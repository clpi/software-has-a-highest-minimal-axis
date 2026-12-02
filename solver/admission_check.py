#!/usr/bin/env python3
"""Check derived HMA admission, full output equivalence, and native replay receipts."""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import online
import online_check
import verify

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "solver/results/admission.json"

HEADER = r'''import OnlineHmaTotality
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Hma HmaReplay HmaCertified
namespace AdmissionControls
def row00 : Fin 2 → Bool := fun _ => false
def row01 : Fin 2 → Bool := fun a => decide (a = 1)
def row10 : Fin 2 → Bool := fun a => decide (a = 0)
def row11 : Fin 2 → Bool := fun _ => true
def full : Inst (Fin 2) Bool (Fin 2) Bool where
  axes := [0,1]
  axesnodup := by decide
  axescomplete := by decide
  comps := [0,1]
  contract := [row00,row01,row10,row11]
  beh := fun x b => x b
  edges := [[0,1]]
  weight := fun _ => 1
  weightpos := by intro e he hs; decide
def short : Inst (Fin 2) Bool (Fin 2) Bool := {full with contract := [row00,row01,row10]}
def changed : Inst (Fin 2) Bool (Fin 2) Bool :=
  {full with beh := fun x b => if !x 0 && !x 1 then true else x b}
def edgeChanged : Inst (Fin 2) Bool (Fin 2) Bool :=
  {full with weight := fun _ => 5, weightpos := by intro e he hs; decide}
def empty : Inst (Fin 2) Bool (Fin 2) Bool := {full with contract := []}
def reordered : Inst (Fin 2) Bool (Fin 2) Bool :=
  {full with axes := [1,0], axesnodup := by decide, axescomplete := by decide}
def recomped : Inst (Fin 2) Bool (Fin 2) Bool := {full with comps := [1,0]}
def zero : Inst (Fin 0) Bool (Fin 0) Bool where
  axes := []
  axesnodup := by decide
  axescomplete := by decide
  comps := []
  contract := []
  beh := fun x b => b.elim0
  edges := []
  weight := fun _ => 1
  weightpos := by intro e he hs; decide
def original (I : Inst (Fin 2) Bool (Fin 2) Bool) := render I (livelist I) finLexPrefer
def fullStart : Session full := ⟨start full (by decide),1,0⟩
def shortStart : Session short := ⟨start short (by decide),1,0⟩
def carried (rows : List (Fin 2 → Bool)) : Certified full :=
  ⟨HmaExecutable.rebuild full rows, HmaExecutable.rebuild_valid full (by decide) rows⟩
def missingStart : Session full := ⟨carried [row00],7,4⟩
def duplicateStart : Session full := ⟨carried (full.contract ++ full.contract),1,0⟩
def stats {I : Inst (Fin 2) Bool (Fin 2) Bool}
    (result : Option (Session I × Nat × Nat)) : Option (List Nat) :=
  result.map (fun (next,added,removed) =>
    [next.state.val.rows.length,next.nextSeq,next.epoch,added,removed])
'''

# Each wrong value is a false proposition that must fail by kernel reduction.
CLAIMS = [
    ("append_work", "stats (advance short full shortStart 1 0)", "some [4,2,0,3,0]", "some [4,2,0,0,0]"),
    ("withdraw_work", "stats (advance full short fullStart 1 0)", "some [3,2,0,0,3]", "some [3,2,0,0,0]"),
    ("replace_work", "stats (advance full changed fullStart 1 0)", "some [4,2,0,3,3]", "some [4,2,0,0,0]"),
    ("edges_reuse_pairs", "stats (advance full edgeChanged fullStart 1 0)", "some [4,2,0,0,0]", "none"),
    ("withdraw_all", "stats (advance full empty fullStart 1 0)", "some [0,2,0,0,6]", "some [0,2,0,0,4]"),
    ("unmatched_finish_refused", "(finish full missingStart.state finLexPrefer).isNone", "true", "false"),
    ("unmatched_rows_repaired", "stats (advance full full missingStart 7 4)", "some [4,8,4,6,0]", "none"),
    ("duplicate_rows_accepted", "stats (advance full full duplicateStart 1 0)", "some [8,2,0,0,0]", "none"),
    ("rebase_dimensions", "(rebase full zero (by decide) fullStart 1 0).map (fun s => [s.state.val.rows.length,s.nextSeq,s.epoch])", "some [0,2,1]", "some [0,2,0]"),
    ("stale_sequence", "stats (advance full full fullStart 0 0)", "none", "some [4,2,0,0,0]"),
    ("stale_epoch", "stats (advance full full fullStart 1 1)", "none", "some [4,2,0,0,0]"),
    ("axis_order_boundary", "stats (advance full reordered fullStart 1 0)", "none", "some [4,2,0,0,0]"),
    ("component_order_boundary", "stats (advance full recomped fullStart 1 0)", "none", "some [4,2,0,0,0]"),
    ("changed_minimal_complete", "(original changed).minimal", "[[1],[0]]", "[[0]]"),
    ("changed_choice", "(original changed).chosen", "some [0]", "some [1]"),
    ("empty_choice", "(original empty).chosen", "some []", "none"),
]

DERIVED = [
    ("append", "short", "full", "shortStart", 1, 0, "[[0,1]]"),
    ("withdraw", "full", "short", "fullStart", 1, 0, "[[0,1]]"),
    ("replace", "full", "changed", "fullStart", 1, 0, "[[1],[0]]"),
    ("edges", "full", "edgeChanged", "fullStart", 1, 0, "[[0,1]]"),
    ("empty", "full", "empty", "fullStart", 1, 0, "[[]]"),
    ("unmatched", "full", "full", "missingStart", 7, 4, "[[0,1]]"),
    ("duplicates", "full", "full", "duplicateStart", 1, 0, "[[0,1]]"),
]

GENERAL = [
    "HmaReconcile.reconcile_total", "HmaReconcile.reconcile_some_iff_schema",
    "HmaReconcile.finish_total", "HmaReconcile.solve_original_value",
    "HmaReconcile.reconcile_matches_batch", "HmaReconcile.reconcile_nodup",
    "HmaReconcile.advance_total", "HmaReconcile.advance_pair_balance",
    "HmaReconcile.advance_some_iff_schema_clock", "HmaReconcile.rebase_total",
    "OnlineHmaTotality.advance_total", "OnlineHmaTotality.rebase_total",
    "OnlineHmaTotality.observe_total", "OnlineHmaTotality.advance_observe_total",
    "OnlineHmaTotality.rebase_observe_total", "OnlineHmaTotality.start_observe_total",
    "OnlineHmaTotality.checkpoint_observe_total",
]


def source() -> str:
    result = HEADER
    for name, expression, correct, _ in CLAIMS:
        result += f"theorem {name} : {expression} = {correct} := by decide\n"
    for name, old, new, session, seq, epoch, minima in DERIVED:
        result += f'''theorem derived_{name} :
    ∃ next additions removals output,
      advance {old} {new} {session} {seq} {epoch} = some (next,additions,removals) ∧
      finish {new} next.state finLexPrefer = some output ∧
      output.value = original {new} ∧ output.value.minimal = {minima} := by
  obtain ⟨next, additions, removals, output, ha, _, hf, heq, _, _⟩ :=
    HmaReconcile.advance_total {old} {new} {session} rfl rfl {seq} {epoch} rfl rfl finLexPrefer
  have ho : output.value = original {new} :=
    heq.trans (HmaReconcile.solve_original_value {new} next.state.property.1 finLexPrefer)
  refine ⟨next, additions, removals, output, ha, hf, ho, ?_⟩
  rw [ho]
  decide
'''
    result += "end AdmissionControls\n"
    for name in proof_names():
        result += f"#print axioms {name}\n"
    return result


def proof_names() -> list[str]:
    return (["AdmissionControls." + c[0] for c in CLAIMS] +
            ["AdmissionControls.derived_" + c[0] for c in DERIVED] + GENERAL)


def audit(output: bytes) -> dict:
    result = {}
    for line in output.decode().splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if match:
            used = sorted(filter(None, (x.strip() for x in match[2].split(","))))
        else:
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            verify.need(match is not None, "unexpected admission audit line: " + line)
            used = []
        verify.need(set(used) <= {"propext", "Classical.choice", "Quot.sound"},
                    "unexpected admission proof dependency")
        verify.need(match[1] not in result, "duplicate admission audit declaration")
        result[match[1]] = used
    verify.need(set(result) == set(proof_names()), "admission proof audit incomplete")
    return result


def native_cases() -> dict:
    rows = [[[str(a), str(b)], [str(a), str(b)]] for a in (0, 1) for b in (0, 1)]
    full = {"axes": 2, "components": 2, "scope": "admission", "domains": [["0", "1"], ["0", "1"]],
            "rows": rows, "edges": [[[0, 1], 1]]}
    short, changed, edges, empty = (copy.deepcopy(full) for _ in range(4))
    short["rows"].pop()
    changed["rows"][0][1] = ["1", "1"]
    edges["edges"][0][1] = 5
    empty["rows"] = []
    return {"append": (short, full, 3, 0), "withdraw": (full, short, 0, 3),
            "replace": (full, changed, 3, 3), "edges": (full, edges, 0, 0),
            "empty": (full, empty, 0, 6)}


def execute_native(binary: Path) -> tuple[bytes, dict]:
    raw, receipts = bytearray(), {}

    def exchange(native, request):
        reply = native.exchange(request)
        raw.extend(native.last_line)
        return reply

    for name, (before, after, additions, removals) in native_cases().items():
        with online_check.native_session(binary) as native:
            verify.need(exchange(native, {"op": "start", "input": before})["ok"], name + " start refused")
            reply = exchange(native, {"op": "advance", "seq": 1, "epoch": 0, "input": after})
            verify.need(reply["ok"], name + " valid advance refused")
            observation = reply["observation"]
            verify.need((observation["pair_additions"], observation["pair_removals"]) == (additions, removals),
                        name + " incremental pair work differs")
            verify.need((observation["next_seq"], observation["epoch"]) == (2, 0), name + " invalid clock")
        with online_check.native_session(binary) as native:
            batch = exchange(native, {"op": "start", "input": after})
            verify.need(batch["ok"], name + " batch refused")
            verify.need(observation["result"] == batch["observation"]["result"],
                        name + " complete result differs from fresh solve")
        receipts[name] = {"pair_additions": additions, "pair_removals": removals,
                          "complete_result_matches_fresh": True,
                          "result_sha256": hashlib.sha256(verify.canonical(observation["result"]).encode()).hexdigest()}

    full = native_cases()["withdraw"][0]
    zero = {"axes": 0, "components": 0, "scope": "zero", "domains": [], "rows": [], "edges": []}
    with online_check.native_session(binary) as native:
        baseline = exchange(native, {"op": "start", "input": full})["observation"]
        attacks = []
        for label, seq, epoch in (("sequence", 0, 0), ("epoch", 1, 1)):
            attacks.append((label, {"op": "advance", "seq": seq, "epoch": epoch, "input": full}))
        for label, field, value in (("scope", "scope", "changed"),
                                    ("domains", "domains", [["0", "1", "2"], ["0", "1"]]),
                                    ("dimensions", "axes", 3),
                                    ("duplicate_rows", "rows", full["rows"] + full["rows"][:1])):
            altered = copy.deepcopy(full)
            altered[field] = value
            attacks.append((label, {"op": "advance", "seq": 1, "epoch": 0, "input": altered}))
        for label, attack in attacks:
            verify.need(not exchange(native, attack)["ok"], "native accepted invalid " + label)
            inspection = exchange(native, {"op": "inspect", "seq": 1, "epoch": 0})
            verify.need(inspection["ok"], "inspection refused after " + label)
            current = inspection["observation"]
            verify.need(all(current[key] == baseline[key] for key in ("result", "cells", "support", "rows")),
                        "refusal mutated carried state: " + label)
        checkpoint = exchange(native, {"op": "checkpoint", "seq": 1, "epoch": 0})
        verify.need(checkpoint["ok"] and checkpoint["observation"]["result"] == baseline["result"],
                    "checkpoint changed complete result")
        rebased = exchange(native, {"op": "rebase", "seq": 1, "epoch": 0, "input": zero})
        verify.need(rebased["ok"] and rebased["observation"]["next_seq"] == 2 and
                    rebased["observation"]["epoch"] == 1, "dimension-changing rebase refused")
    with online_check.native_session(binary) as native:
        batch = exchange(native, {"op": "start", "input": zero})
        verify.need(batch["ok"] and rebased["observation"]["result"] == batch["observation"]["result"],
                    "rebase complete result differs from fresh solve")
    receipts["rebase_zero"] = {"next_seq": 2, "epoch": 1, "complete_result_matches_fresh": True}
    receipts["refusals"] = {"cases": [label for label, _ in attacks], "state_preserved": True}
    receipts["checkpoint"] = {"complete_result_preserved": True, "clock_preserved": True}
    return bytes(raw), receipts


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--emit-source", action="store_true")
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--binary", type=Path)
    args = parser.parse_args()
    if args.emit_source:
        sys.stdout.write(source())
        return 0
    verify.need(args.lean_dir is not None, "admission checks require cold-built gate modules")
    lean = os.environ.get("LEAN", "lean")
    # The standing gate gives one clean import directory. Development may supply
    # a secondary import path explicitly while the required modules remain local.
    env = dict(os.environ, LEAN_PATH=str(args.lean_dir))
    for module in ("ReconcileTotality", "OnlineHmaTotality"):
        verify.need((args.lean_dir / (module + ".olean")).is_file(), "missing compiled " + module)
    text = source()
    with tempfile.TemporaryDirectory(prefix="hma-admission-") as directory:
        directory = Path(directory)
        generated = []
        for seed in (11, 29):
            process = subprocess.run([sys.executable, str(Path(__file__).resolve()), "--emit-source"],
                env=dict(os.environ, PYTHONHASHSEED=str(seed)), capture_output=True, timeout=60)
            verify.need(process.returncode == 0 and not process.stderr, "admission source generation failed")
            generated.append(process.stdout)
        verify.need(text.encode() == generated[0] == generated[1], "admission sources differ byte-for-byte")

        def compile_file(path):
            return subprocess.run([lean, "-DwarningAsError=true", "--root=" + str(directory), str(path)],
                                  env=env, capture_output=True, timeout=180)

        path = directory / "Accepted.lean"
        path.write_text(text)
        compilations = [compile_file(path), compile_file(path)]
        for result in compilations:
            verify.need(result.returncode == 0 and not result.stderr,
                        "kernel rejected admission controls:\n" + (result.stdout + result.stderr).decode())
        verify.need(compilations[0].stdout == compilations[1].stdout, "kernel audit bytes differ")
        audited = audit(compilations[0].stdout)
        for name, expression, _, wrong in CLAIMS:
            path = directory / ("Rejected_" + name + ".lean")
            path.write_text(HEADER + f"theorem claimed : {expression} = {wrong} := by decide\nend AdmissionControls\n")
            result = compile_file(path)
            diagnostic = (result.stdout + result.stderr).decode()
            verify.need(result.returncode != 0 and "tactic 'decide' proved that the proposition" in diagnostic
                        and "is false" in diagnostic,
                        "false admission claim did not fail for the expected logical reason: " + name + "\n" + diagnostic)
        binary = args.binary or (Path(os.environ["HMA_REASONING_BINARY"]) if os.environ.get("HMA_REASONING_BINARY") else
                                 online.build_binary(args.lean_dir, lean, directory))
        first, receipts = execute_native(binary)
        second, again = execute_native(binary)
        verify.need(first == second and receipts == again, "native admission transcripts differ byte-for-byte")
        report = {"schema": 1, "mode": "derived-admission-and-complete-output",
                  "kernel_closed_controls": len(CLAIMS), "derived_closed_outputs": len(DERIVED),
                  "false_claims_refused": [item[0] for item in CLAIMS],
                  "source_sha256": hashlib.sha256(text.encode()).hexdigest(),
                  "source_two_process_bytes": "EXACT", "kernel_audit_two_process_bytes": "EXACT",
                  "native_two_process_bytes": "EXACT", "native_transcript_sha256": hashlib.sha256(first).hexdigest(),
                  "proof_dependencies": audited, "native": receipts,
                  "boundaries": ["JSON decoder and Python wire encoding are checked, not universally proved",
                                 "compiler and process execution are outside the kernel theorem",
                                 "pure reconciliation requires identical ordered axis/component lists",
                                 "native advance also requires identical scope/domains and dimensions",
                                 "correct sequence and epoch are required; rebase changes schema explicitly",
                                 "typed carried state includes Valid; row matching and uniqueness are not admission premises"]}
        encoded = verify.canonical(report)
        if args.record:
            RESULT.write_text(encoded)
        else:
            verify.need(RESULT.is_file() and RESULT.read_text() == encoded, "recorded admission checks are absent or stale")
        print(f"ADMISSION GATE PASS: {len(CLAIMS)} closed controls, {len(DERIVED)} derived complete outputs; "
              f"{len(CLAIMS)} false claims refused; native advance/rebase/batch checks exact; two-run bytes EXACT")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
