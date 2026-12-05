#!/usr/bin/env python3
"""Kernel-check captured native receipts against the actual policy step state.

Counters describe evidence work committed by accepted transitions. A rejected
revision can compute a candidate atlas before atomically discarding it; its
execution time and discarded computation are not charged by these counters.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import online
import reasoning
import verify

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "solver/results/policy-certificates.json"

# These observed counters are compared with typed projections of the state
# returned by the real decoder and transition, not with the Python oracle.
COUNTERS = [
    "profiles_needed", "profiles_reused", "comparisons_needed", "comparisons_reused",
    "atlas_cells", "atlas_records", "atlas_comparisons", "atlas_profiles_needed",
    "atlas_profiles_reused", "atlas_comparisons_needed", "atlas_comparisons_reused",
    "cold_profiles_needed", "cold_comparisons_needed", "revision_profiles_needed",
    "revision_comparisons_needed", "cumulative_profiles", "cumulative_comparisons",
    "cumulative_cold_profiles", "cumulative_cold_comparisons",
    "cumulative_revision_profiles", "cumulative_revision_comparisons",
]


def aspiration(target, preferred):
    return {"kind": "aspiration", "target": target, "scales": [1] * len(target),
            "preferred": preferred}


def campaigns():
    atlas = {"dimensions": 2, "actions": 2, "outcomes": 2, "states": [
        {"terminal": [0, 0], "actions": [
            {"id": a, "outcomes": [
                {"id": 0, "next": 1, "costs": [0, 0]},
                {"id": 1, "next": 1, "costs": [5, 5]}]} for a in range(2)]},
        {"terminal": [0, 0], "actions": [
            {"id": a, "outcomes": [{"id": 0, "next": 1, "costs": costs}]}
            for a, costs in enumerate([[0, 4], [4, 0]])]},
    ]}
    revision_start = copy.deepcopy(atlas)
    revision_start["states"][1]["terminal"] = [1, 0]
    revised = copy.deepcopy(atlas)
    rejected = copy.deepcopy(atlas)
    rejected["states"][1]["terminal"] = [100, 100]
    duplicate = {"dimensions": 2, "actions": 4, "outcomes": 1, "states": [
        {"terminal": [0, 0], "actions": [
            {"id": a, "outcomes": [{"id": 0, "next": 0, "costs": costs}]}
            for a, costs in enumerate([[0, 4], [2, 3], [2, 3], [4, 0]])]},
    ]}
    return {
        "atlas": [
            ({"op": "start", "model": atlas, "weights": [1, 1], "horizon": 2, "state": 0}, True),
            ({"op": "outcome", "outcome": 0}, True),
        ],
        "revision": [
            ({"op": "start", "model": revision_start, "weights": [1, 1], "horizon": 1, "state": 0}, True),
            ({"op": "revise", "model": revised, "weights": [1, 1]}, True),
        ],
        "same": [
            ({"op": "start", "model": revised, "weights": [1, 1], "horizon": 1, "state": 0}, True),
            ({"op": "revise", "model": revised, "weights": [1, 1]}, True),
        ],
        "rejection": [
            ({"op": "start", "model": atlas, "weights": [1, 1], "horizon": 1, "state": 1}, True),
            ({"op": "revise", "model": rejected, "weights": [1, 1]}, False),
            ({"op": "inspect"}, True),
            ({"op": "checkpoint"}, True),
        ],
        "identity": [
            ({"op": "start", "model": duplicate, "preference": aspiration([2, 3], 2),
              "horizon": 1, "state": 0}, True),
            ({"op": "preference", "preference": aspiration([2, 3], 1)}, True),
        ],
    }


def capture(binary: Path):
    transcript, records = bytearray(), []
    for name, requests in campaigns().items():
        with online.Native(binary, args=["policy"]) as native:
            seq, epoch = 0, 0
            for index, (values, accepted) in enumerate(requests):
                request = copy.deepcopy(values)
                if request["op"] != "start":
                    request.update(seq=seq, epoch=epoch)
                reply = native.exchange(request)
                transcript.extend(native.last_line)
                verify.need(reply["ok"] is accepted, f"unexpected policy admission at {name}/{index}")
                if reply["ok"]:
                    seq, epoch = reply["observation"]["next_seq"], reply["observation"]["epoch"]
                records.append({"case": name, "index": index, "request": request, "reply": reply})
    return bytes(transcript), records


def lean_int(value):
    verify.need(type(value) is int, "policy certificate integer required")
    return str(value) if value >= 0 else "(" + str(value) + ")"


def lean_bool(value):
    verify.need(type(value) is bool, "policy certificate boolean required")
    return str(value).lower()


def lean_list(values, encode=lean_int):
    verify.need(type(values) is list, "policy certificate list required")
    return "[" + ",".join(encode(value) for value in values) + "]"


def lean_json(value):
    if value is None:
        return "Json.null"
    if type(value) is bool:
        return "Json.bool " + lean_bool(value)
    if type(value) is int:
        return "toJson (" + lean_int(value) + " : Int)"
    if type(value) is str:
        return "Json.str " + json.dumps(value, ensure_ascii=False)
    if type(value) is list:
        return "Json.arr #[" + ",".join("(" + lean_json(v) + ")" for v in value) + "]"
    verify.need(type(value) is dict, "policy certificate unsupported JSON value")
    return "Json.mkObj [" + ",".join("(" + json.dumps(key) + "," + lean_json(item) + ")"
                                      for key, item in value.items()) + "]"


HEADER = r'''import OnlinePolicy
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace PolicyReceipt
open Lean
structure Receipt where
  objective : String
  state : Nat
  remaining : Nat
  seq : Nat
  epoch : Nat
  selected : Option (Nat × List Int)
  action : Option Nat
  catalogue : List (Nat × List Int)
  frontier : List (Nat × List Int)
  policies : List (Nat × Bool × List Int)
  spent : List Nat
  budget : List Nat
  initial : List Nat
  objectiveCost : Option Int
  ids : List Nat
  counts : List Nat
  updates : List (Nat × Nat × List Nat × Nat × Nat × Nat)
  reset : Bool
  deriving DecidableEq
def preserve (old : Option OnlinePolicy.Packed)
    (reply : Except String (OnlinePolicy.Packed × Json)) : Option OnlinePolicy.Packed :=
  match reply with
  | .error _ => old
  | .ok (next, _) => some next
'''


def projection_source():
    return r'''
def layerUpdates {n a o d h : Nat}
    {M : OptimalController.Model Nat (Fin n) (Fin a) (Fin o)}
    (layer : PolicyAtlas.Layer M d h) : List (Nat × Nat × List Nat × Nat × Nat × Nat) :=
  (List.finRange n).map (fun s =>
    let w := layer.work.get s
    (s.val,h,w.profileIds,w.profilesReused,w.comparisons,w.comparisonsReused))
def atlasUpdates {n a o d : Nat}
    {M : OptimalController.Model Nat (Fin n) (Fin a) (Fin o)} :
    {h : Nat} → PolicyAtlas.Atlas M d h → List (Nat × Nat × List Nat × Nat × Nat × Nat)
  | 0, .zero layer => layerUpdates layer
  | _ + 1, .succ layer lower => atlasUpdates lower ++ layerUpdates layer
inductive Result where
  | error (message : String)
  | ok (receipt : Receipt)
  deriving DecidableEq
def project (changed cold : Bool) (reply : Except String (OnlinePolicy.Packed × Json)) : Result :=
  match reply with
  | .error message => .error message
  | .ok (packed, _) =>
    let selected := OnlinePolicy.selected packed
    let root := (PolicyAtlas.top packed.atlas).work.get packed.state
    let profiles := if changed then PolicyAtlas.profileWork packed.atlas else 0
    let comparisons := if changed then PolicyAtlas.comparisonWork packed.atlas else 0
    .ok ⟨if packed.aspiration.isSome then "aspiration-coordinatewise-worst" else "weighted-coordinatewise-worst",
      packed.state.val,packed.horizon,packed.nextSeq,packed.epoch,
      selected.map (fun p => (p.id,p.profile)),
      (OnlinePolicy.selectedRecord packed).bind (fun r => OnlinePolicy.firstAction r.policy),
      packed.pareto.val.catalogue.map (fun p => (p.id,p.profile)),
      (ParametricPareto.frontier packed.pareto.val).map (fun p => (p.id,p.profile)),
      packed.records.val.map (fun r => (r.id,r.admitted,r.profile)),
      packed.spent,packed.budget,packed.initialBound,
      if packed.aspiration.isSome then selected.map
        (ParetoAspiration.Preference.objective packed.pareto.val.axes (OnlinePolicy.preferenceOf packed)) else none,
      if changed then root.profileIds else [],
      [if changed then root.profileIds.length else 0,
       if changed then root.profilesReused else packed.records.val.length,
       if changed then root.comparisons else 0,
       if changed then root.comparisonsReused else
         ((PolicyAtlas.top packed.atlas).paretos.get packed.state).val.comparisons.length,
       (packed.n+1)*(packed.horizon+1),PolicyAtlas.recordCount packed.atlas,PolicyAtlas.matrixCount packed.atlas,
       profiles,if changed then PolicyAtlas.profileReuse packed.atlas else PolicyAtlas.recordCount packed.atlas,
       comparisons,if changed then PolicyAtlas.comparisonReuse packed.atlas else PolicyAtlas.matrixCount packed.atlas,
       if cold then profiles else 0,if cold then comparisons else 0,
       if cold then 0 else profiles,if cold then 0 else comparisons,
       packed.cumulativeProfiles,packed.cumulativeComparisons,packed.coldProfiles,packed.coldComparisons,
       packed.cumulativeProfiles-packed.coldProfiles,packed.cumulativeComparisons-packed.coldComparisons],
      if changed then atlasUpdates packed.atlas else [],cold⟩
'''


def projection_expression(record):
    operation = record["request"]["op"]
    changed = operation in {"start", "revise", "checkpoint", "rebase"}
    cold = operation in {"start", "checkpoint", "rebase"}
    return "project " + lean_bool(changed) + " " + lean_bool(cold) + " reply_" + receipt_name(record)


def lean_point(point):
    return "(" + lean_int(point["id"]) + "," + lean_list(point["profile"]) + ")"


def lean_optional(value, encode=lean_int):
    return "none" if value is None else "some " + encode(value)


def receipt_value(reply):
    if not reply["ok"]:
        return "Result.error " + json.dumps(reply["error"])
    value = reply["observation"]
    policy = lambda p: "(" + lean_int(p["id"]) + "," + lean_bool(p["admitted"]) + "," + \
        lean_list(p["profile"]) + ")"
    update = lambda u: "(" + lean_int(u["state"]) + "," + lean_int(u["remaining"]) + "," + \
        lean_list(u["recomputed_ids"]) + "," + lean_int(u["profiles_reused"]) + "," + \
        lean_int(u["comparisons_needed"]) + "," + lean_int(u["comparisons_reused"]) + ")"
    fields = [json.dumps(value["objective"]), lean_int(value["state"]), lean_int(value["remaining"]),
              lean_int(value["next_seq"]), lean_int(value["epoch"]), lean_optional(value["selected"], lean_point),
              lean_optional(value["action"]), lean_list(value["catalogue"], lean_point),
              lean_list(value["frontier"], lean_point), lean_list(value["policies"], policy),
              lean_list(value["spent"]), lean_list(value["budget"]), lean_list(value["initial_bound"]),
              lean_optional(value.get("objective_cost")), lean_list(value["recomputed_ids"]),
              lean_list([value[field] for field in COUNTERS]), lean_list(value["atlas_updates"], update),
              lean_bool(value["problem_reset"])]
    return "Result.ok ⟨" + ",".join(fields) + "⟩"


def receipt_name(record):
    return record["case"] + str(record["index"])


def typed_input(model):
    rows = []
    for row in model["states"]:
        actions = []
        for action in row["actions"]:
            branches = ["⟨" + lean_int(outcome["id"]) + "," + lean_int(outcome["next"]) + "," +
                        lean_list(outcome["costs"]) + "⟩" for outcome in action["outcomes"]]
            actions.append("⟨" + lean_int(action["id"]) + ",[" + ",".join(branches) + "]⟩")
        rows.append("⟨" + lean_list(row["terminal"]) + ",[" + ",".join(actions) + "]⟩")
    return "⟨" + lean_int(len(model["states"])-1) + "," + lean_int(model["actions"]-1) + "," + \
        lean_int(model["outcomes"]-1) + ",⟨⟨" + lean_int(model["dimensions"]) + ",#[" + \
        ",".join(rows) + "]⟩,by decide⟩⟩"


def typed_core(record, previous):
    request, name = record["request"], receipt_name(record)
    operation = request["op"]
    definitions = ""
    if "model" in request:
        definitions += f"def input_{name} : OnlineController.Input := {typed_input(request['model'])}\n"
    if operation == "start":
        preference = request.get("preference")
        weights = request.get("weights", [0]*request["model"]["dimensions"])
        parameters = "none" if preference is None else "some ⟨" + lean_list(preference["target"]) + "," + \
            lean_list(preference["scales"]) + "," + lean_int(preference["preferred"]) + "⟩"
        expression = f"let next := OnlinePolicy.start input_{name} {lean_list(weights)} " + \
            f"{lean_int(request['horizon'])} {lean_int(request['state'])} ({parameters}); " + \
            ".ok (next,OnlinePolicy.observeWork next true)"
    else:
        statements = [f"let some old := {previous} | throw \"policy session not started\""]
        if operation == "revise":
            statements.extend([f"let next ← OnlinePolicy.revise old input_{name} {lean_list(request['weights'])}",
                               "return (next,OnlinePolicy.observeWork next false)"])
        elif operation == "outcome":
            verify.need(request["outcome"] == 0, "focused outcome must use the carrier's first element")
            statements.extend(["let next ← OnlinePolicy.acceptOutcome old ⟨0,Nat.zero_lt_succ old.o⟩",
                               "return (next,OnlinePolicy.observeIdle next)"])
        elif operation == "preference":
            pref = request["preference"]
            parameters = "⟨" + lean_list(pref["target"]) + "," + lean_list(pref["scales"]) + "," + \
                lean_int(pref["preferred"]) + "⟩"
            statements.extend(["let next := OnlinePolicy.withPreference {old with nextSeq := old.nextSeq + 1} " +
                               "(.aspiration " + parameters + ")", "return (next,OnlinePolicy.observeIdle next)"])
        elif operation == "parameters":
            statements.extend(["let next := {old with weights := " + lean_list(request["weights"]) +
                               ", aspiration := none, nextSeq := old.nextSeq + 1}",
                               "return (next,OnlinePolicy.observeIdle next)"])
        elif operation == "checkpoint":
            statements.extend(["let next ← OnlinePolicy.reconstruct old old.horizon old.state old.budget old.spent false",
                               "return (next,OnlinePolicy.observeWork next true)"])
        else:
            verify.need(operation == "inspect", "unhandled focused operation")
            statements.append("return (old,OnlinePolicy.observeIdle old)")
        expression = "do\n  " + "\n  ".join(statements)
    return definitions + f"def core_{name} : Except String (OnlinePolicy.Packed × Json) := {expression}\n"


def audit_names(records):
    names = {"receipt_" + receipt_name(record) for record in records}
    names.update("decode_" + receipt_name(record) for record in records if "model" in record["request"])
    names.update("start_" + receipt_name(record) for record in records if record["index"] == 0)
    return names


def source(records):
    definitions, claims, audits = [], [], []
    for record in records:
        name = receipt_name(record)
        previous_name = record["case"] + str(record["index"] - 1)
        old = "none" if record["index"] == 0 else "state_" + previous_name
        definitions.append(f"def request_{name} : Json := {lean_json(record['request'])}\n")
        definitions.append(typed_core(record, old))
        definitions.append(f"def reply_{name} := core_{name}\n")
        definitions.append(f"def state_{name} := preserve ({old}) reply_{name}\n")
        if "model" in record["request"]:
            model_json = lean_json(record["request"]["model"])
            definitions.append(f"theorem decode_{name} : OnlineController.decode ({model_json}) = .ok input_{name} := by rfl\n")
        if record["index"] == 0:
            definitions.append(f"theorem start_{name} : OnlinePolicy.step none request_{name} = reply_{name} := by rfl\n")
        claims.append(f"theorem receipt_{name} : {projection_expression(record)} = {receipt_value(record['reply'])} := by decide\n")
    for name in sorted(audit_names(records)):
        audits.append(f"#print axioms PolicyReceipt.{name}\n")
    return HEADER + projection_source() + "".join(definitions + claims) + "end PolicyReceipt\n" + "".join(audits)


def audit(output, expected):
    result = {}
    for line in output.decode().splitlines():
        match = re.fullmatch(r"'PolicyReceipt\.((?:receipt_|decode_|start_)\w+)' depends on axioms: \[(.*)\]", line)
        if match:
            used = sorted(filter(None, (part.strip() for part in match[2].split(","))))
        else:
            match = re.fullmatch(r"'PolicyReceipt\.((?:receipt_|decode_|start_)\w+)' does not depend on any axioms", line)
            verify.need(match is not None, "unexpected policy kernel output: " + line)
            used = []
        verify.need(set(used) <= {"propext", "Classical.choice", "Quot.sound"},
                    "unexpected policy receipt dependency")
        verify.need(match[1] not in result, "duplicate policy receipt audit")
        result[match[1]] = used
    verify.need(set(result) == expected, "incomplete policy receipt audit")
    return result


def corruptions(records):
    by_name = {receipt_name(record): record for record in records}
    targets = [
        ("cold-atlas-record-count", "atlas0", "atlas_records"),
        ("retained-atlas-matrix-count", "atlas1", "atlas_comparisons"),
        ("supported-outcome-recomputation", "atlas1", "atlas_profiles_needed"),
        ("revision-cumulative-work", "revision1", "cumulative_profiles"),
        ("unchanged-model-new-comparison", "same1", "atlas_comparisons_needed"),
        ("equal-profile-identity", "identity0", "selected"),
        ("latent-lower-layer-work", "revision1", "atlas_updates"),
    ]
    for label, name, field in targets:
        record = by_name[name]
        wrong = copy.deepcopy(record["reply"])
        value = wrong["observation"]
        if field == "selected":
            verify.need(value["selected"] == {"id": 2, "profile": [2, 3]}, "duplicate control changed")
            value["selected"]["id"] = 1
        elif field == "atlas_updates":
            lower = next(u for u in value[field] if u["remaining"] == 0 and u["state"] == 1)
            verify.need(lower["recomputed_ids"], "lower-layer revision control is vacuous")
            lower["recomputed_ids"] = []
        else:
            value[field] += 1
        yield label, record, wrong


def kernel_check(records, build, lean, temporary):
    text = source(records)
    path = temporary / "PolicyAccepted.lean"
    path.write_text(text)
    env = dict(os.environ, LEAN_PATH=str(temporary) + os.pathsep + str(build.resolve()))

    def compile_file(file, output=False):
        command = [lean, "-DwarningAsError=true", "--root=" + str(temporary)]
        if output:
            command.extend(["-o", str(file.with_suffix(".olean"))])
        command.append(str(file))
        return subprocess.run(command, env=env, capture_output=True, timeout=240)

    checked = compile_file(path, output=True)
    verify.need(checked.returncode == 0 and not checked.stderr,
                "kernel rejected captured policy receipts:\n" + (checked.stdout + checked.stderr).decode())
    dependencies = audit(checked.stdout, audit_names(records))
    refused = []
    for label, record, wrong in corruptions(records):
        file = temporary / ("PolicyRejected_" + label + ".lean")
        file.write_text("import PolicyAccepted\nset_option maxRecDepth 32768\n"
                        "set_option maxHeartbeats 16000000\nopen PolicyReceipt\n"
                        "theorem refused : " + projection_expression(record) + " = " + receipt_value(wrong) + " := by decide\n")
        result = compile_file(file)
        diagnostic = (result.stdout + result.stderr).decode()
        verify.need(result.returncode != 0 and "tactic 'decide' proved that the proposition" in diagnostic
                    and "is false" in diagnostic,
                    "corrupt policy receipt did not fail for the expected logical reason: " + label + "\n" + diagnostic)
        refused.append(label)
    return {"captured_runtime_receipts": len(records), "kernel_start_step_bridges": sum(r["index"] == 0 for r in records),
            "kernel_model_decoder_bridges": sum("model" in r["request"] for r in records), "false_receipts_refused": refused,
            "source_sha256": hashlib.sha256(text.encode()).hexdigest(), "proof_dependencies": dependencies,
            "checked_fields": ["objective", "state", "remaining", "next_seq", "epoch", "selected", "action",
                "catalogue", "frontier", "policies[id,admitted,profile]", "spent", "budget", "initial_bound",
                "objective_cost", "recomputed_ids", *COUNTERS, "atlas_updates", "problem_reset"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hma-policy-certificates-") as directory:
            temporary = Path(directory)
            build = args.lean_dir or temporary / "proof"
            if args.lean_dir is None:
                reasoning.cold_build(build, args.lean, ["policy"])
            shared = os.environ.get("HMA_REASONING_BINARY")
            binary = Path(shared) if shared else reasoning.build_binary(build, args.lean, temporary / "native", ["policy"])
            first, records = capture(binary)
            second, repeated = capture(binary)
            verify.need(first == second and records == repeated,
                        "policy certificate native transcripts differ byte-exactly")
            certificates = kernel_check(records, build, args.lean, temporary)
            report = {"schema": 1, "engine": "captured-policy-core-transition-kernel-equalities",
                "native_two_process_bytes": "EXACT", "native_transcript_sha256": hashlib.sha256(first).hexdigest(),
                "kernel": certificates,
                "receipts": [{"case": r["case"], "index": r["index"], "op": r["request"]["op"],
                    "accepted": r["reply"]["ok"],
                    "response_sha256": hashlib.sha256(verify.canonical(r["reply"]).encode()).hexdigest()}
                    for r in records],
                "counter_scope": "evidence work committed by accepted transitions",
                "boundaries": [
                    "Rejected revisions may compute a candidate atlas before atomically discarding it; their work is not committed to cumulative evidence counters.",
                    "These counters do not measure execution time, all machine instructions, allocations, or work discarded by rejected requests.",
                    "Every concrete model decoder is linked by kernel definitional equality to its captured JSON input, and each startup is linked to OnlinePolicy.step. Subsequent checks execute actual OnlinePolicy.revise/acceptOutcome/reconstruct/withPreference definitions over carried typed states; captured output fields are compared by decide with typed projections.",
                    "The captured receipt projection checks every named counter and all per-cell work receipts, with current policy/profile/frontier/choice/budget fields; it does not serialize every retained policy tree.",
                    "The compiler, process I/O, and Python encoding remain checked execution boundaries rather than universal theorems.",
                ]}
            encoded = verify.canonical(report)
            if args.record:
                RESULT.write_text(encoded)
            else:
                verify.need(RESULT.is_file() and RESULT.read_text() == encoded,
                            "recorded policy certificates are absent or stale")
            print(f"POLICY CERTIFICATE GATE PASS: {len(records)} captured runtime receipts kernel-checked through "
                  f"actual OnlinePolicy transitions; {len(certificates['false_receipts_refused'])} false nearby receipts "
                  "kernel-rejected; accepted-transition evidence counters; raw bytes EXACT")
        return 0
    except (verify.Rejected, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print("POLICY CERTIFICATE GATE REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
