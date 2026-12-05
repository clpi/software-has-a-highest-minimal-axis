#!/usr/bin/env python3
"""Check carried qualification, append epochs, and exact compact continuation.

Every distinct active prefix is evaluated through the original Lean definitions.
The independent scheduling oracle enumerates complete finite policies. Native
replay checks compare raw bytes, including every suffix after every checkpoint.
Small captured append/restore transitions are also reduced by ordinary decide.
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

import autonomous_check
import certified
import certified_check
import incremental
import online
import policy_check
from policy_certificate_check import lean_json
import qualification_check
import verify

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "solver/results/streaming.json"


def sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def digest(value) -> str:
    return sha(verify.canonical(value).encode())


def choose_two(n: int) -> int:
    return n * (n - 1) // 2


class Campaign:
    """Expected progress and work are derived before observing the native reply."""

    def __init__(self, native, fixture, expected, lean, build, captures):
        self.native = native
        self.fixture = certified.normalized(fixture)
        self.source = None
        self.expected, self.lean, self.build = expected, lean, build
        self.captures = captures
        self.policy = policy_check.Reference()
        self.processed = 0
        self.prior, self.epoch_batches = [], []
        self.initial_weights, self.initial_preference = [], None
        self.initial_horizon = self.epoch_start = 0
        self.requests, self.raw, self.successful = [], [], []
        self.snapshots, self.decisions, self.arrivals, self.refusals = [], [], [], []
        self.original_inputs = set()
        self.observation = None

    def command(self, op, **fields):
        return {"op": op, "seq": self.policy.seq, "epoch": self.policy.epoch, **fields}

    def exchange(self, request, accepted=True):
        reply = self.native.exchange(request)
        self.requests.append(copy.deepcopy(request))
        self.raw.append(self.native.last_line)
        verify.need(reply["ok"] == accepted, "unexpected streaming admission: " +
                    verify.canonical([request, reply]))
        if accepted:
            self.successful.append(copy.deepcopy(request))
            return reply["observation"]
        return reply["error"]

    def preference(self):
        return copy.deepcopy(self.policy.aspiration or {"kind": "linear", "weights": self.policy.weights})

    def snapshot(self):
        return {"schema": 1, "instance": online.encode(self.source),
                "prior_batches": self.prior[:], "epoch_batches": self.epoch_batches[:],
                "horizon": self.initial_horizon, "initial_weights": self.initial_weights[:],
                "initial_preference": copy.deepcopy(self.initial_preference),
                "weights": self.policy.weights[:], "preference": self.preference(),
                "next_seq": self.policy.seq, "epoch": self.policy.epoch}

    def check(self, observed, policy, costs=None, execution=None, extra=None):
        costs = costs or [0, 0, 0]
        prefix = copy.deepcopy(self.source)
        prefix["contract"] = prefix["contract"][:self.processed]
        key = digest(prefix)
        self.original_inputs.add(key)
        if key not in self.expected:
            self.expected[key] = verify.compute_expected(prefix, lean=self.lean, build_dir=self.build)
        decoded = online.decode_record(prefix, observed["hma"], self.policy.seq, self.policy.epoch)
        verify.compare_result(self.expected[key], decoded["result"])
        certified_check.check_cells(incremental.Incremental(prefix), decoded, prefix)
        verify.need(observed["hma"]["pair_additions"] == costs[0] and
                    observed["hma"]["pair_removals"] == 0, "streaming pair measurement disagrees")
        batches = self.prior + self.epoch_batches
        verify.need(sum(batches) == self.processed, "independent streaming batch accounting diverged")
        wanted = {"next_seq": self.policy.seq, "epoch": self.policy.epoch,
                  "qualified_rows": self.processed, "total_rows": len(self.source["contract"]),
                  "remaining_rows": len(self.source["contract"]) - self.processed,
                  "cumulative_pairs": choose_two(self.processed),
                  "nonempty_batches": sum(k > 0 for k in batches), "tariff": sum(k*k for k in batches),
                  "hma": observed["hma"], "policy": policy, "executed": execution, **(extra or {})}
        verify.need(verify.canonical(observed) == verify.canonical(wanted),
                    "streaming state, full policy atlas, commitment or work differs from independent evaluation")
        verify.need(policy["spent"][0] == choose_two(self.processed) - choose_two(self.epoch_start),
                    "new commitment rewrote earlier pair work")
        self.observation = copy.deepcopy(observed)
        return observed

    def begin(self, rows, horizon, weights, append=False, preference=None):
        old_rows = len(self.source["contract"]) if self.source else 0
        source = copy.deepcopy(self.fixture)
        source["contract"] = source["contract"][:rows]
        op = "append" if append else "start"
        request = {"op": op, "instance": online.encode(source), "horizon": horizon, "weights": weights}
        if preference is not None:
            request["preference"] = preference
        if append:
            request.update(seq=self.policy.seq, epoch=self.policy.epoch)
        reference = policy_check.Reference()
        if append:
            reference.seq, reference.epoch = self.policy.seq + 1, self.policy.epoch + 1
            self.prior = [k for k in self.prior + self.epoch_batches if k]
        self.policy = reference
        self.epoch_batches = []
        self.initial_horizon, self.epoch_start = horizon, self.processed
        self.source = source
        initial = {"op": "start", "model": qualification_check.model_for(rows, horizon),
                   "state": self.processed*(horizon+1)+horizon, "horizon": horizon, "weights": weights}
        if preference is not None:
            initial["preference"] = preference
        expected = reference.apply(initial)
        self.initial_weights = reference.weights[:]
        self.initial_preference = self.preference()
        extra = None
        if append:
            arrival = {"new_rows": rows-old_rows, "retained_rows": self.processed,
                       "pair_evaluations": 0, "new_commitment": True}
            extra = {"arrival": arrival}
            self.arrivals.append({**arrival, "available_rows": rows, "horizon": horizon,
                                  "old_corpus_complete": self.processed == old_rows,
                                  "retained_pairs": choose_two(self.processed)})
        self.check(self.exchange(request), expected, extra=extra)

    def save(self, capture_restore=False):
        expected = self.policy.apply({"op": "inspect"})
        snap = self.snapshot()
        obs = self.check(self.exchange(self.command("checkpoint")), expected, extra={"checkpoint": snap})
        self.snapshots.append({"at": len(self.requests), "checkpoint": copy.deepcopy(snap),
                               "observation": copy.deepcopy(obs), "capture": capture_restore})
        return snap

    def capture(self, label):
        if self.captures is not None:
            self.captures.append((label, copy.deepcopy(self.successful), copy.deepcopy(self.observation)))

    def tick(self):
        before = self.processed
        expected_before = self.policy.apply({"op": "inspect"})
        batch = expected_before["action"]
        verify.need(type(batch) is int and 0 <= batch <= len(self.source["contract"])-before,
                    "independent policy selected invalid batch")
        edge = autonomous_check.branch(self.policy.model, self.policy.state, batch)
        costs = [before*batch + choose_two(batch), int(batch > 0), batch*batch]
        verify.need(edge is not None and edge["costs"] == costs, "schedule branch work disagrees")
        request = self.command("tick")
        expected = self.policy.apply({"op": "outcome", "outcome": 0})
        self.processed += batch
        self.epoch_batches.append(batch)
        execution = {"action": batch, "before_rows": before, "after_rows": self.processed,
                     "measured_costs": costs, "predicted_costs": costs,
                     "outcome": 0, "next_state": edge["next"]}
        self.check(self.exchange(request), expected, costs, execution)
        self.decisions.append({**execution, "epoch": self.policy.epoch,
                               "selected": expected_before["selected"]})

    def finish(self):
        while self.policy.horizon:
            self.tick()
            self.save()
        verify.need(self.processed == len(self.source["contract"]), "epoch did not finish its declared corpus")

    def change(self, op, **fields):
        request = self.command(op, **fields)
        expected = self.policy.apply(request)
        self.check(self.exchange(request), expected)

    def refuse(self, label, request):
        before = self.snapshot()
        error = self.exchange(request, accepted=False)
        self.refusals.append({"case": label, "error": error})
        verify.need(self.save() == before, "refused request changed the continuation snapshot")

    def challenge_live(self):
        self.refuse("stale_sequence", self.command("inspect", seq=self.policy.seq-1))
        self.refuse("stale_epoch", self.command("inspect", epoch=self.policy.epoch+1))
        self.refuse("injected_action", self.command("tick", action=0))
        self.refuse("injected_measurement", self.command("tick", measured_costs=[0, 0, 0]))
        self.refuse("restore_into_active_process", {"op": "restore", "checkpoint": self.snapshot()})

    def challenge_arrival(self):
        original = online.encode(self.source)
        changes = []
        if original["rows"]:
            changed = copy.deepcopy(original)
            changed["rows"] = changed["rows"][:-1]
            changes.append(("old_row_removed", changed))
            changed = copy.deepcopy(original)
            if changed["components"]:
                changed["rows"][0][1][0] = "changed-observation"
            else:
                changed["rows"][0][0][0] = changed["domains"][0][-1]
            changes.append(("old_row_mutated", changed))
        changed = copy.deepcopy(original)
        changed["domains"][0].append("new-domain-value")
        changes.append(("domains_changed", changed))
        changed = copy.deepcopy(original)
        changed["edges"] = [] if changed["edges"] else [[[], 0]]
        changes.append(("edges_changed", changed))
        for label, changed in changes:
            self.refuse(label, self.command("append", instance=changed, horizon=1, weights=[0, 0, 1]))

    def replays(self):
        proofs, raw = [], bytearray()
        for index, saved in enumerate(self.snapshots):
            with online.Native(self.native_path, args=["qualification"]) as resumed:
                command = {"op": "restore", "checkpoint": saved["checkpoint"]}
                reply = resumed.exchange(command)
                raw.extend(resumed.last_line)
                verify.need(reply["ok"], "producer checkpoint was refused: " + reply.get("error", ""))
                observed = copy.deepcopy(reply["observation"])
                restoration = observed.pop("restoration")
                expected = copy.deepcopy(saved["observation"])
                expected.pop("checkpoint")
                verify.need(verify.canonical(observed) == verify.canonical(expected),
                            "restored state, selection, budgets or atlas differ from producer")
                verify.need(restoration == {"pairs": expected["cumulative_pairs"],
                    "policy_profiles": expected["policy"]["cumulative_cold_profiles"],
                    "policy_comparisons": expected["policy"]["cumulative_cold_comparisons"]},
                    "reconstruction work is not separately and exactly reported")
                if saved["capture"] and self.captures is not None:
                    self.captures.append(("restore_"+str(index), [command], copy.deepcopy(reply["observation"])))
                suffix = bytearray()
                for request, original in zip(self.requests[saved["at"]:], self.raw[saved["at"]:]):
                    resumed.exchange(request)
                    verify.need(resumed.last_line == original, "checkpoint continuation differs byte-for-byte")
                    suffix.extend(resumed.last_line)
                raw.extend(suffix)
                proofs.append({"after_request": saved["at"], "suffix_responses": len(self.requests)-saved["at"],
                               "checkpoint_sha256": digest(saved["checkpoint"]),
                               "suffix_sha256": sha(bytes(suffix)), "reconstruction_work": restoration})
        return proofs, bytes(raw)


def run_case(binary, name, fixture, expected, lean, build, captures):
    with online.Native(binary, args=["qualification"]) as native:
        c = Campaign(native, fixture, expected, lean, build, captures)
        c.native_path = binary
        if name == "X-arrivals":
            c.begin(2, 2, [0, 0, 1]); c.save(); c.challenge_live()
            c.tick(); c.save()
            c.begin(4, 2, [0, 0, 1], append=True); c.save(); c.challenge_arrival()
            point = c.policy.choices()[0][-1]
            c.change("preference", preference={"kind": "aspiration", "target": point["profile"],
                                               "scales": [1, 1, 1], "preferred": point["id"]})
            c.save(); c.tick(); c.save()
            c.change("parameters", weights=[1, 0, 0]); c.save(); c.finish()
            c.begin(6, 2, [0, 1, 0], append=True); c.save(); c.finish()
            catalogue = policy_check.Reference.full_catalogue(policy_check.all_profiles(
                qualification_check.model_for(8, 2), 2, c.processed*3+2))
            balanced = next(p for p in catalogue if p["profile"][1:] == [2, 2])
            c.begin(8, 2, [1, 0, 0], append=True,
                    preference={"kind": "aspiration", "target": balanced["profile"],
                                "scales": [1, 1, 1], "preferred": balanced["id"]})
            c.save(); c.finish()
        elif name == "X-segmentation":
            c.begin(2, 1, [0, 1, 0]); c.save(); c.finish()
            c.begin(8, 1, [0, 1, 0], append=True); c.save(); c.finish()
        elif name == "D":
            c.begin(1, 2, [0, 1, 0]); c.save(); c.tick(); c.save()
            c.begin(2, 1, [0, 0, 1], append=True); c.save(); c.finish()
        elif name == "E-empty":
            c.begin(0, 0, [0, 0, 0]); c.save()
            c.begin(0, 0, [0, 0, 0], append=True); c.save()
        elif name == "E-singleton":
            c.begin(0, 1, [0, 0, 1]); c.save(); c.tick(); c.save()
            c.begin(1, 1, [0, 0, 1], append=True); c.save(); c.finish()
            verify.need(c.prior == [], "finished zero-batch history was not erased")
        elif name == "kernel-transport":
            c.begin(1, 1, [0, 0, 1]); c.save(); c.tick(); c.save()
            c.begin(2, 1, [0, 0, 1], append=True); c.capture("append_after_completion"); c.save(True)
            c.tick(); c.capture("tick_after_arrival"); c.save(True)
        else:
            raise ValueError("unknown campaign")
        c.refuse("terminal_tick", c.command("tick"))
        completed = copy.deepcopy(c.observation)
    suffixes, replay_raw = c.replays()
    main_raw = b"".join(c.raw)
    report = {"rows": c.processed, "arrivals": c.arrivals, "decisions": c.decisions,
              "costs": [completed["cumulative_pairs"], completed["nonempty_batches"], completed["tariff"]],
              "result": completed["hma"]["result"], "refusals": c.refusals,
              "requests": len(c.requests), "distinct_original_inputs": len(c.original_inputs),
              "checkpoint_replays": suffixes, "execution_sha256": sha(main_raw),
              "replay_sha256": sha(replay_raw), "byte_exact": True}
    return report, main_raw, replay_raw, c.snapshots


def snapshot_controls(binary, snapshots):
    """Reject inconsistent work/commitments; coherent alternatives are not forgery claims."""
    saved = next(s for s in snapshots if s["checkpoint"]["prior_batches"] == [1]
                 and s["checkpoint"]["epoch_batches"] == [2]
                 and s["checkpoint"]["initial_weights"] == [0, 0, 1])
    original = saved["checkpoint"]
    variants = []

    def variant(label, change):
        bad = copy.deepcopy(original)
        change(bad)
        variants.append((label, bad))

    variant("claimed_counter", lambda v: v.update(cumulative_pairs=0))
    variant("claimed_cache", lambda v: v.update(atlas=[]))
    variant("unknown_schema", lambda v: v.update(schema=2))
    variant("batch_exceeds_corpus", lambda v: v.update(prior_batches=[100]))
    variant("batches_exceed_horizon", lambda v: v.update(epoch_batches=[0, 0, 0]))
    variant("clock_precedes_work", lambda v: v.update(next_seq=0))
    variant("clock_precedes_arrivals", lambda v: v.update(epoch=v["next_seq"]))
    variant("initial_epoch_has_prior_work", lambda v: v.update(epoch=0))
    variant("linear_preference_mismatch", lambda v: v.update(
        initial_preference={"kind": "linear", "weights": [1, 0, 0]}))
    variant("wrong_objective_dimension", lambda v: v.update(weights=[0, 0]))
    variant("duplicate_configuration", lambda v: v["instance"]["rows"].append(copy.deepcopy(v["instance"]["rows"][0])))
    variant("infeasible_recorded_branch", lambda v: v.update(epoch_batches=[3]))
    variant("inconsistent_initial_commitment", lambda v: v.update(initial_weights=[0, 1, 0],
        initial_preference={"kind": "linear", "weights": [0, 1, 0]}))
    reports, raw = [], bytearray()
    with online.Native(binary, args=["qualification"]) as native:
        verify.need(native.exchange({"op": "restore", "checkpoint": original})["ok"], "control checkpoint invalid")
        expected_restore = native.last_line
    for label, bad in variants:
        with online.Native(binary, args=["qualification"]) as native:
            reply = native.exchange({"op": "restore", "checkpoint": bad})
            raw.extend(native.last_line)
            verify.need(not reply["ok"], "inconsistent checkpoint accepted: " + label)
            reports.append({"case": label, "error": reply["error"]})
            native.exchange({"op": "restore", "checkpoint": original})
            raw.extend(native.last_line)
            verify.need(native.last_line == expected_restore, "refused restore modified fresh process state")
    return reports, bytes(raw)


def kernel_checks(captures, lean, build):
    """Kernel-reduce actual decoded append/restore paths and their complete output."""
    header = '''import StreamingQualification
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 4096
open Lean
namespace StreamingReceipts
def replay (state : Option StreamingQualification.Packed) : List Json → Except String (StreamingQualification.Packed × Json)
  | [] => .error "empty request sequence"
  | request :: rest => do
    let (next, observed) ← StreamingQualification.step state request
    match rest with
    | [] => return (next, observed)
    | _ :: _ => replay (some next) rest
abbrev Snapshot := List Nat × List (List Nat) × Nat × Nat
def snapshot {m : Nat} (s : HmaCheck.Snapshot (Fin m)) : Snapshot :=
  (s.live.map Fin.val,s.edges.map (fun e => e.map Fin.val),s.measure.1,s.measure.2)
structure Receipt where
  counts : List Nat
  vectors : List (List Nat)
  selected : Option (Nat × List Int)
  frontier : List (Nat × List Int)
  measured : Option (List Nat)
  deriving DecidableEq
structure RenderedReceipt where
  full : Snapshot
  chosen : Option (List Nat)
  minimal : List (List Nat)
  highest : List (List Nat)
  subsets : List (List Nat × Snapshot × Bool × Bool × Bool)
  dispositions : List (Nat × Nat × Bool)
  deriving DecidableEq
def renderedProjection {n m : Nat} (r : HmaCertified.Rendered (Fin n) (Fin m)) : RenderedReceipt :=
  ⟨snapshot r.full,r.chosen.map (fun v => v.map Fin.val),r.minimal.map (fun v => v.map Fin.val),
   r.highest.map (fun v => v.map Fin.val),
   r.subsets.map (fun v => (v.axes.map Fin.val,snapshot v.value,v.sufficient,v.minimal,v.highest)),
   r.dispositions.map (fun v => (v.axis.val,
     (match v.membership with | .chosen => 0 | .alternative => 1 | .none => 2),v.emergentDead))⟩
def projection (reply : Except String (StreamingQualification.Packed × Json)) : Option Receipt :=
  match reply with
  | .error _ => none
  | .ok (packed, observed) =>
    let s := packed.core.execution
    let p := packed.core.policy
    some ⟨[s.state.val.rows.length,s.remaining.length,s.cumulative,s.batches,s.tariff,
      p.state.val,p.horizon,p.nextSeq,p.epoch,PolicyAtlas.recordCount p.atlas,PolicyAtlas.matrixCount p.atlas,
      p.cumulativeProfiles,p.cumulativeComparisons],
      [p.spent,p.budget,p.initialBound],
      (OnlinePolicy.selected p).map (fun v => (v.id,v.profile)),
      (ParametricPareto.frontier p.pareto.val).map (fun v => (v.id,v.profile)),
      (OnlineController.natList ((observed.getObjValD "executed").getObjValD "measured_costs")).toOption⟩
def output (reply : Except String (StreamingQualification.Packed × Json)) : RenderedReceipt :=
  match reply with
  | .error _ => ⟨([],[],0,0),none,[],[],[],[]⟩
  | .ok (packed, _) => renderedProjection
      (HmaQualification.output packed.core.execution HmaCertified.finLexPrefer).value
def admission (reply : Except String (StreamingQualification.Packed × Json)) : Bool × String :=
  match reply with
  | .error message => (false, message)
  | .ok _ => (true, "")
'''
    definitions, claims = [], []
    for index, (label, commands, observation) in enumerate(captures):
        name = f"receipt_{index}"
        requests = ",".join("(" + lean_json(c) + ")" for c in commands)
        definitions.append(f"def {name}_requests : List Json := [{requests}]\n")
        expr = f"(projection (replay none {name}_requests),output (replay none {name}_requests))"
        claims.append((name, expr, qualification_check.kernel_value(observation), observation, label))
    verify.need(len(claims) == 4, "missing actual append/execute/restore kernel captures")
    # Two semantically invalid requests: one changes an old row, and one replays
    # a branch that fits corpus/horizon but violates the original policy budget.
    append_commands = copy.deepcopy(captures[0][1])
    append_commands[-1]["instance"]["rows"][0][0][0] = append_commands[-1]["instance"]["domains"][0][-1]
    restore_command = copy.deepcopy(next(c[1][0] for c in captures if c[1][0]["op"] == "restore"))
    snap = restore_command["checkpoint"]
    snap.update(prior_batches=[], epoch_batches=[1], horizon=2, next_seq=4,
                initial_weights=[0, 1, 0], weights=[0, 1, 0],
                initial_preference={"kind": "linear", "weights": [0, 1, 0]},
                preference={"kind": "linear", "weights": [0, 1, 0]})
    for name, commands, message in [
        ("old_row_refused", append_commands, "arrival must preserve the complete old row prefix"),
        ("commitment_refused", [restore_command], "checkpoint batch has no feasible frontier witness")]:
        requests = ",".join("(" + lean_json(c) + ")" for c in commands)
        definitions.append(f"def {name}_requests : List Json := [{requests}]\n")
        claims.append((name, f"admission (replay none {name}_requests)",
                       "(false, " + json.dumps(message) + ")", None, name))
    prefix = header + "".join(definitions)
    source = prefix + "".join(f"theorem {name} : {expr} = {value} := by decide\n"
        for name, expr, value, _, _ in claims) + "end StreamingReceipts\n" + \
        "".join(f"#print axioms StreamingReceipts.{name}\n" for name, *_ in claims)
    rejected = []
    env = dict(os.environ, LEAN_PATH=str(build))
    with tempfile.TemporaryDirectory(prefix="hma-streaming-receipts-") as tmp:
        tmp = Path(tmp)

        def compile_text(name, text):
            path = tmp / name
            path.write_text(text)
            return subprocess.run([lean, "-DwarningAsError=true", "--root="+str(tmp), str(path)],
                                  env=env, capture_output=True, timeout=360)

        result = compile_text("Accepted.lean", source)
        verify.need(result.returncode == 0, "streaming kernel receipt failed:\n" +
                    (result.stdout+result.stderr).decode())
        audit_text = result.stdout.decode()
        audit_pattern = r"'StreamingReceipts\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])"
        matches = list(re.finditer(audit_pattern, audit_text))
        verify.need(not re.sub(audit_pattern, "", audit_text).strip(), "unexpected streaming axiom audit output")
        audits = {}
        for match in matches:
            name = match[1]
            verify.need(name not in audits, "duplicate streaming axiom audit")
            used = sorted(filter(None, (v.strip() for v in (match[2] or "").split(","))))
            verify.need(set(used) <= {"propext", "Classical.choice", "Quot.sound"}, "unexpected streaming axiom")
            audits[name] = used
        verify.need(set(audits) == {c[0] for c in claims}, "incomplete streaming axiom audit")

        def reject(label, expr, wrong):
            text = prefix + f"theorem false_receipt : {expr} = {wrong} := by decide\nend StreamingReceipts\n"
            result = compile_text("Rejected_"+label+".lean", text)
            output = (result.stdout+result.stderr).decode()
            verify.need(result.returncode != 0 and "tactic 'decide' proved that the proposition" in output and
                        "is false" in output, "false streaming receipt did not fail logically: " + label + "\n" + output)
            rejected.append(label)

        actual = claims[1]
        for label in ("cumulative_pairs", "tariff", "selected_identity", "remaining_commitment", "complete_hma_output"):
            bad = copy.deepcopy(actual[3])
            if label in {"cumulative_pairs", "tariff"}:
                bad[label] += 1
            elif label == "selected_identity":
                bad["policy"]["selected"]["id"] += 1
            elif label == "remaining_commitment":
                bad["policy"]["budget"][0] += 1
            else:
                bad["hma"]["result"]["chosen"] = [99]
            reject(label, actual[1], qualification_check.kernel_value(bad))
        for name, expr, _, observation, _ in claims:
            if observation is None:
                reject(name, expr, '(true, "")')
    return {"captured_receipts": len(captures), "kernel_checked": len(claims),
            "kernel_rejected": rejected, "axioms": audits, "source_sha256": sha(source.encode()),
            "projection": "actual decoded append/execute/restore state, work, commitment, complete policy frontier and complete HMA rendering",
            "capture_scope": "one-axis two-row zero-component transport instance; runtime X/D/E original-definition checks cover behavioral witnesses",
            "claims": [c[4] for c in claims]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--binary", type=Path)
    args = parser.parse_args()
    try:
        binary = args.binary or Path(os.environ["HMA_REASONING_BINARY"])
        build, lean = Path(os.environ["HMA_BUILD_DIR"]), os.environ.get("LEAN", "lean")
        expected, captures, reports = {}, [], {}
        snapshots = None
        for name, fixture_name in [("X-arrivals", "X"), ("X-segmentation", "X"), ("D", "D"),
                                   ("E-empty", "E-empty"), ("E-singleton", "E-singleton"),
                                   ("kernel-transport", None)]:
            fixture = verify.read_json(ROOT / "solver/instances" / (fixture_name+".json")) if fixture_name else {
                "schema": 1, "name": "kernel-transport", "axes": [{"name": "a", "values": [0, 1, 2]}],
                "components": [], "contract": [{"axes": [0], "behavior": []}, {"axes": [1], "behavior": []}],
                "hyperedges": []}
            first, raw, suffix, saved = run_case(binary, name, fixture, expected, lean, build,
                                                 captures if fixture_name is None else None)
            second, raw_second, suffix_second, _ = run_case(binary, name, fixture, expected, lean, build, None)
            verify.need(raw == raw_second and suffix == suffix_second and
                        verify.canonical(first) == verify.canonical(second), "streaming native execution is not byte-exact")
            reports[name] = first
            if name == "X-arrivals":
                snapshots = saved
            print(f"STREAMING {name}: {len(first['arrivals'])} arrivals; batches={[d['action'] for d in first['decisions']]}; "
                  f"costs={first['costs']}; {len(saved)} checkpoint suffixes EXACT; original definitions EXACT; bytes EXACT", flush=True)
        a, b = reports["X-arrivals"], reports["X-segmentation"]
        verify.need(a["result"] == b["result"] and a["costs"][0] == b["costs"][0] == 28,
                    "batch partition or arrival segmentation changed complete X output or pair accounting")
        controls, control_raw = snapshot_controls(binary, snapshots)
        controls_second, control_raw_second = snapshot_controls(binary, snapshots)
        verify.need(controls == controls_second and control_raw == control_raw_second,
                    "inconsistent-checkpoint refusal/retry is not byte-exact")
        report = {"schema": 1, "scope": "finite append-only corpus arrivals and exact continuation of each declared commitment",
                  "cost_units": ["insertRows incident pair work", "nonempty batches", "declared batch-square tariff"],
                  "arrival_semantics": "new finite future commitment; existing witness state, pairs, batches and tariff retained",
                  "checkpoint_semantics": "reconstruct current state and original epoch commitment from source and batch receipts; no trusted counters or caches",
                  "not_claimed": ["authentication of external snapshot history", "optimal past choices after a new arrival",
                                  "universal serialized checkpoint round-trip theorem", "wall-clock or memory optimality"],
                  "cases": reports, "original_definition_inputs": len(expected),
                  "segmentation_agreement": ["X-arrivals", "X-segmentation"],
                  "checkpoint_refusals": controls, "checkpoint_control_sha256": sha(control_raw),
                  "kernel": kernel_checks(captures, lean, build)}
        encoded = verify.canonical(report)
        if args.record:
            RESULT.write_text(encoded)
        else:
            verify.need(RESULT.is_file() and RESULT.read_text() == encoded, "streaming receipt is absent or stale")
        arrivals = sum(len(c["arrivals"]) for c in reports.values())
        replays = sum(len(c["checkpoint_replays"]) for c in reports.values())
        print(f"STREAMING GATE PASS: {len(reports)} campaigns; {arrivals} arrivals; {replays} complete checkpoint suffixes; "
              f"{len(expected)} original-definition inputs; {report['kernel']['kernel_checked']} kernel obligations; "
              f"{len(report['kernel']['kernel_rejected'])} false claims refused; raw bytes EXACT", flush=True)
        return 0
    except (RuntimeError, verify.Rejected, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print("STREAMING GATE REJECTED: " + str(error), flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
