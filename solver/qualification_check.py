#!/usr/bin/env python3
"""Check one native select/execute/measure/admit loop against Lean and full search."""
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
from policy_certificate_check import lean_json, lean_list, lean_bool, lean_int
import verify

ROOT = Path(__file__).resolve().parents[1]


def model_for(total: int, horizon: int) -> dict:
    states = []
    for processed in range(total + 1):
        for slots in range(horizon + 1):
            remaining = total - processed
            batches = [0] if not remaining or not slots else (
                [remaining] if slots == 1 else list(range(1, remaining + 1)))
            states.append({"terminal": [0, 0, 0], "actions": [
                {"id": k, "outcomes": [{"id": 0,
                    "next": (processed + k) * (horizon + 1) + max(0, slots - 1),
                    "costs": [processed * k + k * (k - 1) // 2, int(k > 0), k * k]}]}
                for k in batches]})
    return {"actions": total + 1, "outcomes": 1, "dimensions": 3, "states": states}


def digest(value) -> str:
    return hashlib.sha256(verify.canonical(value).encode()).hexdigest()


def kernel_value(observation: dict) -> str:
    p, h = observation["policy"], observation["hma"]["result"]
    point = lambda v: "(" + lean_int(v["id"]) + "," + lean_list(v["profile"]) + ")"
    optional = lambda v, encode: "none" if v is None else "some (" + encode(v) + ")"
    matrix = lambda v: lean_list(v, lean_list)
    snapshot = lambda v: "(" + lean_list(v["live"]) + "," + matrix(v["edges"]) + "," + \
        lean_int(v["rho"][0]) + "," + lean_int(v["rho"][1]) + ")"
    row = lambda v: "(" + lean_list(v["axes"]) + "," + snapshot(v) + "," + \
        lean_bool(v["sufficient"]) + "," + lean_bool(v["minimal"]) + "," + lean_bool(v["highest"]) + ")"
    disposition = lambda v: "(" + lean_int(v["axis"]) + "," + str({"chosen":0,"alternative":1,"none":2}[v["membership"]]) + "," + lean_bool(v["emergent_dead"]) + ")"
    counts = [observation[k] for k in ("qualified_rows", "remaining_rows", "cumulative_pairs", "nonempty_batches", "tariff")]
    counts += [p[k] for k in ("state", "remaining", "next_seq", "epoch", "atlas_records", "atlas_comparisons",
                             "cumulative_profiles", "cumulative_comparisons")]
    measured = None if observation["executed"] is None else observation["executed"]["measured_costs"]
    native = "some ⟨" + ",".join([
        lean_list(counts), matrix([p["spent"], p["budget"], p["initial_bound"]]),
        optional(p["selected"], point), lean_list(p["frontier"], point), optional(measured, lean_list)
    ]) + "⟩"
    rendered = "⟨" + ",".join([
        snapshot(h["full"]),
        optional(h["chosen"], lean_list), matrix(h["minimal"]), matrix(h["highest"]),
        lean_list(h["subsets"], row), lean_list(h["dispositions"], disposition)
    ]) + "⟩"
    return "(" + native + "," + rendered + ")"


def kernel_checks(records: list[tuple[list[dict], dict]], lean: str, build: Path) -> dict:
    """Reduce actual typed request transitions and compare their captured fields."""
    header = '''import OnlineQualification
import Controls
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 4096
open Lean
namespace QualificationReceipts
def textResult : Except String String → Bool × String
  | .ok value => (true, value)
  | .error message => (false, message)
def replay (state : Option OnlineQualification.Packed) : List Json → Except String (OnlineQualification.Packed × Json)
  | [] => .error "empty request sequence"
  | request :: rest => do
    let (next, observed) ← OnlineQualification.step state request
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
def projection (reply : Except String (OnlineQualification.Packed × Json)) : Option Receipt :=
  match reply with
  | .error _ => none
  | .ok (packed, observed) =>
    let s := packed.execution
    let p := packed.policy
    some ⟨[s.state.val.rows.length,s.remaining.length,s.cumulative,s.batches,s.tariff,
      p.state.val,p.horizon,p.nextSeq,p.epoch,PolicyAtlas.recordCount p.atlas,PolicyAtlas.matrixCount p.atlas,
      p.cumulativeProfiles,p.cumulativeComparisons],
      [p.spent,p.budget,p.initialBound],
      (OnlinePolicy.selected p).map (fun v => (v.id,v.profile)),
      (ParametricPareto.frontier p.pareto.val).map (fun v => (v.id,v.profile)),
      (OnlineController.natList ((observed.getObjValD "executed").getObjValD "measured_costs")).toOption⟩
'''
    definitions, claims = [], []
    seen = set()
    for commands, observation in records:
        key = digest([commands, observation])
        if key in seen:
            continue
        seen.add(key)
        name = f"receipt_{len(claims)}"
        requests = ",".join("(" + lean_json(c) + ")" for c in commands)
        definitions.append(f"def {name}_requests : List Json := [{requests}]\n")
        # Native String hashing is deliberately outside kernel reduction. The
        # complete output is checked against the original standing instance;
        # generic output_original proves the carried renderer's refinement.
        total = len(commands[0]["instance"]["rows"])
        identities = {0: ("Ctl.inste1", "E-empty"), 1: ("Ctl.inste2", "E-singleton"), 2: ("Ctl.instd", "D")}
        verify.need(total in identities, "kernel capture has no original Controls identity")
        original, fixture = identities[total]
        canonical_input = online.encode(verify.read_json(ROOT / "solver/instances" / (fixture + ".json")))
        verify.need(verify.canonical(commands[0]["instance"]) == verify.canonical(canonical_input),
                    "captured input does not match the entire original Controls fixture")
        count = observation["qualified_rows"]
        definitions.append(f"def {name}_instance := HmaIncremental.withContract {original} ({original}.contract.take {count})\n")
        rendered = f"renderedProjection (HmaCertified.render {name}_instance (Hma.livelist {name}_instance) HmaCertified.finLexPrefer)"
        expr = f"(projection (replay none {name}_requests),{rendered})"
        correct = kernel_value(observation)
        claims.append((name, expr, correct, observation))

    # These deliberately wrong internal models test the measured/model barrier,
    # even though the public lane constructs its own schedule model.
    tiny = verify.read_json(ROOT / "solver/instances/D.json")
    definitions.append("def input : Json := " + lean_json(online.encode(tiny)) + "\n")
    definitions.append('''def internalAttempt (j : Json) : Except String Nat := do
  let input ← OnlineHma.decode input
  let model ← OnlineController.decode j
  let initial ← OnlineQualification.startWithModel input model 1 [0, 1, 1]
  let receipt ← OnlineQualification.execute initial
  return receipt.action.val
''')
    bad_models = []
    bad = model_for(2, 1)
    bad["states"][1]["actions"][0]["outcomes"][0]["costs"][0] += 1
    bad_models.append(("measured_mismatch", bad, "measured witness work disagrees with selected model branch"))
    bad = model_for(2, 1)
    bad["states"][1]["actions"][0]["outcomes"][0]["next"] = 0
    bad_models.append(("wrong_successor", bad, "model successor disagrees with executed prefix"))
    bad = model_for(2, 1)
    bad["states"][1]["actions"] = [{"id": 0, "outcomes": [{"id": 0, "next": 0, "costs": [0, 0, 0]}]}]
    bad_models.append(("unfinished_terminal", bad, "terminal policy has not qualified the full corpus"))
    bad = model_for(2, 1)
    bad["actions"] = 4
    bad["states"][1]["actions"] = [{"id": 3, "outcomes": [{"id": 0, "next": 4, "costs": [3, 1, 9]}]}]
    bad_models.append(("oversize_batch", bad, "selected batch exceeds remaining corpus"))
    for name, model, message in bad_models:
        definitions.append(f"def {name}_model := " + lean_json(model) + "\n")
        claims.append((name, f"textResult ((internalAttempt {name}_model).map toString)", f"(false, {json.dumps(message)})", None))

    source = header + "".join(definitions) + "".join(
        f"theorem {name} : {expr} = {correct} := by decide\n" for name, expr, correct, _ in claims) + \
        "end QualificationReceipts\n" + "".join(f"#print axioms QualificationReceipts.{name}\n" for name, *_ in claims)
    env = dict(os.environ, LEAN_PATH=str(build))
    rejected = []
    with tempfile.TemporaryDirectory(prefix="hma-qualification-certificates-") as tmp:
        tmp = Path(tmp)

        def compile_text(name, text):
            path = tmp / name
            path.write_text(text)
            return subprocess.run([lean, "-DwarningAsError=true", "--root=" + str(tmp), str(path)],
                                  env=env, capture_output=True, timeout=360)

        accepted = compile_text("Accepted.lean", source)
        verify.need(accepted.returncode == 0, "qualification kernel receipt failed:\n" +
                    accepted.stdout.decode() + accepted.stderr.decode())
        audits = {}
        for line in accepted.stdout.decode().splitlines():
            match = re.fullmatch(r"'QualificationReceipts\.([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])", line)
            verify.need(match is not None, "unexpected qualification kernel audit: " + line)
            used = sorted(filter(None, (v.strip() for v in (match[3] or "").split(","))))
            verify.need(set(used) <= {"propext", "Classical.choice", "Quot.sound"}, "unexpected qualification axiom")
            audits[match[1]] = used
        verify.need(set(audits) == {c[0] for c in claims}, "incomplete qualification kernel audit")
        actual = next((c for c in claims if c[3] is not None and c[3]["executed"] is not None), None)
        verify.need(actual is not None, "qualification certificates require an actual executed receipt")
        for label in ("cumulative_pairs", "measured_pair_work", "selected_identity", "original_hma_output"):
            corrupted = copy.deepcopy(actual[3])
            if label == "cumulative_pairs":
                corrupted["cumulative_pairs"] += 1
            elif label == "measured_pair_work":
                corrupted["executed"]["measured_costs"][0] += 1
            elif label == "selected_identity":
                corrupted["policy"]["selected"]["id"] += 1
            else:
                corrupted["hma"]["result"]["chosen"] = [99]
            wrong = kernel_value(corrupted)
            text = header + "".join(definitions) + f"theorem false_receipt : {actual[1]} = {wrong} := by decide\nend QualificationReceipts\n"
            result = compile_text("Rejected_" + label + ".lean", text)
            output = (result.stdout + result.stderr).decode()
            verify.need(result.returncode != 0 and "tactic 'decide' proved that the proposition" in output and "is false" in output,
                        "corrupted qualification receipt did not fail logically: " + label + "\n" + output)
            rejected.append(label)
        for name, *_ in bad_models:
            text = header + "".join(definitions) + f'theorem false_admission : textResult ((internalAttempt {name}_model).map toString) = (true, "2") := by decide\nend QualificationReceipts\n'
            result = compile_text("Rejected_" + name + ".lean", text)
            output = (result.stdout + result.stderr).decode()
            verify.need(result.returncode != 0 and "tactic 'decide' proved that the proposition" in output and "is false" in output,
                        "contradicted internal model was accepted: " + name + "\n" + output)
            rejected.append(name)
    return {"captured_receipts": len(seen), "native_projection": "actual decoded step states, costs, budgets, full policy frontier and selection",
            "output_projection": "entire Rendered value against original Controls instance at each processed prefix",
            "hash_boundary": "native String hashing is not kernel-reduced; universal renderer refinement and original-definition agreement remain required",
            "internal_model_refusals": [m[0] for m in bad_models],
            "kernel_checked": len(claims), "kernel_rejected": rejected,
            "source_sha256": hashlib.sha256(source.encode()).hexdigest(), "axioms": audits}


def run_case(binary: Path, fixture: dict, horizon: int, weights: list[int],
             preference: dict | None, reparameterize: bool, expected_cache: dict,
             kernel_records: list, capture: bool) -> tuple[dict, bytes]:
    fixture = certified.normalized(fixture)
    total = len(fixture["contract"])
    model = model_for(total, horizon)
    reference = policy_check.Reference()
    commands, observations, decisions = [], [], []
    transcript = bytearray()
    rejected = []
    start = {"op": "start", "instance": online.encode(fixture), "horizon": horizon, "weights": weights}
    initial_policy = {"op": "start", "model": model, "horizon": horizon, "state": horizon, "weights": weights}
    if preference is not None:
        start["preference"] = preference
        initial_policy["preference"] = preference

    with online.Native(binary, args=["qualification"]) as native:
        def check(reply, expected_policy, costs, execution, capture_receipt=True):
            verify.need(reply["ok"], "qualification refused: " + reply.get("error", ""))
            obs = reply["observation"]
            count = obs["qualified_rows"]
            verify.need(type(count) is int and 0 <= count <= total, "invalid qualified row count")
            prefix = copy.deepcopy(fixture)
            prefix["contract"] = prefix["contract"][:count]
            receipt = online.decode_record(prefix, obs["hma"], expected_policy["next_seq"], expected_policy["epoch"])
            key = digest(prefix)
            if key not in expected_cache:
                expected_cache[key] = verify.compute_expected(prefix)
            verify.compare_result(expected_cache[key], receipt["result"])
            certified_check.check_cells(incremental.Incremental(prefix), receipt, prefix)
            verify.need(obs["hma"]["pair_additions"] == costs[0] and obs["hma"]["pair_removals"] == 0,
                        "actual witness work disagrees with receipt")
            wanted = {"next_seq": expected_policy["next_seq"], "epoch": expected_policy["epoch"],
                "qualified_rows": count, "total_rows": total, "remaining_rows": total-count,
                "cumulative_pairs": count*(count-1)//2, "nonempty_batches": expected_policy["spent"][1],
                "tariff": expected_policy["spent"][2], "hma": obs["hma"], "policy": expected_policy,
                "executed": execution}
            verify.need(verify.canonical(obs) == verify.canonical(wanted),
                        "native qualification receipt or full policy/atlas evidence disagrees")
            verify.need(obs["cumulative_pairs"] == expected_policy["spent"][0], "empirical/model cumulative work diverged")
            if capture and capture_receipt:
                kernel_records.append((copy.deepcopy(commands), copy.deepcopy(obs)))
            observations.append(obs)
            return obs

        def exchange(command):
            commands.append(copy.deepcopy(command))
            result = native.exchange(command)
            transcript.extend(native.last_line)
            return result

        expected = reference.apply(initial_policy)
        obs = check(exchange(start), expected, [0, 0, 0], None)
        initial_frontier = copy.deepcopy(obs["policy"]["frontier"])
        cold = {key: obs["policy"][key] for key in ("atlas_cells", "atlas_records", "atlas_comparisons",
            "cumulative_profiles", "cumulative_comparisons")}

        def refuse(label, command):
            result = native.exchange(command)
            transcript.extend(native.last_line)
            verify.need(not result["ok"], "invalid qualification command accepted: " + label)
            rejected.append(label)
            inspected = native.exchange({"op": "inspect", "seq": obs["next_seq"], "epoch": obs["epoch"]})
            transcript.extend(native.last_line)
            verify.need(inspected["ok"], "refusal damaged qualification state")
            expected_idle = reference.apply({"op": "inspect"})
            check(inspected, expected_idle, [0, 0, 0], None, capture_receipt=False)
            verify.need(inspected["observation"]["qualified_rows"] == obs["qualified_rows"], "refusal changed executor state")

        # Challenge the live, positive-horizon session before any batch executes.
        # Terminal-only rejection would not establish this admission boundary.
        for label, values in [
            ("stale_sequence", {"op": "inspect", "seq": obs["next_seq"]-1}),
            ("stale_epoch", {"op": "inspect", "epoch": obs["epoch"]+1}),
            ("external_outcome", {"op": "outcome", "outcome": 0}),
            ("injected_measurement", {"op": "tick", "measured_costs": [0, 0, 0]}),
            ("injected_action", {"op": "tick", "action": 0}),
        ]:
            refuse(label, {"seq": obs["next_seq"], "epoch": obs["epoch"], **values})
        for index in range(horizon):
            if reparameterize and index == 1:
                command = {"op": "parameters", "seq": obs["next_seq"], "epoch": obs["epoch"], "weights": [0, 100, 1]}
                expected = reference.apply(command)
                obs = check(exchange(command), expected, [0, 0, 0], None)
            before = obs["qualified_rows"]
            selected = copy.deepcopy(obs["policy"]["selected"])
            action = obs["policy"]["action"]
            verify.need(type(action) is int and 0 <= action <= total-before, "invalid selected batch")
            edge = autonomous_check.branch(model, obs["policy"]["state"], action)
            costs = [before*action + action*(action-1)//2, int(action > 0), action*action]
            verify.need(edge is not None and edge["costs"] == costs, "schedule model disagrees with direct pair formula")
            command = {"op": "tick", "seq": obs["next_seq"], "epoch": obs["epoch"]}
            expected = reference.apply({"op": "outcome", "outcome": 0})
            execution = {"action": action, "before_rows": before, "after_rows": before+action,
                "measured_costs": costs, "predicted_costs": costs, "outcome": 0, "next_state": edge["next"]}
            obs = check(exchange(command), expected, costs, execution)
            verify.need(obs["policy"]["atlas_profiles_needed"] == 0 and obs["policy"]["atlas_comparisons_needed"] == 0 and
                        obs["policy"]["cumulative_profiles"] == cold["cumulative_profiles"] and
                        obs["policy"]["cumulative_comparisons"] == cold["cumulative_comparisons"],
                        "native outcome rebuilt policy evidence")
            decisions.append({**execution, "selected": selected, "chosen_hma": obs["hma"]["result"]["chosen"],
                "retained_records": obs["policy"]["atlas_records"], "retained_comparisons": obs["policy"]["atlas_comparisons"],
                "new_profile_evaluations": 0, "new_dominance_evaluations": 0})

        verify.need(obs["qualified_rows"] == total and obs["policy"]["remaining"] == 0,
                    "native execution stopped before full qualification")
        baseline = copy.deepcopy(obs)
        # Refusals do not become a replay prefix: the process preserves state.
        refuse("terminal_tick", {"op": "tick", "seq": obs["next_seq"], "epoch": obs["epoch"]})
        return {"horizon": horizon, "rows": total, "weights": weights, "preference": preference,
            "initial_frontier": initial_frontier, "cold_evidence": cold, "decisions": decisions,
            "costs": [baseline["cumulative_pairs"], baseline["nonempty_batches"], baseline["tariff"]],
            "final_chosen": baseline["hma"]["result"]["chosen"], "refused": rejected,
            "byte_exact": True}, bytes(transcript)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--binary", type=Path)
    args = parser.parse_args()
    try:
        binary = args.binary or Path(os.environ["HMA_REASONING_BINARY"])
        build = Path(os.environ["HMA_BUILD_DIR"])
        lean = os.environ.get("LEAN", "lean")
        expected_cache, kernel_records = {}, []
        cases = [
            ("X-single", "X", 3, [0, 100, 1], None, False),
            ("X-balanced", "X", 3, [0, 1, 10], None, False),
            ("X-reparameterized", "X", 3, [0, 1, 10], None, True),
            ("D", "D", 1, [0, 1, 10], None, False),
            ("E-empty", "E-empty", 0, [0, 0, 0], None, False),
            ("E-singleton", "E-singleton", 1, [0, 0, 0], None, False),
        ]
        # Every initial X frontier identity, not just every distinct profile.
        reference = policy_check.Reference()
        all_profiles = policy_check.all_profiles(model_for(8, 3), 3, 3)
        full = reference.full_catalogue(all_profiles)
        frontier = [p for p in full if not any(policy_check.dominates(q, p) for q in full)]
        for point in frontier:
            cases.append(("X-identity-"+str(point["id"]), "X", 3, [0, 0, 0],
                          {"kind": "aspiration", "target": point["profile"], "scales": [1, 1, 1], "preferred": point["id"]}, False))
        report = {"schema": 1, "scope": "one native select/execute/measure/check/admit process; finite ordered qualification schedules",
            "cost_units": ["insertRows incident pair work", "nonempty batches", "declared batch-square tariff"],
            "counter_scope": "accepted-transition evidence evaluations; cold atlas construction is counted separately",
            "cases": {}, "initial_X_frontier": frontier}
        for name, fixture_name, horizon, weights, preference, change in cases:
            fixture = verify.read_json(ROOT / "solver/instances" / (fixture_name + ".json"))
            capture = fixture_name in {"D", "E-empty", "E-singleton"}
            first, raw = run_case(binary, fixture, horizon, weights, preference, change, expected_cache, kernel_records, capture)
            second, raw_second = run_case(binary, fixture, horizon, weights, preference, change, expected_cache, [], False)
            verify.need(raw == raw_second and verify.canonical(first) == verify.canonical(second), "native qualification replay is not byte-exact")
            if preference is not None:
                verify.need(first["decisions"][0]["selected"]["id"] == preference["preferred"], "constructive policy identity was not selected")
            report["cases"][name] = {**first, "execution_sha256": hashlib.sha256(raw).hexdigest()}
            print(f"QUALIFICATION {name}: batches={[d['action'] for d in first['decisions']]}; costs={first['costs']}; "
                  "actual witness work/model admission EXACT; original definitions EXACT; outcome evidence reuse EXACT; bytes EXACT", flush=True)
        report["kernel"] = kernel_checks(kernel_records, lean, build)
        report["original_definition_inputs"] = len(expected_cache)
        report["decisions"] = sum(len(c["decisions"]) for c in report["cases"].values())
        encoded = verify.canonical(report)
        path = ROOT / "solver/results/qualification.json"
        if args.record:
            path.write_text(encoded)
        else:
            verify.need(path.is_file() and path.read_text() == encoded, "qualification receipt is absent or stale")
        print(f"QUALIFICATION GATE PASS: {len(cases)} regimes; {report['decisions']} native autonomous decisions; "
              f"every X frontier identity reachable; {report['kernel']['kernel_checked']} kernel receipts; "
              f"{len(report['kernel']['kernel_rejected'])} false claims refused; native measurements before admission; raw bytes EXACT", flush=True)
        return 0
    except (RuntimeError, verify.Rejected, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print("QUALIFICATION GATE REJECTED: " + str(error), flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
