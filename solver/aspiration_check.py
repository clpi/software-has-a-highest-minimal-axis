#!/usr/bin/env python3
"""Check complete Pareto choice, its carried receipts, and kernel agreement."""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile

import certified
import online
import pareto_check
import reasoning
import solve
import verify

ROOT = Path(__file__).resolve().parents[1]
UNCHANGED = object()


def aspiration(target, preferred, scales=None):
    return {"kind": "aspiration", "target": target,
            "scales": scales if scales is not None else [1] * len(target), "preferred": preferred}


def deviations(point, preference):
    return [scale * (value - target) for value, target, scale in
            zip(point["profile"], preference["target"], preference["scales"], strict=True)]


def score(point, preference):
    return max([0, *deviations(point, preference)])


def expected(points, weights, preference, seq, epoch, needed, reused, cumulative,
             hma_result=None, resources=None, hma_observation=None):
    frontier = [p for p in points if not any(pareto_check.dominates(q, p) for q in points)]
    selected = min(frontier, key=lambda p: (score(p, preference), sum(p["profile"]),
                    0 if p["id"] == preference["preferred"] else p["id"] + 1)) if frontier else None
    regions = [{"point": p["id"], "score": score(p, preference), "inequalities": [
        {"against": q["id"], "score": score(q, preference),
         "holds": score(p, preference) <= score(q, preference)} for q in points]} for p in frontier]
    return {"next_seq": seq, "epoch": epoch, "dimensions": len(weights), "weights": weights,
            "catalogue": points, "frontier": frontier, "regions": regions,
            "active_regions": [r["point"] for r in regions if all(i["holds"] for i in r["inequalities"])],
            "selected": selected, "weighted_cost": None if selected is None else
                sum(w * c for w, c in zip(weights, selected["profile"], strict=True)),
            "comparisons": [[p["id"], q["id"], pareto_check.dominates(p, q)] for p in points for q in points],
            "comparisons_needed": needed, "comparisons_reused": reused,
            "cumulative_comparisons": cumulative, "hma_result": hma_result, "resources": resources,
            "hma_observation": hma_observation, "preference": preference,
            "objective": "aspiration-max-deviation", "objective_value":
                None if selected is None else score(selected, preference),
            "thresholds": [{"point": p["id"], "score": score(p, preference),
                            "deviations": deviations(p, preference)} for p in points]}


def check(observation, points, weights, preference, seq, epoch, needed, reused, cumulative,
          hma_result=None, resources=None, hma_observation=None):
    if preference is None:
        pareto_check.check(observation, points, weights, seq, epoch, needed, reused, cumulative,
                           hma_result, resources, hma_observation)
        return
    wanted = expected(points, weights, preference, seq, epoch, needed, reused, cumulative,
                      hma_result, resources, hma_observation)
    verify.need(verify.canonical(observation) == verify.canonical(wanted),
                "aspiration receipt disagrees with the complete current input")


class Runner:
    def __init__(self, process, records):
        self.process, self.records = process, records
        self.points, self.weights, self.preference = [], [], None
        self.seq, self.epoch, self.cumulative = 0, 0, 0
        self.hma_result, self.resources = None, None
        self.receipt = None
        self.requests = hashlib.sha256()
        self.prefixes, self.controls = 0, []

    def command(self, op, **values):
        request = {"op": op, **values}
        if op not in {"start", "hma_start"}:
            request.update(seq=self.seq, epoch=self.epoch)
        return request

    def send(self, request, *, points=UNCHANGED, weights=UNCHANGED, preference=UNCHANGED,
             needed=0, reused=0, hma_result=UNCHANGED, resources=UNCHANGED,
             hma_source=None, hma_clock=None):
        self.requests.update(verify.canonical(request).encode())
        reply = self.process.exchange(request)
        verify.need(reply["ok"], "lawful aspiration request rejected: " + reply.get("error", ""))
        for name, value in [("points", points), ("weights", weights), ("preference", preference),
                            ("hma_result", hma_result), ("resources", resources)]:
            if value is not UNCHANGED:
                setattr(self, name, copy.deepcopy(value))
        if request["op"] != "inspect":
            self.seq += 1
        if request["op"] in {"rebase", "hma_rebase"}:
            self.epoch += 1
        self.cumulative += needed
        hma_observation = None
        if hma_source is not None:
            hma_observation = reply["observation"]["hma_observation"]
            online.decode_record(hma_source, hma_observation, *hma_clock)
            self.hma_result = reply["observation"]["hma_result"]
        self.receipt = reply["observation"]
        self.validate(self.receipt, needed, reused, hma_observation)
        self.prefixes += 1
        if self.preference is not None:
            item = {"points": self.points, "preference": self.preference,
                    "observation": self.receipt}
            self.records.append(copy.deepcopy(item))
        return self.receipt

    def validate(self, receipt, needed=0, reused=0, hma_observation=None):
        check(receipt, self.points, self.weights, self.preference, self.seq, self.epoch,
              needed, reused, self.cumulative, self.hma_result, self.resources, hma_observation)

    def choose(self, preference):
        if preference["kind"] == "linear":
            return self.send(self.command("preference", preference=preference),
                             weights=preference["weights"], preference=None)
        return self.send(self.command("preference", preference=preference), preference=preference)

    def reach_every_identity(self):
        frontier = copy.deepcopy(self.receipt["frontier"])
        reached = []
        for point in frontier:
            receipt = self.choose(aspiration(point["profile"], point["id"]))
            verify.need(receipt["selected"] == point, "constructive parameter witness missed a Pareto identity")
            reached.append(point["id"])
        return reached

    def reject(self, request, label):
        self.requests.update(verify.canonical(request).encode())
        reply = self.process.exchange(request)
        verify.need(not reply["ok"], "malformed preference request accepted: " + label)
        self.send(self.command("inspect"))
        self.controls.append("atomic-" + label)

    def report(self):
        return {"prefixes": self.prefixes, "responses": self.process.response_count,
                "controls": self.controls, "cumulative_comparisons": self.cumulative,
                "request_sha256": self.requests.hexdigest(),
                "output_sha256": self.process.output_digest.hexdigest()}


def run_generic(binary, transcript, records):
    initial = [{"id": 0, "profile": [0, 3]}, {"id": 1, "profile": [2, 2]},
               {"id": 2, "profile": [3, 0]}, {"id": 3, "profile": [2, 2]},
               {"id": 4, "profile": [4, 4]}]
    with pareto_check.native(binary, ["pareto"], transcript) as process:
        run = Runner(process, records)
        preference = aspiration([2, 2], 1)
        run.send(run.command("start", dimensions=2, catalogue=initial, preference=preference),
                 points=initial, weights=[0, 0], preference=preference, needed=25)
        verify.need(run.receipt["selected"]["id"] == 1, "unsupported point was not selected at startup")
        reached = run.reach_every_identity()
        verify.need(reached == [0, 1, 2, 3], "complete initial identity range changed")
        run.choose(aspiration([4, 4], 4))
        verify.need(run.receipt["selected"]["id"] == 0, "dominated preferred identity was selected")
        for preference in [aspiration([2, 2], 999), aspiration([-10, -9], 3, [0, 0]),
                           aspiration([-10**30, 10**30], 2, [10**30, 1]),
                           aspiration([1, -5], 3, [0, 7])]:
            run.choose(preference)
        run.send(run.command("weights", weights=[1, 1]), weights=[1, 1], preference=None)
        verify.need(run.receipt["selected"]["id"] == 0, "legacy linear mode failed to resume")
        run.choose({"kind": "linear", "weights": [0, 1]})
        run.choose(aspiration([2, 2], 3))
        rng = random.Random(161803)
        prefix_ranges = []
        for step in range(12):
            current = copy.deepcopy(run.points)
            if step % 4 == 0:
                selected = run.receipt["selected"]
                current.append({"id": max(p["id"] for p in current) + 1,
                    "profile": [v + rng.randint(-3, 3) for v in selected["profile"]]})
            elif step % 4 == 1:
                selected = run.receipt["selected"]
                current = [p for p in current if p["id"] != selected["id"]]
            elif step % 4 == 2:
                current[rng.randrange(len(current))]["profile"] = [rng.randint(-7, 7) for _ in range(2)]
            needed, reused = pareto_check.pair_work(run.points, current)
            run.send(run.command("reconcile", catalogue=current), points=current, needed=needed, reused=reused)
            prefix_ranges.append(run.reach_every_identity())
        malformed = [
            ("short-target", aspiration([1], 0, [1, 1])),
            ("short-scales", aspiration([1, 1], 0, [1])),
            ("negative-scale", aspiration([1, 1], 0, [-1, 1])),
            ("boolean-scale", aspiration([1, 1], 0, [True, 1])),
            ("boolean-target", aspiration([False, 1], 0)),
            ("boolean-identity", aspiration([1, 1], True)),
            ("negative-identity", aspiration([1, 1], -1)),
            ("unknown-kind", {"kind": "unknown"}),
            ("extra-parameter", {**aspiration([1, 1], 0), "extra": 0}),
            ("missing-parameter", {"kind": "aspiration", "target": [1, 1], "scales": [1, 1]}),
            ("linear-negative", {"kind": "linear", "weights": [1, -1]}),
        ]
        for label, preference in malformed:
            run.reject(run.command("preference", preference=preference), label)
        stale = run.command("preference", preference=aspiration([0, 0], 0))
        stale["seq"] -= 1
        run.reject(stale, "stale-sequence")
        stale = run.command("preference", preference=aspiration([0, 0], 0))
        stale["epoch"] += 1
        run.reject(stale, "stale-epoch")
        run.reject(run.command("rebase", dimensions=3, catalogue=[],
                    preference=aspiration([0, 0], 0)), "rebase-dimension-mismatch")
        baseline = copy.deepcopy(run.receipt)
        corruptions = []
        for label, field, value in [("missing-frontier", "frontier", []),
                ("missing-regions", "regions", []), ("missing-thresholds", "thresholds", []),
                ("wrong-selection", "selected", None), ("false-count", "comparisons_needed", True),
                ("wrong-preference", "preference", aspiration([0, 0], 999))]:
            bad = copy.deepcopy(baseline)
            bad[field] = value
            corruptions.append((label, bad))
        bad = copy.deepcopy(baseline)
        bad["comparisons"][-1][2] = not bad["comparisons"][-1][2]
        corruptions.append(("latent-comparison", bad))
        bad = copy.deepcopy(baseline)
        bad["regions"][0]["inequalities"][-1]["score"] += 1
        corruptions.append(("latent-region-score", bad))
        bad = copy.deepcopy(baseline)
        bad["thresholds"][-1]["deviations"][0] += 1
        corruptions.append(("latent-threshold", bad))
        for label, bad in corruptions:
            try:
                run.validate(bad)
            except verify.Rejected:
                run.controls.append(label)
            else:
                raise verify.Rejected("corrupt aspiration receipt accepted: " + label)
        boundaries = []
        for points, preference in [([], aspiration([], 0, [])),
                ([{"id": 2, "profile": []}, {"id": 9, "profile": []}], aspiration([], 9, [])),
                ([{"id": 1, "profile": [-5, 2]}, {"id": 2, "profile": [-2, -1]},
                  {"id": 3, "profile": [-5, 2]}], aspiration([-5, 2], 3)),
                (initial, aspiration([2, 2], 3))]:
            dimension = len(preference["target"])
            run.send(run.command("rebase", dimensions=dimension, catalogue=points, preference=preference),
                     points=points, weights=[0] * dimension, preference=preference, needed=len(points) ** 2)
            boundaries.append({"dimensions": dimension, "range": run.reach_every_identity()})
        run.send(run.command("rebase", dimensions=2, catalogue=initial, weights=[1, 1]),
                 points=initial, weights=[1, 1], preference=None, needed=25)
        run.choose(aspiration([2, 2], 1))
        report = run.report()
        report.update(initial_range=reached, incremental_ranges=prefix_ranges, boundary_ranges=boundaries)
        return report


def run_hma(binary, transcript, records):
    cases = {}
    for name in ["X", "D", "E-empty", "E-singleton", "arena", "tie", "typed-weighted", "empty-universe"]:
        source = certified.normalized(online.load_line((ROOT / "solver/instances" / (name + ".json")).read_bytes()))
        result = solve.solve(source)
        resources = [1] * len(source["axes"])
        points = pareto_check.hma_points(source, result, resources)
        preference = aspiration([0, 0, 0], 0)
        with pareto_check.native(binary, ["pareto"], transcript) as process:
            run = Runner(process, records)
            run.send(run.command("hma_start", input=online.encode(source), resources=resources,
                                 preference=preference), points=points, weights=[0, 0, 0],
                     preference=preference, needed=len(points) ** 2, resources=resources,
                     hma_source=source, hma_clock=(1, 0))
            initial_choice = copy.deepcopy(run.hma_result["chosen"])
            initial_range = run.reach_every_identity()
            verify.need(run.hma_result["chosen"] == initial_choice, "preference changed original HMA selection")
            new_resources = [9 if name == "X" else -7] + resources[1:] if resources else []
            current = pareto_check.hma_points(source, result, new_resources)
            needed, reused = pareto_check.pair_work(run.points, current)
            run.send(run.command("resources", resources=new_resources), points=current,
                     resources=new_resources, needed=needed, reused=reused)
            resource_range = run.reach_every_identity()
            verify.need(run.hma_result["chosen"] == initial_choice, "resource profile changed original HMA selection")
            if source["contract"]:
                source["contract"] = source["contract"][:-1]
            result = solve.solve(source)
            current = pareto_check.hma_points(source, result, new_resources)
            needed, reused = pareto_check.pair_work(run.points, current)
            run.send(run.command("hma_advance", input=online.encode(source), resources=new_resources),
                     points=current, needed=needed, reused=reused, hma_source=source, hma_clock=(2, 0))
            next_range = run.reach_every_identity()
            preference = aspiration([0, 0, 0], 0, [0, 0, 0])
            run.send(run.command("hma_rebase", input=online.encode(source), resources=new_resources,
                                 preference=preference), points=current, preference=preference,
                     needed=len(current) ** 2, hma_source=source, hma_clock=(3, 1))
            final_range = run.reach_every_identity()
            cases[name] = {**run.report(), "initial_range": initial_range,
                           "resource_range": resource_range, "updated_range": next_range,
                           "rebased_range": final_range, "original_hma_selected": initial_choice,
                           "final_frontier": run.receipt["frontier"]}
    return cases


def lean_int(value):
    verify.need(type(value) is int, "kernel receipt integer required")
    return "(" + str(value) + ")" if value < 0 else str(value)


def lean_list(values, encode):
    return "[" + ",".join(encode(v) for v in values) + "]"


def lean_point(point):
    return "⟨" + lean_int(point["id"]) + "," + lean_list(point["profile"], lean_int) + "⟩"


def lean_pair(point):
    return "(" + lean_int(point["id"]) + "," + lean_list(point["profile"], lean_int) + ")"


def lean_bool(value):
    verify.need(type(value) is bool, "kernel receipt boolean required")
    return str(value).lower()


HEADER = """import ParetoAspiration
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace AspirationReceipt
open ParametricPareto ParetoAspiration
structure Receipt where
  frontier : List (Nat × List Int)
  selected : Option (Nat × List Int)
  comparisons : List (Nat × Nat × Bool)
  regions : List (Nat × Int × List (Nat × Int × Bool))
  active : List Nat
  thresholds : List (Nat × Int × List Int)
  deriving DecidableEq
def projection (s : State) (parameters : Parameters) : Receipt :=
  let score := ParetoAspiration.score s.axes parameters.targetOf parameters.scalesOf
  ⟨(frontier s).map (fun p => (p.id,p.profile)),
   (ParetoAspiration.select s parameters.targetOf parameters.scalesOf parameters.preferred).map
     (fun p => (p.id,p.profile)),
   s.comparisons.map (fun c => (c.left.id,c.right.id,c.value)),
   (regions s).map (fun r => (r.point.id,score r.point,r.inequalities.map
     (fun row => (row.against.id,score row.against,decide (score r.point ≤ score row.against))))),
   ((regions s).filter (ParetoAspiration.acceptsParameters s.axes parameters.targetOf parameters.scalesOf)).map
     (fun r => r.point.id),
   s.catalogue.map (fun p => (p.id,score p,s.axes.map
     (fun i => (parameters.scalesOf i : Int) * (cost p i - parameters.targetOf i))))⟩
"""


def kernel_expression(record):
    preference = record["preference"]
    params = "⟨" + lean_list(preference["target"], lean_int) + "," + \
        lean_list(preference["scales"], lean_int) + "," + lean_int(preference["preferred"]) + "⟩"
    return "projection (build (List.range " + str(len(preference["target"])) + ") " + \
        lean_list(record["points"], lean_point) + ") " + params


def kernel_value(observation):
    selected = observation["selected"]
    region = lambda r: "(" + lean_int(r["point"]) + "," + lean_int(r["score"]) + "," + \
        lean_list(r["inequalities"], lambda row: "(" + lean_int(row["against"]) + "," +
            lean_int(row["score"]) + "," + lean_bool(row["holds"]) + ")") + ")"
    threshold = lambda row: "(" + lean_int(row["point"]) + "," + lean_int(row["score"]) + "," + \
        lean_list(row["deviations"], lean_int) + ")"
    cell = lambda row: "(" + lean_int(row[0]) + "," + lean_int(row[1]) + "," + lean_bool(row[2]) + ")"
    return "⟨" + lean_list(observation["frontier"], lean_pair) + "," + \
        ("none" if selected is None else "some " + lean_pair(selected)) + "," + \
        lean_list(observation["comparisons"], cell) + "," + lean_list(observation["regions"], region) + "," + \
        lean_list(observation["active_regions"], lean_int) + "," + \
        lean_list(observation["thresholds"], threshold) + "⟩"


def kernel_check(records, build, lean, temporary):
    claims = {}
    for record in records:
        expression, value = kernel_expression(record), kernel_value(record["observation"])
        key = expression + " = " + value
        claims.setdefault(key, (expression, value))
    source = HEADER + "".join(f"theorem receipt{i} : {expression} = {value} := by decide\n"
        for i, (expression, value) in enumerate(claims.values())) + "end AspirationReceipt\n" + \
        "".join(f"#print axioms AspirationReceipt.receipt{i}\n" for i in range(len(claims)))
    accepted = temporary / "AspirationAccepted.lean"
    accepted.write_text(source)
    env = dict(os.environ, LEAN_PATH=str(build.resolve()))

    def compile_file(path):
        return subprocess.run([lean, "-DwarningAsError=true", "--root=" + str(temporary), str(path)],
                              env=env, capture_output=True, timeout=240)

    checked = compile_file(accepted)
    verify.need(checked.returncode == 0, "kernel rejected captured aspiration receipts:\n" +
                checked.stdout.decode() + checked.stderr.decode())
    audited = {}
    for line in checked.stdout.decode().splitlines():
        match = re.fullmatch(r"'AspirationReceipt\.(receipt\d+)' depends on axioms: \[(.*)\]", line)
        if match:
            used = sorted(filter(None, (x.strip() for x in match[2].split(","))))
        else:
            match = re.fullmatch(r"'AspirationReceipt\.(receipt\d+)' does not depend on any axioms", line)
            verify.need(match is not None, "unexpected kernel output: " + line)
            used = []
        verify.need(set(used) <= {"propext", "Classical.choice", "Quot.sound"}, "unexpected kernel dependency")
        audited[match[1]] = used
    verify.need(len(audited) == len(claims), "kernel receipt audit incomplete")
    first = records[0]
    mutants = []
    for label in ["unsupported-choice", "equal-profile-frontier", "hidden-comparison", "region-threshold",
                  "region-bound", "active-region", "raw-deviation"]:
        bad = copy.deepcopy(first["observation"])
        if label == "unsupported-choice":
            bad["selected"] = first["points"][0]
        elif label == "equal-profile-frontier":
            bad["frontier"] = [p for p in bad["frontier"] if p["id"] != 3]
        elif label == "hidden-comparison":
            bad["comparisons"][-1][2] = True
        elif label == "region-threshold":
            bad["regions"][0]["inequalities"][-1]["score"] += 1
        elif label == "region-bound":
            bad["regions"][0]["inequalities"][-1]["holds"] = False
        elif label == "active-region":
            bad["active_regions"] = []
        elif label == "raw-deviation":
            bad["thresholds"][-1]["deviations"][0] += 1
        path = temporary / ("AspirationRejected_" + label + ".lean")
        path.write_text(HEADER + "theorem refused : " + kernel_expression(first) + " = " + kernel_value(bad) +
                        " := by decide\nend AspirationReceipt\n")
        result = compile_file(path)
        output = (result.stdout + result.stderr).decode()
        verify.need(result.returncode != 0 and "tactic 'decide' proved that the proposition" in output and
                    "is false" in output, "corrupt receipt failed for an unexpected reason: " + label + "\n" + output)
        mutants.append(label)
    return {"captured_receipts": len(records), "distinct_kernel_receipts": len(claims),
            "rejected_false_receipts": mutants, "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
            "axioms": audited}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hma-aspiration-") as temp:
            temporary = Path(temp)
            build = Path(args.lean_dir) if args.lean_dir else temporary / "proof"
            if not args.lean_dir:
                reasoning.cold_build(build, args.lean, ["pareto"])
            shared = os.environ.get("HMA_REASONING_BINARY")
            binary = Path(shared) if shared else reasoning.build_binary(build, args.lean,
                                                                        temporary / "native", ["pareto"])
            records, repeated = [], []
            first_path, second_path = temporary / "first.jsonl", temporary / "second.jsonl"
            with first_path.open("wb") as transcript:
                first = {"generic": run_generic(binary, transcript, records),
                         "hma": run_hma(binary, transcript, records)}
            with second_path.open("wb") as transcript:
                second = {"generic": run_generic(binary, transcript, repeated),
                          "hma": run_hma(binary, transcript, repeated)}
            verify.need(first_path.read_bytes() == second_path.read_bytes(),
                        "aspiration raw transcript bytes differ across fresh processes")
            verify.need(verify.canonical(first) == verify.canonical(second) and
                        verify.canonical(records) == verify.canonical(repeated),
                        "aspiration decoded receipts differ across fresh processes")
            certificates = kernel_check(records, build, args.lean, temporary)
            report = {"schema": 1, "engine": "fixed-persistent-Lean-complete-Pareto-choice",
                      "two_process_bytes": "EXACT", "kernel": certificates, **first}
            encoded = json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
            path = ROOT / "solver/results/aspiration.json"
            if args.record:
                path.write_text(encoded)
            else:
                verify.need(path.exists() and path.read_text() == encoded,
                            "recorded aspiration receipts are absent or stale")
            prefixes = first["generic"]["prefixes"] + sum(c["prefixes"] for c in first["hma"].values())
            print(f"ASPIRATION GATE PASS: {prefixes} online prefixes; complete identity reachability, "
                  "unsupported and equal-profile choices, cached regions, exact thresholds, X/D/E/arena HMA profiles; "
                  f"{certificates['distinct_kernel_receipts']} captured receipts kernel-checked, "
                  f"{len(certificates['rejected_false_receipts'])} corrupt receipts kernel-rejected; raw bytes EXACT")
        return 0
    except (verify.Rejected, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print("ASPIRATION GATE REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
