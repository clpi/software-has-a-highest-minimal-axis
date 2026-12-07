#!/usr/bin/env python3
"""Exact fresh-policy and native-cache validation across guarded-program edits.

The fresh oracle enumerates every contingent tree independently of the Lean
repair engine. Cache accounting is checked separately against actual retained
entries; full captured native transitions are reduced in the ordinary kernel.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

import circuit_check
import online
import program_check as pc
import reasoning
import systems_check as sc
import verify

ROOT = Path(__file__).resolve().parents[1]
MODULE = "IncrementalProgramRuntime"


def canonical(value):
    return verify.canonical(value)


def exact(left, right):
    return canonical(left) == canonical(right)


def state(control=0, registers=(), accumulated=(0,)):
    return {"control": control, "registers": list(registers), "accumulated": list(accumulated)}


def at(control):
    return pc.expr("eq", {"control": True}, pc.const(control))


def reached(control):
    return pc.expr("le", pc.const(control), {"control": True})


def chain(length=3, late_cost=1, *, offpath=False, modes=("additive",)):
    instructions = [
        pc.instruction(0, index, guard_value=at(index), target=pc.const(index + 1),
            costs=tuple(late_cost if index == length - 1 else 1 for _ in modes))
        for index in range(length)
    ]
    if offpath:
        instructions.append(pc.instruction(9, 999, guard_value=at(99), target=pc.const(100),
            costs=tuple(123 for _ in modes)))
    return pc.program(instructions, reached(length), modes=modes)


def shared_child(late_cost=2):
    """Two different parent states reach one identical successor subproblem."""
    return pc.program([
        pc.instruction(0, 10, guard_value=at(0), target=pc.const(1), costs=(0,)),
        pc.instruction(0, 11, guard_value=at(0), target=pc.const(2), costs=(0,)),
        pc.instruction(0, 20, guard_value=at(1), target=pc.const(3), costs=(0,)),
        pc.instruction(1, 21, guard_value=at(1), target=pc.const(3), costs=(0,)),
        pc.instruction(0, 30, guard_value=at(2), target=pc.const(3), costs=(0,)),
        pc.instruction(1, 31, guard_value=at(2), target=pc.const(3), costs=(0,)),
        pc.instruction(0, 40, guard_value=at(3), target=pc.const(4), costs=(late_cost,)),
    ], reached(4))


def identity_family():
    return pc.program([
        pc.instruction(0, 0, guard_value=at(0), target=pc.const(1), costs=(0, 5)),
        pc.instruction(1, 1, guard_value=at(0), target=pc.const(1), costs=(3, 3)),
        pc.instruction(2, 2, guard_value=at(0), target=pc.const(1), costs=(5, 0)),
        pc.instruction(3, 3, guard_value=at(0), target=pc.const(1), costs=(3, 3)),
    ], reached(1), modes=("additive", "peak"))


def branch_completion(complete=True):
    return pc.program([
        pc.instruction(0, 10, guard_value=at(0), target=pc.const(1), costs=(2,)),
        pc.instruction(0, 11, guard_value=at(0), target=pc.const(1 if complete else 2), costs=(7,)),
    ], pc.expr("eq", {"control": True}, pc.const(1)))


def stationary():
    return pc.program([
        pc.instruction(0, 0, target={"control": True}, costs=(0,)),
    ], pc.expr("eq", pc.const(0), pc.const(1)))


def fresh_samples(program, initial, horizon):
    """Full independent enumeration, including every infeasible policy identity."""
    rows = pc.policies(program, initial, horizon)
    return [
        {"tree": copy.deepcopy(row["tree"]),
         "profile": [max(leaf["accumulated"][axis] for leaf in row["leaves"])
                     for axis in range(program["dimensions"])],
         "feasible": all(pc.guard(leaf, program["goal"]) for leaf in row["leaves"])}
        for row in rows
    ]


def sampled_catalogue(samples):
    return [{"id": index, "profile": row["profile"]}
            for index, row in enumerate(samples) if row["feasible"]]


def fresh_frontier(program, initial, horizon):
    return pc.prepared(program, initial, horizon)


def assert_fresh(program, initial, horizon, samples, prepared):
    """Compare complete ordering and all values; no projection-only agreement."""
    expected = fresh_samples(program, initial, horizon)
    sc.agree(samples, expected, "incremental samples versus exhaustive fresh policies")
    sc.agree(prepared, fresh_frontier(program, initial, horizon),
             "incremental prepared source/tree/goal/table/frontier versus fresh enumeration")
    sc.agree(sampled_catalogue(samples), prepared["table"]["catalogue"],
             "stable original enumeration IDs through goal filtering")


def local_rows(program, initial, horizon):
    """Visible local dependencies, computed only from this reached state."""
    if horizon == 0:
        return {"leaf": {"profile": list(initial["accumulated"]),
                         "feasible": pc.guard(initial, program["goal"])}}
    return {"branches": [
        {"action": action, "outcomes": [
            {"outcome": outcome, "state": pc.execute(program, initial, action, outcome)[0]}
            for outcome in pc.outcomes(program, initial, action)]}
        for action in pc.actions(program, initial)]}


def fresh_reached_problems(program, initial, horizon):
    """Ordered reached keys for assertions about sharing, with no global state table."""
    result = []
    seen = set()

    def visit(current, remaining):
        key = canonical([remaining, current])
        if key in seen:
            return
        seen.add(key)
        result.append({"horizon": remaining, "state": copy.deepcopy(current)})
        if remaining:
            for action in pc.actions(program, current):
                for outcome in pc.outcomes(program, current, action):
                    visit(pc.execute(program, current, action, outcome)[0], remaining - 1)

    visit(initial, horizon)
    return result


def revised(program, mutate):
    updated = copy.deepcopy(program)
    mutate(updated)
    return updated


def linear(*weights):
    return pc.linear(*weights)


def aspiration(point):
    return {"kind": "aspiration", "target": list(point["profile"]),
            "scales": [1] * len(point["profile"]), "preferred": point["id"]}


WORK = ("cache_probes", "local_checks", "reused_subproblems", "recomputed_subproblems",
        "produced_policies", "dominance_probes", "reused_dominance_cells", "computed_dominance_cells")


def work(**updates):
    return dict.fromkeys(WORK, 0) | updates


def add_work(left, right):
    return {name: left[name] + right[name] for name in WORK}


def signature_values(signature, archive):
    if signature["kind"] == "leaf":
        return [{"tree": {"stop": True}, "profile": list(signature["profile"]),
                 "feasible": signature["feasible"]}]
    values = []
    dimensions = signature["dimensions"]
    for branch in signature["branches"]:
        choices = [archive[child["version"]]["values"] for child in branch["outcomes"]]
        for combination in itertools.product(*choices):
            values.append({
                "tree": {"action": branch["action"], "branches": [
                    {"outcome": child["outcome"], "tree": value["tree"]}
                    for child, value in zip(branch["outcomes"], combination, strict=True)]},
                "profile": [max(value["profile"][axis] for value in combination)
                            for axis in range(dimensions)],
                "feasible": all(value["feasible"] for value in combination)})
    return copy.deepcopy(values)


def repair_policy(program, initial, horizon, previous):
    archive = copy.deepcopy(previous)
    measured = work()
    visits = []

    def visit(current, remaining):
        measured["local_checks"] += 1
        if remaining == 0:
            signature = {"kind": "leaf", "profile": list(current["accumulated"]),
                         "feasible": pc.guard(current, program["goal"])}
        else:
            branches = []
            for action in pc.actions(program, current):
                children = []
                for outcome in pc.outcomes(program, current, action):
                    successor = pc.execute(program, current, action, outcome)[0]
                    children.append({"outcome": outcome, "version": visit(successor, remaining - 1)})
                branches.append({"action": action, "outcomes": children})
            signature = {"kind": "step", "dimensions": program["dimensions"], "branches": branches}
        key = {"horizon": remaining, "state": copy.deepcopy(current)}
        for index, entry in enumerate(archive):
            measured["cache_probes"] += 1
            if exact(entry["key"], key) and exact(entry["signature"], signature):
                measured["reused_subproblems"] += 1
                visits.append({"key": key, "version": index, "reused": True})
                return index
        values = signature_values(signature, archive)
        index = len(archive)
        archive.append({"key": key, "signature": signature, "values": values})
        measured["recomputed_subproblems"] += 1
        measured["produced_policies"] += len(values)
        visits.append({"key": key, "version": index, "reused": False})
        sc.agree(values, fresh_samples(program, current, remaining),
                 "each new cache subproblem versus independent full enumeration")
        return index

    version = visit(initial, horizon)
    verify.need(len(archive) == len(previous) + measured["recomputed_subproblems"],
                "policy archive growth disagrees with actual new versions")
    verify.need(measured["local_checks"] == measured["recomputed_subproblems"] + measured["reused_subproblems"],
                "visited-subproblem accounting lost a hit or miss")
    verify.need(exact(archive[:len(previous)], previous), "policy archive rewrote historical evidence")
    return archive, version, measured, visits


def dominance_value(key):
    left, right = key["left"], key["right"]
    return all(sc.read(left, axis) <= sc.read(right, axis) for axis in key["axes"]) and any(
        sc.read(left, axis) < sc.read(right, axis) for axis in key["axes"])


def repair_dominance(previous, dimensions, catalogue):
    archive, measured, cells = copy.deepcopy(previous), work(), []
    for left in catalogue:
        for right in catalogue:
            key = {"axes": list(range(dimensions)), "left": left["profile"], "right": right["profile"]}
            found = None
            for entry in archive:
                measured["dominance_probes"] += 1
                if exact(entry["key"], key):
                    found = entry
                    break
            if found is None:
                found = {"key": copy.deepcopy(key), "value": dominance_value(key)}
                archive.append(found)
                measured["computed_dominance_cells"] += 1
            else:
                measured["reused_dominance_cells"] += 1
            cells.append({"left": copy.deepcopy(left), "right": copy.deepcopy(right), "value": found["value"]})
    verify.need(measured["computed_dominance_cells"] + measured["reused_dominance_cells"] == len(catalogue)**2,
                "dominance reuse does not cover every ordered current pair")
    verify.need(len(archive) == len(previous) + measured["computed_dominance_cells"],
                "dominance archive growth disagrees with new evaluations")
    return archive, {"axes": list(range(dimensions)), "catalogue": copy.deepcopy(catalogue),
                     "comparisons": cells}, measured


def extra_json(extra, before=None):
    prior = work() if before is None else before["work"]
    return {"policy_archive_entries": len(extra["archive"]),
            "dominance_archive_entries": len(extra["dominance"]), "root_version": extra["rootVersion"],
            "cumulative_work": copy.deepcopy(extra["work"]),
            "new_work": {name: extra["work"][name] - prior[name] for name in WORK}}


class Oracle(pc.Oracle):
    def __init__(self):
        super().__init__()
        self.extra = None
        self.last_visits = []

    def observe(self, core, old=None, **fields):
        result = super().observe(core, old, **fields)
        if self.extra is not None:
            result["incremental"] = extra_json(self.extra, self.extra if old is not None else None)
        return result

    def decorate(self, observation, before):
        if self.extra is not None:
            observation["incremental"] = extra_json(self.extra, before)
        return observation

    def transition(self, request):
        op = sc.string(sc.field(request, "op"))
        before = copy.deepcopy(self.extra)
        if self.extra is None and op != "incremental":
            return super().transition(request)
        if self.extra is None and op == "incremental":
            sc.keys(request, ("op", "seq", "epoch"))
        sc.demand(self.core is not None, "program session not started")
        self.clock(request)
        core, old = self.core, copy.deepcopy(self.core)
        if op == "incremental":
            sc.demand(self.extra is None, "incremental program mode already enabled")
            sc.keys(request, ("op", "seq", "epoch"))
            core["prepared"], core["saved"] = None, None
            core["nextSeq"] += 1
            core["epoch"] += 1
            self.extra = {"archive": [], "dominance": [], "work": work(), "rootVersion": None}
            return self.decorate(self.observe(core, old), before)
        if op == "revise":
            sc.keys(request, ("op", "seq", "epoch", "program"))
            new = pc.decode_program(request["program"])
            sc.demand(new["dimensions"] == core["program"]["dimensions"] and
                      new["modes"] == core["program"]["modes"],
                      "program revision changes resource dimensions or accumulation modes")
            core["program"] = new
            core["prepared"], core["saved"] = None, None
            core["nextSeq"] += 1
            core["epoch"] += 1
            self.extra["rootVersion"] = None
            return self.decorate(self.observe(core, old), before)
        if op == "prepare":
            sc.keys(request, ("op", "seq", "epoch"))
            fresh = core["prepared"] is None
            reused = True
            if fresh:
                prior_size = len(self.extra["archive"])
                archive, version, measured, visits = repair_policy(
                    core["program"], core["state"], core["horizon"], self.extra["archive"])
                samples = archive[version]["values"]
                catalogue = sampled_catalogue(samples)
                dominance, table, comparisons = repair_dominance(self.extra["dominance"],
                    core["program"]["dimensions"], catalogue)
                prepared = {"program": copy.deepcopy(core["program"]), "state": copy.deepcopy(core["state"]),
                    "horizon": core["horizon"], "trees": [copy.deepcopy(row["tree"]) for row in samples],
                    "table": table,
                    "frontier": [point for point in catalogue if not any(
                        cell["value"] for cell in table["comparisons"] if exact(cell["right"], point))]}
                assert_fresh(core["program"], core["state"], core["horizon"], samples, prepared)
                self.last_visits = visits
                reused = version < prior_size
                core["prepared"] = prepared
                core["work"]["preparations"] += 1
                core["work"]["materialized_policy_roots"] += 0 if reused else len(prepared["trees"])
                core["work"]["dominance_cells"] += comparisons["computed_dominance_cells"]
                self.extra.update(archive=archive, dominance=dominance, rootVersion=version,
                                  work=add_work(self.extra["work"], add_work(measured, comparisons)))
            core["saved"] = None
            core["nextSeq"] += 1
            return self.decorate(self.observe(core, old, prepared_new=fresh, root_reused=reused), before)
        observation = super().transition(request)
        if op not in ("inspect", "frontier"):
            self.extra["rootVersion"] = None
        return self.decorate(observation, before)

    def _apply(self, request):
        op = sc.string(sc.field(request, "op"))
        if op == "restore":
            sc.keys(request, ("op", "snapshot"))
            sc.demand(self.core is None, "restore requires a fresh program session")
            snapshot = request["snapshot"]
            if type(snapshot) is not dict or "kind" not in snapshot:
                legacy = pc.Oracle()
                observation = legacy._apply(request)
                self.core, self.recipe, self.extra = legacy.core, legacy.recipe, None
                return observation
            sc.demand(snapshot["kind"] == "incremental-program", "unknown program snapshot schema")
            sc.keys(snapshot, ("schema", "kind", "recipe"))
            sc.demand(sc.nat(snapshot["schema"]) == 2, "unknown program snapshot schema")
            recipe = sc.array(snapshot["recipe"])
            for item in recipe:
                name = sc.string(sc.field(item, "op"))
                sc.demand(name not in ("inspect", "frontier", "snapshot", "restore"),
                          "non-mutating or nested replay entry")
                self.transition(item)
            sc.demand(self.core is not None, "empty reconstruction recipe")
            sc.demand(self.extra is not None, "incremental snapshot has no incremental state")
            self.recipe = copy.deepcopy(recipe)
            return self.observe(self.core, self.core, restored=True, replayed_requests=len(recipe),
                                replay_work=copy.deepcopy(self.extra["work"]))
        if op == "snapshot":
            sc.keys(request, ("op", "seq", "epoch"))
            sc.demand(self.core is not None, "program session not started")
            self.clock(request)
            snapshot = {"schema": 1, "recipe": self.recipe} if self.extra is None else {
                "schema": 2, "kind": "incremental-program", "recipe": self.recipe}
            return self.observe(self.core, self.core, snapshot=snapshot)
        observation = self.transition(request)
        if op not in ("inspect", "frontier"):
            self.recipe.append(copy.deepcopy(request))
        return observation

    def apply(self, request):
        candidate = copy.deepcopy(self)
        try:
            observation = candidate._apply(copy.deepcopy(request))
        except sc.Refused as error:
            return {"ok": False, "error": str(error)}
        self.__dict__ = candidate.__dict__
        return {"ok": True, "observation": observation}


class Campaign(pc.Campaign):
    def __init__(self, binary, transcript, records, name):
        self.native = online.Native(binary, args=["program"])
        self.oracle = Oracle()
        self.transcript, self.records, self.name = transcript, records, name
        self.prefix, self.lines, self.refusals = [], [], 0

    def exchange(self, request, *, capture=False, refused=False):
        observation = super().exchange(request, capture=capture, refused=refused)
        if capture:
            self.records[-1]["extra"] = copy.deepcopy(self.oracle.extra)
        return observation

    def activate(self, program, horizon, registers=(), control=0, *, capture=False):
        self.exchange(pc.start(program, horizon, registers, control))
        return self.exchange({"op": "incremental"}, capture=capture)

    def revise(self, program, *, capture=False):
        return self.exchange({"op": "revise", "program": program}, capture=capture)

    def prepare(self, *, capture=False):
        return self.exchange({"op": "prepare"}, capture=capture)

    def frontier(self, preference, *, capture=False):
        return self.exchange({"op": "frontier", "preference": preference}, capture=capture)["frontier"]


def measured(observation):
    return copy.deepcopy(observation["incremental"]["new_work"])


def cold_or_repaired(c, label, changes):
    observation = c.prepare()
    changes.append({"case": label, "root_version": observation["incremental"]["root_version"],
                    "root_reused": observation["root_reused"], "work": measured(observation),
                    "catalogue": copy.deepcopy(c.oracle.core["prepared"]["table"]["catalogue"])})
    return observation


def campaigns(binary):
    transcript, records, result = bytearray(), [], {}

    with Campaign(binary, transcript, records, "semantic-edit-and-historical-rollback") as c:
        original, changes = chain(2), []
        c.activate(original, 2)
        cold = c.prepare(capture=True)
        first_version = cold["incremental"]["root_version"]
        verify.need(measured(cold)["recomputed_subproblems"] == 3, "two-step cold dependency count")
        warm = c.prepare()
        verify.need(not warm["prepared_new"] and warm["root_reused"] and measured(warm) == work(),
                    "already installed preparation should not repeat repair")
        before = copy.deepcopy(c.oracle.extra)
        c.frontier(linear(1))
        verify.need(exact(before, c.oracle.extra), "parameter query altered historical archive")
        c.revise(original)
        same = cold_or_repaired(c, "identical-code", changes)
        verify.need(same["prepared_new"] and same["root_reused"] and
                    measured(same)["produced_policies"] == 0 and measured(same)["local_checks"] == 3,
                    "semantic root reuse must still account for reachable checks")
        offpath = chain(2, offpath=True)
        c.revise(offpath)
        unused = cold_or_repaired(c, "unreachable-instruction-added", changes)
        verify.need(unused["root_reused"] and measured(unused)["recomputed_subproblems"] == 0,
                    "unreachable instruction invalidated reachable policies")
        offpath2 = revised(offpath, lambda p: p["instructions"][-1].update(costs=[pc.const(999)]))
        c.revise(offpath2)
        unused2 = cold_or_repaired(c, "unreachable-cost-edited", changes)
        verify.need(unused2["root_reused"], "offpath charge should preserve semantic root")
        late = chain(2, late_cost=9)
        c.revise(late)
        changed = cold_or_repaired(c, "late-successor-cost", changes)
        verify.need(not changed["root_reused"] and changed["incremental"]["root_version"] != first_version and
                    c.frontier(linear(1))["selected"]["profile"] == [10],
                    "late successor reused stale root profile")
        c.revise(original)
        rollback = cold_or_repaired(c, "historical-rollback", changes)
        verify.need(rollback["incremental"]["root_version"] == first_version and
                    measured(rollback)["recomputed_subproblems"] == 0 and
                    measured(rollback)["computed_dominance_cells"] == 0,
                    "rollback failed to recover the actual prior evidence")
        equivalent = revised(original, lambda p: p["instructions"][0].update(
            costs=[pc.expr("add", pc.const(1), pc.const(0))]))
        c.revise(equivalent)
        rewrite = cold_or_repaired(c, "equivalent-expression-rewrite", changes)
        verify.need(rewrite["root_reused"], "equivalent evaluated expression should reuse policy evidence")
        result[c.name] = c.summary() | {"changes": changes, "historical_root": first_version}

    with Campaign(binary, transcript, records, "late-successor-kernel") as c:
        c.activate(chain(2), 2)
        c.prepare()
        c.revise(chain(2, late_cost=8))
        repaired = c.prepare(capture=True)
        verify.need(c.frontier(linear(1))["selected"]["profile"] == [9], "late successor false reuse")
        result[c.name] = c.summary() | {"repair_work": measured(repaired)}

    with Campaign(binary, transcript, records, "shared-child-repaired-once") as c:
        c.activate(shared_child(), 3)
        c.prepare()
        old_size = len(c.oracle.extra["archive"])
        c.revise(shared_child(5))
        repaired = c.prepare(capture=True)
        values = c.oracle.extra["archive"][c.oracle.extra["rootVersion"]]["values"]
        verify.need(len(values) == 4 and all(value["profile"] == [5] and value["feasible"] for value in values),
                    "shared-child edit lost contingent combinations")
        new = c.oracle.extra["archive"][old_size:]
        changed_child = [row for row in new if row["key"]["horizon"] == 1 and
                         row["key"]["state"]["control"] == 3]
        verify.need(len(changed_child) == 1 and measured(repaired)["reused_subproblems"] > 0,
                    "shared child was not reused across both distinct parents")
        result[c.name] = c.summary() | {"repair_work": measured(repaired),
            "new_shared_child_versions": len(changed_child), "complete_policy_count": len(values),
            "distinct_reached_problems": len(fresh_reached_problems(shared_child(5), state(), 3))}

    with Campaign(binary, transcript, records, "goal-revision-and-universal-completion") as c:
        good = branch_completion()
        c.activate(good, 1)
        c.prepare()
        incomplete = branch_completion(False)
        c.revise(incomplete)
        c.prepare(capture=True)
        bad = c.frontier(linear(1), capture=True)
        verify.need(bad["status"] == "infeasible", "one unfinished adversarial outcome was ignored")
        c.reject({"op": "tick", "preference": linear(1), "outcome": 10,
                  "observed": state(1, accumulated=(2,)) | {"charged": [2]}}, capture=True)
        c.revise(good)
        restored = c.prepare()
        verify.need(restored["root_reused"] and c.frontier(linear(1))["selected"]["profile"] == [7],
                    "goal-capable historical root was not restored")
        stricter = revised(good, lambda p: p.update(goal=reached(2)))
        c.revise(stricter)
        c.prepare()
        verify.need(c.frontier(linear(1))["status"] == "infeasible", "goal leaf edit left stale feasibility")
        result[c.name] = c.summary()

    with Campaign(binary, transcript, records, "profile-cache-identity-shifts-and-rollback") as c:
        original = identity_family()
        c.activate(original, 1)
        cold = c.prepare()
        verify.need(measured(cold)["computed_dominance_cells"] == 9 and
                    measured(cold)["reused_dominance_cells"] == 7,
                    "equal-profile cold comparisons were not shared")
        frontier = c.frontier(linear(1, 1))["points"]
        verify.need(len(frontier) == 4, "equal-profile identities were collapsed")
        for point in frontier:
            verify.need(c.frontier(aspiration(point))["selected"] == point,
                        "a complete Pareto identity is not parametrically reachable")
        changed = revised(original, lambda p: p["instructions"][-1].update(costs=[pc.const(2), pc.const(4)]))
        c.revise(changed)
        edited = c.prepare(capture=True)
        verify.need(measured(edited)["computed_dominance_cells"] == 7 and
                    measured(edited)["reused_dominance_cells"] == 9,
                    "one novel profile must compute only its seven incident ordered pairs")
        renamed = copy.deepcopy(changed)
        renamed["instructions"] = renamed["instructions"][1:] + renamed["instructions"][:1]
        for index, instruction in enumerate(renamed["instructions"]):
            instruction["action"], instruction["outcome"] = index + 20, index + 30
        c.revise(renamed)
        shifted = c.prepare()
        verify.need(measured(shifted)["computed_dominance_cells"] == 0 and
                    measured(shifted)["reused_dominance_cells"] == 16,
                    "identity-only changes invalidated profile-keyed comparison evidence")
        c.revise(original)
        rollback = c.prepare()
        verify.need(rollback["root_reused"] and measured(rollback)["computed_dominance_cells"] == 0,
                    "identity rollback rebuilt old comparisons")
        query = c.frontier(aspiration({"id": 3, "profile": [3, 3]}), capture=True)
        verify.need(query["selected"]["id"] == 3, "duplicate profile lost its separate original identity")
        result[c.name] = c.summary() | {"cold": measured(cold), "one_profile_edit": measured(edited),
            "identity_shift": measured(shifted), "rollback": measured(rollback),
            "frontier_identities_reachable": 4}

    with Campaign(binary, transcript, records, "menu-outcome-owner-and-transition-edits") as c:
        base = pc.program([pc.instruction(0, 10, guard_value=at(0), target=pc.const(1), costs=(2,))],
                          pc.expr("eq", {"control": True}, pc.const(1)))
        c.activate(base, 1)
        c.prepare()
        extra_action = copy.deepcopy(base)
        extra_action["instructions"].append(pc.instruction(1, 20, guard_value=at(0),
                                                           target=pc.const(1), costs=(1,)))
        c.revise(extra_action)
        c.prepare()
        verify.need(len(c.oracle.core["prepared"]["trees"]) == 2 and
                    c.frontier(linear(1))["selected"]["profile"] == [1], "new enabled action not optimized")
        extra_bad = copy.deepcopy(extra_action)
        extra_bad["instructions"].append(pc.instruction(1, 21, guard_value=at(0),
                                                        target=pc.const(2), costs=(0,)))
        c.revise(extra_bad)
        c.prepare()
        verify.need(c.frontier(linear(1))["selected"]["profile"] == [2],
                    "new losing outcome failed to exclude an incomplete action")
        environment = revised(extra_bad, lambda p: p.update(owner=pc.const(1)))
        c.revise(environment)
        c.prepare()
        verify.need(c.frontier(linear(1))["status"] == "infeasible",
                    "ownership edit left controller choosing an environment branch")
        c.revise(base)
        collapsed = c.prepare()
        verify.need(collapsed["root_reused"], "menu contraction failed exact historical root reuse")
        updates = revised(base, lambda p: p["instructions"][0].update(
            updates=[{"register": 2, "value": pc.const(6)}]))
        c.revise(updates)
        c.prepare()
        c.perform("tick", preference=linear(1))
        verify.need(c.oracle.core["state"]["registers"] == [0, 0, 6],
                    "changed transition register frame was not interpreted")
        result[c.name] = c.summary()

    with Campaign(binary, transcript, records, "horizon-subproblem-growth-and-reuse") as c:
        p = stationary()
        c.activate(p, 3)
        cold = c.prepare()
        original_size = len(c.oracle.extra["archive"])
        c.exchange({"op": "replan", "horizon": 2})
        shorter = c.prepare()
        verify.need(shorter["root_reused"] and measured(shorter)["produced_policies"] == 0,
                    "shorter same-state horizon should reuse an earlier subproblem")
        c.exchange({"op": "replan", "horizon": 4})
        longer = c.prepare()
        verify.need(measured(longer)["recomputed_subproblems"] == 1 and
                    len(c.oracle.extra["archive"]) == original_size + 1,
                    "horizon extension must materialize only the new stationary root")
        c.exchange({"op": "replan", "horizon": 0})
        leaf = c.prepare()
        verify.need(leaf["root_reused"] and c.frontier(linear(1))["status"] == "infeasible",
                    "zero-horizon unfinished leaf unexpectedly feasible")
        complete = revised(p, lambda p: p.update(goal=pc.truth()))
        c.revise(complete)
        c.prepare()
        verify.need(c.frontier(linear(1))["selected"]["profile"] == [0], "leaf goal revision was ignored")
        result[c.name] = c.summary() | {"cold": measured(cold), "shorter": measured(shorter),
                                      "longer": measured(longer), "zero": measured(leaf)}

    with Campaign(binary, transcript, records, "incurred-state-observation-and-stale-continuation") as c:
        p = chain(3, modes=("additive", "peak"))
        c.activate(p, 3, registers=(4,))
        c.prepare()
        request = c.execution_request("tick", preference=linear(1, 1))
        wrong = copy.deepcopy(request)
        wrong["observed"]["charged"][0] += 1
        c.reject(wrong, capture=True)
        wrong_state = copy.deepcopy(request)
        wrong_state["observed"]["registers"][0] += 1
        c.reject(wrong_state)
        c.exchange(request, capture=True)
        prior_state = copy.deepcopy(c.oracle.core["state"])
        retained = c.execution_request("continue")
        revised_code = chain(3, late_cost=8, modes=("additive", "peak"))
        c.revise(revised_code)
        verify.need(exact(c.oracle.core["state"], prior_state) and c.oracle.core["horizon"] == 2 and
                    c.oracle.core["saved"] is None, "revision reset incurred resources/state or kept old commitment")
        c.reject(retained, capture=True)
        repaired = c.prepare()
        verify.need(c.frontier(linear(1, 1))["selected"]["profile"] == [10, 8],
                    "repaired policy forgot incurred additive or peak resource state")
        c.perform("tick", preference=linear(1, 1))
        c.perform("continue")
        verify.need(c.oracle.core["state"]["accumulated"] == [10, 8],
                    "continued checked execution disagrees with repaired profile")
        result[c.name] = c.summary() | {"repaired_work": measured(repaired)}

    with Campaign(binary, transcript, records, "activation-preserves-legacy-work-and-invalidates") as c:
        p = chain(2)
        c.exchange(pc.start(p, 2))
        c.prepare()
        legacy_work = copy.deepcopy(c.oracle.core["work"])
        legacy_snapshot = c.exchange({"op": "snapshot"})["snapshot"]
        activated = c.exchange({"op": "incremental"})
        verify.need(activated["cumulative_work"] == legacy_work and activated["new_work"] == pc.work() and
                    activated["incremental"]["new_work"] == work() and c.oracle.core["prepared"] is None,
                    "activation reset legacy work or charged it again")
        c.reject({"op": "incremental"})
        c.reject({"op": "frontier", "preference": linear(1)})
        c.prepare()
        result[c.name] = c.summary()
    with Campaign(binary, transcript, records, "legacy-schema-one-remains-legacy") as c:
        restored = c.exchange({"op": "restore", "snapshot": legacy_snapshot})
        verify.need("incremental" not in restored and c.oracle.extra is None,
                    "legacy reconstruction silently enabled a new contract")
        c.frontier(linear(1))
        result[c.name] = c.summary()

    with Campaign(binary, transcript, records, "revision-decoder-and-clock-refusals") as c:
        c.reject({"op": "incremental", "seq": 0, "epoch": 0, "unlisted": 1})
        c.reject({"op": "incremental", "seq": 0, "epoch": 0})
        original = chain(2, modes=("additive", "peak"))
        c.activate(original, 2)
        c.prepare()
        mode_edit = revised(original, lambda p: p.update(modes=["peak", "peak"]))
        c.reject({"op": "revise", "program": mode_edit})
        c.reject({"op": "revise", "program": chain(2)})
        duplicate = revised(original, lambda p: p["instructions"].append(copy.deepcopy(p["instructions"][0])))
        c.reject({"op": "revise", "program": duplicate})
        bad_updates = revised(original, lambda p: p["instructions"][0].update(
            updates=[{"register": 0, "value": pc.const(1)}, {"register": 0, "value": pc.const(2)}]))
        c.reject({"op": "revise", "program": bad_updates})
        c.reject({"op": "revise", "program": revised(original, lambda p: p.update(dimensions=True))})
        c.reject({"op": "revise", "program": original, "seq": 0})
        c.reject({"op": "revise", "program": original, "epoch": 0})
        c.reject({"op": "revise", "program": original, "hidden_profile": [0, 0]})
        c.reject({"op": "prepare", "seq": True})
        c.reject({"op": "continue", "outcome": None, "observed": state() | {"charged": [0]}})
        result[c.name] = c.summary()

    with Campaign(binary, transcript, records, "previously-unreachable-successor-becomes-reachable") as c:
        p = chain(2, offpath=True)
        c.activate(p, 2)
        c.prepare()
        changed = revised(p, lambda p: p["instructions"][0].update(target=pc.const(99)))
        changed["goal"] = reached(100)
        c.revise(changed)
        repaired = c.prepare()
        verify.need(not repaired["root_reused"] and c.frontier(linear(1))["selected"]["profile"] == [124],
                    "newly reached instruction reused absence-of-dependency evidence")
        result[c.name] = c.summary() | {"repair_work": measured(repaired)}

    with Campaign(binary, transcript, records, "incremental-reconstruction-producer") as producer:
        p = chain(2)
        producer.activate(p, 2)
        producer.prepare()
        producer.revise(chain(2, late_cost=3))
        producer.prepare()
        producer.revise(p)
        producer.prepare()
        producer.perform("tick", preference=linear(1))
        snapshot = producer.exchange({"op": "snapshot"})["snapshot"]
        verify.need(snapshot["schema"] == 2 and len(producer.oracle.extra["archive"]) > 3 and
                    len(producer.oracle.extra["dominance"]) > 1,
                    "reconstruction did not carry inactive historical versions")
        start_line = len(producer.lines)
        suffix = [
            {"op": "prepare"}, {"op": "frontier", "preference": linear(1)},
            {"op": "revise", "program": chain(2, late_cost=3)}, {"op": "prepare"},
            {"op": "frontier", "preference": linear(1)},
        ]
        for request in suffix:
            producer.exchange(request)
        producer.perform("tick", preference=linear(1))
        expected_suffix = b"".join(producer.lines[start_line:])
        recorded_suffix = copy.deepcopy(producer.prefix[-len(suffix)-1:])
        result[producer.name] = producer.summary()
        with Campaign(binary, transcript, records, "incremental-reconstruction-consumer") as consumer:
            consumer.exchange({"op": "restore", "snapshot": snapshot})
            for request in recorded_suffix:
                consumer.exchange(request)
            verify.need(b"".join(consumer.lines[1:]) == expected_suffix,
                        "restored historical cache producer suffix differs byte-for-byte")
            verify.need(exact(consumer.oracle.core, producer.oracle.core) and
                        exact(consumer.oracle.extra, producer.oracle.extra) and
                        exact(consumer.oracle.recipe, producer.oracle.recipe),
                        "replay omitted hidden historical cache or retained source data")
            result[consumer.name] = consumer.summary() | {"complete_suffix_byte_exact": True,
                "inactive_policy_versions": len(consumer.oracle.extra["archive"]),
                "historical_dominance_entries": len(consumer.oracle.extra["dominance"])}

    with Campaign(binary, transcript, records, "small-kernel-reconstruction-producer") as c:
        c.activate(chain(2), 2)
        c.prepare()
        c.perform("tick", preference=linear(1))
        small_snapshot = c.exchange({"op": "snapshot"})["snapshot"]
        result[c.name] = c.summary()
    with Campaign(binary, transcript, records, "small-kernel-reconstruction-consumer") as c:
        c.exchange({"op": "restore", "snapshot": small_snapshot}, capture=True)
        result[c.name] = c.summary()

    with Campaign(binary, transcript, records, "incremental-reconstruction-refusals") as c:
        c.reject({"op": "restore", "snapshot": {"schema": 0, "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": True, "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": 2, "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": 2, "recipe": [pc.start(chain(1), 1)]}})
        c.reject({"op": "restore", "snapshot": {"schema": 2, "kind": "wrong", "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": 2, "kind": True, "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": 2, "kind": "incremental-program", "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": 2, "kind": "incremental-program",
                                              "recipe": [pc.start(chain(1), 1)]}})
        for inserted in ({"op": "inspect"}, {"op": "snapshot"}, {"op": "restore", "snapshot": small_snapshot}):
            malformed = copy.deepcopy(small_snapshot)
            malformed["recipe"].append(inserted)
            c.reject({"op": "restore", "snapshot": malformed})
        malformed = copy.deepcopy(small_snapshot)
        malformed["recipe"][-1]["observed"]["charged"][0] += 1
        c.reject({"op": "restore", "snapshot": malformed}, capture=True)
        mislabeled = copy.deepcopy(small_snapshot)
        mislabeled["schema"] = 1
        c.reject({"op": "restore", "snapshot": mislabeled})
        c.exchange({"op": "restore", "snapshot": small_snapshot})
        c.reject({"op": "restore", "snapshot": small_snapshot})
        result[c.name] = c.summary()

    result["scope"] = {
        "fresh_oracle": "every ordered contingent policy, exact goal feasibility, final-resource profile, and Pareto identity",
        "policy_repair": "recomputed reached local signatures and exact child versions; cache hits reuse scored Cartesian products",
        "dominance_repair": "profile-keyed ordered comparisons reused independently of policy identities",
        "historical_evidence": "append-only typed local signatures, child-version dependencies, full samples and dominance entries",
        "measurements": "reported cache probes/local checks/materializations/comparator evaluations; no whole-CPU or physical-cost claim",
        "limits": "finite branching and horizon; reachable traversal and ordered table assembly remain; no polynomial bound or automatic physical-model fidelity",
    }
    return result, bytes(transcript), records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hma-policy-repair-") as directory:
            temporary = Path(directory)
            build = args.lean_dir or temporary / "proof"
            if args.lean_dir is None:
                reasoning.cold_build(build, args.lean, ["program"])
            binary = Path(os.environ["HMA_REASONING_BINARY"]) if os.environ.get("HMA_REASONING_BINARY") else \
                reasoning.build_binary(build, args.lean, temporary / "native", ["program"])
            first, first_bytes, records = campaigns(binary)
            second, second_bytes, _ = campaigns(binary)
            verify.need(canonical(first) == canonical(second) and first_bytes == second_bytes,
                        "incremental policy repair campaigns are not byte-exact across two fresh full runs")
            import policy_repair_certificates
            kernel = policy_repair_certificates.check(records, build, args.lean, temporary / "receipts")
            circuit_check.trailing_output_control()
            wrong = copy.deepcopy(records[0]["reply"])
            verify.need(wrong["observation"]["cumulative_work"]["preparations"] == 1,
                        "Boolean/integer alias control requires an actual integer one")
            wrong["observation"]["cumulative_work"]["preparations"] = True
            try:
                sc.agree(wrong, records[0]["reply"], "Boolean/integer cache receipt corruption")
            except verify.Rejected:
                pass
            else:
                raise verify.Rejected("Boolean replaced an integer in a policy repair receipt")
            report = {"schema": 1, "status": "PASS", "campaigns": first, "scenario_groups": len(first)-1,
                "native_byte_exact": True, "native_sha256": hashlib.sha256(first_bytes).hexdigest(),
                "native_responses_per_run": len(first_bytes.splitlines()), "kernel_receipts": kernel,
                "native_trailing_output_rejected": True, "typed_observation_corruption_rejected": True,
                "typed_recorded_report_comparison": True}
            boolean_report = copy.deepcopy(report)
            boolean_report["schema"] = True
            verify.need(canonical(boolean_report) != canonical(report), "stored report type control failed")
            destination = ROOT / "solver/results/policy-repair.json"
            if args.record:
                destination.write_text(canonical(report))
            else:
                verify.need(canonical(verify.read_json(destination)) == canonical(report),
                            "recorded policy repair validation differs")
            print("POLICY REPAIR PASS: arbitrary same-schema program edits, exact complete fresh-policy agreement, "
                  "append-only subproblem and dominance reuse, checked historical carried state, replay, byte-exact determinism")
            print(canonical(report), end="")
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print("POLICY REPAIR REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
