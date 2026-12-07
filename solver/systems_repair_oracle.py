"""Independent archive/accounting oracle for finite-system policy repair.

The executable checks separately enumerate all contingent policies using the
finite-system interpreter. This module reconstructs only cache signatures and
work accounting; it never treats a reported cache hit as evidence of semantics.
"""
from __future__ import annotations

import copy
import itertools

import systems_check as sc
import verify


POLICY_WORK = ("probes", "local_checks", "reused", "recomputed", "produced_policies")
DOMINANCE_WORK = ("probes", "reused", "computed")
SEMANTIC_FIELDS = ("context", "referenceNode", "node", "referenceCost", "actualCost")


def zero_policy():
    return dict.fromkeys(POLICY_WORK, 0)


def zero_dominance():
    return dict.fromkeys(DOMINANCE_WORK, 0)


def empty():
    return {"archive": [], "dominance": [], "coordinate_version": None, "scalar": None}


def exact(left, right):
    return verify.canonical(left) == verify.canonical(right)


def semantic_key(core, remaining):
    return {**{field: copy.deepcopy(core[field]) for field in SEMANTIC_FIELDS}, "remaining": remaining}


def distinct(values):
    # EvidenceArchive.distinct preserves the final occurrence of each outcome.
    return [value for index, value in enumerate(values)
            if not any(exact(value, later) for later in values[index + 1:])]


def evaluate(signature, archive):
    if signature["kind"] == "leaf":
        return [{"tree": {"stop": True}, "profile": signature["profile"], "feasible": True}]
    result = []
    for branch in signature["branches"]:
        alternatives = [archive[child["version"]]["values"] for child in branch["outcomes"]]
        for chosen in itertools.product(*alternatives):
            result.append({
                "tree": {"action": copy.deepcopy(branch["action"]), "branches": [
                    {"outcome": copy.deepcopy(child["outcome"]), "tree": copy.deepcopy(value["tree"])}
                    for child, value in zip(branch["outcomes"], chosen, strict=True)]},
                "profile": [max(value["profile"][axis] for value in chosen)
                            for axis in range(signature["dimensions"])],
                "feasible": all(value["feasible"] for value in chosen),
            })
    return result


def repair(core, remaining, catalogue, horizon, previous, menu, commit, *, scalar=False):
    archive, measured = copy.deepcopy(previous), zero_policy()
    dimensions = 1 if scalar else len(core["context"]["metrics"])
    weights = list(core["weights"])

    def visit(current, budget, rounds):
        measured["local_checks"] += 1
        if rounds == 0:
            profile = [sc.potential(weights, current["actualCost"])] if scalar else [
                sc.read(current["actualCost"], axis) for axis in range(dimensions)]
            signature = {"kind": "leaf", "profile": profile, "feasible": True}
        else:
            branches = []
            for action, outcomes in menu(current, budget, catalogue):
                children = []
                for outcome in distinct(outcomes):
                    successor, allowance = commit(current, budget, catalogue, action, outcome)
                    children.append({"outcome": copy.deepcopy(outcome),
                                     "version": visit(successor, allowance, rounds - 1)})
                branches.append({"action": copy.deepcopy(action), "outcomes": children})
            signature = {"kind": "step", "dimensions": dimensions, "branches": branches}
        key = {"horizon": rounds, "state": semantic_key(current, budget)}
        for index, entry in enumerate(archive):
            measured["probes"] += 1
            if exact(entry["key"], key) and exact(entry["signature"], signature):
                measured["reused"] += 1
                return index
        values = evaluate(signature, archive)
        archive.append({"key": key, "signature": signature, "values": values})
        measured["recomputed"] += 1
        measured["produced_policies"] += len(values)
        return len(archive) - 1

    version = visit(core, remaining, horizon)
    verify.need(measured["local_checks"] == measured["reused"] + measured["recomputed"],
                "system policy accounting omitted a visited subproblem")
    verify.need(len(archive) == len(previous) + measured["recomputed"],
                "system policy archive growth disagrees with recomputed subproblems")
    verify.need(exact(archive[:len(previous)], previous), "system repair rewrote historical entries")
    return archive, version, measured


def repair_dominance(previous, dimensions, catalogue):
    archive, measured, cells = copy.deepcopy(previous), zero_dominance(), []
    axes = list(range(dimensions))
    for left in catalogue:
        for right in catalogue:
            key = {"axes": axes, "left": left["profile"], "right": right["profile"]}
            found = None
            for entry in archive:
                measured["probes"] += 1
                if exact(entry["key"], key):
                    found = entry
                    break
            if found is None:
                a, b = left["profile"], right["profile"]
                value = all(sc.read(a, axis) <= sc.read(b, axis) for axis in axes) and any(
                    sc.read(a, axis) < sc.read(b, axis) for axis in axes)
                found = {"key": copy.deepcopy(key), "value": value}
                archive.append(found)
                measured["computed"] += 1
            else:
                measured["reused"] += 1
            cells.append({"left": copy.deepcopy(left), "right": copy.deepcopy(right), "value": found["value"]})
    verify.need(measured["reused"] + measured["computed"] == len(catalogue) ** 2,
                "system dominance accounting omitted an ordered current pair")
    verify.need(len(archive) == len(previous) + measured["computed"],
                "system dominance archive growth disagrees with computed comparisons")
    return archive, {"axes": axes, "catalogue": copy.deepcopy(catalogue), "comparisons": cells}, measured


def report(planning, version, *, prior_size, current=False, policy=None, dominance=None):
    return {"root_reused": current or version < prior_size, "current_prepared_reused": current,
            "policy_work": zero_policy() if policy is None else policy,
            "dominance_work": zero_dominance() if dominance is None else dominance,
            "policy_archive_entries": len(planning["archive"]),
            "dominance_archive_entries": len(planning["dominance"]), "root_version": version}


def assert_fresh(samples, exhaustive, core, *, scalar=False):
    dimensions = len(core["context"]["metrics"])
    expected = [{"tree": row["tree"], "profile": [max(
        sc.potential(core["weights"], leaf) for leaf in row["leaves"])] if scalar else [
        max(sc.read(leaf, axis) for leaf in row["leaves"]) for axis in range(dimensions)],
        "feasible": True} for row in exhaustive]
    sc.agree(samples, expected, "repaired complete system policy identities/profiles versus fresh enumeration")
