#!/usr/bin/env python3
"""Independent whole-policy, graph-repair, and native replay validation."""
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
import reasoning
import systems_check as sc
import verify

ROOT = Path(__file__).resolve().parents[1]
WORK = ("cache_probes", "cold_runs", "repair_runs", "problem_comparisons",
        "delta_membership_tests", "dependency_row_tests", "pair_checks", "rounds",
        "extraction_runs", "extraction_row_tests", "verification_rows",
        "preparations", "policy_roots", "dominance_cells")
READONLY = ("inspect", "evidence", "plan", "joint_plan", "joint_frontier")


def dominates(left, right):
    return all(a <= b for a, b in zip(left, right, strict=True)) and any(
        a < b for a, b in zip(left, right, strict=True))


def zeros():
    return dict.fromkeys(WORK, 0)


def universe(problem):
    return [[a, b] for a in range(len(problem["before"]["observations"]))
            for b in range(len(problem["after"]["observations"]))]


def seed(problem):
    a, b = problem["before"], problem["after"]
    return [[x, y] for x, y in universe(problem) if
            a["observations"][x] == b["observations"][y] and a["owners"][x] == b["owners"][y]]


def graph(problem):
    old, new = problem["before"], problem["after"]
    roots = [p for p in universe(problem) if p not in seed(problem)]
    rules = []
    def eligible(a, b):
        return a["label"] == b["label"] and (not problem["cost_mode"] or sc.cost_le(b["cost"], a["cost"]))
    for a, b in universe(problem):
        left, right = sc.outgoing(old, a), sc.outgoing(new, b)
        rules.extend(([[e["target"], f["target"]] for f in right if eligible(e, f)], [a, b]) for e in left)
        rules.extend(([[e["target"], f["target"]] for e in left if eligible(e, f)], [a, b]) for f in right)
    return roots, rules


def saturate(carrier, roots, rules):
    candidates = [{"head": p, "premises": [], "from_root": True} for p in roots]
    candidates += [{"head": h, "premises": ps, "from_root": False} for ps, h in rules]
    known, rows, tests = [], [], 0
    for _ in range(len(carrier) + 1):
        initial = len(known)
        for row in candidates:
            tests += 1
            if row["head"] not in known and all(p in known for p in row["premises"]):
                known.append(row["head"])
                rows.append(row)
        if len(known) == initial:
            break
    return {"known": known, "rows": rows, "rowTests": tests}


def symdiff(a, b):
    return [v for v in a if v not in b] + [v for v in b if v not in a]


def compatible(problem, relation, pair):
    a, b = pair
    old, new = problem["before"], problem["after"]
    def matches(e, f):
        return (e["label"] == f["label"] and
                (not problem["cost_mode"] or sc.cost_le(f["cost"], e["cost"])) and
                [e["target"], f["target"]] in relation)
    left, right = sc.outgoing(old, a), sc.outgoing(new, b)
    return all(any(matches(e, f) for f in right) for e in left) and all(
        any(matches(e, f) for e in left) for f in right)


def repair(previous, problem):
    expected = sc.greatest(problem["cost_mode"], problem["before"], problem["after"])
    work = zeros()
    if previous is None:
        work.update(cold_runs=1, pair_checks=expected["pair_checks"], rounds=expected["rounds"])
        return {"problem": problem, "relation": expected["relation"]}, universe(problem), [], work
    work["repair_runs"] = work["problem_comparisons"] = 1
    prior = previous["problem"]
    if prior == problem:
        return copy.deepcopy(previous), [], universe(problem), work
    old_roots, old_rules = graph(prior)
    roots, rules = graph(problem)
    delta = symdiff(universe(prior), universe(problem)) + symdiff(old_roots, roots)
    delta += [head for _, head in symdiff(old_rules, rules)]
    dependencies = [([p], head) for premises, head in old_rules + rules for p in premises]
    propagation = saturate(universe(prior) + universe(problem), delta, dependencies)
    affected = propagation["known"]
    work["dependency_row_tests"] = propagation["rowTests"]
    work["delta_membership_tests"] = sum(map(len, (universe(prior), universe(problem),
                                                   old_roots, roots, old_rules, rules)))
    relation = [p for p in seed(problem) if p in affected or p in previous["relation"]]
    for _ in range(len(relation)):
        work["rounds"] += 1
        work["pair_checks"] += sum(p in affected for p in relation)
        following = [p for p in relation if p not in affected or compatible(problem, relation, p)]
        if following == relation:
            break
        relation = following
    relation = [p for p in seed(problem) if p in relation]
    sc.agree(relation, expected["relation"], "independent repair versus full relation")
    return {"problem": problem, "relation": relation}, affected, [
        p for p in universe(problem) if p not in affected], work


def providers(context, value):
    result = []
    for raw in sc.array(value):
        sc.keys(raw, ("model", "state", "overhead"))
        model = sc.decode_model(context, raw["model"])
        node = sc.nat(raw["state"])
        sc.demand(node < len(model["observations"]), "migration state outside model")
        result.append({"model": model, "state": node,
                       "overhead": sc.vector(len(context["metrics"]), raw["overhead"])})
    return result


def routes(count, budget):
    if budget == 0:
        return [[]]
    return [[]] + [[ident] + suffix for ident in range(count) for suffix in routes(count, budget-1)]


def follow(core, remaining, catalogue, route):
    o = sc.Oracle()
    o.core = copy.deepcopy(core)
    for ident in route:
        sc.demand(remaining > 0, "total migration budget exhausted")
        sc.demand(ident < len(catalogue), "migration provider outside catalogue")
        o.transition({"op": "migrate", "seq": o.core["nextSeq"], "epoch": o.core["epoch"],
                      **catalogue[ident]})
        remaining -= 1
    return o.core, remaining


def menu(core, remaining, catalogue):
    result = []
    for route in routes(len(catalogue), remaining):
        try:
            destination, _ = follow(core, remaining, catalogue, route)
        except sc.Refused:
            continue
        moves = sc.outgoing(destination["active"], destination["node"]) or [None]
        actions = moves if destination["active"]["owners"][destination["node"]] == 0 else [None]
        for action in actions:
            result.append(({"route": route, "move": action}, [action] if
                           destination["active"]["owners"][destination["node"]] == 0 else moves))
    return result


def commit(core, remaining, catalogue, action, outcome):
    destination, remaining = follow(core, remaining, catalogue, action["route"])
    o = sc.Oracle()
    o.core = destination
    if outcome is not None:
        o.perform(outcome)
    else:
        sc.demand(not sc.outgoing(o.core["active"], o.core["node"]),
                  "halt is unavailable while an execution edge is enabled")
    o.core["nextSeq"] += 1
    o.core["horizon"] = max(0, o.core["horizon"] - 1)
    return o.core, remaining


def policies(core, remaining, catalogue, horizon):
    if horizon == 0:
        return [{"tree": {"stop": True}, "leaves": [copy.deepcopy(core["actualCost"])]}]
    result = []
    for action, outcomes in menu(core, remaining, catalogue):
        outcomes = [outcome for i, outcome in enumerate(outcomes) if outcome not in outcomes[i+1:]]
        alternatives = []
        for outcome in outcomes:
            child, budget = commit(core, remaining, catalogue, action, outcome)
            alternatives.append(policies(child, budget, catalogue, horizon-1))
        for choice in itertools.product(*alternatives):
            result.append({"tree": {"action": action, "branches": [
                {"outcome": outcome, "tree": branch["tree"]}
                for outcome, branch in zip(outcomes, choice, strict=True)]},
                "leaves": [leaf for branch in choice for leaf in branch["leaves"]]})
    return result


def prepare(core, remaining, catalogue):
    full = policies(core, remaining, catalogue, core["horizon"])
    dimensions = len(core["context"]["metrics"])
    entries = [{"id": i, "profile": [max(sc.read(leaf, axis) for leaf in policy["leaves"])
                                  for axis in range(dimensions)]} for i, policy in enumerate(full)]
    cells = [{"left": a, "right": b, "value": dominates(a["profile"], b["profile"])}
             for a in entries for b in entries]
    return {"providers": copy.deepcopy(catalogue), "horizon": core["horizon"], "source": copy.deepcopy(core),
            "remaining": remaining, "trees": [p["tree"] for p in full],
            "table": {"axes": list(range(dimensions)), "catalogue": entries, "comparisons": cells}}


def frontier(prepared):
    entries = prepared["table"]["catalogue"]
    return [p for p in entries if not any(dominates(q["profile"], p["profile"]) for q in entries)]


def selected(prepared, preference):
    point = circuit_check.select({"entries": frontier(prepared)}, preference)
    return {"providers": copy.deepcopy(prepared["providers"]), "horizon": prepared["horizon"],
            "source": copy.deepcopy(prepared["source"]), "remaining": prepared["remaining"],
            "tree": copy.deepcopy(prepared["trees"][point["id"]]), "entry": copy.deepcopy(point),
            "dimensions": len(prepared["source"]["context"]["metrics"])}


def saved_json(saved):
    return {"remaining_horizon": saved["horizon"], "original_point": saved["entry"], "tree": saved["tree"]}


def prepared_json(value):
    return {"horizon": value["horizon"], "policy_count": len(value["trees"]),
            "matrix_cells": len(value["table"]["comparisons"])}


def frontier_json(value, preference):
    choice = selected(value, preference)
    return {"points": frontier(value), "selected": choice["entry"], "tree": choice["tree"],
            "preference": preference,
            "profile_scope": "coordinatewise worst final declared resources over every admitted outcome"}


class Oracle(sc.Oracle):
    def __init__(self):
        super().__init__()
        self.extra = None

    def extra_json(self, old=None):
        e, prior = self.extra, old or {"work": zeros()}
        return {"catalogue": e["catalogue"], "migration_budget_remaining": e["remaining"],
                "migration_budget_granted": e["granted"], "current_comparison": e["current"],
                "comparison_archive_entries": len(e["comparisons"]),
                "explanation_archive_entries": len(e["explanations"]),
                "prepared": None if e["prepared"] is None else prepared_json(e["prepared"]),
                "saved": None if e["saved"] is None else saved_json(e["saved"]),
                "cumulative_work": e["work"],
                "new_work": {k: e["work"][k]-prior["work"][k] for k in WORK}}

    def observe_extra(self, old_core=None, old_extra=None, **fields):
        return super().observe(old_core, adaptive=self.extra_json(old_extra), **fields)

    def invalidate(self):
        self.extra["prepared"] = self.extra["saved"] = None
        self.extra["planning"]["scalar"] = None
        self.extra["rootVersion"] = None

    def current_source(self, value):
        return (value["providers"] == self.extra["catalogue"] and value["source"] == self.core and
                value["remaining"] == self.extra["remaining"] and value["horizon"] == self.core["horizon"])

    def continue_selected(self, choice, index):
        sc.demand(self.current_source(choice), "stale retained policy source")
        sc.demand("action" in choice["tree"], "selected policy is complete")
        action = choice["tree"]["action"]
        options = next(options for candidate, options in menu(
            self.core, self.extra["remaining"], self.extra["catalogue"]) if candidate == action)
        sc.demand(index < len(options), "outcome outside selected action")
        outcome = options[index]
        self.core, self.extra["remaining"] = commit(self.core, self.extra["remaining"],
                                                   self.extra["catalogue"], action, outcome)
        child = next(branch["tree"] for branch in choice["tree"]["branches"] if branch["outcome"] == outcome)
        self.invalidate()
        self.extra["saved"] = {**copy.deepcopy(choice), "source": copy.deepcopy(self.core),
            "remaining": self.extra["remaining"], "horizon": choice["horizon"]-1, "tree": copy.deepcopy(child)}
        self.extra["prepared"] = None
        return outcome

    def _apply(self, request):
        op = sc.string(sc.field(request, "op"))
        if op == "restore":
            sc.keys(request, ("op", "snapshot"))
            sc.demand(self.core is None, "restore requires a fresh systems session")
            raw = request["snapshot"]
            sc.keys(raw, ("schema", "recipe"))
            schema = sc.nat(raw["schema"])
            if schema == 1:
                return super()._apply(request)
            sc.demand(schema == 3, "unknown systems snapshot schema")
            recovered = Oracle()
            recipe = sc.array(raw["recipe"])
            for entry in recipe:
                kind = sc.string(sc.field(entry, "op"))
                sc.demand(kind not in READONLY + ("snapshot", "restore"), "non-mutating or nested replay entry")
                recovered._apply(entry)
            sc.demand(recovered.core is not None, "empty reconstruction recipe")
            sc.demand(recovered.extra is not None, "adaptive snapshot has no adaptive state")
            self.core, self.extra, self.recipe = recovered.core, recovered.extra, copy.deepcopy(recipe)
            return self.observe_extra(self.core, self.extra, restored=True,
                                      replayed_requests=len(recipe), replay_work=self.extra["work"])
        if self.extra is None:
            if op != "adapt":
                return super()._apply(request)
            sc.keys(request, ("op", "seq", "epoch", "catalogue", "migration_budget"))
            sc.demand(self.core is not None, "systems session not started")
            self.clock(request)
            catalogue = providers(self.core["context"], request["catalogue"])
            budget = sc.nat(request["migration_budget"])
            import systems_repair_oracle as planning
            self.extra = {"catalogue": catalogue, "remaining": budget, "granted": budget, "current": None,
                          "comparisons": [], "explanations": [], "work": zeros(), "prepared": None, "saved": None,
                          "planning": planning.empty(), "rootVersion": None}
            self.core["nextSeq"] += 1
            self.recipe.append(request)
            return self.observe_extra()
        self.clock(request)
        old_core, old_extra = copy.deepcopy(self.core), copy.deepcopy(self.extra)
        e, c = self.extra, self.core
        if op == "snapshot":
            sc.keys(request, ("op", "seq", "epoch"))
            return self.observe_extra(c, e, snapshot={"schema": 3, "recipe": self.recipe})
        if op == "adapt":
            raise sc.Refused("migration budget has already been granted")
        fields = {}
        if op == "catalogue":
            sc.keys(request, ("op", "seq", "epoch", "catalogue"))
            e["catalogue"] = providers(c["context"], request["catalogue"])
            c["nextSeq"] += 1
            self.invalidate()
        elif op in ("comparison_start", "comparison_edit"):
            sc.keys(request, ("op", "seq", "epoch", "before", "after", "cost_mode"))
            sc.demand(op != "comparison_edit" or e["current"] is not None, "comparison edit needs a prior problem")
            problem = {"cost_mode": sc.boolean(request["cost_mode"]),
                       "before": sc.decode_model(c["context"], request["before"]),
                       "after": sc.decode_model(c["context"], request["after"])}
            found = None
            for previous in e["comparisons"]:
                e["work"]["cache_probes"] += 1
                if previous["problem"] == problem:
                    found = previous
                    break
            if found is None:
                value, affected, retained, delta = repair(e["current"], problem)
                e["comparisons"].append(copy.deepcopy(value))
                e["work"] = {k: e["work"][k]+delta[k] for k in WORK}
            else:
                value, affected, retained = found, [], universe(problem)
            e["current"] = copy.deepcopy(value)
            c["nextSeq"] += 1
            self.invalidate()
            fields["repair"] = {"cache_hit": found is not None, "affected": affected, "retained": retained}
        elif op == "explain":
            sc.keys(request, ("op", "seq", "epoch", "pair"))
            pair = sc.vector(2, request["pair"])
            sc.demand(e["current"] is not None, "explanation needs a comparison")
            problem = e["current"]["problem"]
            sc.demand(pair in universe(problem), "pair outside comparison carrier")
            found = next((saved for saved in e["explanations"] if saved["problem"] == problem), None)
            if found is None:
                roots, rules = graph(problem)
                found = {"problem": problem, "result": saturate(universe(problem), roots, rules)}
                e["explanations"].append(copy.deepcopy(found))
                e["work"]["extraction_runs"] += 1
                e["work"]["extraction_row_tests"] += found["result"]["rowTests"]
                hit = False
            else:
                hit = True
            accepted = pair in e["current"]["relation"]
            rejected = pair in found["result"]["known"]
            verify.need(accepted != rejected, "independent witness disagrees with greatest relation")
            e["work"]["verification_rows"] += len(found["result"]["rows"])
            c["nextSeq"] += 1
            self.invalidate()
            fields["explanation"] = {"pair": pair, "accepted": accepted, "verified_rejection": rejected,
                "cache_hit": hit, "rows": found["result"]["rows"], "known": found["result"]["known"]}
        elif op in ("joint_plan", "joint_tick"):
            sc.keys(request, ("op", "seq", "epoch") if op == "joint_plan" else ("op", "seq", "epoch", "outcome"))
            sc.demand(c["horizon"] > 0, "zero remaining planning horizon")
            full = policies(c, e["remaining"], e["catalogue"], c["horizon"])
            best = min(full, key=lambda policy: max(sc.potential(c["weights"], leaf) for leaf in policy["leaves"]))
            action = best["tree"]["action"]
            options = next(options for candidate, options in menu(c, e["remaining"], e["catalogue"]) if candidate == action)
            fields["joint_policy"] = {"action": action, "outcomes": options,
                "worst_final_value": max(sc.potential(c["weights"], leaf) for leaf in best["leaves"])}
            if op == "joint_tick":
                index = sc.nat(request["outcome"])
                sc.demand(index < len(options), "outcome outside selected action")
                self.core, e["remaining"] = commit(c, e["remaining"], e["catalogue"], action, options[index])
                self.invalidate()
                fields["committed_outcome"] = options[index]
        elif op == "frontier_prepare":
            import systems_repair_oracle as planning
            sc.keys(request, ("op", "seq", "epoch"))
            cache = e["planning"]
            current = e["prepared"] is not None and self.current_source(e["prepared"])
            prior_size = len(cache["archive"])
            c["nextSeq"] += 1
            if current:
                value = copy.deepcopy(e["prepared"])
                value["source"] = copy.deepcopy(c)
                version = cache["coordinate_version"]
                receipt = planning.report(cache, version, prior_size=prior_size, current=True)
            else:
                archive, version, policy_work = planning.repair(c, e["remaining"], e["catalogue"],
                    c["horizon"], cache["archive"], menu, commit)
                samples = archive[version]["values"]
                fresh = policies(c, e["remaining"], e["catalogue"], c["horizon"])
                planning.assert_fresh(samples, fresh, c)
                value = prepare(c, e["remaining"], e["catalogue"])
                dominance, table, dominance_work = planning.repair_dominance(cache["dominance"],
                    len(c["context"]["metrics"]), value["table"]["catalogue"])
                sc.agree(table, value["table"], "repaired system dominance versus exhaustive comparisons")
                cache.update(archive=archive, dominance=dominance, coordinate_version=version)
                receipt = planning.report(cache, version, prior_size=prior_size,
                                          policy=policy_work, dominance=dominance_work)
            e["prepared"], e["saved"] = value, None
            cache["scalar"] = None
            e["rootVersion"] = version
            e["work"]["preparations"] += 1
            e["work"]["policy_roots"] += len(value["trees"])
            e["work"]["dominance_cells"] += len(value["table"]["comparisons"])
            fields["planning_repair"] = receipt
        elif op == "scalar_prepare":
            import systems_repair_oracle as planning
            sc.keys(request, ("op", "seq", "epoch"))
            cache = e["planning"]
            saved = cache["scalar"]
            current = saved is not None and self.current_source(saved) and saved["weights"] == c["weights"]
            prior_size = len(cache["archive"])
            c["nextSeq"] += 1
            if current:
                value = copy.deepcopy(saved)
                value["source"] = copy.deepcopy(c)
                version = value["version"]
                receipt = planning.report(cache, version, prior_size=prior_size, current=True)
            else:
                archive, version, policy_work = planning.repair(c, e["remaining"], e["catalogue"],
                    c["horizon"], cache["archive"], menu, commit, scalar=True)
                samples = archive[version]["values"]
                fresh = policies(c, e["remaining"], e["catalogue"], c["horizon"])
                planning.assert_fresh(samples, fresh, c, scalar=True)
                cache["archive"] = archive
                value = {"source": copy.deepcopy(c), "providers": copy.deepcopy(e["catalogue"]),
                         "remaining": e["remaining"], "horizon": c["horizon"], "weights": list(c["weights"]),
                         "version": version, "values": copy.deepcopy(samples)}
                receipt = planning.report(cache, version, prior_size=prior_size, policy=policy_work)
            e["prepared"] = e["saved"] = None
            cache["scalar"] = value
            e["rootVersion"] = version
            e["work"]["preparations"] += 1
            e["work"]["policy_roots"] += len(value["values"])
            fields["planning_repair"] = receipt
        elif op in ("joint_frontier", "joint_frontier_tick"):
            sc.keys(request, ("op", "seq", "epoch", "preference") if op == "joint_frontier" else
                    ("op", "seq", "epoch", "preference", "outcome"))
            value = e["prepared"]
            sc.demand(value is not None, "frontier has not been prepared")
            sc.demand(self.current_source(value), "stale prepared frontier source")
            preference = sc.preference(len(c["context"]["metrics"]), request["preference"])
            fields["joint_frontier"] = frontier_json(value, preference)
            if op == "joint_frontier_tick":
                choice = selected(value, preference)
                self.continue_selected(choice, sc.nat(request["outcome"]))
                fields["original_point"] = choice["entry"]
        elif op == "joint_continue":
            sc.keys(request, ("op", "seq", "epoch", "outcome"))
            choice = e["saved"]
            sc.demand(choice is not None, "no retained policy")
            outcome = self.continue_selected(choice, sc.nat(request["outcome"]))
            fields = {"continued_outcome": outcome, "original_point": choice["entry"]}
        else:
            if op == "migrate":
                sc.demand(e["remaining"] > 0, "total migration budget exhausted")
            wire = super()._apply(request)
            if op not in READONLY:
                self.invalidate()
            if op == "migrate":
                e["remaining"] -= 1
            wire["adaptive"] = self.extra_json(old_extra)
            return wire
        if op not in READONLY:
            self.recipe.append(request)
        return self.observe_extra(old_core, old_extra, **fields)

    def apply(self, request):
        candidate = copy.deepcopy(self)
        try:
            observation = candidate._apply(copy.deepcopy(request))
        except sc.Refused as error:
            return {"ok": False, "error": str(error)}
        self.core, self.extra, self.recipe = candidate.core, candidate.extra, candidate.recipe
        return {"ok": True, "observation": copy.deepcopy(observation)}


class Campaign(sc.Campaign):
    def __init__(self, binary, transcript, records, name):
        super().__init__(binary, transcript, records, name)
        self.oracle = Oracle()

    def exchange(self, request, *, capture=False, refused=False):
        result = super().exchange(request, capture=capture, refused=refused)
        if capture:
            self.records[-1]["extra"] = copy.deepcopy(self.oracle.extra)
        return result

    def summary(self):
        return {"requests": len(self.prefix), "refusals": self.refusals,
                "final": self.oracle.observe_extra(self.oracle.core, self.oracle.extra)
                         if self.oracle.extra else self.oracle.observe(self.oracle.core)}


def start_request(model, horizon=2, weights=None, context=None):
    dimensions = len(model["edges"][0]["cost"]) if model["edges"] else len(weights or [1])
    context = context or sc.context(peaks=(False,) * dimensions)
    return {"op": "start", "context": context, "model": model, "state": 0,
            "horizon": horizon, "weights": weights if weights is not None else [1] * dimensions}


def candidate(model, overhead=None):
    dimensions = len(model["edges"][0]["cost"]) if model["edges"] else 1
    return {"model": model, "state": 0, "overhead": overhead if overhead is not None else [0] * dimensions}


def adapt(campaign, catalogue=(), budget=0):
    return campaign.exchange({"op": "adapt", "catalogue": list(catalogue), "migration_budget": budget})


def comparison(campaign, before, after, mode=True, start=False, capture=False):
    return campaign.exchange({"op": "comparison_start" if start else "comparison_edit",
        "before": before, "after": after, "cost_mode": mode}, capture=capture)


def campaigns(binary):
    report, transcript, records = {}, bytearray(), []
    baseline = sc.loop((10,))
    cheap = sc.loop((7,))
    fast = sc.loop((1,))
    linear = {"kind": "linear", "weights": [1]}

    chain = sc.model([0, 1, 2], [0, 0, 0], [sc.edge(0, 0, [1], 1), sc.edge(1, 0, [1], 2)])
    broken = copy.deepcopy(chain)
    broken["edges"].pop()
    with Campaign(binary, transcript, records, "dependency-repair") as c:
        c.exchange(start_request(baseline))
        adapt(c)
        c.reject({"op": "comparison_edit", "before": chain, "after": chain, "cost_mode": True})
        comparison(c, chain, chain, start=True)
        changed = comparison(c, chain, broken, capture=True)
        verify.need([0, 0] not in changed["adaptive"]["current_comparison"]["relation"],
                    "dependency propagation did not remove predecessor")
        c.exchange({"op": "explain", "pair": [0, 0]}, capture=True)
        again = c.exchange({"op": "explain", "pair": [1, 1]})
        verify.need(again["adaptive"]["new_work"]["extraction_runs"] == 0, "repeated witness recomputed")
        c.exchange({"op": "explain", "pair": [2, 2]})
        c.reject({"op": "explain", "pair": [3, 0]})
        restored = comparison(c, chain, chain)
        verify.need(restored["repair"]["cache_hit"], "revisited complete problem not reused")
        verify.need(restored["adaptive"]["new_work"]["pair_checks"] == 0, "cached relation rechecked")
        comparison(c, chain, broken)
        report[c.name] = c.summary()

    for name, before, after, mode in (
        ("cost-mode", sc.loop((2,)), sc.loop((3,)), False),
        ("observation-edit", sc.loop((1,)), sc.loop((1,), observation=9), True),
        ("owner-edit", sc.loop((1,)), sc.loop((1,), owner=1), True),
        ("carrier-growth", sc.model([0], [0], []), sc.model([0, 1], [0, 0], []), True),
        ("carrier-contraction", sc.model([0, 1], [0, 0], []), sc.model([0], [0], []), True),
        ("empty-carrier", sc.model([], [], []), sc.model([], [], []), True),
    ):
        with Campaign(binary, transcript, records, name) as c:
            c.exchange(start_request(baseline))
            adapt(c)
            comparison(c, before, before, start=True)
            comparison(c, before, after, mode, capture=name == "cost-mode")
            if name == "cost-mode":
                changed = comparison(c, before, after, True)
                verify.need(changed["adaptive"]["current_comparison"]["relation"] == [], "cost bound ignored")
                c.exchange({"op": "explain", "pair": [0, 0]})
            elif universe({"before": before, "after": after}):
                c.exchange({"op": "explain", "pair": [0, 0]})
            else:
                c.reject({"op": "explain", "pair": [0, 0]})
            report[c.name] = c.summary()

    isolated = sc.model([0, 1], [0, 0], [sc.edge(0, 0, [1], 0), sc.edge(1, 0, [1], 1)])
    altered = copy.deepcopy(isolated)
    altered["edges"][1]["cost"] = [2]
    with Campaign(binary, transcript, records, "isolated-reuse") as c:
        c.exchange(start_request(baseline))
        adapt(c)
        comparison(c, isolated, isolated, start=True)
        value = comparison(c, isolated, altered, capture=True)
        verify.need([0, 0] in value["repair"]["retained"], "unaffected acceptance was not reused")
        verify.need(value["adaptive"]["new_work"]["pair_checks"] <
                    sc.greatest(True, isolated, altered)["pair_checks"], "isolated edit did not reduce pair work")
        report[c.name] = c.summary()

    alternatives = sc.model([0, 1, 1], [0, 0, 0],
        [sc.edge(0, 0, [1], 1), sc.edge(0, 0, [1], 2)])
    one_bad = copy.deepcopy(alternatives)
    one_bad["observations"][1] = 2
    with Campaign(binary, transcript, records, "all-premises-and-cycle") as c:
        c.exchange(start_request(baseline))
        adapt(c)
        comparison(c, alternatives, one_bad, start=True)
        for pair in [[0, 0], [1, 1], [1, 2]]:
            c.exchange({"op": "explain", "pair": pair})
        comparison(c, sc.loop((1,)), sc.loop((1,)))
        value = c.exchange({"op": "explain", "pair": [0, 0]})
        verify.need(value["explanation"]["known"] == [], "rootless cycle invented a refutation")
        report[c.name] = c.summary()

    with Campaign(binary, transcript, records, "future-funded-migration") as c:
        c.exchange(start_request(baseline, horizon=2))
        c.exchange({"op": "migrate", **candidate(cheap)})
        adapt(c, [candidate(fast, [3])], 1)
        value = c.exchange({"op": "joint_plan"})
        verify.need(value["joint_policy"]["action"]["route"] == [] and
                    value["joint_policy"]["worst_final_value"] == 11, "future funded optimum missed")
        c.exchange({"op": "frontier_prepare"}, capture=True)
        query = c.exchange({"op": "joint_frontier", "preference": linear}, capture=True)
        verify.need(query["joint_frontier"]["selected"]["profile"] == [11], "wrong full-horizon resource bound")
        first = c.exchange({"op": "joint_frontier_tick", "preference": linear, "outcome": 0}, capture=True)
        verify.need(first["actual_cost"] == [7] and first["adaptive"]["saved"]["original_point"]["profile"] == [11],
                    "retained original resource promise changed")
        snapshot = c.exchange({"op": "snapshot"})["snapshot"]
        suffix = [{"op": "joint_continue", "outcome": 0}, {"op": "inspect"}]
        suffix_bytes = []
        for request in suffix:
            c.exchange(request)
            suffix_bytes.append(c.native.last_line)
        verify.need(c.oracle.core["actualCost"] == [11] and c.oracle.extra["remaining"] == 0,
                    "future funded policy did not execute its migration")
        c.reject({"op": "joint_continue", "outcome": 0})
        report[c.name] = c.summary()
    with Campaign(binary, transcript, records, "retained-reconstruction") as c:
        c.exchange({"op": "restore", "snapshot": snapshot}, capture=True)
        replayed = []
        for request in suffix:
            c.exchange(request)
            replayed.append(c.native.last_line)
        verify.need(replayed == suffix_bytes, "retained suffix reconstruction differs byte-exactly")
        report[c.name] = c.summary()

    with Campaign(binary, transcript, records, "immediate-funded-and-total-budget") as c:
        c.exchange(start_request(baseline, horizon=3))
        c.exchange({"op": "migrate", **candidate(cheap)})
        c.exchange({"op": "advance", "edge": 0})
        adapt(c, [candidate(fast, [3]), candidate(cheap)], 1)
        value = c.exchange({"op": "joint_plan"})
        verify.need(value["joint_policy"]["action"]["route"] == [0], "funded improvement missed")
        c.exchange({"op": "joint_tick", "outcome": 0})
        c.reject({"op": "migrate", **candidate(fast)})
        c.reject({"op": "adapt", "catalogue": [], "migration_budget": 99})
        c.exchange({"op": "catalogue", "catalogue": [candidate(fast)]})
        verify.need(c.oracle.extra["remaining"] == 0, "catalogue refresh replenished lifetime budget")
        c.exchange({"op": "joint_tick", "outcome": 0})
        report[c.name] = c.summary()

    points = [[0, 5], [3, 3], [5, 0], [3, 3]]
    choices = sc.model([0], [0], [sc.edge(0, i % 2, cost, 0) for i, cost in enumerate(points)])
    # Distinct labels distinguish the duplicate-profile alternatives.
    choices["edges"][3]["label"] = 0
    choices["edges"][1]["label"] = 1
    with Campaign(binary, transcript, records, "all-pareto-identities") as c:
        c.exchange(start_request(choices, horizon=1, weights=[1, 1]))
        adapt(c)
        c.exchange({"op": "frontier_prepare"}, capture=True)
        found = c.exchange({"op": "joint_frontier", "preference": {"kind": "linear", "weights": [1, 1]}})
        verify.need(len(found["joint_frontier"]["points"]) == 4, "supported or tied identity omitted")
        for point in found["joint_frontier"]["points"]:
            chosen = c.exchange({"op": "joint_frontier", "preference": circuit_check.aspiration(point)},
                                capture=point["id"] == 3)
            verify.need(chosen["joint_frontier"]["selected"] == point, "Pareto identity not parameter-reachable")
            verify.need(not any(chosen["adaptive"]["new_work"].values()), "parameter query rematerialized policy work")
        c.exchange({"op": "catalogue", "catalogue": []})
        c.reject({"op": "joint_frontier", "preference": {"kind": "linear", "weights": [1, 1]}})
        c.reject({"op": "joint_continue", "outcome": 0})
        report[c.name] = c.summary()

    adversary = sc.model([0, 1, 2, 3], [1, 0, 0, 0], [
        sc.edge(0, 0, [0, 0], 1), sc.edge(0, 1, [0, 0], 2),
        sc.edge(1, 0, [1, 8], 3), sc.edge(1, 1, [4, 2], 3),
        sc.edge(2, 0, [8, 1], 3), sc.edge(2, 1, [2, 4], 3)])
    with Campaign(binary, transcript, records, "contingent-adversarial-frontier") as c:
        c.exchange(start_request(adversary, horizon=2, weights=[1, 1]))
        adapt(c)
        c.exchange({"op": "frontier_prepare"})
        result = c.exchange({"op": "joint_frontier", "preference": {"kind": "linear", "weights": [1, 1]}},
                            capture=True)
        verify.need(result["joint_frontier"]["selected"]["profile"] == [4, 4],
                    "contingent coordinatewise robust envelope incorrect")
        c.exchange({"op": "joint_frontier_tick", "preference": {"kind": "linear", "weights": [1, 1]}, "outcome": 1})
        c.exchange({"op": "joint_continue", "outcome": 0})
        verify.need(all(a <= b for a, b in zip(c.oracle.core["actualCost"], [4, 4])), "realized branch exceeds bound")
        report[c.name] = c.summary()

    with Campaign(binary, transcript, records, "peak-and-explicit-replan") as c:
        c.exchange(start_request(sc.loop((2, 7)), horizon=2, weights=[1, 1],
                                 context=sc.context(peaks=(False, True))))
        adapt(c)
        c.exchange({"op": "frontier_prepare"})
        value = c.exchange({"op": "joint_frontier", "preference": {"kind": "linear", "weights": [1, 1]}})
        verify.need(value["joint_frontier"]["selected"]["profile"] == [4, 7], "peak accumulated additively")
        c.exchange({"op": "joint_frontier_tick", "preference": {"kind": "linear", "weights": [1, 1]}, "outcome": 0})
        c.exchange({"op": "parameters", "horizon": 2, "weights": [0, 1]})
        c.reject({"op": "joint_continue", "outcome": 0}, capture=True)
        c.exchange({"op": "frontier_prepare"})
        value = c.exchange({"op": "joint_frontier", "preference": {"kind": "linear", "weights": [0, 1]}})
        verify.need(value["joint_frontier"]["selected"]["profile"] == [6, 7], "replan erased incurred costs")
        report[c.name] = c.summary()

    for horizon in (0, 2):
        with Campaign(binary, transcript, records, "dead-end-" + str(horizon)) as c:
            c.exchange(start_request(sc.model([0], [0], []), horizon=horizon, weights=[],
                                     context=sc.context(peaks=())))
            adapt(c)
            c.exchange({"op": "frontier_prepare"})
            result = c.exchange({"op": "joint_frontier", "preference": {"kind": "linear", "weights": []}})
            verify.need(result["joint_frontier"]["selected"]["profile"] == [], "zero-resource frontier omitted")
            if horizon:
                c.exchange({"op": "joint_frontier_tick", "preference": {"kind": "linear", "weights": []}, "outcome": 0})
                c.exchange({"op": "joint_continue", "outcome": 0})
            else:
                c.reject({"op": "joint_frontier_tick", "preference": {"kind": "linear", "weights": []}, "outcome": 0})
            report[c.name] = c.summary()

    with Campaign(binary, transcript, records, "admission-and-clock-controls") as c:
        c.exchange(start_request(baseline))
        c.reject({"op": "adapt", "catalogue": [], "migration_budget": True})
        adapt(c, [candidate(fast, [1])], 1)
        c.reject({"op": "migrate", **candidate(fast, [1])}, capture=True)
        c.reject({"op": "joint_plan", "seq": 0})
        c.reject({"op": "catalogue", "catalogue": [candidate(fast, [])]})
        c.reject({"op": "joint_tick", "outcome": 99})
        c.exchange({"op": "frontier_prepare"})
        c.reject({"op": "joint_frontier", "preference": {"kind": "linear", "weights": []}})
        c.exchange({"op": "compare", "before": baseline, "after": baseline, "cost_mode": True})
        c.reject({"op": "joint_frontier", "preference": linear})
        report[c.name] = c.summary()

    with Campaign(binary, transcript, records, "snapshot-controls") as c:
        c.reject({"op": "restore", "snapshot": {"schema": 2, "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": 3, "recipe": []}})
        malformed = copy.deepcopy(snapshot)
        malformed["recipe"].append({"op": "inspect"})
        c.reject({"op": "restore", "snapshot": malformed})
        c.reject({"op": "restore", "snapshot": {"schema": 3, "recipe": [start_request(baseline)]}})
        c.exchange({"op": "restore", "snapshot": snapshot})
        c.reject({"op": "restore", "snapshot": snapshot})
        report[c.name] = c.summary()

    report["scope"] = {
        "relation": "incremental exact greatest relation; unchanged-pair reuse; complete canonical generated refutations",
        "policy": "every contingent policy in each tested finite horizon and remaining lifetime migration budget",
        "resource": "coordinatewise worst final declared additive/peak resources, not a scalar-envelope substitution",
        "reuse": "cached relation/witness and prepared parameter queries; retained continuation makes no new policy roots",
        "work": "named source-level counters; hardware cost and rejected speculative computation are excluded",
        "reconstruction": "complete accepted recipe; current state and retained commitment rebuilt through actual transitions"}
    return report, bytes(transcript), records


def main():
    import adaptive_certificates
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hma-adaptive-") as directory:
            temporary = Path(directory)
            build = args.lean_dir or temporary / "proof"
            if args.lean_dir is None:
                reasoning.cold_build(build, args.lean, ["systems"])
            binary = Path(os.environ["HMA_REASONING_BINARY"]) if os.environ.get("HMA_REASONING_BINARY") else \
                reasoning.build_binary(build, args.lean, temporary / "native", ["systems"])
            first, raw, records = campaigns(binary)
            second, again, _ = campaigns(binary)
            verify.need(first == second and raw == again, "adaptive native runs differ byte-exactly")
            kernel = adaptive_certificates.check(records, build, args.lean, temporary / "receipts")
            circuit_check.trailing_output_control()
            altered = copy.deepcopy(records[0]["reply"])
            altered["observation"]["next_seq"] = True
            try:
                sc.agree(altered, records[0]["reply"], "Boolean-integer control")
            except verify.Rejected:
                pass
            else:
                raise verify.Rejected("Boolean integer alias escaped comparison")
            result = {"schema": 1, "status": "PASS", "campaigns": first, "scenario_groups": len(first)-1,
                "native_responses_per_run": len(raw.splitlines()), "native_byte_exact": True,
                "native_sha256": hashlib.sha256(raw).hexdigest(), "kernel_receipts": kernel,
                "native_trailing_output_rejected": True, "typed_observation_corruption_rejected": True}
            destination = ROOT / "solver/results/adaptive.json"
            if args.record:
                destination.write_text(verify.canonical(result))
            else:
                verify.need(verify.canonical(verify.read_json(destination)) == verify.canonical(result),
                            "recorded adaptive validation differs")
            print("ADAPTIVE PASS: exact repair, generated refutations, complete contingent Pareto policies, "
                  "funded joint migration, retained bounds, kernel receipts, byte-exact replay")
            print(verify.canonical(result), end="")
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print("ADAPTIVE REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
