#!/usr/bin/env python3
"""Independent exhaustive oracles and captured native checks for finite systems."""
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
import verify

ROOT = Path(__file__).resolve().parents[1]
WORK_FIELDS = ("evaluations", "normalization_tests", "join_tests", "normalizer_inputs")


def agree(actual, expected, label):
    verify.need(verify.canonical(actual) == verify.canonical(expected),
                "systems oracle disagreement: " + label + "\nactual=" +
                verify.canonical(actual) + "expected=" + verify.canonical(expected))


class Refused(Exception):
    pass


def demand(condition, message):
    if not condition:
        raise Refused(message)


def field(value, name):
    demand(type(value) is dict, "object expected")
    demand(name in value, "property not found: " + name)
    return value[name]


def keys(value, names):
    demand(type(value) is dict, "object expected")
    demand(set(value) == set(names), "unexpected or missing object fields")


def nat(value):
    demand(type(value) is int and value >= 0, "Natural number expected")
    return value


def string(value):
    demand(type(value) is str, "String expected")
    return value


def boolean(value):
    demand(type(value) is bool, "Bool expected")
    return value


def array(value):
    demand(type(value) is list, "array expected")
    return value


def naturals(value):
    return [nat(v) for v in array(value)]


def vector(dimensions, value):
    result = naturals(value)
    demand(len(result) == dimensions, "wrong resource dimensions")
    return result


def integers(dimensions, value, message="wrong objective dimensions"):
    result = array(value)
    for item in result:
        demand(type(item) is int, "Integer expected")
    demand(len(result) == dimensions, message)
    return result


def boundary(value):
    result = []
    for row in array(value):
        row = array(row)
        demand(len(row) == 2, "boundary binding needs variable and value")
        result.append([nat(row[0]), nat(row[1])])
    demand(all(a[0] < b[0] for a, b in zip(result, result[1:])), "boundary variables must be unique and sorted")
    return result


def preference(dimensions, value):
    kind = string(field(value, "kind"))
    if kind == "linear":
        keys(value, ("kind", "weights"))
        weights = naturals(value["weights"])
        demand(len(weights) == dimensions, "wrong parameter dimensions")
        return {"kind": kind, "weights": weights}
    if kind == "aspiration":
        keys(value, ("kind", "target", "scales", "preferred"))
        target = integers(dimensions, value["target"], "wrong resource dimensions")
        scales = naturals(value["scales"])
        demand(len(scales) == dimensions, "wrong parameter dimensions")
        return {"kind": kind, "target": target, "scales": scales, "preferred": nat(value["preferred"])}
    raise Refused("unknown preference kind")


def decode_context(value):
    keys(value, ("scope", "labels", "actors", "metrics"))
    scope = string(value["scope"])
    labels = [string(v) for v in array(value["labels"])]
    actors = [string(v) for v in array(value["actors"])]
    metrics = []
    for metric in array(value["metrics"]):
        keys(metric, ("name", "unit", "peak"))
        metrics.append({"name": string(metric["name"]), "unit": string(metric["unit"]),
                        "peak": boolean(metric["peak"])})
    demand(scope != "" and actors, "scope and actors must be nonempty")
    names = [m["name"] for m in metrics]
    demand(len(set(labels)) == len(labels) and len(set(actors)) == len(actors) and
           len(set(names)) == len(names), "duplicate semantic names")
    demand(all(labels) and all(actors) and all(m["name"] and m["unit"] for m in metrics),
           "empty semantic name or unit")
    return {"scope": scope, "labels": labels, "actors": actors, "metrics": metrics}


def decode_model(context, value):
    keys(value, ("observations", "owners", "edges"))
    observations, owners = naturals(value["observations"]), naturals(value["owners"])
    edges = []
    for edge in array(value["edges"]):
        keys(edge, ("source", "label", "cost", "target"))
        edges.append({"source": nat(edge["source"]), "label": nat(edge["label"]),
                      "cost": vector(len(context["metrics"]), edge["cost"]), "target": nat(edge["target"])})
    demand(len(owners) == len(observations) and all(
        e["source"] < len(observations) and e["target"] < len(observations) for e in edges),
        "invalid finite-system state or endpoint")
    demand(all(o < len(context["actors"]) for o in owners), "owner outside actor schema")
    demand(all(e["label"] < len(context["labels"]) for e in edges), "label outside alphabet")
    demand(len({verify.canonical(e) for e in edges}) == len(edges), "duplicate edge record")
    return {"observations": observations, "owners": owners, "edges": edges}


def read(cost, index):
    return cost[index] if index < len(cost) else 0


def cost_le(left, right):
    return all(read(left, i) <= read(right, i) for i in range(max(len(left), len(right))))


def compose(context, left, right):
    return [max(read(left, i), read(right, i)) if context["metrics"][i]["peak"] else
            read(left, i) + read(right, i) for i in range(max(len(left), len(right)))]


def outgoing(model, state):
    return [e for e in model["edges"] if e["source"] == state]


def greatest(cost_mode, before, after):
    """Descending two-way relational elimination, independent of the Lean runtime."""
    relation = [(a, b) for a, observation in enumerate(before["observations"])
                for b, other in enumerate(after["observations"])
                if observation == other and before["owners"][a] == after["owners"][b]]
    rounds = checks = 0
    for _ in range(len(relation)):
        rounds += 1
        checks += len(relation)
        admitted = set(relation)

        def matches(old, new):
            return (old["label"] == new["label"] and
                    (not cost_mode or cost_le(new["cost"], old["cost"])) and
                    (old["target"], new["target"]) in admitted)

        next_relation = []
        for a, b in relation:
            old_edges, new_edges = outgoing(before, a), outgoing(after, b)
            if (all(any(matches(old, new) for new in new_edges) for old in old_edges) and
                    all(any(matches(old, new) for old in old_edges) for new in new_edges)):
                next_relation.append((a, b))
        if next_relation == relation:
            break
        relation = next_relation
    return {"relation": [list(pair) for pair in relation], "rounds": rounds, "pair_checks": checks}


def workload(context, model, initial, word):
    executions = [{"state": initial, "cost": []}]
    enabled, inspections, transitions = True, 0, 0
    for label in word:
        following = []
        inspections += len(executions) * len(model["edges"])
        for execution in executions:
            options = [e for e in model["edges"] if e["source"] == execution["state"] and e["label"] == label]
            enabled = enabled and bool(options)
            following.extend({"state": e["target"], "cost": compose(context, execution["cost"], e["cost"])}
                             for e in options)
        transitions += len(following)
        executions = following
    return {"uniformly_enabled": enabled, "executions": executions,
            "profile": [max([0] + [read(e["cost"], i) for e in executions])
                        for i in range(len(context["metrics"]))] if enabled else None,
            "inspected_edges": inspections, "produced_transitions": transitions}


def potential(weights, cost):
    return sum(w * read(cost, i) for i, w in enumerate(weights))


def policies(context, model, state, accumulated, horizon, weights):
    """Enumerate complete contingent policy trees, evaluating final potentials.

    No Bellman table or copied value recurrence is used: environment children
    are combined by Cartesian product into every possible contingent policy.
    """
    if not horizon:
        return [{"action": None, "worst": potential(weights, accumulated), "leaves": [accumulated]}]
    moves = outgoing(model, state) or [None]
    controlled = model["owners"][state] == 0
    catalogue = []
    for action in moves if controlled else [None]:
        outcomes = [action] if controlled else moves
        children = []
        for outcome in outcomes:
            target = state if outcome is None else outcome["target"]
            cost = accumulated if outcome is None else compose(context, accumulated, outcome["cost"])
            children.append(policies(context, model, target, cost, horizon - 1, weights))
        for continuation in itertools.product(*children):
            leaves = [cost for branch in continuation for cost in branch["leaves"]]
            catalogue.append({"action": action, "worst": max(potential(weights, c) for c in leaves),
                              "leaves": leaves})
    return catalogue


def plan(context, model, state, accumulated, horizon, weights):
    catalogue = policies(context, model, state, accumulated, horizon, weights)
    chosen = min(catalogue, key=lambda p: p["worst"])
    outcomes = [chosen["action"]] if model["owners"][state] == 0 else outgoing(model, state) or [None]
    return {"action": chosen["action"], "outcomes": outcomes,
            "worst_increment": chosen["worst"] - potential(weights, accumulated),
            "initial_potential": potential(weights, accumulated)}, catalogue


def complete_plans(context, query, catalogue):
    """Every compatible assignment, each legal route, and its actual fee events."""
    eligible = [[offer for offer in catalogue if offer["capability"] == cap]
                for cap in query["capabilities"]]
    assignments = []
    for combination in itertools.product(*eligible):
        choices, bindings = list(combination), {}
        valid = True
        for offer in choices:
            for variable, value in offer["boundary"]:
                if variable in bindings and bindings[variable] != value:
                    valid = False
                bindings[variable] = value
        if valid:
            assignments.append(choices)
    providers = [offer["provider"] for offer in catalogue]
    providers = [provider for i, provider in enumerate(providers) if provider not in providers[i + 1:]]
    routed = [({"kind": "direct", "provider": provider}, chosen)
              for provider in providers for chosen in assignments
              if all(offer["provider"] == provider for offer in chosen)]
    routed += [({"kind": "hybrid"}, chosen) for chosen in assignments]
    plans = []
    for route, choices in routed:
        events, switches, bindings = [], 0, {}
        previous = None
        for offer in choices:
            events.append(offer["profile"])
            if route["kind"] == "hybrid":
                events.append(query["dispatch"])
                if previous is not None and previous != offer["provider"]:
                    events.append(query["switching"])
                    switches += 1
            previous = offer["provider"]
            bindings.update(offer["boundary"])
        profile = [max([0] + [event[i] for event in events]) if metric["peak"] else
                   sum(event[i] for event in events) for i, metric in enumerate(context["metrics"])]
        if query["budget"] is not None and not all(a <= b for a, b in zip(profile, query["budget"], strict=True)):
            continue
        plans.append({"route": route, "choices": choices, "profile": profile,
                      "dispatches": len(choices) if route["kind"] == "hybrid" else 0,
                      "switches": switches, "bindings": [list(pair) for pair in sorted(bindings.items())],
                      "events": events})
    return plans


class Oracle:
    def __init__(self):
        self.core = None
        self.recipe = []

    def resolve(self, cost_mode, before, after):
        c = self.core
        key = {"context": c["context"], "cost_mode": cost_mode, "before": before, "after": after}
        c["queries"] += 1
        found = next((e for e in c["archive"] if e["key"] == key), None)
        if found is not None:
            return copy.deepcopy(found["value"])
        value = greatest(cost_mode, before, after)
        c["archive"].insert(0, copy.deepcopy({"key": key, "value": value}))
        c["evaluations"] += 1
        c["pairChecks"] += value["pair_checks"]
        return value

    def resolve_workload(self, model, initial, word):
        c = self.core
        key = {"context": c["context"], "model": model, "initial": initial, "word": word}
        c["workloadQueries"] += 1
        found = next((e for e in c["workloads"] if e["key"] == key), None)
        if found is not None:
            return copy.deepcopy(found["value"])
        value = workload(c["context"], model, initial, word)
        c["workloads"].insert(0, copy.deepcopy({"key": key, "value": value}))
        c["workloadEvaluations"] += 1
        c["inspectedEdges"] += value["inspected_edges"]
        c["producedTransitions"] += value["produced_transitions"]
        return value

    def observe(self, old=None, **extra):
        c = self.core
        prior = old or {}
        dimensions = len(c["context"]["metrics"])
        value = {
            "next_seq": c["nextSeq"], "epoch": c["epoch"], "context": c["context"],
            "model": c["active"], "baseline": c["baseline"], "state": c["node"],
            "reference_state": c["referenceNode"], "observation": c["active"]["observations"][c["node"]],
            "owner": c["active"]["owners"][c["node"]],
            "actual_cost": [read(c["actualCost"], i) for i in range(dimensions)],
            "reference_cost": [read(c["referenceCost"], i) for i in range(dimensions)],
            "word": c["word"], "moves": c["moves"], "migrations": c["migrations"],
            "horizon": c["horizon"], "weights": c["weights"], "archive_entries": len(c["archive"]),
            "queries": c["queries"] - prior.get("queries", 0),
            "new_evaluations": c["evaluations"] - prior.get("evaluations", 0),
            "pair_checks": c["pairChecks"] - prior.get("pairChecks", 0),
            "cumulative_queries": c["queries"], "cumulative_evaluations": c["evaluations"],
            "cumulative_pair_checks": c["pairChecks"], "workload_archive_entries": len(c["workloads"]),
            "workload_queries": c["workloadQueries"] - prior.get("workloadQueries", 0),
            "new_workload_evaluations": c["workloadEvaluations"] - prior.get("workloadEvaluations", 0),
            "inspected_edges": c["inspectedEdges"] - prior.get("inspectedEdges", 0),
            "produced_transitions": c["producedTransitions"] - prior.get("producedTransitions", 0),
            "cumulative_workload_queries": c["workloadQueries"],
            "cumulative_workload_evaluations": c["workloadEvaluations"],
            "cumulative_inspected_edges": c["inspectedEdges"],
            "cumulative_produced_transitions": c["producedTransitions"],
            "portfolio_archive_entries": len(c["portfolioArchive"]),
            "cumulative_portfolio_work": c["portfolioWork"],
            "cost_scope": "declared resource charges of interpreted transitions and accepted migration overhead",
            "checker_scope": "greatest observation-and-owner-preserving two-way local relation; all finite trace lengths",
        }
        value.update(extra)
        return copy.deepcopy(value)

    def clock(self, request):
        seq, epoch = nat(field(request, "seq")), nat(field(request, "epoch"))
        demand(seq == self.core["nextSeq"] and epoch == self.core["epoch"], "stale systems sequence or epoch")

    def perform(self, edge):
        c = self.core
        demand(edge["source"] == c["node"] and edge in c["active"]["edges"],
               "transition is not enabled at current state")
        relation = self.resolve(True, c["baseline"], c["active"])["relation"]
        demand([c["referenceNode"], c["node"]] in relation,
               "current implementation lost its reference correspondence")
        witness = next(((i, candidate) for i, candidate in enumerate(c["baseline"]["edges"])
                        if candidate["source"] == c["referenceNode"] and candidate["label"] == edge["label"]
                        and cost_le(edge["cost"], candidate["cost"])
                        and [candidate["target"], edge["target"]] in relation), None)
        demand(witness is not None, "reference transition witness unavailable")
        index, reference = witness
        actual = compose(c["context"], c["actualCost"], edge["cost"])
        budget = compose(c["context"], c["referenceCost"], reference["cost"])
        demand(cost_le(actual, budget), "cumulative cost exceeds reference execution")
        c.update(node=edge["target"], referenceNode=reference["target"], actualCost=actual,
                 referenceCost=budget, word=c["word"] + [edge["label"]], moves=c["moves"] + 1)
        return {"edge": edge, "reference_edge": index, "reference_charge": reference["cost"],
                "measured_charge": edge["cost"]}

    def portfolio(self, request, old):
        keys(request, ("op", "seq", "epoch", "capabilities", "offers", "request", "preference"))
        c, capabilities = self.core, []
        context = c["context"]
        dimensions = len(context["metrics"])
        for raw in array(request["capabilities"]):
            keys(raw, ("id", "contract", "state", "word"))
            ident = nat(raw["id"])
            contract = decode_model(context, raw["contract"])
            initial = nat(raw["state"])
            demand(initial < len(contract["observations"]), "capability state outside contract")
            word = naturals(raw["word"])
            demand(all(label < len(context["labels"]) for label in word), "capability word outside alphabet")
            capabilities.append({"id": ident, "contract": contract, "state": initial, "word": word})
        demand(len({cap["id"] for cap in capabilities}) == len(capabilities), "duplicate capability identity")
        query = request["request"]
        keys(query, ("capabilities", "dispatch", "switching", "budget"))
        requested = naturals(query["capabilities"])
        demand(all(any(cap["id"] == ident for cap in capabilities) for ident in requested),
               "requested capability has no contract")
        dispatch, switching = integers(dimensions, query["dispatch"]), integers(dimensions, query["switching"])
        budget = None if query["budget"] is None else integers(dimensions, query["budget"])
        demand(all(n >= 0 for n in dispatch + switching), "invalid portfolio fee or budget schema")
        query = {"capabilities": requested, "dispatch": dispatch, "switching": switching, "budget": budget}
        pref = preference(dimensions, request["preference"])
        for cap in capabilities:
            measured = self.resolve_workload(cap["contract"], cap["state"], cap["word"])
            demand(measured["uniformly_enabled"], "capability word is not uniformly enabled by its contract")
        catalogue, verdicts, identities = [], [], set()
        for raw in array(request["offers"]):
            keys(raw, ("provider", "implementation", "capability", "boundary", "model", "state"))
            provider, implementation, ident = nat(raw["provider"]), nat(raw["implementation"]), nat(raw["capability"])
            identity = provider, implementation, ident
            demand(identity not in identities, "duplicate provider implementation capability identity")
            cap = next((cap for cap in capabilities if cap["id"] == ident), None)
            demand(cap is not None, "offer capability has no contract")
            bindings = boundary(raw["boundary"])
            machine = decode_model(context, raw["model"])
            initial = nat(raw["state"])
            demand(initial < len(machine["observations"]), "offer state outside model")
            certificate = self.resolve(False, cap["contract"], machine)
            qualified = [cap["state"], initial] in certificate["relation"]
            verdict = {"provider": provider, "implementation": implementation, "capability": ident,
                       "qualified": qualified}
            identities.add(identity)
            if not qualified:
                verdict["reason"] = "no observation-and-owner-preserving bisimulation"
                verdicts.append(verdict)
                continue
            measurement = self.resolve_workload(machine, initial, cap["word"])
            demand(measurement["uniformly_enabled"], "qualified provider lost a uniformly enabled workload")
            offer = {"provider": provider, "implementation": implementation, "capability": ident,
                     "boundary": bindings, "profile": measurement["profile"]}
            catalogue.append(offer)
            verdict.update(measurement=measurement, offer=offer)
            verdicts.append(verdict)
        plans = complete_plans(context, query, catalogue)
        rows = [{"id": i, "boundary": [], "profile": p["profile"]} for i, p in enumerate(plans)]
        work = dict.fromkeys(WORK_FIELDS, 0)

        def resolve_circuit(key):
            found = next((e for e in c["portfolioArchive"] if e["key"] == key), None)
            if found is not None:
                return copy.deepcopy(found["value"]["table"])
            value = circuit_check.evaluate(key)
            c["portfolioArchive"].insert(0, copy.deepcopy({"key": key, "value": value}))
            for name, amount in circuit_check.metric(value).items():
                work[name] += amount
            return copy.deepcopy(value["table"])

        leaf = resolve_circuit({"kind": "normalize", "dimensions": dimensions, "capacity": len(rows), "entries": rows})
        frontier = resolve_circuit({"kind": "project", "dimensions": dimensions, "capacity": len(rows),
                                    "keep": [], "entries": leaf["entries"]})
        exhaustive = [row for row in rows if not any(
            all(a <= b for a, b in zip(other["profile"], row["profile"], strict=True)) and
            any(a < b for a, b in zip(other["profile"], row["profile"], strict=True)) for other in rows)]
        agree(frontier["entries"], exhaustive, "portfolio complete-assignment Pareto frontier")
        selected = circuit_check.select(frontier, pref)
        for name in WORK_FIELDS:
            c["portfolioWork"][name] += work[name]
        c["nextSeq"] += 1
        portfolio = {"admissions": verdicts, "qualified_offers": catalogue, "feasible_plans": len(plans),
            "frontier": frontier["entries"], "witnesses": [{"id": row["id"], "plan": plans[row["id"]]}
                                                           for row in frontier["entries"]],
            "selected": selected, "selected_plan": None if selected is None else plans[selected["id"]],
            "work": work, "preference": pref,
            "scope": "independent capability invocations; complete feasible plan enumeration; measured finite-model profiles and explicit route fees"}
        return self.observe(old, portfolio=portfolio)

    def transition(self, request):
        op = string(field(request, "op"))
        if op == "start":
            keys(request, ("op", "context", "model", "state", "horizon", "weights"))
            demand(self.core is None, "systems session already started")
            context = decode_context(request["context"])
            model = decode_model(context, request["model"])
            node = nat(request["state"])
            demand(node < len(model["observations"]), "initial state outside model")
            horizon = nat(request["horizon"])
            weights = vector(len(context["metrics"]), request["weights"])
            self.core = {"context": context, "baseline": model, "active": model,
                "referenceNode": node, "node": node, "referenceCost": [], "actualCost": [], "word": [],
                "moves": 0, "migrations": 0, "archive": [], "queries": 0, "evaluations": 0,
                "pairChecks": 0, "horizon": horizon, "weights": weights, "nextSeq": 1, "epoch": 0,
                "workloads": [], "workloadQueries": 0, "workloadEvaluations": 0, "inspectedEdges": 0,
                "producedTransitions": 0, "portfolioArchive": [], "portfolioWork": dict.fromkeys(WORK_FIELDS, 0)}
            result = self.resolve(True, model, model)
            demand([node, node] in result["relation"], "self correspondence rejected")
            return self.observe()
        demand(self.core is not None, "systems session not started")
        self.clock(request)
        old = copy.deepcopy(self.core)
        c, context = self.core, self.core["context"]
        if op in ("inspect", "evidence"):
            keys(request, ("op", "seq", "epoch"))
            return self.observe(old, **({"archive": c["archive"]} if op == "evidence" else {}))
        if op == "compare":
            keys(request, ("op", "seq", "epoch", "before", "after", "cost_mode"))
            before, after = decode_model(context, request["before"]), decode_model(context, request["after"])
            mode = boolean(request["cost_mode"])
            result = self.resolve(mode, before, after)
            c["nextSeq"] += 1
            return self.observe(old, comparison=result, cost_mode=mode)
        if op == "advance":
            keys(request, ("op", "seq", "epoch", "edge"))
            index = nat(request["edge"])
            demand(index < len(c["active"]["edges"]), "transition index outside model")
            receipt = self.perform(c["active"]["edges"][index])
            c["nextSeq"] += 1
            c["horizon"] = max(0, c["horizon"] - 1)
            return self.observe(old, execution=receipt, autonomous=False)
        if op == "workload":
            keys(request, ("op", "seq", "epoch", "model", "state", "word"))
            model = decode_model(context, request["model"])
            initial = nat(request["state"])
            demand(initial < len(model["observations"]), "workload initial state outside model")
            word = naturals(request["word"])
            demand(all(label < len(context["labels"]) for label in word), "workload label outside alphabet")
            result = self.resolve_workload(model, initial, word)
            c["nextSeq"] += 1
            return self.observe(old, workload=result)
        if op == "migrate":
            keys(request, ("op", "seq", "epoch", "model", "state", "overhead"))
            model = decode_model(context, request["model"])
            node = nat(request["state"])
            overhead = vector(len(context["metrics"]), request["overhead"])
            demand(node < len(model["observations"]), "migration state outside model")
            relation = self.resolve(True, c["active"], model)["relation"]
            demand([old["node"], node] in relation, "migration lacks cost-improving current-state correspondence")
            relation = self.resolve(True, c["baseline"], model)["relation"]
            demand([old["referenceNode"], node] in relation, "migration lacks reference-state correspondence")
            actual = compose(context, old["actualCost"], overhead)
            demand(cost_le(actual, old["referenceCost"]), "migration overhead exceeds accumulated resource savings")
            c.update(active=model, node=node, actualCost=actual, migrations=c["migrations"] + 1,
                     nextSeq=c["nextSeq"] + 1, epoch=c["epoch"] + 1)
            return self.observe(old, migration_overhead=overhead, state_correspondence=[old["node"], node])
        if op == "parameters":
            keys(request, ("op", "seq", "epoch", "horizon", "weights"))
            c["horizon"] = nat(request["horizon"])
            c["weights"] = vector(len(context["metrics"]), request["weights"])
            c["nextSeq"] += 1
            return self.observe(old)
        if op == "portfolio":
            return self.portfolio(request, old)
        if op in ("plan", "tick"):
            keys(request, ("op", "seq", "epoch") if op == "plan" else ("op", "seq", "epoch", "outcome"))
            demand(c["horizon"] > 0, "zero remaining planning horizon")
            policy, _ = plan(context, c["active"], c["node"], c["actualCost"], c["horizon"], c["weights"])
            if op == "plan":
                return self.observe(old, policy=policy)
            index = nat(request["outcome"])
            demand(index < len(policy["outcomes"]), "outcome outside selected action")
            outcome = policy["outcomes"][index]
            before_potential = potential(c["weights"], c["actualCost"])
            receipt = {"halted": True} if outcome is None else self.perform(outcome)
            increment = potential(c["weights"], c["actualCost"]) - before_potential
            c["nextSeq"] += 1
            c["horizon"] -= 1
            return self.observe(old, execution=receipt, autonomous=True, policy=policy,
                                measured_potential_increment=increment)
        raise Refused("unknown systems operation")

    def _apply(self, request):
        op = string(field(request, "op"))
        if op == "restore":
            keys(request, ("op", "snapshot"))
            demand(self.core is None, "restore requires a fresh systems session")
            snapshot = request["snapshot"]
            keys(snapshot, ("schema", "recipe"))
            demand(nat(snapshot["schema"]) == 1, "unknown systems snapshot schema")
            recipe = array(snapshot["recipe"])
            for entry in recipe:
                entry_op = string(field(entry, "op"))
                demand(entry_op not in ("inspect", "evidence", "plan", "snapshot", "restore"),
                       "non-mutating or nested replay entry")
                self.transition(entry)
            demand(self.core is not None, "empty reconstruction recipe")
            self.recipe = copy.deepcopy(recipe)
            c = self.core
            return self.observe(c, restored=True, replayed_requests=len(recipe),
                replay_evaluations=c["evaluations"], replay_pair_checks=c["pairChecks"],
                replay_workload_evaluations=c["workloadEvaluations"], replay_inspected_edges=c["inspectedEdges"],
                replay_portfolio_work=c["portfolioWork"])
        if op == "snapshot":
            keys(request, ("op", "seq", "epoch"))
            demand(self.core is not None, "systems session not started")
            self.clock(request)
            return self.observe(self.core, snapshot={"schema": 1, "recipe": self.recipe})
        observation = self.transition(request)
        if op not in ("inspect", "evidence", "plan"):
            self.recipe.append(copy.deepcopy(request))
        return observation

    def apply(self, request):
        candidate = copy.deepcopy(self)
        try:
            observation = candidate._apply(copy.deepcopy(request))
        except Refused as error:
            return {"ok": False, "error": str(error)}
        self.core, self.recipe = candidate.core, candidate.recipe
        return {"ok": True, "observation": observation}


class Campaign:
    def __init__(self, binary, transcript, records, name):
        self.native = online.Native(binary, args=["systems"])
        self.oracle = Oracle()
        self.transcript, self.records, self.name = transcript, records, name
        self.prefix, self.lines = [], []
        self.refusals = 0

    def exchange(self, request, *, capture=False, refused=False):
        request = copy.deepcopy(request)
        if request.get("op") not in ("start", "restore") and self.oracle.core is not None:
            request.setdefault("seq", self.oracle.core["nextSeq"])
            request.setdefault("epoch", self.oracle.core["epoch"])
        expected = self.oracle.apply(request)
        verify.need(expected["ok"] is not refused, "campaign admission expectation is wrong: " +
                    self.name + ": " + verify.canonical(expected))
        reply = self.native.exchange(request)
        self.transcript.extend(self.native.last_line)
        self.lines.append(self.native.last_line)
        self.prefix.append(request)
        agree(reply, expected, self.name + "/" + str(len(self.prefix)) + "/" + str(request.get("op")))
        if not reply["ok"]:
            self.refusals += 1
        if capture:
            self.records.append({"case": self.name + "-" + str(len(self.prefix)),
                "prefix": copy.deepcopy(self.prefix), "reply": reply,
                "raw_reply": self.native.last_line.decode(), "core": copy.deepcopy(self.oracle.core),
                "recipe": copy.deepcopy(self.oracle.recipe)})
        return reply.get("observation", reply)

    def reject(self, request, *, capture=False):
        result = self.exchange(request, capture=capture, refused=True)
        if self.oracle.core is not None:
            self.exchange({"op": "inspect"})
        return result

    def summary(self):
        return {"requests": len(self.prefix), "refusals": self.refusals,
                "final": self.oracle.observe(self.oracle.core) if self.oracle.core else None}

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.native.__exit__(*args)


def context(scope="finite-systems", peaks=(False, True)):
    return {"scope": scope, "labels": ["request", "reply"], "actors": ["system", "environment"],
            "metrics": [{"name": "metric" + str(i), "unit": "declared-units", "peak": peak}
                        for i, peak in enumerate(peaks)]}


def edge(source, label, cost, target):
    return {"source": source, "label": label, "cost": list(cost), "target": target}


def model(observations, owners, edges):
    return {"observations": list(observations), "owners": list(owners), "edges": list(edges)}


def loop(cost=(2, 2), owner=0, observation=0):
    return model([observation], [owner], [edge(0, 0, cost, 0)])


def protocol(cost):
    return model([0, 1], [0, 1], [edge(0, 0, cost, 1), edge(1, 1, cost, 0)])


def start(machine, *, ctx=None, state=0, horizon=3, weights=(1, 1)):
    return {"op": "start", "context": ctx or context(), "model": machine,
            "state": state, "horizon": horizon, "weights": list(weights)}


def compare(before, after, cost_mode=True):
    return {"op": "compare", "before": before, "after": after, "cost_mode": cost_mode}


def capability(ident, contract=None, word=(0,)):
    return {"id": ident, "contract": contract or loop((9, 9)), "state": 0, "word": list(word)}


def offer(provider, implementation, cap, cost, bindings=()):
    return {"provider": provider, "implementation": implementation, "capability": cap,
            "boundary": [list(p) for p in bindings], "model": loop(cost), "state": 0}


def portfolio_request(capabilities, offers, requested, dispatch=(1, 1), switching=(2, 2), budget=None):
    return {"op": "portfolio", "capabilities": capabilities, "offers": offers,
            "request": {"capabilities": list(requested), "dispatch": list(dispatch),
                        "switching": list(switching), "budget": budget},
            "preference": {"kind": "linear", "weights": [1, 1]}}


def portfolio_campaigns(binary, transcript, records):
    result = {}
    tiny = portfolio_request([capability(0, loop((3, 3)))],
        [offer(0, 0, 0, (1, 1)), offer(1, 0, 0, (1, 1))], [0])
    with Campaign(binary, transcript, records, "portfolio-receipt") as c:
        c.exchange(start(loop()))
        r = c.exchange(tiny)
        verify.need([row["id"] for row in r["portfolio"]["frontier"]] == [0, 1],
                    "equal-profile provider identity disappeared")
        selectable = []
        for point in r["portfolio"]["frontier"]:
            request = copy.deepcopy(tiny)
            request["preference"] = circuit_check.aspiration(point)
            selected = c.exchange(request)
            verify.need(selected["portfolio"]["selected"] == {"id": point["id"], "profile": point["profile"]},
                        "portfolio identity is not parametrically reachable")
            verify.need(selected["portfolio"]["work"] == dict.fromkeys(WORK_FIELDS, 0),
                        "preference-only portfolio query performed new normalization")
            selectable.append(point["id"])
        injected = copy.deepcopy(tiny)
        injected["offers"][0]["profile"] = [0, 0]
        c.reject(injected)
        result["portfolio-receipt"] = {**c.summary(), "equal_profile_ids_reachable": selectable,
                                        "untrusted_profile_injection_refused": True}

    minimal = portfolio_request([capability(0, loop())], [offer(0, 0, 0, (2, 2))], [0],
                                dispatch=(0, 0), switching=(0, 0))
    with Campaign(binary, transcript, records, "portfolio-kernel") as c:
        c.exchange(start(loop()))
        receipt = c.exchange(minimal, capture=True)
        verify.need([row["id"] for row in receipt["portfolio"]["frontier"]] == [0, 1],
                    "equal-cost direct and hybrid route identities collapsed")
        result["portfolio-kernel"] = c.summary()

    caps = [capability(0), capability(1)]
    offers = [offer(0, 0, 0, (1, 8), ((0, 0),)), offer(0, 1, 1, (8, 1), ((0, 0),)),
              offer(1, 0, 0, (4, 2), ((0, 0),)), offer(1, 1, 1, (2, 4), ((0, 0),))]
    query = portfolio_request(caps, offers, [0, 1])
    with Campaign(binary, transcript, records, "portfolio-composition") as c:
        c.exchange(start(loop()))
        initial = c.exchange(query)["portfolio"]
        profiles = [row["profile"] for row in initial["frontier"]]
        verify.need(profiles == [[6, 4], [16, 2]], "mixed complete-plan frontier unexpected")
        frankenstein = [min(profile[i] for profile in profiles) for i in range(2)]
        verify.need(frankenstein not in profiles, "test lacks incompatible coordinate winners")
        expensive = copy.deepcopy(query)
        expensive["request"].update(dispatch=[50, 50], switching=[50, 50])
        fee_result = c.exchange(expensive)["portfolio"]
        verify.need(fee_result["selected_plan"]["route"] == {"kind": "direct", "provider": 1} and
                    fee_result["selected_plan"]["profile"] == [6, 4], "dispatch fees erased direct fallback")
        bounded = copy.deepcopy(query)
        bounded["request"]["budget"] = [6, 4]
        c.exchange(bounded)
        bounded["request"]["budget"] = [5, 3]
        unavailable = c.exchange(bounded)["portfolio"]
        verify.need(unavailable["frontier"] == [] and unavailable["selected"] is None, "budget admitted impossible plan")
        missing = copy.deepcopy(query)
        missing["offers"] = [o for o in missing["offers"] if o["capability"] == 0]
        missing_result = c.exchange(missing)["portfolio"]
        verify.need(missing_result["feasible_plans"] == 0, "missing capability silently omitted")
        conflict = copy.deepcopy(query)
        conflict["offers"][1]["boundary"] = [[0, 1]]
        conflict_result = c.exchange(conflict)["portfolio"]
        verify.need([p["profile"] for p in conflict_result["frontier"]] == [[6, 4]],
                    "incompatible provider bindings were mixed")
        extension = copy.deepcopy(query)
        extension["offers"] += [offer(2, 0, 0, (1, 1)), offer(2, 1, 1, (1, 1))]
        appended = c.exchange(extension)["portfolio"]
        verify.need(appended["selected"]["profile"] == [2, 1], "new provider failed to improve complete conjunction")
        revisit = c.exchange(query)
        verify.need(revisit["new_evaluations"] == revisit["new_workload_evaluations"] == 0 and
                    revisit["portfolio"]["work"] == dict.fromkeys(WORK_FIELDS, 0),
                    "append and revisit failed exact evidence reuse")
        conjunction = copy.deepcopy(query)
        conjunction["capabilities"].append(capability(2))
        conjunction["offers"] += [offer(0, 2, 2, (2, 2)), offer(1, 2, 2, (3, 3))]
        conjunction["request"]["capabilities"].append(2)
        combined = c.exchange(conjunction)["portfolio"]
        verify.need(all([o["capability"] for o in w["plan"]["choices"]] == [0, 1, 2]
                        for w in combined["witnesses"]), "extended capability request was not fully implemented")
        wrong_behavior = copy.deepcopy(query)
        bad = offer(9, 0, 0, (0, 0))
        bad["model"]["observations"] = [9]
        wrong_behavior["offers"].append(bad)
        rejected_offer = c.exchange(wrong_behavior)["portfolio"]
        verify.need(rejected_offer["admissions"][-1]["qualified"] is False and
                    len(rejected_offer["qualified_offers"]) == 4, "wrong provider behavior entered catalogue")
        repeated = c.exchange(wrong_behavior)
        verify.need(repeated["new_evaluations"] == repeated["new_workload_evaluations"] == 0,
                    "negative provider evidence was not reusable")
        no_uniform = copy.deepcopy(query)
        no_uniform["capabilities"][0]["word"] = [1]
        c.reject(no_uniform)
        duplicate = copy.deepcopy(query)
        duplicate["offers"].append(copy.deepcopy(duplicate["offers"][0]))
        c.reject(duplicate)
        negative_fee = copy.deepcopy(query)
        negative_fee["request"]["dispatch"][0] = -1
        c.reject(negative_fee)
        result["portfolio-composition"] = {**c.summary(), "initial": initial,
            "high_fees": fee_result, "missing_capability": missing_result,
            "boundary_conflict": conflict_result, "new_provider": appended,
            "new_capability": combined, "coordinate_minima_without_plan": frankenstein,
            "negative_provider_evidence_reused": True, "append_revisit_new_evaluations": 0,
            "scope": "each plan is a complete compatible assignment and concrete route, with profiles derived from certified exhaustive workloads"}

    with Campaign(binary, transcript, records, "portfolio-strict-synthesis") as c:
        c.exchange(start(loop()))
        split = portfolio_request([capability(0), capability(1)],
            [offer(0, 0, 0, (0, 0)), offer(0, 1, 1, (10, 10)),
             offer(1, 0, 0, (10, 10)), offer(1, 1, 1, (0, 0))], [0, 1],
            dispatch=(1, 1), switching=(1, 1))
        combined = c.exchange(split)["portfolio"]
        selected = combined["selected_plan"]
        verify.need(selected["profile"] == [3, 1] and selected["route"] == {"kind": "hybrid"} and
                    [choice["provider"] for choice in selected["choices"]] == [0, 1] and
                    selected["dispatches"] == 2 and selected["switches"] == 1,
                    "cross-provider synthesis failed to beat both direct baselines after all route fees")
        result["portfolio-strict-synthesis"] = {**c.summary(), "direct_baselines": [[10, 10], [10, 10]],
                                               "selected_plan": selected, "strictly_beats_both": True}
    return result


def campaigns(binary):
    transcript, records, result = bytearray(), [], {}
    base, cheap = loop(), loop((1, 1))
    with Campaign(binary, transcript, records, "correspondence") as c:
        c.exchange(start(base), capture=True)
        permutation_before = protocol((3, 4))
        permutation_after = model([1, 0], [1, 0], [edge(1, 0, (2, 3), 0), edge(0, 1, (2, 3), 1)])
        checks = {}
        for name, before, after, mode in [
            ("dfa-state-permutation", permutation_before, permutation_after, True),
            ("nfa-cheap", base, cheap, True),
            ("nfa-slow-branch-behavior", base,
             model([0], [0], [edge(0, 0, (1, 1), 0), edge(0, 0, (3, 2), 0)]), False),
            ("nfa-slow-branch-cost", base,
             model([0], [0], [edge(0, 0, (1, 1), 0), edge(0, 0, (3, 2), 0)]), True),
            ("nfa-extra-label", base, model([0], [0], [edge(0, 0, (1, 1), 0), edge(0, 1, (1, 1), 0)]), False),
            ("owner-mismatch", base, loop((1, 1), owner=1), False),
            ("mealy-observation-mismatch", permutation_before,
             model([0, 9], [0, 1], [edge(0, 0, (1, 1), 1), edge(1, 1, (1, 1), 0)]), False),
            ("empty-state-space", base, model([], [], []), False),
        ]:
            reply = c.exchange(compare(before, after, mode), capture=name == "dfa-state-permutation")
            checks[name] = reply["comparison"]
        chain = model([0] * 7, [0] * 7, [edge(i, 0, (1, 1), i + 1) for i in range(6)])
        checks["chain-versus-unbounded-loop"] = c.exchange(compare(base, chain, False))["comparison"]
        verify.need(checks["chain-versus-unbounded-loop"]["relation"] == [] and
                    checks["chain-versus-unbounded-loop"]["rounds"] == 7,
                    "coinductive check stopped at a bounded trace cutoff")
        repeat = c.exchange(compare(permutation_before, permutation_after, True))
        verify.need(repeat["new_evaluations"] == repeat["pair_checks"] == 0,
                    "identical model comparison did not reuse exact evidence")
        c.exchange({"op": "evidence"})
        result["correspondence"] = {**c.summary(), "checks": checks, "repeated_query_new_work": 0}

    with Campaign(binary, transcript, records, "migration") as c:
        baseline, fast, faster = protocol((10, 10)), protocol((4, 4)), protocol((2, 2))
        c.exchange(start(baseline, horizon=8))
        c.reject({"op": "migrate", "model": fast, "state": 0, "overhead": [1, 0]})
        c.exchange({"op": "migrate", "model": fast, "state": 0, "overhead": [0, 0]})
        c.exchange({"op": "advance", "edge": 0})
        c.reject({"op": "migrate", "model": faster, "state": 0, "overhead": [0, 0]})
        c.reject({"op": "migrate", "model": protocol((5, 5)), "state": 1, "overhead": [0, 0]})
        c.reject({"op": "migrate", "model": faster, "state": 1, "overhead": [7, 0]})
        funded = c.exchange({"op": "migrate", "model": faster, "state": 1, "overhead": [2, 3]})
        c.exchange({"op": "advance", "edge": 1})
        final = c.exchange({"op": "migrate", "model": faster, "state": 0, "overhead": [1, 9]})
        verify.need(funded["actual_cost"] == [6, 4] and final["actual_cost"] == [9, 9] and
                    final["reference_cost"] == [20, 10], "mixed cumulative migration ledger incorrect")
        result["migration"] = {**c.summary(), "funded_cost": funded["actual_cost"],
            "wrong_state_reset_refused": True, "worse_current_model_refused": True,
            "unfunded_overhead_refused": True}

    with Campaign(binary, transcript, records, "migration-receipt") as c:
        c.exchange(start(base))
        c.exchange({"op": "migrate", "model": cheap, "state": 0, "overhead": [0, 0]})
        c.exchange({"op": "advance", "edge": 0})
        c.exchange({"op": "migrate", "model": cheap, "state": 0, "overhead": [1, 0]}, capture=True)
        result["migration-receipt"] = c.summary()

    horizon_model = model([0, 1, 2], [0, 0, 0], [edge(0, 0, (0, 0), 1), edge(0, 1, (2, 0), 2),
        edge(1, 0, (10, 0), 1), edge(2, 1, (0, 0), 2)])
    with Campaign(binary, transcript, records, "autonomous-horizon") as c:
        c.exchange(start(horizon_model, horizon=2, weights=(1, 0)))
        two = c.exchange({"op": "plan"}, capture=True)
        policy_catalogue = policies(context(), horizon_model, 0, [], 2, [1, 0])
        c.exchange({"op": "parameters", "horizon": 1, "weights": [1, 0]})
        one = c.exchange({"op": "plan"})
        verify.need(two["policy"]["action"]["label"] == 1 and one["policy"]["action"]["label"] == 0,
                    "horizon did not change the globally optimal action")
        c.exchange({"op": "tick", "outcome": 0})
        c.reject({"op": "plan"})
        c.reject({"op": "tick", "outcome": 0})
        result["autonomous-horizon"] = {**c.summary(), "horizon_one": one["policy"],
            "horizon_two": two["policy"], "complete_policy_count": len(policy_catalogue),
            "all_policy_worst_final_costs": [p["worst"] for p in policy_catalogue]}

    environment_model = model([0, 1, 2], [1, 0, 0], [edge(0, 0, (1, 2), 1), edge(0, 1, (4, 1), 2)])
    with Campaign(binary, transcript, records, "autonomous-environment") as c:
        c.exchange(start(environment_model, horizon=1))
        r = c.exchange({"op": "tick", "outcome": 1}, capture=True)
        verify.need(r["policy"]["action"] is None and len(r["policy"]["outcomes"]) == 2 and
                    r["policy"]["worst_increment"] == 5, "environment minimax quantifier incorrect")
        result["autonomous-environment"] = c.summary()

    adaptive = model([0, 1, 2, 3], [1, 0, 0, 0], [edge(0, 0, (0, 0), 1), edge(0, 1, (0, 0), 2),
        edge(1, 0, (1, 1), 3), edge(1, 1, (7, 0), 3),
        edge(2, 0, (6, 0), 3), edge(2, 1, (2, 1), 3)])
    adaptive_policies = policies(context(), adaptive, 0, [], 2, [1, 0])
    adaptive_runs = []
    for outcome in (0, 1):
        with Campaign(binary, transcript, records, "adaptive-outcome-" + str(outcome)) as c:
            c.exchange(start(adaptive, horizon=2, weights=(1, 0)))
            selected = c.exchange({"op": "plan"})["policy"]
            c.exchange({"op": "tick", "outcome": outcome})
            continuation = c.exchange({"op": "plan"})["policy"]
            c.exchange({"op": "tick", "outcome": 0})
            verify.need(selected["worst_increment"] == 2 and continuation["action"]["label"] == outcome,
                        "adaptive minimax continuation ignored the observed environment outcome")
            adaptive_runs.append({**c.summary(), "selected": selected, "continuation": continuation})
    result["adaptive-contingent-policies"] = {"runs": adaptive_runs,
        "complete_policy_count": len(adaptive_policies),
        "all_policy_worst_final_costs": [p["worst"] for p in adaptive_policies]}

    carried = model([0], [0], [edge(0, 0, (0, 9), 0), edge(0, 1, (1, 3), 0)])
    with Campaign(binary, transcript, records, "autonomous-carried-peak") as c:
        c.exchange(start(carried, horizon=3))
        before = c.exchange({"op": "plan"})
        c.exchange({"op": "advance", "edge": 0})
        after = c.exchange({"op": "plan"}, capture=True)
        verify.need(before["policy"]["action"]["label"] == 1 and
                    after["policy"]["action"]["label"] == 0 and after["policy"]["worst_increment"] == 0,
                    "carried peak resource was counted again")
        c.exchange({"op": "parameters", "horizon": 2, "weights": [0, 0]})
        zero = c.exchange({"op": "plan"})
        verify.need(zero["policy"]["action"] == carried["edges"][0], "zero-weight tie is unstable")
        c.reject({"op": "tick", "outcome": 1})
        result["autonomous-carried-peak"] = {**c.summary(), "before": before["policy"], "after": after["policy"]}

    with Campaign(binary, transcript, records, "halt") as c:
        c.exchange(start(model([0], [0], []), horizon=1))
        halted = c.exchange({"op": "tick", "outcome": 0}, capture=True)
        verify.need(halted["execution"] == {"halted": True} and halted["moves"] == 0 and
                    halted["measured_potential_increment"] == 0, "halt manufactured an automaton edge")
        c.reject({"op": "plan"})
        result["halt"] = c.summary()

    with Campaign(binary, transcript, records, "empty-resource-schema") as c:
        empty_context = context("empty-resource-schema", ())
        empty_context["labels"] = []
        empty_model = model([0], [0], [])
        c.exchange(start(empty_model, ctx=empty_context, horizon=1, weights=()))
        c.exchange({"op": "workload", "model": empty_model, "state": 0, "word": []})
        c.exchange({"op": "tick", "outcome": 0})
        result["empty-resource-schema"] = c.summary()

    fork = model([0, 1, 1, 2], [0, 1, 1, 0], [edge(0, 0, (1, 9), 1), edge(0, 0, (4, 2), 2),
        edge(1, 1, (3, 1), 3), edge(2, 1, (2, 7), 3)])
    blocked = copy.deepcopy(fork)
    blocked["edges"].pop()
    with Campaign(binary, transcript, records, "workload") as c:
        c.exchange(start(fork))
        complete = c.exchange({"op": "workload", "model": fork, "state": 0, "word": [0, 1]}, capture=True)
        partial = c.exchange({"op": "workload", "model": blocked, "state": 0, "word": [0, 1]})
        repeated = c.exchange({"op": "workload", "model": fork, "state": 0, "word": [0, 1]})
        c.exchange({"op": "workload", "model": fork, "state": 0, "word": []})
        verify.need(complete["workload"]["profile"] == [6, 9] and
                    [6, 9] not in [e["cost"] for e in complete["workload"]["executions"]],
                    "coordinate maxima were confused with joint attainment")
        verify.need(not partial["workload"]["uniformly_enabled"] and partial["workload"]["profile"] is None and
                    len(partial["workload"]["executions"]) == 1, "successful branch concealed blocked branch")
        verify.need(repeated["new_workload_evaluations"] == repeated["inspected_edges"] == 0,
                    "workload cache did not reuse exact evidence")
        result["workload"] = {**c.summary(), "complete": complete["workload"], "blocked": partial["workload"],
                              "different_coordinate_witnesses": True, "repeat_new_work": 0}

    with Campaign(binary, transcript, records, "blocked-receipt") as c:
        c.exchange(start(base))
        c.exchange({"op": "workload", "model": blocked, "state": 0, "word": [0, 1]}, capture=True)
        result["blocked-receipt"] = c.summary()

    with Campaign(binary, transcript, records, "malformed") as c:
        bad_context = context()
        bad_context["labels"] = ["request", "request"]
        c.reject(start(base, ctx=bad_context))
        c.exchange(start(base))
        c.reject({"op": "parameters", "horizon": True, "weights": [1, 1]}, capture=True)
        c.reject({"op": "inspect", "seq": 0})
        c.reject({"op": "inspect", "epoch": 1})
        c.reject({"op": "inspect", "extra": 0})
        c.reject({"op": "advance", "edge": -1})
        c.reject({"op": "advance", "edge": 9})
        for bad in [model([0], [], []), model([0], [2], []),
                    model([0], [0], [edge(0, 0, (1, 1), 1)]),
                    model([0], [0], [edge(0, 2, (1, 1), 0)]),
                    model([0], [0], [edge(0, 0, (1,), 0)]),
                    model([False], [0], []),
                    model([0], [0], [edge(0, 0, (1, 1), 0)] * 2)]:
            c.reject(compare(base, bad))
        c.reject(compare(base, cheap, 1))
        c.reject({"op": "workload", "model": base, "state": 0, "word": [2]})
        c.reject({"op": "workload", "model": base, "state": 1, "word": []})
        c.reject(start(base))
        result["malformed"] = c.summary()

    with Campaign(binary, transcript, records, "reconstruction-producer") as producer:
        producer.exchange(start(protocol((4, 4)), horizon=5))
        producer.exchange({"op": "migrate", "model": protocol((2, 2)), "state": 0, "overhead": [0, 0]})
        producer.exchange({"op": "advance", "edge": 0})
        producer.exchange({"op": "workload", "model": cheap, "state": 0, "word": [0, 0]})
        producer.exchange(compare(base, cheap, False))
        replay_portfolio = portfolio_request([capability(0, loop((3, 3)))],
            [offer(0, 0, 0, (1, 1)), offer(1, 0, 0, (1, 1))], [0])
        portfolio_created = producer.exchange(replay_portfolio)
        verify.need(portfolio_created["portfolio_archive_entries"] > 0 and
                    portfolio_created["cumulative_portfolio_work"]["evaluations"] > 0,
                    "reconstruction fixture did not create portfolio evidence")
        producer.exchange({"op": "parameters", "horizon": 3, "weights": [0, 1]})
        producer.exchange({"op": "evidence"})
        snapshot = producer.exchange({"op": "snapshot"})["snapshot"]
        suffix = [{"op": "advance", "edge": 1},
                  {"op": "workload", "model": cheap, "state": 0, "word": [0, 0]},
                  compare(base, cheap, False), replay_portfolio, {"op": "plan"},
                  {"op": "migrate", "model": protocol((1, 1)), "state": 0, "overhead": [1, 0]},
                  {"op": "snapshot"}]
        original_lines = []
        for request in suffix:
            observation = producer.exchange(request)
            if request["op"] == "portfolio":
                verify.need(observation["new_evaluations"] == observation["new_workload_evaluations"] == 0 and
                            observation["portfolio"]["work"] == dict.fromkeys(WORK_FIELDS, 0),
                            "producer portfolio revisit recomputed existing evidence")
            original_lines.append(producer.native.last_line)
        with Campaign(binary, transcript, records, "reconstruction-consumer") as consumer:
            consumer.exchange({"op": "restore", "snapshot": snapshot})
            reconstructed_lines = []
            for request in suffix:
                observation = consumer.exchange(request)
                if request["op"] == "portfolio":
                    verify.need(observation["portfolio_archive_entries"] > 0 and
                                observation["new_evaluations"] == observation["new_workload_evaluations"] == 0 and
                                observation["portfolio"]["work"] == dict.fromkeys(WORK_FIELDS, 0),
                                "restored portfolio evidence was not reused")
                reconstructed_lines.append(consumer.native.last_line)
            verify.need(original_lines == reconstructed_lines, "reconstruction suffix bytes differ from producer")
            result["reconstruction"] = {"producer": producer.summary(), "consumer": consumer.summary(),
                "accepted_recipe_requests": len(snapshot["recipe"]), "suffix_requests": len(suffix),
                "complete_producer_suffix_byte_exact": True,
                "nonempty_portfolio_archive_reconstructed": True,
                "suffix_sha256": hashlib.sha256(b"".join(original_lines)).hexdigest()}

    with Campaign(binary, transcript, records, "reconstruction-small-producer") as producer:
        producer.exchange(start(cheap, horizon=2))
        producer.exchange({"op": "advance", "edge": 0})
        small_snapshot = producer.exchange({"op": "snapshot"})["snapshot"]
    with Campaign(binary, transcript, records, "reconstruction-receipt") as c:
        c.exchange({"op": "restore", "snapshot": small_snapshot}, capture=True)
        c.exchange({"op": "advance", "edge": 0})
        result["reconstruction-receipt"] = c.summary()
    with Campaign(binary, transcript, records, "reconstruction-refusals") as c:
        corrupted = copy.deepcopy(small_snapshot)
        corrupted["recipe"][-1]["seq"] += 1
        c.reject({"op": "restore", "snapshot": corrupted})
        nested = copy.deepcopy(small_snapshot)
        nested["recipe"].append({"op": "inspect", "seq": 2, "epoch": 0})
        c.reject({"op": "restore", "snapshot": nested})
        c.reject({"op": "restore", "snapshot": {"schema": 2, "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": 1, "recipe": []}})
        c.exchange({"op": "restore", "snapshot": small_snapshot})
        c.reject({"op": "restore", "snapshot": small_snapshot})
        result["reconstruction-refusals"] = c.summary()

    result.update(portfolio_campaigns(binary, transcript, records))
    result["scope"] = {
        "relation": "greatest strong observation/owner-preserving two-way local simulation; no trace-language completeness claim",
        "planning": "complete finite contingent policy enumeration for each tested horizon, ownership model, current costs and weights",
        "workload": "all transitions for each tested input word; all-reachable-prefix enabledness; coordinatewise maxima",
        "work": "accepted logical evaluation/expansion work; rejected candidate computation and hardware time excluded",
        "zero_portfolio_work": "zero new circuit normalization evidence; complete plan enumeration and output construction still run",
        "trace_equivalence_samples_are_not_the_proof": True,
    }
    return result, bytes(transcript), records


def main():
    import systems_certificates
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hma-systems-") as directory:
            temporary = Path(directory)
            build = args.lean_dir or temporary / "proof"
            if args.lean_dir is None:
                reasoning.cold_build(build, args.lean, ["systems"])
            binary = Path(os.environ["HMA_REASONING_BINARY"]) if os.environ.get("HMA_REASONING_BINARY") else \
                reasoning.build_binary(build, args.lean, temporary / "native", ["systems"])
            first, first_bytes, records = campaigns(binary)
            second, second_bytes, _ = campaigns(binary)
            verify.need(first == second and first_bytes == second_bytes,
                        "systems sessions were not byte-exact deterministic across two complete runs")
            kernel = systems_certificates.check(records, build, args.lean, temporary / "receipts")
            circuit_check.trailing_output_control()
            wrong = copy.deepcopy(records[0]["reply"])
            wrong["observation"]["next_seq"] = True
            try:
                agree(wrong, records[0]["reply"], "Boolean-integer control")
            except verify.Rejected:
                pass
            else:
                raise verify.Rejected("Boolean replaced integer in a systems receipt")
            result = {"schema": 1, "status": "PASS", "campaigns": first,
                "native_byte_exact": True, "native_sha256": hashlib.sha256(first_bytes).hexdigest(),
                "scenario_groups": len(first) - 1,
                "native_responses_per_run": len(first_bytes.splitlines()),
                "native_trailing_output_rejected": True, "typed_observation_corruption_rejected": True,
                "kernel_receipts": kernel}
            stale_type = copy.deepcopy(result)
            stale_type["schema"] = True
            verify.need(verify.canonical(stale_type) != verify.canonical(result),
                        "recorded-report comparison confused Boolean and integer")
            result["typed_recorded_report_comparison"] = True
            destination = ROOT / "solver/results/systems.json"
            if args.record:
                destination.write_text(verify.canonical(result))
            else:
                verify.need(verify.canonical(verify.read_json(destination)) == verify.canonical(result),
                            "recorded systems validation differs")
            print("SYSTEMS PASS: greatest-relation agreement, exhaustive workloads and contingent policies, "
                  "stateful cost-preserving migration, exact evidence reuse, complete kernel receipts, byte-exact reconstruction")
            print(verify.canonical(result), end="")
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print("SYSTEMS REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
