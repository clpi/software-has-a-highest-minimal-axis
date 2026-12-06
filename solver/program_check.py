#!/usr/bin/env python3
"""Independent execution and whole-policy oracle for unbounded register programs."""
from __future__ import annotations

import argparse
import copy
import hashlib
import itertools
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
WORK = ("preparations", "materialized_policy_roots", "dominance_cells", "committed_steps")


def work(**values):
    return dict.fromkeys(WORK, 0) | values


def expression(state, value):
    if "const" in value:
        return value["const"]
    if "reg" in value:
        return sc.read(state["registers"], value["reg"])
    if "control" in value:
        return state["control"]
    a, b = expression(state, value["left"]), expression(state, value["right"])
    return {"add": lambda: a+b, "mul": lambda: a*b, "sub": lambda: max(0, a-b),
            "max": lambda: max(a, b)}[value["op"]]()


def guard(state, value):
    if "true" in value:
        return True
    if value["op"] == "and":
        return guard(state, value["left"]) and guard(state, value["right"])
    a, b = expression(state, value["left"]), expression(state, value["right"])
    return {"eq": a == b, "le": a <= b, "lt": a < b}[value["op"]]


def enabled(program, state):
    return [] if guard(state, program["goal"]) else [i for i in program["instructions"] if guard(state, i["guard"])]


def actions(program, state):
    available = enabled(program, state)
    if not available or expression(state, program["owner"]) != 0:
        return [None]
    ids = [i["action"] for i in available]
    return [value for index, value in enumerate(ids) if value not in ids[index+1:]]


def outcomes(program, state, action):
    available = enabled(program, state)
    if not available:
        return [None]
    return [i["outcome"] for i in available if expression(state, program["owner"]) != 0 or i["action"] == action]


def execute(program, state, action, outcome):
    verify.need(action in actions(program, state) and outcome in outcomes(program, state, action),
                "independent interpreter received an unavailable action/outcome")
    if outcome is None:
        return copy.deepcopy(state), [0]*program["dimensions"]
    instruction = next(i for i in enabled(program, state) if i["outcome"] == outcome)
    assignments = {u["register"]: expression(state, u["value"]) for u in instruction["updates"]}
    width = max([len(state["registers"])] + [i+1 for i in assignments])
    registers = [assignments.get(i, sc.read(state["registers"], i)) for i in range(width)]
    charges = [expression(state, e) for e in instruction["costs"]]
    accumulated = [max(old, charge) if mode == "peak" else old + charge
        for old, charge, mode in zip(state["accumulated"], charges, program["modes"], strict=True)]
    return {"control": expression(state, instruction["target"]), "registers": registers,
            "accumulated": accumulated}, charges


def policies(program, state, horizon):
    if horizon == 0:
        return [{"tree": {"stop": True}, "leaves": [copy.deepcopy(state)]}]
    rows = []
    for action in actions(program, state):
        choices = outcomes(program, state, action)
        suffixes = [policies(program, execute(program, state, action, outcome)[0], horizon-1) for outcome in choices]
        for combination in itertools.product(*suffixes):
            rows.append({"tree": {"action": action, "branches": [
                {"outcome": outcome, "tree": child["tree"]} for outcome, child in zip(choices, combination, strict=True)]},
                "leaves": [leaf for child in combination for leaf in child["leaves"]]})
    return rows


def prepared(program, state, horizon):
    rows = policies(program, state, horizon)
    qualified = [{"id": i, "profile": [max(leaf["accumulated"][axis] for leaf in row["leaves"])
                                         for axis in range(program["dimensions"])]}
                 for i, row in enumerate(rows) if all(guard(leaf, program["goal"]) for leaf in row["leaves"])]
    dominates = lambda a, b: all(x <= y for x, y in zip(a["profile"], b["profile"], strict=True)) and \
        any(x < y for x, y in zip(a["profile"], b["profile"], strict=True))
    frontier = [point for point in qualified if not any(dominates(other, point) for other in qualified)]
    cells = [{"left": a, "right": b, "value": dominates(a, b)} for a in qualified for b in qualified]
    return copy.deepcopy({"program": program, "state": state, "horizon": horizon,
        "trees": [row["tree"] for row in rows], "frontier": frontier,
        "table": {"axes": list(range(program["dimensions"])), "catalogue": qualified, "comparisons": cells}})


def const(value):
    return {"const": value}


def reg(index):
    return {"reg": index}


def expr(op, a, b):
    return {"op": op, "left": a, "right": b}


def truth():
    return {"true": True}


def instruction(action, outcome, *, guard_value=None, target=None, updates=(), costs=(1,)):
    return {"action": action, "outcome": outcome, "guard": guard_value or truth(),
        "target": target or {"control": True},
        "updates": [{"register": index, "value": value} for index, value in updates],
        "costs": [const(value) if type(value) is int else value for value in costs]}


def program(instructions, goal, *, owner=None, modes=("additive",)):
    return {"dimensions": len(modes), "modes": list(modes), "owner": owner or const(0),
            "goal": goal, "instructions": instructions}


def tiered_worker(jobs):
    return program([
        instruction(0, 0, updates=[(0, expr("add", reg(0), const(1)))], costs=(7, 1)),
        instruction(1, 1, guard_value=expr("eq", reg(1), const(0)), updates=[(1, const(1))], costs=(10, 4)),
        instruction(2, 2, guard_value=expr("eq", reg(1), const(1)),
                    updates=[(0, expr("add", reg(0), const(1)))], costs=(1, 2)),
    ], expr("le", const(jobs), reg(0)), modes=("additive", "peak"))


def decode_expression(value):
    if type(value) is dict:
        for key in ("const", "reg", "control"):
            if key in value:
                sc.keys(value, (key,))
                if key == "control":
                    sc.demand(sc.boolean(value[key]), "control expression marker must be true")
                else:
                    sc.nat(value[key])
                return copy.deepcopy(value)
    sc.keys(value, ("op", "left", "right"))
    op = sc.string(value["op"])
    left, right = decode_expression(value["left"]), decode_expression(value["right"])
    sc.demand(op in ("add", "mul", "sub", "max"), "unknown expression operation")
    return expr(op, left, right)


def decode_guard(value):
    if type(value) is dict and "true" in value:
        sc.keys(value, ("true",))
        sc.demand(sc.boolean(value["true"]), "truth guard marker must be true")
        return truth()
    sc.keys(value, ("op", "left", "right"))
    op = sc.string(value["op"])
    decoder = decode_guard if op == "and" else decode_expression
    left, right = decoder(value["left"]), decoder(value["right"])
    sc.demand(op in ("eq", "le", "lt", "and"), "unknown guard operation")
    return expr(op, left, right)


def decode_program(value):
    sc.keys(value, ("dimensions", "modes", "owner", "goal", "instructions"))
    dimensions = sc.nat(value["dimensions"])
    modes = [sc.string(m) for m in sc.array(value["modes"])]
    sc.demand(all(m in ("additive", "peak") for m in modes), "unknown resource accumulation mode")
    owner, goal = decode_expression(value["owner"]), decode_guard(value["goal"])
    instructions = []
    for raw in sc.array(value["instructions"]):
        sc.keys(raw, ("action", "outcome", "guard", "target", "updates", "costs"))
        action, outcome = sc.nat(raw["action"]), sc.nat(raw["outcome"])
        condition, target = decode_guard(raw["guard"]), decode_expression(raw["target"])
        updates = []
        for u in sc.array(raw["updates"]):
            sc.keys(u, ("register", "value"))
            updates.append({"register": sc.nat(u["register"]), "value": decode_expression(u["value"])})
        costs = [decode_expression(c) for c in sc.array(raw["costs"])]
        instructions.append({"action": action, "outcome": outcome, "guard": condition,
            "target": target, "updates": updates, "costs": costs})
    ids = [i["outcome"] for i in instructions]
    valid = len(modes) == dimensions and len(ids) == len(set(ids)) and all(
        len(i["costs"]) == dimensions and len(i["updates"]) == len({u["register"] for u in i["updates"]})
        for i in instructions)
    sc.demand(valid, "invalid program dimensions, duplicate outcomes, or duplicate update registers")
    return {"dimensions": dimensions, "modes": modes, "owner": owner, "goal": goal, "instructions": instructions}


def select_prepared(value, preference):
    point = circuit_check.select({"entries": value["frontier"]}, preference)
    if point is None:
        return None
    return copy.deepcopy({"program": value["program"], "horizon": value["horizon"], "state": value["state"],
        "tree": value["trees"][point["id"]], "entry": point})


def selection_json(value):
    return None if value is None else {"remaining_horizon": value["horizon"],
        "original_point": value["entry"], "tree": value["tree"]}


def prepared_json(value):
    return None if value is None else {"horizon": value["horizon"], "policy_count": len(value["trees"]),
        "feasible_count": len(value["table"]["catalogue"]), "matrix_cells": len(value["table"]["comparisons"])}


class Oracle(sc.Oracle):
    def __init__(self):
        self.core, self.recipe = None, []

    def clock(self, request):
        sequence, epoch = sc.nat(sc.field(request, "seq")), sc.nat(sc.field(request, "epoch"))
        sc.demand(sequence == self.core["nextSeq"], "stale or out-of-order sequence")
        sc.demand(epoch == self.core["epoch"], "stale program epoch")

    def observe(self, core, old=None, **extra):
        p, s = core["program"], core["state"]
        goal = guard(s, p["goal"])
        before = work() if old is None else old["work"]
        return copy.deepcopy({"next_seq": core["nextSeq"], "epoch": core["epoch"], "program": p,
            "state": s, "horizon": core["horizon"], "goal": goal,
            "terminal": "goal" if goal else "running" if enabled(p, s) else "deadend",
            "owner": expression(s, p["owner"]),
            "available": [{"action": a, "outcomes": outcomes(p, s, a)} for a in actions(p, s)],
            "prepared": prepared_json(core["prepared"]), "saved": selection_json(core["saved"]),
            "cumulative_work": core["work"], "new_work": {k: core["work"][k] - before[k] for k in WORK}, **extra})

    def commit(self, selected, outcome, observed):
        c, old = self.core, copy.deepcopy(self.core)
        sc.demand(all(selected[k] == c[k] for k in ("program", "state", "horizon")), "selected continuation is stale")
        sc.demand(selected["horizon"] > 0, "selected policy is complete")
        tree = selected["tree"]
        sc.demand("action" in tree, "selected policy has no continuation")
        child = next((b["tree"] for b in tree["branches"] if b["outcome"] == outcome), None)
        sc.demand(child is not None, "outcome is not in the selected policy")
        successor, charged = execute(c["program"], c["state"], tree["action"], outcome)
        sc.keys(observed, ("control", "registers", "accumulated", "charged"))
        actual = {"control": sc.nat(observed["control"]), "registers": sc.naturals(observed["registers"]),
            "accumulated": sc.naturals(observed["accumulated"])}
        measured = sc.naturals(observed["charged"])
        sc.demand(actual == successor, "observed state disagrees with the program interpreter")
        sc.demand(measured == charged, "observed charge disagrees with the declared cost expressions")
        c["state"], c["horizon"] = successor, selected["horizon"] - 1
        c["prepared"] = None
        c["saved"] = copy.deepcopy(selected | {"state": successor, "horizon": c["horizon"], "tree": child})
        c["work"]["committed_steps"] += 1
        c["nextSeq"] += 1
        c["epoch"] += 1
        return self.observe(c, old, execution={"action": tree["action"], "outcome": outcome,
            "charged": charged, "state": successor})

    def transition(self, request):
        op = sc.string(sc.field(request, "op"))
        if op == "start":
            sc.keys(request, ("op", "program", "initial", "horizon"))
            sc.demand(self.core is None, "program session already started")
            p = decode_program(request["program"])
            initial = request["initial"]
            sc.keys(initial, ("control", "registers"))
            state = {"control": sc.nat(initial["control"]), "registers": sc.naturals(initial["registers"]),
                "accumulated": [0] * p["dimensions"]}
            self.core = {"program": p, "state": state, "horizon": sc.nat(request["horizon"]),
                "prepared": None, "saved": None, "work": work(), "nextSeq": 1, "epoch": 0}
            return self.observe(self.core)
        sc.demand(self.core is not None, "program session not started")
        self.clock(request)
        c, old = self.core, copy.deepcopy(self.core)
        if op == "inspect":
            sc.keys(request, ("op", "seq", "epoch"))
            return self.observe(c, old)
        if op == "prepare":
            sc.keys(request, ("op", "seq", "epoch"))
            fresh = c["prepared"] is None
            if fresh:
                c["prepared"] = prepared(c["program"], c["state"], c["horizon"])
                c["work"]["preparations"] += 1
                c["work"]["materialized_policy_roots"] += len(c["prepared"]["trees"])
                c["work"]["dominance_cells"] += len(c["prepared"]["table"]["comparisons"])
            c["saved"] = None
            c["nextSeq"] += 1
            return self.observe(c, old, prepared_new=fresh)
        if op in ("frontier", "tick"):
            sc.keys(request, ("op", "seq", "epoch", "preference", "outcome", "observed") if op == "tick" else
                ("op", "seq", "epoch", "preference"))
            p = c["prepared"]
            sc.demand(p is not None, "frontier preparation required")
            preference = sc.preference(c["program"]["dimensions"], request["preference"])
            selected = select_prepared(p, preference)
            if op == "frontier":
                return self.observe(c, old, frontier={"status": "infeasible" if selected is None else "feasible",
                    "points": p["frontier"], "selected": None if selected is None else selected["entry"],
                    "tree": None if selected is None else selected["tree"],
                    "profile_scope": "coordinatewise worst final accumulated resources; every terminal outcome satisfies goal"})
            sc.demand(selected is not None, "no policy satisfies the goal for every outcome")
            outcome = None if request["outcome"] is None else sc.nat(request["outcome"])
            return self.commit(selected, outcome, request["observed"])
        if op == "continue":
            sc.keys(request, ("op", "seq", "epoch", "outcome", "observed"))
            sc.demand(c["saved"] is not None, "no retained policy")
            outcome = None if request["outcome"] is None else sc.nat(request["outcome"])
            return self.commit(c["saved"], outcome, request["observed"])
        if op == "replan":
            sc.keys(request, ("op", "seq", "epoch", "horizon"))
            c["horizon"] = sc.nat(request["horizon"])
            c["prepared"], c["saved"] = None, None
            c["nextSeq"] += 1
            c["epoch"] += 1
            return self.observe(c, old)
        raise sc.Refused("unknown program operation")

    def _apply(self, request):
        op = sc.string(sc.field(request, "op"))
        if op == "restore":
            sc.keys(request, ("op", "snapshot"))
            sc.demand(self.core is None, "restore requires a fresh program session")
            snapshot = request["snapshot"]
            sc.keys(snapshot, ("schema", "recipe"))
            sc.demand(sc.nat(snapshot["schema"]) == 1, "unknown program snapshot schema")
            recipe = sc.array(snapshot["recipe"])
            for item in recipe:
                name = sc.string(sc.field(item, "op"))
                sc.demand(name not in ("inspect", "frontier", "snapshot", "restore"), "non-mutating or nested replay entry")
                self.transition(item)
            sc.demand(self.core is not None, "empty reconstruction recipe")
            self.recipe = copy.deepcopy(recipe)
            return self.observe(self.core, self.core, restored=True, replayed_requests=len(recipe))
        if op == "snapshot":
            sc.keys(request, ("op", "seq", "epoch"))
            sc.demand(self.core is not None, "program session not started")
            self.clock(request)
            return self.observe(self.core, self.core, snapshot={"schema": 1, "recipe": self.recipe})
        observation = self.transition(request)
        if op not in ("inspect", "frontier"):
            self.recipe.append(copy.deepcopy(request))
        return observation


class Campaign(sc.Campaign):
    def __init__(self, binary, transcript, records, name):
        self.native = online.Native(binary, args=["program"])
        self.oracle = Oracle()
        self.transcript, self.records, self.name = transcript, records, name
        self.prefix, self.lines, self.refusals = [], [], 0

    def execution_request(self, op, *, preference=None, outcome="first"):
        c = self.oracle.core
        selected = select_prepared(c["prepared"], preference) if op == "tick" else c["saved"]
        verify.need(selected is not None and "branches" in selected["tree"], "fixture has no executable policy")
        tree = selected["tree"]
        if outcome == "first":
            outcome = tree["branches"][0]["outcome"]
        state, charged = execute(c["program"], c["state"], tree["action"], outcome)
        return {"op": op, "outcome": outcome, "observed": state | {"charged": charged}} | \
            ({"preference": preference} if op == "tick" else {})

    def perform(self, op, *, preference=None, outcome="first", capture=False):
        return self.exchange(self.execution_request(op, preference=preference, outcome=outcome), capture=capture)


def start(p, horizon, registers=(), control=0):
    return {"op": "start", "program": p, "initial": {"control": control, "registers": list(registers)}, "horizon": horizon}


def linear(*weights):
    return {"kind": "linear", "weights": list(weights)}


def campaigns(binary):
    transcript, records, result = bytearray(), [], {}
    worker = tiered_worker(3)
    with Campaign(binary, transcript, records, "completed-work-changes-the-optimum") as c:
        c.exchange(start(worker, 3, (0, 0)))
        c.exchange({"op": "prepare"})
        short = c.exchange({"op": "frontier", "preference": linear(1, 0)})["frontier"]
        verify.need([p["profile"] for p in short["points"]] == [[21, 1]], "unfinished compiled work counted as cheap success")
        c.exchange({"op": "replan", "horizon": 4})
        c.exchange({"op": "prepare"})
        fast = c.exchange({"op": "frontier", "preference": linear(1, 0)})["frontier"]
        small = c.exchange({"op": "frontier", "preference": linear(0, 1)})["frontier"]
        verify.need(fast["selected"]["profile"] == [13, 4] and fast["tree"]["action"] == 1 and
                    small["selected"]["profile"] == [21, 1] and small["tree"]["action"] == 0,
                    "goal-constrained horizon/parameter change selected wrong implementation")
        warm = c.exchange({"op": "prepare"})
        verify.need(not warm["prepared_new"] and warm["new_work"] == work(), "unchanged program preparation rebuilt policies")
        original = fast["selected"]
        c.perform("tick", preference=linear(1, 0))
        for _ in range(3):
            final = c.perform("continue")
            verify.need(final["saved"]["original_point"] == original and final["new_work"] == work(committed_steps=1),
                        "retained program policy was repriced or reconstructed")
        verify.need(final["goal"] and final["state"]["registers"] == [3, 1] and
                    final["state"]["accumulated"] == [13, 4], "compiled work was not actually completed")
        c.reject({"op": "continue", "outcome": None, "observed": final["state"] | {"charged": [0, 0]}})
        result[c.name] = c.summary() | {"horizon_3_optimum": [21, 1], "horizon_4_time_optimum": [13, 4],
            "horizon_4_peak_optimum": [21, 1], "retained_original_bound": original, "goal_completed": True}

    counter = program([instruction(0, 41, target=expr("add", {"control": True}, const(1)),
        updates=[(0, expr("add", reg(0), const(1)))], costs=(expr("mul", reg(0), reg(0)), expr("add", reg(0), const(1))))],
        expr("le", const(1_000_002), reg(0)), modes=("additive", "peak"))
    with Campaign(binary, transcript, records, "unbounded-state-and-state-dependent-cost") as c:
        c.exchange(start(counter, 2, (1_000_000,), 17))
        c.exchange({"op": "prepare"})
        selected = c.exchange({"op": "frontier", "preference": linear(1, 1)})["frontier"]["selected"]
        verify.need(selected["profile"] == [2_000_002_000_001, 1_000_002], "data-dependent charge expression changed")
        c.perform("tick", preference=linear(1, 1))
        final = c.perform("continue")
        verify.need(final["state"]["control"] == 19 and final["state"]["registers"] == [1_000_002] and final["goal"],
                    "unbounded control/register transition did not execute")
        result[c.name] = c.summary() | {"global_state_space_enumerated": False, "explored_policy_roots": 1}

    simultaneous = program([instruction(8, 88, target=expr("add", {"control": True}, const(1)),
        updates=[(0, reg(1)), (1, reg(0)), (4, expr("max", reg(8), reg(1)))],
        costs=(expr("sub", reg(0), reg(1)), expr("mul", reg(0), reg(1))))],
        expr("and", expr("eq", {"control": True}, const(1)), expr("eq", reg(4), const(5))), modes=("additive", "peak"))
    with Campaign(binary, transcript, records, "simultaneous-update-and-register-growth") as c:
        c.exchange(start(simultaneous, 1, (3, 5)))
        c.exchange({"op": "prepare"})
        final = c.perform("tick", preference=linear(1, 1), capture=True)
        verify.need(final["state"] == {"control": 1, "registers": [5, 3, 0, 0, 5], "accumulated": [0, 15]},
                    "updates were sequential or missing registers were not zero")
        result[c.name] = c.summary()

    goal = expr("eq", reg(0), const(1))
    bad = program([instruction(0, 10, updates=[(0, const(1))], costs=(2,)),
                   instruction(1, 11, updates=[(0, const(0))], costs=(0,))], goal, owner=const(1))
    good = copy.deepcopy(bad)
    good["instructions"][1]["updates"][0]["value"] = const(1)
    good["instructions"][1]["costs"] = [const(7)]
    with Campaign(binary, transcript, records, "every-adversarial-outcome-must-complete") as c:
        c.exchange(start(bad, 1, (0,)))
        c.exchange({"op": "prepare"}, capture=True)
        response = c.exchange({"op": "frontier", "preference": linear(1)}, capture=True)
        verify.need(response["frontier"]["status"] == "infeasible" and not response["frontier"]["points"],
                    "existential success was substituted for universal goal success")
        c.reject({"op": "tick", "preference": linear(1), "outcome": 10,
            "observed": {"control": 0, "registers": [1], "accumulated": [2], "charged": [2]}}, capture=True)
        result[c.name] = c.summary()
    for outcome in (10, 11):
        with Campaign(binary, transcript, records, "adversarial-completion-" + str(outcome)) as c:
            c.exchange(start(good, 1, (0,)))
            c.exchange({"op": "prepare"})
            f = c.exchange({"op": "frontier", "preference": linear(1)})["frontier"]
            verify.need(f["selected"]["profile"] == [7] and len(f["tree"]["branches"]) == 2, "adversarial worst goal bound wrong")
            c.perform("tick", preference=linear(1), outcome=outcome, capture=outcome == 11)
            result[c.name] = c.summary()

    envelope = program([
        instruction(0, 0, updates=[(0, const(1))], costs=(0, 10)),
        instruction(0, 1, updates=[(0, const(1))], costs=(10, 0)),
        instruction(1, 2, updates=[(0, const(1))], costs=(6, 6)),
    ], goal, modes=("additive", "peak"))
    with Campaign(binary, transcript, records, "robust-envelope-versus-weighted-path") as c:
        c.exchange(start(envelope, 1, (0,)))
        c.exchange({"op": "prepare"}, capture=True)
        f = c.exchange({"op": "frontier", "preference": linear(1, 1)})["frontier"]
        verify.need(f["selected"]["profile"] == [6, 6] and f["tree"]["action"] == 1,
                    "max weighted path was substituted for the declared robust-profile objective")
        c.perform("tick", preference=linear(1, 1))
        result[c.name] = c.summary() | {"branch_robust_profile": [10, 10], "branch_max_weighted_path": 10,
            "selected_robust_profile": [6, 6], "selected_robust_weighted_objective": 12}

    with Campaign(binary, transcript, records, "replan-preserves-incurred-work-and-resources") as c:
        c.exchange(start(worker, 4, (0, 0)))
        c.exchange({"op": "prepare"})
        first = c.perform("tick", preference=linear(1, 0))
        verify.need(first["state"] == {"control": 0, "registers": [0, 1], "accumulated": [10, 4]},
                    "setup receipt does not contain incurred cost/state")
        changed = c.exchange({"op": "replan", "horizon": 2})
        verify.need(changed["state"] == first["state"] and changed["prepared"] is None and changed["saved"] is None,
                    "replanning reset incurred costs or retained an obsolete policy")
        c.exchange({"op": "prepare"})
        f = c.exchange({"op": "frontier", "preference": linear(1, 0)})["frontier"]
        verify.need(f["status"] == "infeasible", "replanning ignored unfinished job count")
        c.exchange({"op": "replan", "horizon": 3})
        c.exchange({"op": "prepare"})
        f = c.exchange({"op": "frontier", "preference": linear(1, 0)})["frontier"]
        verify.need(f["selected"]["profile"] == [13, 4], "replanned profile omitted sunk additive/peak resources")
        c.perform("tick", preference=linear(1, 0))
        fresh = c.exchange({"op": "prepare"})
        verify.need(fresh["saved"] is None and fresh["prepared_new"], "explicit preparation failed to replace old continuation")
        c.perform("tick", preference=linear(1, 0))
        final = c.perform("continue")
        verify.need(final["goal"] and final["state"]["accumulated"] == [13, 4], "replanned completion lost cumulative ledger")
        result[c.name] = c.summary()

    grouped = copy.deepcopy(bad)
    grouped["owner"] = const(0)
    grouped["instructions"][1]["action"] = 0
    grouped["instructions"].append(instruction(2, 12, updates=[(0, const(1))], costs=(9,)))
    with Campaign(binary, transcript, records, "controlled-action-nondeterminism") as c:
        c.exchange(start(grouped, 1, (0,)))
        c.exchange({"op": "prepare"})
        f = c.exchange({"op": "frontier", "preference": linear(1)})["frontier"]
        verify.need(f["selected"]["profile"] == [9] and f["tree"]["action"] == 2, "controlled branch quantifier changed")
        c.perform("tick", preference=linear(1))
        result[c.name] = c.summary()

    dynamic = program([
        instruction(2, 22, guard_value=expr("eq", reg(0), const(0)), updates=[(0, const(1)), (1, const(1))], costs=(1,)),
        instruction(3, 23, guard_value=expr("eq", reg(0), const(1)), updates=[(0, const(2))], costs=(2,)),
        instruction(4, 24, guard_value=expr("eq", reg(0), const(1)), updates=[(0, const(2))], costs=(8,)),
    ], expr("eq", reg(0), const(2)), owner=reg(1))
    with Campaign(binary, transcript, records, "state-dependent-ownership") as c:
        c.exchange(start(dynamic, 2, (0, 0)))
        c.exchange({"op": "prepare"})
        f = c.exchange({"op": "frontier", "preference": linear(1)})["frontier"]
        verify.need(f["selected"]["profile"] == [9], "future adversarial owner was treated as controller")
        changed = c.perform("tick", preference=linear(1))
        verify.need(changed["owner"] == 1 and changed["available"] == [{"action": None, "outcomes": [23, 24]}],
                    "dynamic owner did not change action admission")
        c.perform("continue", outcome=24)
        result[c.name] = c.summary()

    points = [[0, 5], [3, 3], [5, 0], [3, 3]]
    alternatives = program([instruction(i, i, updates=[(0, const(1))], costs=cost)
        for i, cost in enumerate(points)], goal, modes=("additive", "peak"))
    with Campaign(binary, transcript, records, "complete-pareto-identities-and-parameters") as c:
        c.exchange(start(alternatives, 1, (0,)))
        c.exchange({"op": "prepare"}, capture=True)
        all_points = c.exchange({"op": "frontier", "preference": linear(1, 1)})["frontier"]["points"]
        verify.need([p["profile"] for p in all_points] == points, "unsupported or tied Pareto identity was discarded")
        for point in all_points:
            answer = c.exchange({"op": "frontier", "preference": circuit_check.aspiration(point)}, capture=point["id"] == 3)
            verify.need(answer["frontier"]["selected"] == point and answer["new_work"] == work(),
                        "parameter query failed complete identity coverage or enumerated new policies")
        result[c.name] = c.summary() | {"all_frontier_identities_selected": 4}

    for done, horizon, dimensions in ((True, 2, 1), (False, 2, 1), (True, 0, 0), (False, 0, 0)):
        terminal_program = program([instruction(0, 0, updates=[(0, const(8))], costs=(99,))] if done and dimensions else [],
            truth() if done else expr("eq", const(0), const(1)), modes=("additive",) if dimensions else ())
        with Campaign(binary, transcript, records, f"terminal-goal-{done}-horizon-{horizon}-dimensions-{dimensions}") as c:
            c.exchange(start(terminal_program, horizon))
            c.exchange({"op": "prepare"})
            f = c.exchange({"op": "frontier", "preference": linear(*([1]*dimensions))})["frontier"]
            verify.need((f["selected"] is not None) == done, "goal/deadend/zero-horizon feasibility conflated")
            if done and horizon:
                c.perform("tick", preference=linear(1))
                final = c.perform("continue")
                verify.need(final["state"]["accumulated"] == [0] and final["state"]["registers"] == [],
                            "goal absorption executed a live instruction")
            result[c.name] = c.summary()

    tiny = tiered_worker(1)
    with Campaign(binary, transcript, records, "observed-outcome-and-retained-goal") as c:
        c.exchange(start(tiny, 2, (0, 0)))
        c.exchange({"op": "prepare"})
        request = c.execution_request("tick", preference=linear(0, 1))
        for key in ("control", "registers", "accumulated", "charged"):
            wrong = copy.deepcopy(request)
            if key == "control":
                wrong["observed"][key] += 1
            else:
                wrong["observed"][key][0] += 1
            c.reject(wrong, capture=key == "charged")
        unavailable = copy.deepcopy(request)
        unavailable["outcome"] = None
        c.reject(unavailable)
        c.exchange(request, capture=True)
        snapshot = c.exchange({"op": "snapshot"})["snapshot"]
        suffix = [{"op": "inspect"}, c.execution_request("continue"), {"op": "snapshot"}]
        lines = []
        for r in suffix:
            c.exchange(r)
            lines.append(c.native.last_line)
        with Campaign(binary, transcript, records, "retained-program-reconstruction") as other:
            other.exchange({"op": "restore", "snapshot": snapshot}, capture=True)
            replayed = []
            for r in suffix:
                other.exchange(r)
                replayed.append(other.native.last_line)
            verify.need(b"".join(lines) == b"".join(replayed), "program reconstruction changed retained execution bytes")
        result[c.name] = c.summary() | {"suffix_byte_exact": True, "reconstructed_original_goal_and_bound": True,
            "suffix_sha256": hashlib.sha256(b"".join(lines)).hexdigest()}

    with Campaign(binary, transcript, records, "invalidation-and-fail-closed-decoding") as c:
        invalid = start(tiny, 2, (0, 0))
        mutations = []
        for mode in ("duplicate-outcome", "duplicate-register", "wrong-cost-width", "wrong-modes", "false-marker", "unknown-expression", "initial-cost"):
            wrong = copy.deepcopy(invalid)
            p = wrong["program"]
            if mode == "duplicate-outcome": p["instructions"][1]["outcome"] = 0
            elif mode == "duplicate-register": p["instructions"][0]["updates"] *= 2
            elif mode == "wrong-cost-width": p["instructions"][0]["costs"].pop()
            elif mode == "wrong-modes": p["modes"][0] = "minimum"
            elif mode == "false-marker": p["instructions"][0]["guard"] = {"true": False}
            elif mode == "unknown-expression": p["owner"] = expr("divide", const(1), const(1))
            else: wrong["initial"]["accumulated"] = [0, 0]
            mutations.append(wrong)
        for wrong in mutations:
            c.reject(wrong)
        c.exchange(invalid)
        c.reject({"op": "frontier", "preference": linear(1, 1)})
        c.exchange({"op": "prepare"})
        c.reject({"op": "frontier", "preference": linear(1)})
        c.reject({"op": "prepare", "seq": 0})
        c.reject({"op": "prepare", "epoch": 2})
        c.exchange({"op": "replan", "horizon": 2})
        c.reject({"op": "frontier", "preference": linear(1, 1)})
        c.reject({"op": "continue", "outcome": None, "observed": {}})
        c.exchange({"op": "replan", "horizon": 0})
        c.exchange({"op": "prepare"})
        f = c.exchange({"op": "frontier", "preference": linear(1, 1)})["frontier"]
        verify.need(f["status"] == "infeasible", "new horizon reused obsolete completion certificate")
        result[c.name] = c.summary()

    with Campaign(binary, transcript, records, "program-reconstruction-refusals") as c:
        c.reject({"op": "restore", "snapshot": {"schema": 2, "recipe": []}})
        c.reject({"op": "restore", "snapshot": {"schema": 1, "recipe": []}})
        wrong = copy.deepcopy(snapshot)
        wrong["recipe"][-1]["observed"]["charged"][0] += 1
        c.reject({"op": "restore", "snapshot": wrong})
        wrong = copy.deepcopy(snapshot)
        wrong["recipe"].append({"op": "inspect"})
        c.reject({"op": "restore", "snapshot": wrong})
        c.exchange({"op": "restore", "snapshot": snapshot})
        c.reject({"op": "restore", "snapshot": snapshot})
        result[c.name] = c.summary()

    result["scope"] = {"semantics": "unbounded natural control and growable registers, finite guarded instruction program, explicit requested horizon",
        "goal": "every terminal outcome of the complete contingent policy satisfies the declared predicate",
        "observations": "supplied state and charge must exactly equal interpreter results before a state is committed",
        "optimization": "complete goal-feasible coordinatewise robust Pareto frontier with all equal-profile identities",
        "parameters": "nonnegative linear weights or signed aspiration targets with nonnegative scales and preferred identity",
        "incremental": "prepared tables reused for parameters, retained child policy committed without new enumeration, exact replay",
        "measurements": "caller-supplied exact outcome validation; no authenticated sensor or physical cost calibration claim",
        "limits": "finite horizon and finite branching; no probability distribution, continuous dynamics, unbounded-horizon optimality, or universal program equivalence decision"}
    return result, bytes(transcript), records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hma-program-") as directory:
            temporary = Path(directory)
            build = args.lean_dir or temporary / "proof"
            if args.lean_dir is None:
                reasoning.cold_build(build, args.lean, ["program"])
            binary = Path(os.environ["HMA_REASONING_BINARY"]) if os.environ.get("HMA_REASONING_BINARY") else \
                reasoning.build_binary(build, args.lean, temporary / "native", ["program"])
            first, first_bytes, records = campaigns(binary)
            second, second_bytes, _ = campaigns(binary)
            verify.need(verify.canonical(first) == verify.canonical(second) and first_bytes == second_bytes,
                        "guarded-program campaigns were not byte-exact across two complete runs")
            import program_certificates
            kernel = program_certificates.check(records, build, args.lean, temporary / "receipts")
            circuit_check.trailing_output_control()
            wrong = copy.deepcopy(records[0]["reply"])
            wrong["observation"]["next_seq"] = True
            try:
                sc.agree(wrong, records[0]["reply"], "Boolean-integer program receipt control")
            except verify.Rejected:
                pass
            else:
                raise verify.Rejected("Boolean replaced integer in program receipt")
            report = {"schema": 1, "status": "PASS", "campaigns": first, "scenario_groups": len(first)-1,
                "native_byte_exact": True, "native_sha256": hashlib.sha256(first_bytes).hexdigest(),
                "native_responses_per_run": len(first_bytes.splitlines()), "kernel_receipts": kernel,
                "native_trailing_output_rejected": True, "typed_observation_corruption_rejected": True,
                "typed_recorded_report_comparison": True}
            destination = ROOT / "solver/results/program.json"
            if args.record:
                destination.write_text(verify.canonical(report))
            else:
                verify.need(verify.canonical(verify.read_json(destination)) == verify.canonical(report), "recorded program validation differs")
            print("PROGRAM PASS: unbounded state interpreter, complete goal-feasible policies, cached parametric Pareto queries, "
                  "observed-outcome validation, retained goal/resource guarantees, actual native kernel receipts, byte-exact replay")
            print(verify.canonical(report), end="")
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print("PROGRAM REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
