#!/usr/bin/env python3
"""Independent whole-policy oracle and real native/Node symbolic protocol checks.

The oracle retains ordered trees and actual terminal vectors. It does not use
the implementation's histogram, product-count, or mixed-radix rank algorithms.
Large cases use closed recurrences, with their small counterparts exhaustively
checked. All receipts describe executed requests; --record only promotes a
complete successful run, including the native kernel-certificate checks.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

import adaptive_check as ac
import online
import program_check as pc
import reasoning
import systems_check as sc
import verify

ROOT = Path(__file__).resolve().parents[1]
TRUE = {"op": "true"}
FALSE = {"op": "false"}
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def need(condition, message):
    verify.need(condition, "symbolic: " + message)


def digest(value):
    return hashlib.sha256(verify.canonical(value).encode()).hexdigest()


def exact(left, right, label):
    need(verify.canonical(left) == verify.canonical(right), label)


class Node(online.Native):
    """Reuse the bounded, backpressure-safe process transport, with Node's schema."""

    def __init__(self, transcript):
        executable = shutil.which("node")
        need(executable is not None, "Node executable is required")
        super().__init__(Path(executable), args=[str(ROOT / "solver/symbolic_cli.cjs")])
        self.transcript = transcript

    def raw(self, payload):
        need(not self.broken and not self._closed and not self._pending,
             "unexpected output or closed Node session")
        try:
            line = self._exchange_line(payload)
            self.last_line = line
            self.transcript.extend(line)
            self.output_digest.update(line)
            self.response_count += 1
            message = online.load_line(line)
            need(type(message) is dict and type(message.get("ok")) is bool,
                 "malformed Node response")
            verify.obj(message, {"ok", "result"} if message["ok"] else {"ok", "error"},
                       "Node response")
            if not message["ok"]:
                need(type(message["error"]) is str, "malformed Node refusal")
            return message
        except (OSError, ValueError):
            self._abort()
            raise

    def exchange(self, request):
        return self.raw(verify.canonical(request).encode())

    def ask(self, operation, **fields):
        result = self.exchange({"op": operation, **fields})
        need(result["ok"], "Node refused " + operation + ": " + result.get("error", ""))
        return result["result"]

    def reject(self, request):
        result = self.exchange(request)
        need(not result["ok"], "Node accepted malformed request")
        return result["error"]


def lazy(result, label):
    work = result["work"]
    for field in ("histograms", "products", "comparisons", "profile_cells"):
        need(work[field] == 0, label + " performed eager " + field)


def explicit(model, state, horizon):
    """Enumerate full ordered policies, preserving goal-failed identities."""
    node = model["states"][state]
    if horizon == 0:
        terminal = node["terminal"]
        return [{"state": state, "horizon": 0, "action": None, "after": [],
                 "leaves": [None if terminal is None else tuple(map(int, terminal))]}]
    rows = []
    for action in node["actions"]:
        outcomes = action["outcomes"]
        suffixes = [explicit(model, outcome["next"], horizon - 1) for outcome in outcomes]
        for children in itertools.product(*suffixes):
            rows.append({"state": state, "horizon": horizon, "action": action["id"],
                         "after": [(outcome["id"], child)
                                   for outcome, child in zip(outcomes, children, strict=True)],
                         "leaves": [leaf for child in children for leaf in child["leaves"]]})
            need(len(rows) <= 4096, "explicit oracle case exceeded its declared bound")
    return rows


def terminal_matches(value, predicate):
    op = predicate["op"]
    if op in ("true", "false"):
        return op == "true"
    if op == "caps":
        return all(bound is None or x <= int(bound)
                   for x, bound in zip(value, predicate["values"], strict=True))
    if op == "linear":
        return sum(x * int(w) for x, w in zip(value, predicate["weights"], strict=True)) <= int(predicate["bound"])
    if op == "and":
        return all(terminal_matches(value, arg) for arg in predicate["args"])
    if op == "or":
        return any(terminal_matches(value, arg) for arg in predicate["args"])
    if op == "not":
        return not terminal_matches(value, predicate["arg"])
    raise AssertionError("oracle predicate")


def qualified(row, predicate):
    return all(value is not None and terminal_matches(value, predicate) for value in row["leaves"])


def scores(rows, predicate, weights):
    return [max(sum(x * w for x, w in zip(value, weights, strict=True)) for value in row["leaves"])
            if qualified(row, predicate) else None for row in rows]


def follow_matches(node, got, want, cache):
    exact([got["state"], got["horizon"], got["action"]],
          [want["state"], want["horizon"], want["action"]], "ordered policy root differs")
    need("profile" not in got and "frontier" not in got, "lazy inspection materialized a profile")
    need(len(got["after"]) == len(want["after"]), "outcome arity differs")
    for reference, (outcome, child) in zip(got["after"], want["after"], strict=True):
        exact(reference["outcome"], outcome, "ordered outcome label differs")
        key = reference["version"], reference["id"]
        if key not in cache:
            cache[key] = node.ask("follow", version=key[0], id=key[1])
        follow_matches(node, cache[key], child, cache)


def fixture_states(terminals, menus):
    return {"dimensions": len(next(value for value in terminals if value is not None)),
            "states": [{"terminal": terminal, "actions": actions}
                       for terminal, actions in zip(terminals, menus, strict=True)]}


def action(identity, *children):
    return {"id": identity, "outcomes": [{"id": i, "next": child} for i, child in enumerate(children)]}


def diagonal(dimensions):
    """2^d coordinate profiles but one scalar value and 2d+2 structural nodes."""
    d = dimensions
    zero = [0] * (d + 1)
    states = [{"terminal": zero, "actions": [action("fan", *range(1, d + 1))]}]
    for i in range(d):
        states.append({"terminal": zero, "actions": [action("unique", d + 2 + i), action("shared", d + 1)]})
    for i in range(d + 1):
        terminal = [0] * (d + 1)
        terminal[i] = 1
        index = len(states)
        states.append({"terminal": terminal, "actions": [action("stop", index)]})
    return {"dimensions": d + 1, "states": states}


def correlated():
    good = [action(0, 0, 1), action(1, 0, 1), action(2, 2, 2)]
    bad = [action(i, 2, 2) for i in range(3)]
    return fixture_states([[0, 10], [10, 0], [6, 6]], [good, good, bad])


def predicates(d, rng):
    caps = {"op": "caps", "values": [rng.choice([None, 2, 5, 8]) for _ in range(d)]}
    linear = {"op": "linear", "weights": [rng.randrange(4) for _ in range(d)], "bound": rng.randrange(25)}
    edge = {"op": "caps", "values": [0] + [None] * (d - 1)}
    return [TRUE, FALSE, caps, linear, {"op": "not", "arg": caps},
            {"op": "or", "args": [edge, linear]}, {"op": "and", "args": [caps, linear]},
            {"op": "not", "arg": FALSE}, {"op": "and", "args": []}, {"op": "or", "args": []}]


def check_explicit(node, model, state, horizon, queries, weights, totals):
    built = node.ask("compile", model=model, state=state, horizon=horizon)
    lazy(built, "compile")
    rows = explicit(model, state, horizon)
    version = built["version"]
    need(built["policies"] == str(len(rows)), "whole catalogue count differs")
    need(built["feasible"] == str(sum(qualified(row, TRUE) for row in rows)), "base goal count differs")
    cache = {}
    for rank, row in enumerate(rows):
        got = node.ask("follow", version=version, id=str(rank))
        follow_matches(node, got, row, cache)
        totals["identities"] += 1
    for predicate in queries:
        eligible = [rank for rank, row in enumerate(rows) if qualified(row, predicate)]
        family = node.ask("qualify", version=version, predicate=predicate)
        lazy(family, "family count")
        need(family["work"]["rank_nodes"] == 0 and "first" not in family, "count query performed rank selection")
        need(family["count"] == str(len(eligible)), "predicate family count differs")
        bounds = node.ask("qualify", version=version, predicate=predicate, bounds=True)
        exact([bounds["first"], bounds["last"]],
              [str(eligible[0]), str(eligible[-1])] if eligible else [None, None], "family boundary IDs differ")
        for rank in range(len(rows)):
            inverse = node.ask("rank_qualified", version=version, predicate=predicate, id=str(rank))
            lazy(inverse, "family inverse")
            ordinal = eligible.index(rank) if rank in eligible else None
            exact([inverse["id"], inverse["qualified"], inverse["ordinal"], inverse["count"]],
                  [str(rank), ordinal is not None, None if ordinal is None else str(ordinal), str(len(eligible))],
                  "family inverse rank differs")
            totals["inverse_ranks"] += 1
        for ordinal, rank in enumerate(eligible):
            chosen = node.ask("select_qualified", version=version, predicate=predicate, ordinal=str(ordinal))
            lazy(chosen, "family selection")
            need(chosen["id"] == str(rank) and chosen["ordinal"] == str(ordinal), "selection renumbered catalogue IDs")
            follow_matches(node, chosen, rows[rank], cache)
            totals["selections"] += 1
        values = scores(rows, predicate, weights)
        valid_scores = [value for value in values if value is not None]
        best = min(valid_scores) if valid_scores else None
        winners = [i for i, value in enumerate(values) if value == best] if best is not None else []
        optimal = node.ask("optimal", version=version, predicate=predicate, weights=weights)
        if not winners:
            need(optimal is None, "goal-infeasible optimization returned a policy")
        else:
            lazy(optimal, "scalar optimization")
            exact([optimal["score"], optimal["optimal_identities"], optimal["first"], optimal["policy"]["id"]],
                  [str(best), str(len(winners)), str(winners[0]), str(winners[0])], "global scalar optimum/ties differ")
            for ordinal, rank in enumerate(winners):
                chosen = node.ask("optimal", version=version, predicate=predicate, weights=weights, ordinal=str(ordinal))
                need(chosen["policy"]["id"] == str(rank), "optimal family omitted a tied original identity")
                totals["optimal_selections"] += 1
            preferred = node.ask("optimal", version=version, predicate=predicate, weights=weights, preferred=str(winners[-1]))
            need(preferred["preferred_honored"] and preferred["policy"]["id"] == str(winners[-1]), "optimal preferred tie lost")
            losers = [i for i in range(len(rows)) if i not in winners]
            if losers:
                fallback = node.ask("optimal", version=version, predicate=predicate, weights=weights, preferred=str(losers[-1]))
                need(not fallback["preferred_honored"] and fallback["policy"]["id"] == str(winners[0]), "nonoptimal preferred ID bypassed qualification")
        totals["predicate_families"] += 1
    need(not node.ask("structure", version=version)["profile_materialized"], "lazy queries populated coordinate histogram")
    totals["cases"] += 1
    return built


def node_campaigns():
    transcript = bytearray()
    report = {"explicit": {"cases": 0, "identities": 0, "predicate_families": 0,
                           "inverse_ranks": 0, "selections": 0, "optimal_selections": 0}}
    rng = random.Random(0xC710A6)
    with Node(transcript) as node:
        directed = [
            (correlated(), 0, 2), (diagonal(4), 0, 2),
            (fixture_states([[0, 0]], [[action(0, 0, 0), action("0", 0, 0)]]), 0, 3),
            (fixture_states([[0], [1], [2], [10]],
                            [[action("root", 1, 3)], [action("low", 1), action("masked", 2)],
                             [action("loop", 2)], [action("loop", 3)]]), 0, 2),
            (fixture_states([[0], None, [4]],
                            [[action("bad", 1), action("good", 2), action("also-good", 2)],
                             [action("loop", 1)], [action("loop", 2)]]), 0, 2),
        ]
        for sample in range(16):
            d, size, horizon = rng.randint(1, 3), rng.randint(1, 4), 3 if sample < 8 else rng.randint(0, 3)
            model = {"dimensions": d, "states": []}
            for state in range(size):
                terminal = None if rng.randrange(6) == 0 else [rng.randrange(9) for _ in range(d)]
                menus = [action("action-" + str(i), *[rng.randrange(size) for _ in range(2 if sample < 8 else rng.randint(1, 2))])
                         for i in range(2 if sample < 8 else rng.randint(1, 2))]
                model["states"].append({"terminal": terminal, "actions": menus})
            directed.append((model, rng.randrange(size), horizon))
        for model, state, horizon in directed:
            d = model["dimensions"]
            check_explicit(node, model, state, horizon, predicates(d, rng), [rng.randrange(4) for _ in range(d)], report["explicit"])

        # Universal terminal disjunction differs from a union of universally qualified families.
        trade = fixture_states([[0, 0], [0, 10], [10, 0]],
                               [[action("trade", 1, 2)], [action("loop", 1)], [action("loop", 2)]])
        root = node.ask("compile", model=trade, state=0, horizon=1)["version"]
        left, right = {"op": "caps", "values": [0, None]}, {"op": "caps", "values": [None, 0]}
        counts = [node.ask("qualify", version=root, predicate=p)["count"]
                  for p in [left, right, {"op": "or", "args": [left, right]}]]
        exact(counts, ["0", "0", "1"], "terminal disjunction was replaced by family union")
        report["universal_terminal_disjunction"] = counts

        # The old eager projection is measured only on a bounded witness.
        baseline = node.ask("prepare", model=diagonal(12), state=0, horizon=2)
        need(len(baseline["profiles"]) == 4096 and baseline["policies"] == "4096", "eager witness differs")
        report["coordinate_baseline_d12"] = {"policies": baseline["policies"], "profiles": len(baseline["profiles"]),
                                               "work": baseline["work"]}
    # Fresh process ensures large-case receipts cannot inherit precomputed histograms.
    with Node(transcript) as node:
        d28 = node.ask("compile", model=diagonal(28), state=0, horizon=2)
        opt = node.ask("optimal", version=d28["version"], weights=[1] * 29, ordinal=str((1 << 28) - 1))
        for value in (d28, opt):
            lazy(value, "diagonal d28")
        need(d28["work"]["built"] == 58 and d28["policies"] == str(1 << 28), "d28 structure/count differs")
        exact([opt["score"], opt["optimal_identities"], opt["first"], opt["policy"]["id"]],
              ["1", str(1 << 28), "0", str((1 << 28) - 1)], "d28 scalar family differs")
        report["diagonal_d28"] = {"policies": d28["policies"], "optimal_identities": opt["optimal_identities"],
                                  "structural_versions": d28["work"]["built"], "compile_work": d28["work"],
                                  "optimal_work": opt["work"], "chosen_id": opt["policy"]["id"]}

        binary = fixture_states([[0, 0]], [[action(0, 0, 0), action(1, 0, 0)]])
        b = node.ask("compile", model=binary, state=0, horizon=16)
        count = 1 << 65535
        need(b["policies"] == str(count) and b["work"]["built"] == 17, "binary h16 recurrence differs")
        for rank in [0, count // 2, count - 1]:
            selected = node.ask("select_qualified", version=b["version"], ordinal=str(rank))
            inverse = node.ask("rank_qualified", version=b["version"], id=str(rank))
            need(selected["id"] == inverse["ordinal"] == str(rank), "binary large decimal rank roundtrip differs")
            lazy(selected, "binary h16")
        report["binary_h16"] = {"policy_count_bits": count.bit_length(), "policy_count_decimal_digits": len(str(count)),
                                "policy_count_sha256": hashlib.sha256(str(count).encode()).hexdigest(),
                                "structural_versions": b["work"]["built"], "compile_work": b["work"], "rank_roundtrips": 3}

        c = node.ask("compile", model=correlated(), state=0, horizon=16)
        total, accepted = 3 ** 65535, 1 << 65535
        need(c["policies"] == str(total) and c["work"]["built"] == 49, "correlated h16 recurrence differs")
        pred = {"op": "linear", "weights": [1, 1], "bound": 10}
        family = node.ask("qualify", version=c["version"], predicate=pred)
        need(family["count"] == str(accepted) and family["work"]["rank_nodes"] == 0, "correlated h16 family differs")
        opt = node.ask("optimal", version=c["version"], weights=[1, 1], ordinal=str(accepted - 1))
        exact([opt["score"], opt["optimal_identities"], opt["first"]], ["10", str(accepted), "0"], "correlation was lost")
        for ordinal in [0, accepted // 2, accepted - 1]:
            selected = node.ask("select_qualified", version=c["version"], predicate=pred, ordinal=str(ordinal))
            inverse = node.ask("rank_qualified", version=c["version"], predicate=pred, id=selected["id"])
            need(inverse["qualified"] and inverse["ordinal"] == str(ordinal), "correlated global-rank inverse differs")
            lazy(selected, "correlated h16 selection")
        for value in (c, family, opt):
            lazy(value, "correlated h16")
        need(not node.ask("structure", version=c["version"])["profile_materialized"], "stress query built histogram")
        report["correlated_h16"] = {"total_power": {"base": 3, "exponent": 65535},
            "optimal_power": {"base": 2, "exponent": 65535}, "total_count_bits": total.bit_length(),
            "total_count_decimal_digits": len(str(total)), "total_count_sha256": hashlib.sha256(str(total).encode()).hexdigest(),
            "optimal_count_sha256": hashlib.sha256(str(accepted).encode()).hexdigest(), "score": opt["score"],
            "structural_versions": c["work"]["built"], "compile_work": c["work"], "family_work": family["work"],
            "optimal_work": opt["work"], "rank_roundtrips": 3, "last_global_rank_sha256": hashlib.sha256(opt["policy"]["id"].encode()).hexdigest()}

        old = node.ask("compile", model=diagonal(3), state=0, horizon=2)
        edited = diagonal(3)
        edited["states"][-1]["terminal"] = [7, 0, 0, 0]
        new = node.ask("compile", model=edited, state=0, horizon=2)
        restored = node.ask("compile", model=diagonal(3), state=0, horizon=2)
        need(old["version"] != new["version"] and restored["version"] == old["version"] and restored["work"]["built"] == 0,
             "semantic edit/rollback archive differs")
        before = node.ask("structure", version=old["version"])
        failures = [
            {"op": "compile", "model": binary, "state": 0, "horizon": 21},
            {"op": "follow", "version": before["archive"] + 1, "id": "0"},
            {"op": "follow", "version": old["version"], "id": str(1 << 64)},
            {"op": "select_qualified", "version": old["version"], "ordinal": "8"},
            {"op": "optimal", "version": old["version"], "weights": [1], "ordinal": "0"},
            {"op": "optimal", "version": old["version"], "weights": [1] * 4, "ordinal": "0", "preferred": "0"},
            {"op": "qualify", "version": old["version"], "predicate": {"op": "not", "arg": TRUE, "extra": 0}},
            {"op": "qualify", "version": old["version"], "bounds": 1},
            {"op": "compile_dag", "projection": {"schema": 1, "dimensions": 1, "root": 0, "horizon": 1,
                "nodes": [{"horizon": 1, "terminal": None, "actions": [action("self", 0)]}]}},
        ]
        for invalid in [True, -1, 1.5, 9007199254740992, "01", "-1", "1.0", "1e2"]:
            failures.append({"op": "follow", "version": old["version"], "id": invalid})
        reasons = [node.reject(request) for request in failures]
        for raw in [b'{"op":"structure","op":"summary","version":0}\n',
                    b'{"op":"structure","\\u006fp":"summary","version":0}\n',
                    b'{"op":"structure","version":0,"extra":1}\n',
                    b'{"op":"follow","version":0,"id":-0}\n',
                    b'{"op":"follow","version":0,"id":0e0}\n',
                    b'{"op":"follow","version":0,"id":0.0}\n', b'{}\n', b'null\n', b'\n']:
            need(not node.raw(raw)["ok"], "malformed raw JSON was accepted")
        exact(node.ask("structure", version=old["version"]), before, "refusal changed published archive")
        huge = 1 << 80
        exact_model = fixture_states([[str(huge), "1"]], [[action("only", 0)]])
        big = node.ask("compile", model=exact_model, state=0, horizon=0)
        value = node.ask("optimal", version=big["version"], weights=[str(huge), "1"])
        need(value["score"] == str(huge * huge + 1), "decimal resources/weights were rounded")
        report["controls"] = {"request_refusals": len(failures), "raw_json_refusals": 9,
                              "refusal_reasons_sha256": digest(reasons), "refusal_archive_atomic": True,
                              "old_version_retained": True, "exact_rollback_reuses_version": True,
                              "resource_weight_product_bits": (huge * huge + 1).bit_length()}
    report["responses"] = len(transcript.splitlines())
    report["response_bytes"] = len(transcript)
    return report, bytes(transcript)


def program_diagonal(d):
    control = {"control": True}
    is_root = pc.expr("eq", control, pc.const(0))
    is_child = pc.expr("eq", control, pc.const(1))
    instructions = [pc.instruction(0, i, guard_value=is_root, target=pc.const(1),
                                  updates=[(0, pc.const(i))], costs=[0] * (d + 1)) for i in range(d)]
    for i in range(d):
        guard = pc.expr("and", is_child, pc.expr("eq", pc.reg(0), pc.const(i)))
        for choice in range(2):
            costs = [0] * (d + 1)
            costs[i + 1 if choice == 0 else 0] = 1
            instructions.append(pc.instruction(choice, d + 2 * i + choice, guard_value=guard,
                target=pc.const(2), updates=[(0, pc.const(0))], costs=costs))
    p = pc.program(instructions, pc.expr("eq", control, pc.const(2)),
                   owner=pc.expr("sub", pc.const(1), control), modes=("additive",) * (d + 1))
    return [pc.start(p, 2, registers=[0])]


def program_correlated(horizon):
    control = {"control": True}
    good = pc.expr("lt", control, pc.const(2))
    bad = pc.expr("eq", control, pc.const(2))
    last = pc.expr("sub", pc.const(1), pc.expr("sub", pc.reg(0), pc.const(1)))
    update = [(0, pc.expr("sub", pc.reg(0), pc.const(1)))]
    instructions = []
    for state_bad, guard in [(False, good), (True, bad)]:
        for choice in range(3):
            for outcome in range(2):
                target = 2 if state_bad or choice == 2 else outcome
                terminal = ([0, 10], [10, 0], [6, 6])[target]
                costs = [pc.expr("mul", pc.const(value), last) for value in terminal]
                instructions.append(pc.instruction(choice, (6 if state_bad else 0) + 2 * choice + outcome,
                    guard_value=guard, target=pc.const(target), updates=update, costs=costs))
    p = pc.program(instructions, pc.expr("eq", pc.reg(0), pc.const(0)), modes=("additive", "additive"))
    return [pc.start(p, horizon, registers=[horizon])]


def program_binary(horizon):
    update = [(0, pc.expr("sub", pc.reg(0), pc.const(1)))]
    p = pc.program([pc.instruction(choice, 2 * choice + outcome, updates=update, costs=(0,))
                    for choice in range(2) for outcome in range(2)],
                   pc.expr("eq", pc.reg(0), pc.const(0)))
    return [pc.start(p, horizon, registers=[horizon])]


def program_gaps():
    p = pc.program([pc.instruction(0, 0, target=pc.const(1), costs=(0,)),
                    pc.instruction(1, 1, target=pc.const(2), costs=(3,)),
                    pc.instruction(2, 2, target=pc.const(2), costs=(3,))],
                   pc.expr("eq", {"control": True}, pc.const(2)))
    return [pc.start(p, 1)]


def program_masked():
    control = {"control": True}
    at = lambda index: pc.expr("eq", control, pc.const(index))
    p = pc.program([
        pc.instruction(0, 0, guard_value=at(0), target=pc.const(1), costs=(0,)),
        pc.instruction(0, 1, guard_value=at(0), target=pc.const(2), costs=(0,)),
        pc.instruction(0, 2, guard_value=at(1), target=pc.const(3), costs=(1,)),
        pc.instruction(1, 3, guard_value=at(1), target=pc.const(3), costs=(2,)),
        pc.instruction(0, 4, guard_value=at(2), target=pc.const(3), costs=(10,)),
    ], at(3), owner=pc.expr("sub", pc.const(1), control))
    return [pc.start(p, 2)]


def systems_correlated():
    model = sc.model([0, 1, 0, 0], [0, 1, 0, 0], [
        sc.edge(0, 0, [0, 0], 1), sc.edge(0, 1, [0, 0], 2),
        sc.edge(1, 0, [0, 10], 3), sc.edge(1, 1, [10, 0], 3),
        sc.edge(2, 0, [6, 6], 3)])
    return [ac.start_request(model, horizon=2)]


def systems_migration():
    return [ac.start_request(sc.loop((10,)), horizon=1),
            {"op": "adapt", "seq": 1, "epoch": 0,
             "catalogue": [ac.candidate(sc.loop((1,)))], "migration_budget": 1}]


def source_oracle(source, recipe):
    oracle = pc.Oracle() if source == "program" else ac.Oracle()
    for request in recipe:
        reply = oracle.apply(request)
        need(reply["ok"], "independent source interpreter refused recipe: " + reply.get("error", ""))
    return oracle


def distinct(values):
    return [value for i, value in enumerate(values) if value not in values[i + 1:]]


def check_source_projection(projection, oracle, source):
    """Compare every reachable native edge/goal with independent source execution."""
    nodes = projection["nodes"]
    need(projection["source"] == source and projection["schema"] == 1, "source projection schema differs")
    expected_horizon = oracle.core["horizon"]
    expected_dimensions = (oracle.core["program"]["dimensions"] if source == "program"
                           else len(oracle.core["context"]["metrics"]))
    exact([projection["horizon"], projection["dimensions"]], [expected_horizon, expected_dimensions],
          "projected root horizon/dimensions differ from independently replayed source")
    visited = {}
    providers = oracle.extra["catalogue"] if source == "systems" and oracle.extra else []
    budget = oracle.extra["remaining"] if source == "systems" and oracle.extra else 0
    initial = oracle.core["state"] if source == "program" else (oracle.core, budget)

    def walk(index, state, horizon):
        signature = verify.canonical([horizon, state])
        if index in visited:
            need(visited[index] == signature, "one projected node conflated distinct source horizons or complete states")
            return
        visited[index] = signature
        node = nodes[index]
        need(node["horizon"] == horizon, "projection horizon differs from execution")
        if source == "program":
            p = oracle.core["program"]
            terminal = state["accumulated"] if pc.guard(state, p["goal"]) else None
            menus = [(a, distinct(pc.outcomes(p, state, a))) for a in pc.actions(p, state)] if horizon else []
        else:
            core, remaining = state
            terminal = core["actualCost"]
            menus = [(a, distinct(outcomes)) for a, outcomes in ac.menu(core, remaining, providers)] if horizon else []
        expected_terminal = None if horizon or terminal is None else list(map(str, terminal))
        exact(node["terminal"], expected_terminal, "projected source goal/resources differ")
        need(len(node["actions"]) == len(menus), "projection omitted or added a native action")
        for position, (actual, (move, outcomes)) in enumerate(zip(node["actions"], menus, strict=True)):
            exact(json.loads(actual["id"]), [position, move], "projected action identity/order differs")
            need(len(actual["outcomes"]) == len(outcomes), "projection omitted or added a native outcome")
            for ordinal, (edge, outcome) in enumerate(zip(actual["outcomes"], outcomes, strict=True)):
                exact(json.loads(edge["id"]), [ordinal, outcome], "projected outcome identity/order differs")
                need(type(edge["next"]) is int and 0 <= edge["next"] < index, "projection contains a forward edge")
                child = pc.execute(p, state, move, outcome)[0] if source == "program" else ac.commit(core, remaining, providers, move, outcome)
                walk(edge["next"], child, horizon - 1)

    walk(projection["root"], initial, expected_horizon)
    need(len(visited) == len(nodes), "native projection contains unreachable exported nodes")
    return len(visited)


class NativeCampaign:
    def __init__(self, binary, transcript, records, name):
        self.native = online.Native(binary, args=["symbolic"])
        self.transcript, self.records, self.name = transcript, records, name
        self.prefix, self.generation, self.seq, self.refusals, self.raw_requests = [], 0, 0, 0, 0
        self.observation = None

    def exchange(self, request, *, capture=None, corruptions=None, refused=False):
        request = copy.deepcopy(request)
        if request["op"] != "project":
            request.setdefault("generation", self.generation)
            request.setdefault("seq", self.seq)
        reply = self.native.exchange(request)
        self.prefix.append(request)
        self.transcript.extend(self.native.last_line)
        need(reply["ok"] != refused, self.name + " unexpected native " + ("acceptance" if refused else "refusal: " + reply.get("error", "")))
        if reply["ok"]:
            self.observation = reply["observation"]
            self.generation, self.seq = self.observation["generation"], self.observation["seq"]
            need(self.observation["work"]["materialized_policies"] == 0, "native materialized a policy family")
        else:
            self.refusals += 1
        if capture:
            self.records.append({"case": self.name + "-" + capture, "prefix": copy.deepcopy(self.prefix),
                                 "reply": copy.deepcopy(reply), "corruptions": copy.deepcopy(corruptions or [])})
        return reply if refused else self.observation

    def ask(self, op, **fields):
        return self.exchange({"op": op, **fields})

    def reject(self, op, **fields):
        return self.exchange({"op": op, **fields}, refused=True)

    def raw_reject(self, line):
        need(not self.native._pending, "unexpected native output before malformed input")
        wire = self.native._exchange_line(line)
        reply = online.load_line(wire)
        verify.obj(reply, {"ok", "error"}, "raw symbolic refusal")
        need(reply["ok"] is False and type(reply["error"]) is str, "native accepted malformed raw JSON")
        self.transcript.extend(wire)
        self.refusals += 1
        self.raw_requests += 1
        return reply["error"]

    @property
    def request_count(self):
        return len(self.prefix) + self.raw_requests

    def __enter__(self):
        self.native.__enter__()
        return self

    def __exit__(self, *arguments):
        return self.native.__exit__(*arguments)


def inspection_agrees(node, native, structural):
    need(native["id"] == structural["id"], "native original rank differs from Node")
    need(native["terminal"] == (structural["horizon"] == 0), "native terminal inspection differs")
    if native["terminal"]:
        return
    exact(native["action"], structural["action"], "native selected action differs from Node")
    need(len(native["outcomes"]) == len(structural["after"]), "native selected branch count differs")
    for actual, expected in zip(native["outcomes"], structural["after"], strict=True):
        child = node.ask("structure", version=expected["version"])
        exact([actual["id"], actual["node"], actual["rank"]],
              [expected["outcome"], child["state"], expected["id"]], "native child rank/node differs from Node")


def compare_native_small(campaign, node, source, recipe):
    projected = campaign.ask("project", source=source, recipe=recipe, limit=1000)
    projection = projected["projection"]
    oracle = source_oracle(source, recipe)
    check_source_projection(projection, oracle, source)
    structural = node.ask("compile_dag", projection=projection)
    lazy(structural, "native projection compile")
    version, d = structural["version"], projection["dimensions"]
    model = {"dimensions": d, "states": projection["nodes"]}
    rows = explicit(model, projection["root"], projection["horizon"])
    family_count = selection_count = 0
    for rank in range(len(rows)):
        native = campaign.ask("inspect", rank=str(rank))
        inspection_agrees(node, native["inspection"], node.ask("follow", version=version, id=str(rank)))
    queries = [TRUE, FALSE, {"op": "not", "arg": FALSE},
               {"op": "linear", "weights": [1] * d, "bound": 10},
               {"op": "or", "args": [{"op": "caps", "values": [0] + [None] * (d - 1)},
                                         {"op": "caps", "values": [None] * (d - 1) + [0]}]}]
    for predicate in queries:
        eligible = [i for i, row in enumerate(rows) if qualified(row, predicate)]
        native = campaign.ask("qualify", predicate=predicate)
        local = node.ask("qualify", version=version, predicate=predicate)
        exact([native["total"], native["qualified"]], [str(len(rows)), str(len(eligible))], "native family differs from explicit oracle")
        need(local["count"] == native["qualified"], "native and Node family counts differ")
        for ordinal, rank in enumerate(eligible):
            selected = campaign.ask("select", predicate=predicate, ordinal=str(ordinal))
            admitted = campaign.ask("accept", predicate=predicate, rank=str(rank))
            exact([selected["selected"]["id"], selected["selected"]["ordinal"],
                   admitted["selected"]["id"], admitted["selected"]["ordinal"]],
                  [str(rank), str(ordinal), str(rank), str(ordinal)], "native selected/admitted identity differs")
            local = node.ask("select_qualified", version=version, predicate=predicate, ordinal=str(ordinal))
            inspection_agrees(node, selected["selected"]["inspection"], local)
            selection_count += 1
        rejected = [rank for rank in range(len(rows)) if rank not in eligible]
        if rejected:
            campaign.reject("accept", predicate=predicate, rank=str(rejected[-1]))
        values = scores(rows, predicate, [1] * d)
        feasible = [value for value in values if value is not None]
        if feasible:
            best = min(feasible)
            winners = [i for i, value in enumerate(values) if value == best]
            for ordinal, rank in enumerate(winners):
                optimal = campaign.ask("optimal", predicate=predicate, weights=[1] * d, ordinal=str(ordinal))
                exact([optimal["optimum"], optimal["qualified"], optimal["lower_qualified"], optimal["selected"]["id"]],
                      [str(best), str(len(winners)), "0", str(rank)], "native scalar optimum/tie admission differs")
        else:
            campaign.reject("optimal", predicate=predicate, weights=[1] * d, ordinal="0")
        family_count += 1
    return {"nodes": len(projection["nodes"]), "policies": str(len(rows)), "families": family_count,
            "selected_and_admitted": selection_count, "native_requests": campaign.request_count,
            "refusals": campaign.refusals, "projection_sha256": digest(projection)}


def continue_program(campaign, oracle, outcome=0, *, refused_observation=False, capture=None, corruptions=None):
    current = campaign.observation
    need(current["cursor"] is not None, "program fixture has no admitted cursor")
    inspected = campaign.ask("inspect", rank=current["cursor"]["id"])["inspection"]
    branch = inspected["outcomes"][outcome]
    successor, charged = pc.execute(oracle.core["program"], oracle.core["state"], inspected["native_action"], branch["native_outcome"])
    observed = successor | {"charged": charged}
    if refused_observation:
        observed["charged"] = [value + 1 for value in charged]
    result = campaign.exchange({"op": "continue", "outcome": outcome, "observed": observed},
                               refused=refused_observation, capture=capture, corruptions=corruptions)
    if not refused_observation:
        exact(result["source"]["state"], successor, "actual native program successor differs from independent interpreter")
        need(result["node"] == branch["node"] and result["cursor"]["id"] == branch["rank"], "retained program child identity differs")
        oracle.core["state"] = successor
        oracle.core["horizon"] -= 1
    return result


def continue_systems(campaign, oracle, outcome=0, *, capture=None, corruptions=None):
    current = campaign.observation
    inspected = campaign.ask("inspect", rank=current["cursor"]["id"])["inspection"]
    branch = inspected["outcomes"][outcome]
    providers = oracle.extra["catalogue"] if oracle.extra else []
    remaining = oracle.extra["remaining"] if oracle.extra else 0
    successor, budget = ac.commit(oracle.core, remaining, providers, inspected["native_action"], branch["native_outcome"])
    result = campaign.exchange({"op": "continue", "outcome": outcome}, capture=capture, corruptions=corruptions)
    expected = {"kind": "systems", "state": successor["node"], "reference_state": successor["referenceNode"],
                "actual_cost": list(map(str, successor["actualCost"])), "reference_cost": list(map(str, successor["referenceCost"])),
                "migration_budget": budget}
    exact(result["source"], expected, "native systems successor/reference/budget differs from independent interpreter")
    need(result["node"] == branch["node"] and result["cursor"]["id"] == branch["rank"], "retained systems child identity differs")
    oracle.core = successor
    if oracle.extra:
        oracle.extra["remaining"] = budget
    return result


def native_campaigns(binary):
    transcript, node_transcript, records, report = bytearray(), bytearray(), [], {}
    with Node(node_transcript) as node:
        for name, source, recipe in [
            ("program-goal-gaps", "program", program_gaps()),
            ("program-masked-global-ties", "program", program_masked()),
            ("program-correlated-small", "program", program_correlated(2)),
            ("program-diagonal-small", "program", program_diagonal(3)),
            ("systems-correlated-small", "systems", systems_correlated()),
            ("systems-funded-migration", "systems", systems_migration()),
        ]:
            with NativeCampaign(binary, transcript, records, name) as campaign:
                report[name] = compare_native_small(campaign, node, source, recipe)

        with NativeCampaign(binary, transcript, records, "wide-predicates") as campaign:
            recipe = program_gaps()
            for operation, identity in [("and", TRUE), ("or", FALSE)]:
                predicate = {"op": operation, "args": [identity] * 1023 + [{"op": "caps", "values": [3]}]}
                projected = campaign.ask("project", source="program", recipe=recipe, limit=20)
                compiled = node.ask("compile_dag", projection=projected["projection"])
                chosen = campaign.ask("select", predicate=predicate, ordinal="1")
                local = node.ask("select_qualified", version=compiled["version"], predicate=predicate, ordinal="1")
                need(chosen["qualified"] == "2" and chosen["selected"]["id"] == local["id"] == "2",
                     "wide predicate changed global family identity")
                oracle = source_oracle("program", recipe)
                continued = continue_program(campaign, oracle)
                need(continued["horizon"] == 0 and continued["cursor"] is not None,
                     "wide predicate continuation was not serializable/retained")
            report["wide-predicates"] = {"boolean_operations": ["and", "or"], "arguments_per_query": 1024,
                                         "native_requests": campaign.request_count, "continued_families": 2}

        with NativeCampaign(binary, transcript, records, "exact-native-decimals") as campaign:
            huge = 1 << 80
            p = pc.program([pc.instruction(0, 0, target=pc.const(1), costs=(huge,)),
                            pc.instruction(1, 1, target=pc.const(1), costs=(huge + 1,))],
                           pc.expr("eq", {"control": True}, pc.const(1)))
            recipe = [pc.start(p, 1)]
            projected = campaign.ask("project", source="program", recipe=recipe, limit=10)
            oracle = source_oracle("program", recipe)
            check_source_projection(projected["projection"], oracle, "program")
            compiled = node.ask("compile_dag", projection=projected["projection"])
            chosen = campaign.ask("optimal", predicate=TRUE, weights=[str(huge)], ordinal="0")
            local = node.ask("optimal", version=compiled["version"], weights=[str(huge)])
            need(chosen["optimum"] == local["score"] == str(huge * huge), "native/Node exact Nat objective was rounded")
            continued = continue_program(campaign, oracle)
            exact(continued["source"]["state"]["accumulated"], [huge], "native observed large resource was rounded")
            report["exact-native-decimals"] = {"terminal_resource_bits": huge.bit_length(),
                "weighted_score_bits": (huge * huge).bit_length(), "native_requests": campaign.request_count}

        with NativeCampaign(binary, transcript, records, "masked-continuation") as campaign:
            recipe = program_masked()
            campaign.ask("project", source="program", recipe=recipe, limit=20)
            chosen = campaign.ask("optimal", predicate=TRUE, weights=[1], ordinal="1")
            exact([chosen["optimum"], chosen["qualified"], chosen["selected"]["id"]], ["10", "2", "1"],
                  "globally optimal nonlocal child choice was discarded")
            oracle = source_oracle("program", recipe)
            continued = continue_program(campaign, oracle)
            need(continued["cursor"]["id"] == "1", "root tie identity was replaced by locally cheapest child")
            continued = continue_program(campaign, oracle)
            exact(continued["source"]["state"]["accumulated"], [2], "masked child did not execute its retained action")
            report["masked-continuation"] = {"root_optimum": "10", "root_optimal_identities": "2",
                "selected_original_id": "1", "observed_terminal_resource": 2,
                "locally_minimal_alternative": 1, "native_requests": campaign.request_count}

        # These are real source programs. No fabricated DAG is admitted to native execution.
        for name, recipe, expected_nodes, total, accepted, weights, score in [
            ("program-diagonal-d28", program_diagonal(28), 58, 1 << 28, 1 << 28, [1] * 29, 1),
            ("program-binary-h16", program_binary(16), 17, 1 << 65535, 1 << 65535, [1], 0),
            ("program-correlated-h16", program_correlated(16), 49, 3 ** 65535, 1 << 65535, [1, 1], 10),
        ]:
            with NativeCampaign(binary, transcript, records, name) as campaign:
                projected = campaign.ask("project", source="program", recipe=recipe, limit=1000)
                projection = projected["projection"]
                oracle = source_oracle("program", recipe)
                check_source_projection(projection, oracle, "program")
                need(len(projection["nodes"]) == expected_nodes, name + " source sharing differs")
                structural = node.ask("compile_dag", projection=projection)
                lazy(structural, name + " compile")
                need(structural["policies"] == str(total), name + " Node total recurrence differs")
                counted = campaign.ask("qualify", predicate=TRUE)
                exact([counted["total"], counted["qualified"]], [str(total), str(total)], name + " native total recurrence differs")
                bound = {"op": "linear", "weights": weights, "bound": str(score)}
                counted = campaign.ask("qualify", predicate=bound)
                need(counted["qualified"] == str(accepted), name + " native threshold recurrence differs")
                chosen = campaign.ask("optimal", predicate=TRUE, weights=weights, ordinal=str(accepted - 1))
                local = node.ask("optimal", version=structural["version"], weights=weights, ordinal=str(accepted - 1))
                lazy(local, name + " optimize")
                exact([chosen["optimum"], chosen["qualified"], chosen["lower_qualified"], chosen["selected"]["id"]],
                      [str(score), str(accepted), "0", local["policy"]["id"]], name + " global optimal admission differs")
                inspection_agrees(node, chosen["selected"]["inspection"], local["policy"])
                admitted = campaign.ask("accept", predicate=bound, rank=local["policy"]["id"])
                need(admitted["selected"]["ordinal"] == str(accepted - 1), name + " native inverse differs")
                # Execute every remaining decision on one observed branch while retaining
                # the original root predicate and the original child catalogue identity.
                remaining = projection["horizon"]
                for _ in range(remaining):
                    continued = continue_program(campaign, oracle, outcome=0)
                    need(continued["work"]["reachable_nodes"] == expected_nodes,
                         "continuation rebuilt or expanded source graph")
                need(campaign.observation["horizon"] == 0 and pc.guard(oracle.core["state"], oracle.core["program"]["goal"]),
                     name + " retained policy did not reach its source goal")
                campaign.reject("continue", outcome=0, observed=oracle.core["state"] | {"charged": [0] * len(weights)})
                report[name] = {"source_nodes": expected_nodes, "source_edges": projected["work"]["source_edges"],
                    "policy_count_bits": total.bit_length(), "policy_count_decimal_digits": len(str(total)),
                    "policy_count_sha256": hashlib.sha256(str(total).encode()).hexdigest(),
                    "optimal_count_sha256": hashlib.sha256(str(accepted).encode()).hexdigest(),
                    "optimal_score": str(score), "rank_work": chosen["selected"]["rank_work"],
                    "admission_work": chosen["selected"]["admission_work"], "continuations": remaining,
                    "node_compile_work": structural["work"], "node_optimal_work": local["work"],
                    "native_requests": campaign.request_count, "projection_sha256": digest(projection)}

        with NativeCampaign(binary, transcript, records, "revision-and-refusal") as campaign:
            recipe = program_diagonal(3)
            original = campaign.ask("project", source="program", recipe=recipe, limit=100)
            original_version = node.ask("compile_dag", projection=original["projection"])["version"]
            selected = campaign.ask("optimal", predicate=TRUE, weights=[1] * 4, ordinal="0")
            identity = selected["selected"]["id"]
            before = campaign.ask("inspect", rank=identity)
            routes_over_budget = systems_migration()
            routes_over_budget[-1]["migration_budget"] = 1000
            refusals = [
                {"op": "qualify", "predicate": TRUE, "generation": campaign.generation + 1},
                {"op": "qualify", "predicate": TRUE, "seq": campaign.seq + 1},
                {"op": "accept", "predicate": FALSE, "rank": identity},
                {"op": "accept", "predicate": TRUE, "rank": "8"},
                {"op": "select", "predicate": TRUE, "ordinal": "8"},
                {"op": "continue", "outcome": 100, "observed": {}},
                {"op": "continue", "outcome": 0, "observed": {}},
                {"op": "project", "source": "program", "recipe": recipe, "limit": 1},
                {"op": "project", "source": "program", "recipe": program_binary(18), "limit": 100},
                {"op": "project", "source": "program", "recipe": [], "limit": 100},
                {"op": "project", "source": "systems", "recipe": routes_over_budget, "limit": 100},
                {"op": "project", "source": "program", "recipe": program_gaps() +
                    [{"op": "prepare", "seq": 1, "epoch": 0}], "limit": 100},
                {"op": "project", "source": "systems", "recipe": systems_migration() +
                    [{"op": "frontier_prepare", "seq": 2, "epoch": 0}], "limit": 100},
                {"op": "project", "source": "program", "recipe": program_gaps() +
                    [{"op": "tick", "seq": 1, "epoch": 0, "preference": pc.linear(1), "outcome": 1,
                      "observed": {"control": 2, "registers": [], "accumulated": [3], "charged": [3]}}], "limit": 100},
                {"op": "project", "source": "foreign", "recipe": recipe, "limit": 100},
                {"op": "project", "source": "program", "recipe": recipe, "limit": 100, "projection": original["projection"]},
                {"op": "optimal", "predicate": TRUE, "weights": [1], "ordinal": "0"},
                {"op": "qualify", "predicate": {"op": "caps", "values": [0]}},
                {"op": "qualify", "predicate": {"op": "not", "arg": FALSE, "extra": 0}},
            ]
            for invalid in [True, -1, "01", "-1", "1.0", "1e2"]:
                refusals.append({"op": "inspect", "rank": invalid})
            refusals.append({"op": "qualify", "predicate": {"op": "and", "args": [TRUE] * 4097}})
            errors = []
            for request in refusals:
                error = campaign.exchange(request, refused=True)["error"]
                if request.get("recipe") == routes_over_budget:
                    need(error == "funded migration routes exceed route work budget",
                         "route expansion was not rejected by the intended preflight")
                if request.get("op") == "project" and any(
                        entry.get("op") in ("prepare", "frontier_prepare", "tick") for entry in request["recipe"]):
                    need(error == "source recipe permits only state edits; planner replay is not admitted",
                         "materializing source recipe reached the old planner before rejection")
                errors.append(error)
            raw_errors = [campaign.raw_reject(line) for line in [
                b'{"op":"qualify","op":"inspect","generation":1,"seq":1,"rank":"0"}\n',
                b'{"op":"qualify","\\u006fp":"inspect","generation":1,"seq":1,"rank":"0"}\n',
                b'{"op":"inspect","generation":1,"seq":1,"rank":1.0}\n',
                b'{"op":"inspect","generation":1,"seq":1,"rank":0e0}\n',
                b'{"op":"inspect","generation":1,"seq":1,"rank":-0}\n',
                b'{"op":"inspect","generation":1,"seq":1,"rank":' + b'9' * 40001 + b'}\n',
                b'{}\n', b'null\n', b'\n',
            ]]
            exact(campaign.ask("inspect", rank=identity), before, "native refusal mutated source/cursor/clock")
            oracle = source_oracle("program", recipe)
            continue_program(campaign, oracle, refused_observation=True)
            exact(campaign.ask("inspect", rank=identity), before, "observed-charge refusal mutated cursor")
            continue_program(campaign, oracle)
            changed_recipe = copy.deepcopy(recipe)
            changed_recipe[0]["program"]["instructions"][-1]["costs"][0] = pc.const(7)
            changed = campaign.ask("project", source="program", recipe=changed_recipe, limit=100)
            changed_version = node.ask("compile_dag", projection=changed["projection"])["version"]
            restored = campaign.ask("project", source="program", recipe=recipe, limit=100)
            restored_local = node.ask("compile_dag", projection=restored["projection"])
            need(changed_version != original_version and restored_local["version"] == original_version and restored_local["work"]["built"] == 0,
                 "native source revision/rollback did not preserve Node archive identities")
            campaign.reject("qualify", predicate=TRUE, generation=original["generation"])
            report["revision-and-refusal"] = {"refusals": campaign.refusals, "source_generations": campaign.generation,
                "prior_admitted_continuation_survived_refusals": True, "source_rollback_reused_node_version": True,
                "materializing_program_and_systems_recipes_rejected": True,
                "systems_route_entries_budget_rejected": True,
                "refusal_reasons_sha256": digest(errors), "raw_json_refusals": len(raw_errors),
                "raw_refusal_reasons_sha256": digest(raw_errors), "native_requests": campaign.request_count}

        with NativeCampaign(binary, transcript, records, "funded-continuation") as campaign:
            recipe = systems_migration()
            projected = campaign.ask("project", source="systems", recipe=recipe, limit=100)
            predicate = {"op": "caps", "values": [2]}
            selected = campaign.ask("select", predicate=predicate, ordinal="0")
            need(selected["selected"]["inspection"]["native_action"]["route"] == [0], "resource cap did not select funded provider")
            oracle = source_oracle("systems", recipe)
            continued = continue_systems(campaign, oracle)
            exact([continued["source"]["actual_cost"], continued["source"]["reference_cost"], continued["source"]["migration_budget"]],
                  [["1"], ["10"], 0], "funded migration lost actual/reference/budget authority")
            report["funded-continuation"] = {"source_nodes": len(projected["projection"]["nodes"]),
                "actual_cost": continued["source"]["actual_cost"], "reference_cost": continued["source"]["reference_cost"],
                "remaining_migration_budget": continued["source"]["migration_budget"], "native_requests": campaign.request_count}
    report["responses"] = len(transcript.splitlines())
    report["response_bytes"] = len(transcript)
    report["node_bridge_responses"] = len(node_transcript.splitlines())
    report["node_bridge_response_bytes"] = len(node_transcript)
    return report, bytes(transcript), bytes(node_transcript)


def kernel_campaigns(binary):
    transcript, records = bytearray(), []
    with NativeCampaign(binary, transcript, records, "kernel-program") as campaign:
        recipe = program_gaps()
        projected = campaign.exchange({"op": "project", "source": "program", "recipe": recipe, "limit": 20}, capture="projection")
        failed = next(i for i, value in enumerate(projected["projection"]["nodes"])
                      if value["horizon"] == 0 and value["terminal"] is None)
        records[-1]["corruptions"] = [
            {"label": "goal-qualification", "path": ["observation", "projection", "nodes", failed, "terminal"], "value": ["0"]}]
        campaign.exchange({"op": "qualify", "predicate": {"op": "not", "arg": FALSE}}, capture="family", corruptions=[
            {"label": "family-count", "path": ["observation", "qualified"], "value": "3"}])
        campaign.exchange({"op": "select", "predicate": TRUE, "ordinal": "1"}, capture="selected", corruptions=[
            {"label": "original-rank", "path": ["observation", "selected", "id"], "value": "0"}])
        oracle = source_oracle("program", recipe)
        continue_program(campaign, oracle, refused_observation=True, capture="rejected-observation")
        campaign.exchange({"op": "inspect", "rank": "2"}, capture="after-refusal")
        continue_program(campaign, oracle, capture="committed", corruptions=[
            {"label": "actual-successor", "path": ["observation", "source", "state", "control"], "value": 1}])
    with NativeCampaign(binary, transcript, records, "kernel-systems") as campaign:
        recipe = systems_correlated()
        campaign.exchange({"op": "project", "source": "systems", "recipe": recipe, "limit": 20}, capture="projection")
        chosen = campaign.exchange({"op": "optimal", "predicate": TRUE, "weights": [1, 1], "ordinal": "0"},
            capture="scalar", corruptions=[{"label": "scalar-correlation", "path": ["observation", "optimum"], "value": "12"}])
        need(chosen["optimum"] == "10", "kernel fixture lost correlated scalar objective")
        oracle = source_oracle("systems", recipe)
        continue_systems(campaign, oracle, capture="first-step")
        continue_systems(campaign, oracle, outcome=1, capture="observed-outcome")
    return bytes(transcript), records


def example_requests():
    return {
        "symbolic-program.jsonl": [
            {"op": "project", "source": "program", "recipe": program_gaps(), "limit": 100},
            {"op": "qualify", "generation": 1, "seq": 0, "predicate": {"op": "not", "arg": FALSE}},
            {"op": "optimal", "generation": 1, "seq": 0, "predicate": TRUE, "weights": [1], "ordinal": "0"},
            {"op": "continue", "generation": 1, "seq": 1, "outcome": 0,
             "observed": {"control": 2, "registers": [], "accumulated": [3], "charged": [3]}},
            {"op": "qualify", "generation": 1, "seq": 2, "predicate": {"op": "caps", "values": [3]}},
        ],
        "symbolic-systems.jsonl": [
            {"op": "project", "source": "systems", "recipe": systems_migration(), "limit": 100},
            {"op": "qualify", "generation": 1, "seq": 0, "predicate": {"op": "caps", "values": [2]}},
            {"op": "select", "generation": 1, "seq": 0, "predicate": {"op": "caps", "values": [2]}, "ordinal": "0"},
            {"op": "continue", "generation": 1, "seq": 1, "outcome": 0},
            {"op": "qualify", "generation": 1, "seq": 2, "predicate": {"op": "caps", "values": [2]}},
        ],
    }


def check_examples(binary):
    result, transcript = {}, bytearray()
    for name, expected in example_requests().items():
        raw = (ROOT / "solver/examples" / name).read_bytes()
        need(raw == b"".join(verify.canonical(value).encode() for value in expected), "example bytes differ from exercised scenario")
        replies = []
        with online.Native(binary, args=["symbolic"]) as native:
            for line in raw.splitlines(keepends=True):
                wire = native._exchange_line(line)
                reply = online.load_line(wire)
                need(reply["ok"], "published example refused: " + reply.get("error", ""))
                transcript.extend(wire)
                replies.append(reply)
        final = replies[-1]["observation"]
        need(final["horizon"] == 0 and final["qualified"] == "1" and final["seq"] == 2, "example did not retain terminal guarantee")
        result[name] = {"request_bytes": len(raw), "requests": len(expected), "request_sha256": hashlib.sha256(raw).hexdigest(),
                        "final_source": final["source"], "final_qualified": final["qualified"]}
    return result, bytes(transcript)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--binary", type=Path, default=os.environ.get("HMA_REASONING_BINARY"))
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--report-path", type=Path, help="write a review candidate here with --record, without promoting the standing receipt")
    parser.add_argument("--node-only", action="store_true", help="bounded development run; never records a standing receipt")
    args = parser.parse_args()
    try:
        need(not (args.node_only and args.record), "partial campaigns cannot record standing receipts")
        need(args.report_path is None or args.record, "a report candidate path requires a complete --record run")
        first, raw = node_campaigns()
        second, again = node_campaigns()
        exact(first, second, "Node campaign summaries differ across complete runs")
        need(raw == again, "Node outputs differ byte-exactly across complete runs")
        print("SYMBOLIC NODE PASS: " + str(first["explicit"]["identities"]) + " explicit identities, " +
              str(first["responses"]) + " responses per run, compressed h16/d28 families", flush=True)
        if args.node_only:
            print(verify.canonical(first), end="")
            return 0
        with tempfile.TemporaryDirectory(prefix="hma-symbolic-native-") as directory:
            temporary = Path(directory)
            build = args.lean_dir or temporary / "proof"
            if args.lean_dir is None:
                reasoning.cold_build(build, args.lean, ["symbolic"])
            binary = args.binary or reasoning.build_binary(build, args.lean, temporary / "native", ["symbolic"])
            native, native_raw, bridge_raw = native_campaigns(binary)
            native_again, native_replay, bridge_replay = native_campaigns(binary)
            exact(native, native_again, "native campaign summaries differ across complete runs")
            need(native_raw == native_replay and bridge_raw == bridge_replay,
                 "native/Node source bridge is not byte-exact across independent runs")
            examples, example_raw = check_examples(binary)
            examples_again, examples_replay = check_examples(binary)
            exact(examples, examples_again, "example summaries differ across runs")
            need(example_raw == examples_replay, "examples are not byte-exact across native runs")
            kernel_raw, records = kernel_campaigns(binary)
            print("SYMBOLIC NATIVE PASS: " + str(native["responses"]) + " responses per run, " +
                  str(len(records)) + " complete native kernel fixtures", flush=True)
            import symbolic_certificates
            certificates = symbolic_certificates.check(records, build, args.lean, temporary / "receipts")
            report = {"schema": 1, "status": "PASS", "node": first, "native": native, "examples": examples,
                "node_byte_exact": True, "native_byte_exact": True, "node_sha256": hashlib.sha256(raw).hexdigest(),
                "native_sha256": hashlib.sha256(native_raw).hexdigest(), "bridge_sha256": hashlib.sha256(bridge_raw).hexdigest(),
                "example_sha256": hashlib.sha256(example_raw).hexdigest(), "kernel_native_responses": len(kernel_raw.splitlines()),
                "kernel_native_response_bytes": len(kernel_raw), "kernel_native_sha256": hashlib.sha256(kernel_raw).hexdigest(),
                "kernel_receipts": certificates}
            destination = args.report_path or ROOT / "solver/results/symbolic-native.json"
            if args.record:
                destination.write_text(verify.canonical(report))
            else:
                exact(verify.read_json(destination), report, "recorded native symbolic validation differs")
            print("SYMBOLIC NATIVE COMPLETE: source-certified predicates, original identity rank/select, all scalar ties, "
                  "observed continuations, revision/refusal controls, and ordinary-kernel captured replies")
            print(verify.canonical(report), end="")
        return 0
    except (ImportError, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print("SYMBOLIC NATIVE REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
