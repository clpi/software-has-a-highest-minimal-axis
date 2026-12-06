#!/usr/bin/env python3
"""Validate compositional reasoning, cumulative reuse and actual native receipts.

Small graphs are compared with an unpruned Cartesian semantics. Captured native
JSON transitions are also reduced by the Lean kernel, independently of this
Python oracle. Large families exercise the universally proved graph evaluator;
they are not represented as exhaustively enumerated empirical checks.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile

import circuit_certificates
import online
import pareto_check
import reasoning
import verify

ROOT = Path(__file__).resolve().parents[1]
FIELDS = ("evaluations", "normalization_tests", "join_tests", "normalizer_inputs")


def zero():
    return dict.fromkeys(FIELDS, 0)


def add(a, b):
    return {k: a[k] + b[k] for k in FIELDS}


def agree(actual, expected, label):
    verify.need(verify.canonical(actual) == verify.canonical(expected),
                "native circuit differs from exhaustive/reuse oracle: " + label +
                "\nactual=" + verify.canonical(actual) + "expected=" + verify.canonical(expected))


def entry(ident, profile, boundary=()):
    return {"id": ident, "boundary": [list(p) for p in boundary], "profile": list(profile)}


def leaf(entries, capacity=None):
    return {"kind": "leaf", "capacity": capacity if capacity is not None else
            max((e["id"] for e in entries), default=-1) + 1, "entries": entries}


def program(dimensions, nodes, root=None):
    return {"dimensions": dimensions, "nodes": nodes,
            "root": len(nodes) - 1 if root is None else root}


def linear(dimensions):
    return {"kind": "linear", "weights": [1] * dimensions}


def aspiration(point):
    return {"kind": "aspiration", "target": point["profile"],
            "scales": [1] * len(point["profile"]), "preferred": point["id"]}


def normalize(entries):
    kept, tests = [], 0
    for x in entries:
        dominated = False
        for y in entries:
            tests += 1
            if y["boundary"] == x["boundary"] and pareto_check.dominates(y, x):
                dominated = True
                break
        if not dominated:
            kept.append(copy.deepcopy(x))
    return kept, tests


def compatible(a, b):
    return all(x != y or u == v for x, u in a for y, v in b)


def raw_node(node, values, dimensions):
    kind = node["kind"]
    if kind == "leaf":
        return {"capacity": node["capacity"], "entries": copy.deepcopy(node["entries"])}
    if kind in ("project", "witness"):
        source = copy.deepcopy(values[node["source"]])
        if kind == "project":
            for e in source["entries"]:
                e["boundary"] = [p for p in e["boundary"] if p[0] in node["keep"]]
        else:
            source["entries"] = [e for e in source["entries"] if color(node, e) == "lawful"]
        return source
    left, right = values[node["left"]], values[node["right"]]
    if kind == "union":
        shifted = [dict(e, id=left["capacity"] + e["id"]) for e in right["entries"]]
        return {"capacity": left["capacity"] + right["capacity"],
                "entries": copy.deepcopy(left["entries"] + shifted)}
    joined = []
    for a in left["entries"]:
        for b in right["entries"]:
            if compatible(a["boundary"], b["boundary"]):
                merged = dict(a["boundary"])
                merged.update(dict(b["boundary"]))
                joined.append(entry(a["id"] * right["capacity"] + b["id"],
                    [a["profile"][i] + b["profile"][i] for i in range(dimensions)],
                    sorted(merged.items())))
    return {"capacity": left["capacity"] * right["capacity"], "entries": joined}


def color(node, e):
    bindings = dict(e["boundary"])
    if any(v not in bindings for v in node["scope"]):
        return "missing-scope"
    key = [[v, bindings[v]] for v in node["scope"]]
    pos, neg = key in node["positive"], key in node["negative"]
    return "conflict" if pos and neg else "lawful" if pos else "unlawful" if neg else "unknown"


def key_for(node, values, dimensions):
    kind = node["kind"]
    if kind in ("leaf", "witness"):
        raw = raw_node(node, values, dimensions)
        return {"kind": "normalize", "dimensions": dimensions, **raw}
    if kind == "project":
        a = values[node["source"]]
        return {"kind": kind, "dimensions": dimensions, "capacity": a["capacity"],
                "keep": node["keep"], "entries": a["entries"]}
    a, b = values[node["left"]], values[node["right"]]
    return {"kind": kind, "dimensions": dimensions, "left_capacity": a["capacity"],
            "right_capacity": b["capacity"], "left": a["entries"], "right": b["entries"]}


def evaluate(key):
    kind = key["kind"]
    join_tests = 0
    if kind == "normalize":
        raw = {"capacity": key["capacity"], "entries": key["entries"]}
    elif kind == "project":
        raw = raw_node({"kind": "project", "source": 0, "keep": key["keep"]},
            [{"capacity": key["capacity"], "entries": key["entries"]}], key["dimensions"])
    else:
        values = [{"capacity": key["left_capacity"], "entries": key["left"]},
                  {"capacity": key["right_capacity"], "entries": key["right"]}]
        raw = raw_node({"kind": kind, "left": 0, "right": 1}, values, key["dimensions"])
        if kind == "join":
            join_tests = len(key["left"]) * len(key["right"])
    kept, tests = normalize(raw["entries"])
    return {"table": {"capacity": raw["capacity"], "entries": kept},
            "normalization_tests": tests, "join_tests": join_tests,
            "normalizer_inputs": len(raw["entries"])}


def metric(evaluation):
    return {"evaluations": 1, **{k: evaluation[k] for k in FIELDS[1:]}}


def select(frontier, preference):
    def ranking(e):
        costs = e["profile"]
        if preference["kind"] == "linear":
            primary = sum(w * c for w, c in zip(preference["weights"], costs, strict=True))
            tie = e["id"]
        else:
            primary = max([0] + [s * (c - t) for s, c, t in zip(
                preference["scales"], costs, preference["target"], strict=True)])
            tie = 0 if e["id"] == preference["preferred"] else e["id"] + 1
        return primary, sum(costs), tie
    found = min(frontier["entries"], key=ranking, default=None)
    return None if found is None else {"id": found["id"], "profile": found["profile"]}


def realization(p, values, index, ident):
    node = p["nodes"][index]
    kind = node["kind"]
    if kind == "leaf":
        e = next((e for e in node["entries"] if e["id"] == ident), None)
        verify.need(e is not None, "oracle could not reconstruct leaf")
        return {"entry": copy.deepcopy(e), "leaves": [{"node": index, "id": ident}]}
    if kind == "union":
        cap = values[node["left"]]["capacity"]
        result = realization(p, values, node["left"] if ident < cap else node["right"],
                             ident if ident < cap else ident - cap)
        if ident >= cap:
            result["entry"]["id"] += cap
        return result
    if kind == "join":
        cap = values[node["right"]]["capacity"]
        a = realization(p, values, node["left"], ident // cap)
        b = realization(p, values, node["right"], ident % cap)
        joined = raw_node({"kind": "join", "left": 0, "right": 1},
            [{"capacity": values[node["left"]]["capacity"], "entries": [a["entry"]]},
             {"capacity": cap, "entries": [b["entry"]]}], p["dimensions"])
        verify.need(len(joined["entries"]) == 1, "incompatible selected realization")
        return {"entry": joined["entries"][0], "leaves": a["leaves"] + b["leaves"]}
    result = realization(p, values, node["source"], ident)
    if kind == "project":
        result["entry"]["boundary"] = [b for b in result["entry"]["boundary"] if b[0] in node["keep"]]
    else:
        verify.need(color(node, result["entry"]) == "lawful", "unqualified selected realization")
    return result


class Oracle:
    def __init__(self):
        self.archive = []
        self.branches = {}
        self.current = "main"
        self.seq, self.epoch = 1, 0
        self.cumulative, self.verification = zero(), zero()

    def demand(self, key):
        found = next((e for e in self.archive if e["key"] == key), None)
        if found is not None:
            return copy.deepcopy(found["value"]["table"]), zero()
        value = evaluate(key)
        self.archive.insert(0, copy.deepcopy({"key": key, "value": value}))
        return copy.deepcopy(value["table"]), metric(value)

    def run(self, branch, exhaustive=True):
        p = branch["program"]
        values, full, keys, work = [], [], [], zero()
        for node in p["nodes"]:
            key = key_for(node, values, p["dimensions"])
            table, spent = self.demand(key)
            keys.append(key)
            values.append(table)
            work = add(work, spent)
            if exhaustive:
                raw = raw_node(node, full, p["dimensions"])
                full.append(raw)
                wanted = {"capacity": raw["capacity"], "entries": normalize(raw["entries"])[0]}
                verify.need(table == wanted, "compositional oracle differs from exhaustive node")
        key = key_for({"kind": "project", "source": p["root"], "keep": []}, values, p["dimensions"])
        frontier, spent = self.demand(key)
        keys.append(key)
        work = add(work, spent)
        if exhaustive:
            raw = raw_node({"kind": "project", "source": p["root"], "keep": []}, full, p["dimensions"])
            verify.need(frontier == {"capacity": raw["capacity"], "entries": normalize(raw["entries"])[0]},
                        "root differs from exhaustive global frontier")
        branch.update(values=values, frontier=frontier, requests=keys)
        self.cumulative = add(self.cumulative, work)
        return work, len(keys)

    def observe(self, work=None, requests=0, verified=None):
        work, verified = work or zero(), verified or zero()
        b = self.branches[self.current]
        p, values = b["program"], b["values"]
        selected = select(b["frontier"], b["preference"])
        return {"current_branch": self.current, "next_seq": self.seq, "epoch": self.epoch,
            "dimensions": p["dimensions"], "capacity": b["frontier"]["capacity"],
            "frontier": b["frontier"]["entries"], "selected": selected,
            "realization": None if selected is None else realization(p, values, p["root"], selected["id"]),
            "witnesses": [{"node": i, "scope": n["scope"], "colors": [
                {"id": e["id"], "status": color(n, e)} for e in values[n["source"]]["entries"]]}
                for i, n in enumerate(p["nodes"]) if n["kind"] == "witness"],
            "preference": b["preference"], "nodes": values, "archive_entries": len(self.archive),
            "requests": requests, "hits": requests - work["evaluations"], "work": work,
            "cumulative_work": self.cumulative, "verification_work": verified,
            "cumulative_verification": self.verification,
            "work_scope": "accepted operations in this process; verification reported separately",
            "branches": list(self.branches)}

    def snapshot(self):
        return {"schema": 1, "current": self.current, "next_seq": self.seq, "epoch": self.epoch,
                "archive": copy.deepcopy(self.archive), "branches": [
                    {"name": name, "program": b["program"], "preference": b["preference"]}
                    for name, b in self.branches.items()]}

    def apply(self, request, exhaustive=True):
        op = request["op"]
        work, requests, verified = zero(), 0, zero()
        if op == "start":
            self.branches["main"] = copy.deepcopy({k: request[k] for k in ("program", "preference")})
            work, requests = self.run(self.branches["main"], exhaustive)
        elif op == "restore":
            s = request["snapshot"]
            self.current, self.seq, self.epoch = s["current"], s["next_seq"], s["epoch"]
            self.archive = copy.deepcopy(s["archive"])
            for e in self.archive:
                verify.need(evaluate(e["key"]) == e["value"], "corrupt oracle archive")
                verified = add(verified, metric(e["value"]))
            self.verification = verified
            for b in s["branches"]:
                self.branches[b["name"]] = copy.deepcopy({k: b[k] for k in ("program", "preference")})
                used, count = self.run(self.branches[b["name"]], exhaustive)
                work, requests = add(work, used), requests + count
        else:
            b = self.branches[self.current]
            if op == "preference":
                b["preference"] = copy.deepcopy(request["preference"])
            elif op in ("revise", "replace", "witness", "merge"):
                if op == "revise":
                    b.update(copy.deepcopy({k: request[k] for k in ("program", "preference")}))
                elif op == "replace":
                    b["program"]["nodes"][request["index"]] = copy.deepcopy(request["node"])
                elif op == "witness":
                    n = b["program"]["nodes"][request["index"]]
                    side = "positive" if request["positive"] else "negative"
                    if request["fact"] not in n[side]:
                        n[side].insert(0, copy.deepcopy(request["fact"]))
                else:
                    other = self.branches[request["name"]]["program"]
                    for a, c in zip(b["program"]["nodes"], other["nodes"], strict=True):
                        if a["kind"] == "witness":
                            for side in ("positive", "negative"):
                                for fact in c[side]:
                                    if fact not in a[side]:
                                        a[side].insert(0, copy.deepcopy(fact))
                if op in ("revise", "replace"):
                    self.epoch += 1
                work, requests = self.run(b, exhaustive)
            elif op == "fork":
                self.branches[request["name"]] = copy.deepcopy(b)
                self.current = request["name"]
            elif op == "switch":
                self.current = request["name"]
            elif op == "compact":
                keep = [k for b in self.branches.values() for k in b["requests"]]
                self.archive = [e for e in self.archive if e["key"] in keep]
            elif op == "import":
                for e in request["archive"]:
                    verify.need(evaluate(e["key"]) == e["value"], "corrupt oracle import")
                    verified = add(verified, metric(e["value"]))
                    if not any(e["key"] == old["key"] for old in self.archive):
                        self.archive.insert(0, copy.deepcopy(e))
                self.verification = add(self.verification, verified)
            if op not in ("inspect", "snapshot"):
                self.seq += 1
        observation = self.observe(work, requests, verified)
        if op == "snapshot":
            observation["snapshot"] = self.snapshot()
        if op == "restore":
            observation.update(restored=True, historical_work_retained=False)
        return observation


class Campaign:
    def __init__(self, binary, transcript, records, name):
        self.native = online.Native(binary, args=["circuit"])
        self.oracle = Oracle()
        self.transcript, self.records, self.name = transcript, records, name
        self.prefix, self.count, self.refusals = [], 0, 0

    def exchange(self, request, *, capture=False, exhaustive=True, refused=False):
        request = copy.deepcopy(request)
        if request["op"] not in ("start", "restore"):
            request.setdefault("seq", self.oracle.seq)
            request.setdefault("epoch", self.oracle.epoch)
        reply = self.native.exchange(request)
        self.transcript.extend(self.native.last_line)
        self.prefix.append(request)
        self.count += 1
        if refused:
            verify.need(not reply["ok"], "native accepted invalid circuit request: " + self.name)
            self.refusals += 1
        else:
            verify.need(reply["ok"], "native refused circuit request: " + reply.get("error", ""))
            expected = self.oracle.apply(request, exhaustive)
            agree(reply["observation"], expected, self.name + ": " + request["op"])
        if capture:
            self.records.append({"case": self.name + "-" + str(self.count),
                "prefix": copy.deepcopy(self.prefix), "reply": reply,
                "raw_reply": self.native.last_line.decode()})
        return reply.get("observation", reply)

    def reject(self, request, capture=False):
        self.exchange(request, refused=True, capture=capture)
        self.exchange({"op": "inspect"})

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.native.__exit__(*args)


def binary_family(n, equal=False):
    nodes = [leaf([entry(0, [0]), entry(1, [0 if equal else 1])])]
    nodes += [{"kind": "join", "left": i - 1, "right": 0} for i in range(1, n)]
    return program(1, nodes)


def campaigns(binary, hma_cases):
    transcript, records, results = bytearray(), [], {}
    coupled = program(2, [leaf([entry(0, [0, 0], [(0, 0)]), entry(1, [3, 0], [(0, 1)]),
        entry(2, [3, 0], [(0, 1)])]), leaf([entry(0, [0, 2], [(0, 1), (1, 0)]),
        entry(1, [2, 0], [(0, 1), (1, 1)])]), {"kind": "join", "left": 0, "right": 1}])
    with Campaign(binary, transcript, records, "coupled") as c:
        r = c.exchange({"op": "start", "program": coupled, "preference": linear(2)}, capture=True)
        verify.need([e["id"] for e in r["frontier"]] == [2, 3, 4, 5], "boundary-dependent alternatives lost")
        reachable = []
        for e in r["frontier"]:
            selected = c.exchange({"op": "preference", "preference": aspiration(e)}, capture=e["id"] == 4)
            verify.need(selected["selected"]["id"] == e["id"] and selected["work"] == zero(),
                        "frontier identity not selectable without reevaluation")
            reachable.append(e["id"])
        # Explicitly forgetting a separator changes the declared problem.
        projected = copy.deepcopy(coupled)
        projected["nodes"].insert(1, {"kind": "project", "source": 0, "keep": []})
        projected["nodes"][-1].update(left=1, right=2)
        projected["root"] = 3
        c.exchange({"op": "revise", "program": projected, "preference": linear(2)})
        c.exchange({"op": "revise", "program": coupled, "preference": linear(2)})
        results["coupled"] = {"frontier_ids": reachable, "requests": c.count,
                              "boundary_interactions_checked": True, "full_identity_reachability": True}
    hidden = program(2, [leaf([entry(0, [0, 0]), entry(1, [2, 2]), entry(2, [0, 0])]),
                         {"kind": "project", "source": 0, "keep": []}])
    with Campaign(binary, transcript, records, "reuse") as c:
        c.exchange({"op": "start", "program": hidden, "preference": linear(2)}, capture=True)
        changed = copy.deepcopy(hidden["nodes"][0])
        changed["entries"][1]["profile"] = [3, 3]
        r = c.exchange({"op": "replace", "index": 0, "node": changed}, capture=True)
        verify.need(r["work"]["evaluations"] == 1, "hidden edit needlessly recomputed ancestor")
        visible = copy.deepcopy(changed)
        visible["entries"][0]["profile"] = [4, 4]
        c.exchange({"op": "replace", "index": 0, "node": visible})
        r = c.exchange({"op": "revise", "program": hidden, "preference": linear(2)}, capture=True)
        verify.need(r["work"] == zero(), "A-B-C-A revisit did not reuse accumulated evidence")
        c.exchange({"op": "fork", "name": "historical"})
        c.exchange({"op": "replace", "index": 0, "node": changed})
        c.exchange({"op": "switch", "name": "main"})
        snapshot = c.exchange({"op": "snapshot"}, capture=True)["snapshot"]
        before = len(c.oracle.archive)
        compacted = c.exchange({"op": "compact"})
        verify.need(compacted["archive_entries"] < before, "compaction retained irrelevant historical archive")
        c.exchange({"op": "replace", "index": 0, "node": visible})
        imported = c.exchange({"op": "import", "archive": snapshot["archive"]}, capture=True)
        verify.need(imported["verification_work"]["evaluations"] == len(snapshot["archive"]),
                    "external validation was not charged")
        r = c.exchange({"op": "revise", "program": hidden, "preference": linear(2)})
        verify.need(r["work"] == zero(), "imported certified evidence not reused")
        corrupt = copy.deepcopy(snapshot["archive"])
        corrupt[0]["value"]["normalization_tests"] += 1
        c.reject({"op": "import", "archive": corrupt}, capture=True)
        c.reject({"op": "import", "archive": snapshot["archive"] * 2})
        results["reuse"] = {"requests": c.count, "hidden_edit_new_evaluations": 1,
            "revisit_new_evaluations": 0, "archive_before_compaction": before,
            "archive_after_compaction": compacted["archive_entries"],
            "import_verification": imported["verification_work"], "atomic_refusals": c.refusals}
    witness = program(2, [leaf([entry(0, [0, 2], [(0, 0)]), entry(1, [2, 0], [(0, 1)]),
        entry(2, [1, 1], [(0, 2)]), entry(3, [1, 1], [(0, 2)])]),
        {"kind": "witness", "source": 0, "scope": [0], "positive": [], "negative": []}])
    with Campaign(binary, transcript, records, "witness") as c:
        r = c.exchange({"op": "start", "program": witness, "preference": linear(2)}, capture=True)
        verify.need(r["frontier"] == [], "unknown evidence admitted")
        c.exchange({"op": "witness", "index": 1, "positive": True, "fact": [[0, 0]]})
        c.exchange({"op": "fork", "name": "other"})
        c.exchange({"op": "witness", "index": 1, "positive": True, "fact": [[0, 1]]})
        c.exchange({"op": "switch", "name": "main"})
        c.exchange({"op": "witness", "index": 1, "positive": True, "fact": [[0, 2]]})
        r = c.exchange({"op": "witness", "index": 1, "positive": False, "fact": [[0, 0]]}, capture=True)
        verify.need([e["id"] for e in r["frontier"]] == [2, 3], "conflicting evidence not withdrawn")
        r = c.exchange({"op": "merge", "name": "other"}, capture=True)
        verify.need([e["id"] for e in r["frontier"]] == [1, 2, 3], "branch evidence union incorrect")
        for fact in ([[0, 2]], [[0, 99]]):
            r = c.exchange({"op": "witness", "index": 1, "positive": True, "fact": fact})
            verify.need(r["work"] == zero(), "redundant/irrelevant witness recomputed semantic frames")
        saved = c.exchange({"op": "snapshot"}, capture=True)["snapshot"]
        c.exchange({"op": "fork", "name": "incompatible"})
        revised = copy.deepcopy(witness["nodes"][0])
        revised["entries"][0]["profile"] = [9, 9]
        c.exchange({"op": "replace", "index": 0, "node": revised})
        c.exchange({"op": "switch", "name": "main"})
        c.reject({"op": "merge", "name": "incompatible"})
        c.reject({"op": "witness", "index": 1, "positive": True, "fact": [[1, 2]]})
        results["witness"] = {"requests": c.count, "merged_frontier_ids": [1, 2, 3],
            "conflict_withdrawal": True, "redundant_evidence_new_evaluations": 0,
            "atomic_refusals": c.refusals}
    restored_transcripts = []
    for repeat in range(2):
        local = bytearray()
        with Campaign(binary, local, records if repeat == 0 else [], "restore") as c:
            r = c.exchange({"op": "restore", "snapshot": saved}, capture=True)
            verify.need(r["work"] == zero() and not r["historical_work_retained"],
                        "restoration charged false semantic/history work")
            c.exchange({"op": "preference", "preference": aspiration(entry(3, [1, 1]))})
            c.exchange({"op": "witness", "index": 1, "positive": False, "fact": [[0, 2]]})
            c.exchange({"op": "merge", "name": "other"})
            c.exchange({"op": "snapshot"})
        transcript.extend(local)
        restored_transcripts.append(bytes(local))
    verify.need(restored_transcripts[0] == restored_transcripts[1], "restored suffix not byte-exact")
    corrupt_snapshot = copy.deepcopy(saved)
    corrupt_snapshot["archive"][0]["value"]["table"]["capacity"] += 1
    with Campaign(binary, transcript, records, "bad-restore") as c:
        c.exchange({"op": "restore", "snapshot": corrupt_snapshot}, refused=True, capture=True)
        for field, value in (("next_seq", 0), ("epoch", saved["next_seq"]),
                             ("current", "absent"), ("schema", 2)):
            bad = copy.deepcopy(saved)
            bad[field] = value
            c.exchange({"op": "restore", "snapshot": bad}, refused=True)
        bad = copy.deepcopy(saved)
        bad.update(next_seq=2, epoch=1)
        c.exchange({"op": "restore", "snapshot": bad}, refused=True)
        c.exchange({"op": "restore", "snapshot": saved})
    results["reconstruction"] = {"snapshot_contains_historical_work": False,
        "semantic_views_reconstructed": True, "restored_suffix_byte_exact": True,
        "restored_suffix_sha256": hashlib.sha256(restored_transcripts[0]).hexdigest()}
    # Each branch discovers one premise. Only their combined evidence can
    # qualify the joint decision; merging answer lists would miss it entirely.
    cross = program(2, [leaf([entry(0, [0, 2], [(0, 7)])]),
        leaf([entry(0, [1, 0], [(1, 9)])]),
        {"kind": "witness", "source": 0, "scope": [0], "positive": [], "negative": []},
        {"kind": "witness", "source": 1, "scope": [1], "positive": [], "negative": []},
        {"kind": "join", "left": 2, "right": 3}])
    with Campaign(binary, transcript, records, "cross-branch") as c:
        c.exchange({"op": "start", "program": cross, "preference": linear(2)})
        c.exchange({"op": "fork", "name": "right"})
        right = c.exchange({"op": "witness", "index": 3, "positive": True, "fact": [[1, 9]]})
        c.exchange({"op": "switch", "name": "main"})
        left = c.exchange({"op": "witness", "index": 2, "positive": True, "fact": [[0, 7]]})
        joined = c.exchange({"op": "merge", "name": "right"}, capture=True)
        verify.need(not left["frontier"] and not right["frontier"] and
                    joined["frontier"] == [entry(0, [1, 2])],
                    "cross-input support failed to derive the two-premise decision")
        verify.need(joined["work"]["evaluations"] == 2, "combined support reuse accounting differs")
        withdrawn = c.exchange({"op": "witness", "index": 2, "positive": False, "fact": [[0, 7]]})
        verify.need(not withdrawn["frontier"] and withdrawn["work"] == zero(),
                    "conflict did not revoke the joint decision using retained evidence")
        results["cross_branch_compounding"] = {"requests": c.count,
            "separate_branch_frontier_sizes": [0, 0], "combined_frontier": joined["frontier"],
            "combined_new_evaluations": 2, "conflict_reuses_empty_result": True}
    # Explicit 3-way coupling: no pairwise independence assumption is made.
    nodes = [leaf([entry(v, [-v if j == i else 0 for j in range(3)], [(i, v)])
                   for v in range(2)]) for i in range(3)]
    nodes += [{"kind": "join", "left": 0, "right": 1}, {"kind": "join", "left": 3, "right": 2}]
    allowed = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
    nodes += [leaf([entry(i, [0, 0, 0], list(enumerate(v))) for i, v in enumerate(allowed)]),
              {"kind": "join", "left": 4, "right": 5}]
    with Campaign(binary, transcript, records, "higher-order") as c:
        r = c.exchange({"op": "start", "program": program(3, nodes), "preference": linear(3)}, capture=True)
        verify.need(len(r["frontier"]) == 3, "higher-order interaction factor not enforced")
        results["higher_order"] = {"syntactic_capacity": r["capacity"],
            "feasible_assignments": 4, "frontier": r["frontier"], "selected_leaf_count": len(r["realization"]["leaves"])}
    union = program(1, [leaf([entry(0, [-1]), entry(1, [2])]),
        leaf([entry(0, [-1]), entry(1, [3])]), {"kind": "union", "left": 0, "right": 1}])
    with Campaign(binary, transcript, records, "union") as c:
        c.exchange({"op": "start", "program": union, "preference": linear(1)}, capture=True)
        c.exchange({"op": "preference", "preference": aspiration(entry(2, [-1]))}, capture=True)
    with Campaign(binary, transcript, records, "edge-cases") as c:
        p = program(0, [leaf([entry(0, []), entry(1, [])])])
        r = c.exchange({"op": "start", "program": p, "preference": aspiration(entry(1, []))}, capture=True)
        verify.need(r["selected"]["id"] == 1 and len(r["frontier"]) == 2, "zero-axis identities lost")
        c.exchange({"op": "revise", "program": program(0, [leaf([], 8)]), "preference": linear(0)})
        invalid = [
            {"op": "inspect", "seq": 0}, {"op": "inspect", "epoch": 100},
            {"op": "inspect", "extra": 1}, {"op": "unknown"},
            {"op": "replace", "index": 0, "node": {"kind": "join", "left": 0, "right": 0}},
            {"op": "replace", "index": 0, "node": leaf([entry(0, []), entry(0, [])])},
            {"op": "replace", "index": 0, "node": leaf([entry(0, [1])])},
            {"op": "replace", "index": 0, "node": leaf([entry(0, [], [(0, 0), (0, 1)])])},
            {"op": "replace", "index": 0, "node": leaf([entry(2, [])], 1)},
            {"op": "preference", "preference": {"kind": "linear", "weights": [-1]}},
            {"op": "fork", "name": "main"}, {"op": "switch", "name": "absent"},
            {"op": "revise", "program": {**p, "root": 3}, "preference": linear(0)}]
        for request in invalid:
            c.reject(request)
        missing = program(1, [leaf([entry(0, [0])]), {"kind": "witness", "source": 0,
            "scope": [0], "positive": [[[0, 0]]], "negative": []}])
        r = c.exchange({"op": "revise", "program": missing, "preference": linear(1)})
        verify.need(r["frontier"] == [] and r["witnesses"][0]["colors"][0]["status"] == "missing-scope",
                    "missing witness scope admitted")
        results["edge_cases"] = {"requests": c.count, "atomic_refusals": c.refusals,
            "empty_and_zero_axes": True, "missing_scope_fail_closed": True}
    family = []
    for n, equal in [(1, False), (2, False), (4, False), (8, False), (8, True), (64, False)]:
        with Campaign(binary, transcript, records, "family-" + str(n) + "-" + str(equal)) as c:
            r = c.exchange({"op": "start", "program": binary_family(n, equal),
                            "preference": linear(1)}, exhaustive=n <= 8, capture=n == 64)
            verify.need(r["capacity"] == 2 ** n, "binary capacity incorrect")
            verify.need(len(r["frontier"]) == (2 ** n if equal else 1), "binary frontier incomplete")
            verify.need(len(r["realization"]["leaves"]) == n, "binary choice reconstruction incomplete")
            if n == 64:
                verify.need(r["work"] == {"evaluations": 65, "normalization_tests": 67,
                    "join_tests": 63, "normalizer_inputs": 66}, "large-family measured work incorrect")
            c.exchange({"op": "revise", "program": binary_family(n, equal),
                        "preference": aspiration(entry(r["capacity"] - 1 if equal else 0, [0]))}, exhaustive=n <= 8)
            family.append({"factors": n, "equal_profiles": equal, "syntactic_capacity": r["capacity"],
                "frontier_count": len(r["frontier"]), "work": r["work"],
                "exhaustively_enumerated_in_gate": n <= 8, "reconstructed_leaves": len(r["realization"]["leaves"])})
    results["binary_families"] = family
    results["hma_instances"] = []
    for name, points, capacity in hma_cases:
        with Campaign(binary, transcript, records, "hma-" + name) as c:
            entries = [entry(e["id"], e["profile"]) for e in sorted(points, key=lambda e: e["id"])]
            r = c.exchange({"op": "start", "program": program(3, [leaf(entries, capacity)]),
                            "preference": linear(3)}, capture=True)
            for e in r["frontier"]:
                selected = c.exchange({"op": "preference", "preference": aspiration(e)})
                verify.need(selected["selected"]["id"] == e["id"], "HMA identity not reachable")
            results["hma_instances"].append({"instance": name, "original_definition_minima": len(points),
                "pareto_frontier": r["frontier"], "selected": r["selected"], "requests": c.count})
    results["captured_kernel_prefixes"] = len(records)
    results["native_response_count"] = transcript.count(b"\n")
    return results, bytes(transcript), records


def hma_inputs(build, lean):
    cases = []
    for name in ("X", "D", "E-empty", "E-singleton", "arena"):
        source = verify.read_json(ROOT / "solver/instances" / (name + ".json"))
        result = verify.compute_expected(source, build_dir=build, lean=lean)
        resources = [2, 1, 0] if name == "X" else [1] * len(source["axes"])
        cases.append((name, pareto_check.hma_points(source, result, resources), 2 ** len(source["axes"])))
    return cases


def trailing_output_control():
    code = ('import sys\n'
            'sys.stdin.readline()\n'
            'print(\'{"ok":false,"error":"control"}\',flush=True)\n'
            'sys.stdin.read()\n'
            'print("unexpected trailing output",flush=True)\n')
    try:
        with online.Native(Path(sys.executable), args=["-c", code]) as native:
            native.exchange({"op": "control"})
    except verify.Rejected as error:
        verify.need(str(error) == "unexpected native trailing output after final response",
                    "trailing-output control failed for an unrelated reason")
    else:
        raise verify.Rejected("trailing native output was silently ignored")


def typed_output_control(records):
    original = records[0]["reply"]["observation"]
    verify.need(type(original["next_seq"]) is int and original["next_seq"] == 1,
                "missing integer-versus-Boolean receipt control")
    wrong = copy.deepcopy(original)
    wrong["next_seq"] = True
    try:
        agree(wrong, original, "Boolean clock corruption")
    except verify.Rejected:
        return
    raise verify.Rejected("Boolean was accepted in place of an integer receipt field")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hma-circuit-") as tmp:
            tmp = Path(tmp)
            build = args.lean_dir or tmp / "proof"
            if args.lean_dir is None:
                reasoning.cold_build(build, args.lean, ["circuit"], extra_modules=["BinaryCircuit"])
            binary = Path(os.environ["HMA_REASONING_BINARY"]) if os.environ.get("HMA_REASONING_BINARY") else \
                reasoning.build_binary(build, args.lean, tmp / "native", ["circuit"])
            instances = hma_inputs(build, args.lean)
            first, first_bytes, records = campaigns(binary, instances)
            second, second_bytes, _ = campaigns(binary, instances)
            verify.need(first == second and first_bytes == second_bytes,
                        "complete circuit campaign is not byte-exact deterministic")
            kernel = circuit_certificates.check(records, build, args.lean, tmp)
            trailing_output_control()
            typed_output_control(records)
            result = {"schema": 1, "status": "PASS", "campaign": first,
                "native_byte_exact": True, "native_sha256": hashlib.sha256(first_bytes).hexdigest(),
                "native_trailing_output_rejected": True,
                "typed_observation_corruption_rejected": True,
                "kernel_receipts": kernel,
                "scope": "finite additive keyed circuits; exact declared model and counted operations"}
            path = ROOT / "solver/results/circuit.json"
            if args.record:
                path.write_text(verify.canonical(result))
            else:
                verify.need(verify.canonical(verify.read_json(path)) == verify.canonical(result),
                            "recorded circuit validation differs")
            print("CIRCUIT PASS: exhaustive small-graph agreement, complete identity reachability, "
                  "64-factor reconstruction, cumulative archive reuse, scoped conflict refusal, "
                  "kernel-captured native transitions, byte-exact replay")
            print(verify.canonical(result), end="")
        return 0
    except (OSError, ValueError, RuntimeError) as error:
        print("CIRCUIT REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
