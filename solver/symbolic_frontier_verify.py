#!/usr/bin/env python3
"""Check a client Pareto certificate using only an authoritative family oracle.

The caller binds count and select to one unchanged source generation/root.
No client search state, coordinate domain, profile histogram or claimed
completion bit is trusted. A refusal or work limit is not a certificate.
"""
from __future__ import annotations

def natural(value):
    if type(value) is int and value >= 0:
        return value
    if (type(value) is str and value and value.isascii() and value.isdecimal()
            and (value == "0" or value[0] != "0")):
        return int(value)
    raise ValueError("expected canonical natural")


def normalize_predicate(value, d, depth=0):
    if depth > 64 or not isinstance(value, dict):
        raise ValueError("invalid predicate")
    op = value.get("op")
    if op in ("true", "false") and set(value) == {"op"}:
        return {"op": op}
    if op == "caps" and set(value) == {"op", "values"} and isinstance(value["values"], list) and len(value["values"]) == d:
        return {"op": op, "values": [None if v is None else str(natural(v)) for v in value["values"]]}
    if op == "linear" and set(value) == {"op", "weights", "bound"} and isinstance(value["weights"], list) and len(value["weights"]) == d:
        return {"op": op, "weights": [str(natural(v)) for v in value["weights"]], "bound": str(natural(value["bound"]))}
    if op in ("and", "or") and set(value) == {"op", "args"} and isinstance(value["args"], list):
        return {"op": op, "args": [normalize_predicate(v, d, depth+1) for v in value["args"]]}
    if op == "not" and set(value) == {"op", "arg"}:
        return {"op": op, "arg": normalize_predicate(value["arg"], d, depth+1)}
    raise ValueError("invalid predicate")


def verify_frontier(dimensions, base, points, complete, count, select, *, limit=100000):
    """count(predicate)->natural; select(predicate, ordinal)->original rank.

    The oracle semantics must quantify universally over actual terminal outcomes
    and enforce the source goal. On success all emitted profiles and their
    counts/rank endpoints are checked, and complete is true iff no feasible
    policy survives the independent orthant subtraction.
    """
    if type(dimensions) is not int or dimensions < 1 or type(complete) is not bool:
        raise ValueError("invalid frontier contract")
    if type(limit) is not int or limit < 1:
        raise ValueError("invalid verification limit")
    base = normalize_predicate(base, dimensions)
    work = {"queries": 0, "selections": 0, "box_steps": 0}
    cache = {}

    def predicate(b):
        caps = {"op": "caps", "values": [None if v is None else str(v) for v in b]}
        return caps if base == {"op": "true"} else {"op": "and", "args": [base, caps]}

    def spend(field):
        work[field] += 1
        if sum(work.values()) > limit:
            raise ValueError("frontier verification work limit")

    def query(b):
        b = tuple(b)
        if b not in cache:
            spend("queries")
            cache[b] = natural(count(predicate(b)))
        return cache[b]

    def included(a, b):
        return all(y is None or (x is not None and x <= y) for x, y in zip(a, b, strict=True))

    def add(boxes, b):
        if not query(b):
            return
        for x in boxes:
            spend("box_steps")
            if included(b, x):
                return
        kept = []
        for x in boxes:
            spend("box_steps")
            if not included(x, b):
                kept.append(x)
        boxes[:] = kept + [b]

    initial = (None,) * dimensions
    boxes = [initial] if query(initial) else []
    seen = set()
    total = 0
    for point in points:
        spend("box_steps")
        if not isinstance(point, dict) or not {"profile", "count", "first", "last", "predicate"} <= point.keys():
            raise ValueError("invalid frontier point")
        p = tuple(map(natural, point["profile"]))
        if len(p) != dimensions or p in seen:
            raise ValueError("duplicate or wrong-width frontier profile")
        if not any(included(p, b) for b in boxes):
            raise ValueError("profile is outside uncovered region")
        q = query(p)
        if q == 0 or q != natural(point["count"]):
            raise ValueError("incorrect frontier multiplicity")
        for i, x in enumerate(p):
            if x > 0 and query(p[:i] + (x - 1,) + p[i + 1:]):
                raise ValueError("strictly dominated profile")
        expected = predicate(p)
        # Recompute the predicate instead of trusting the emitted policy family.
        if point["predicate"] != expected:
            raise ValueError("incorrect frontier predicate")
        spend("selections")
        if natural(select(expected, 0)) != natural(point["first"]):
            raise ValueError("incorrect first original rank")
        spend("selections")
        if natural(select(expected, q - 1)) != natural(point["last"]):
            raise ValueError("incorrect last original rank")
        seen.add(p)
        total += q
        next_boxes = []
        for b in boxes:
            for i, x in enumerate(p):
                if x == 0:
                    continue
                spend("box_steps")
                upper = x - 1 if b[i] is None else min(b[i], x - 1)
                add(next_boxes, b[:i] + (upper,) + b[i + 1:])
        boxes = next_boxes
    if complete != (not boxes):
        raise ValueError("incorrect frontier completion")
    return {"complete": complete, "distinct": len(seen), "identities": str(total),
            "remaining_boxes": len(boxes), "work": work}
