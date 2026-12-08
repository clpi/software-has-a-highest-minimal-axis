#!/usr/bin/env python3
"""Cross-check symbolic Pareto pages against actual native source qualification."""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import sys

import symbolic_native_check as sc
from symbolic_frontier_verify import verify_frontier

TRUE = {"op": "true"}


def program_wide(d):
    pc = sc.pc
    control = {"control": True}
    root = pc.expr("eq", control, pc.const(0))
    child = pc.expr("eq", control, pc.const(1))
    instructions = [pc.instruction(0, i, guard_value=root, target=pc.const(1),
                     updates=[(0, pc.const(i))], costs=[0] * d) for i in range(d)]
    for i in range(d):
        guard = pc.expr("and", child, pc.expr("eq", pc.reg(0), pc.const(i)))
        for choice in range(2):
            costs = [0] * d
            costs[i] = choice
            instructions.append(pc.instruction(choice, d + 2*i + choice, guard_value=guard,
                target=pc.const(2), updates=[(0, pc.const(0))], costs=costs))
    p = pc.program(instructions, pc.expr("eq", control, pc.const(2)),
                   owner=pc.expr("sub", pc.const(1), control), modes=("additive",) * d)
    return [pc.start(p, 2, registers=[0])]


def campaign(binary, node, source, recipe, base, name, *, wide=False):
    with sc.NativeCampaign(binary, bytearray(), [], name) as native:
        projection = native.ask("project", source=source, recipe=recipe, limit=1000)["projection"]
        d = projection["dimensions"]
        version = node.ask("compile_dag", projection=projection)["version"]
        page = node.ask("frontier", version=version, predicate=base, limit=1)
        points = list(page["points"])
        while not page["complete"]:
            sc.need(page["cursor"] is not None, "incomplete page lacks cursor")
            page = node.ask("frontier_next", cursor=page["cursor"], limit=1)
            points.extend(page["points"])
        sc.need(not node.ask("structure", version=version)["profile_materialized"], "frontier built a histogram")

        def count(predicate):
            return native.ask("qualify", predicate=predicate)["qualified"]

        def select(predicate, ordinal):
            return native.ask("select", predicate=predicate, ordinal=str(ordinal))["selected"]["id"]

        verified = verify_frontier(d, base, points, True, count, select)
        if wide:
            sc.need(len(points) == 1 and points[0]["profile"] == ["0"]*d and points[0]["count"] == "1",
                    "wide frontier mismatch")
            sc.need(native.observation["total"] == str(2**d), "wide total policy count")
        else:
            model = {"dimensions": d, "states": projection["nodes"]}
            rows = sc.explicit(model, projection["root"], projection["horizon"])
            feasible = [(i, tuple(max(v[j] for v in row["leaves"]) for j in range(d)))
                        for i, row in enumerate(rows) if sc.qualified(row, base)]
            frontier = [(i,p) for i,p in feasible
                        if not any(all(x<=y for x,y in zip(q,p)) and q!=p for _,q in feasible)]
            expected = {}
            for i,p in frontier:
                expected.setdefault(p, []).append(i)
            actual = {tuple(map(int,p["profile"])): (int(p["count"]), int(p["first"]), int(p["last"])) for p in points}
            sc.need(actual == {p:(len(ids),ids[0],ids[-1]) for p,ids in expected.items()}, "native explicit frontier mismatch")

        attacks = 0
        if points:
            for kind in ("count", "first", "last", "predicate", "duplicate", "omitted", "incomplete"):
                corrupted = copy.deepcopy(points)
                complete = True
                if kind in ("count", "first", "last"):
                    corrupted[0][kind] = str(int(corrupted[0][kind])+1)
                elif kind == "predicate":
                    corrupted[0]["predicate"] = {"op":"false"}
                elif kind == "duplicate":
                    corrupted.append(copy.deepcopy(corrupted[0]))
                elif kind == "omitted":
                    corrupted.pop()
                else:
                    complete = False
                try:
                    verify_frontier(d, base, corrupted, complete, count, select)
                except ValueError as error:
                    sc.need("frontier verification work limit" not in str(error), "attack exhausted verification")
                    attacks += 1
                else:
                    raise AssertionError("false frontier certificate accepted: "+kind)
        return {"name":name,"nodes":len(projection["nodes"]),"verified":verified,"false_certificates":attacks}


def main():
    binary = Path(os.environ["HMA_REASONING_BINARY"])
    cases = []
    with sc.Node(bytearray()) as node:
        cases.append(campaign(binary,node,"program",sc.program_diagonal(3),TRUE,"program-diagonal"))
        cases.append(campaign(binary,node,"program",sc.program_masked(),TRUE,"masked-dominance"))
        cases.append(campaign(binary,node,"program",sc.program_gaps(),{"op":"caps","values":[2]},"empty-goal-family"))
        cases.append(campaign(binary,node,"systems",sc.systems_correlated(),TRUE,"systems-correlated"))
        cases.append(campaign(binary,node,"systems",sc.systems_migration(),TRUE,"funded-migration"))
        cases.append(campaign(binary,node,"program",program_wide(32),TRUE,"wide-32",wide=True))
    print("SYMBOLIC FRONTIER NATIVE PASS: "+json.dumps(cases,sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    main()
