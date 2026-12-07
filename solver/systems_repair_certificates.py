"""Complete typed cache-state kernel receipts using the adaptive source projection."""
from __future__ import annotations

import copy

import adaptive_certificates as adaptive
import verify


def corruptions(records):
    def choose(predicate, label):
        for index, record in enumerate(records):
            if record["reply"]["ok"] and predicate(record):
                return index, copy.deepcopy(record)
        raise verify.Rejected("missing systems repair false-claim fixture: " + label)

    i, r = choose(lambda r: r["extra"]["planning"]["archive"], "archive entry")
    r["extra"]["planning"]["archive"].pop()
    yield "omitted-policy-cache-entry", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["archive"], "semantic state key")
    r["extra"]["planning"]["archive"][0]["key"]["state"]["actualCost"] = [999]
    yield "rewritten-semantic-state-key", i, r
    i, r = choose(lambda r: any(e["signature"]["kind"] == "leaf" and e["signature"]["profile"]
                               for e in r["extra"]["planning"]["archive"]), "leaf signature")
    entry = next(e for e in r["extra"]["planning"]["archive"] if e["signature"]["kind"] == "leaf")
    entry["signature"]["profile"][0] += 1
    yield "changed-scalar-or-resource-leaf-signature", i, r
    i, r = choose(lambda r: any(e["signature"]["kind"] == "step"
                               for e in r["extra"]["planning"]["archive"]), "dependency version")
    entry = next(e for e in r["extra"]["planning"]["archive"] if e["signature"]["kind"] == "step")
    entry["signature"]["branches"][0]["outcomes"][0]["version"] = 999
    yield "unbacked-child-version", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["archive"], "cached sample")
    r["extra"]["planning"]["archive"][0]["values"][0]["feasible"] = False
    yield "rewritten-cached-sample-feasibility", i, r
    i, r = choose(lambda r: len(r["extra"]["planning"]["archive"]) > 1, "ordered provenance")
    r["extra"]["planning"]["archive"].reverse()
    yield "reordered-historical-policy-versions", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["dominance"], "cached comparison")
    entry = r["extra"]["planning"]["dominance"][0]
    entry["value"] = not entry["value"]
    yield "false-cached-dominance", i, r
    i, r = choose(lambda r: r["extra"]["rootVersion"] is not None, "root provenance")
    r["extra"]["rootVersion"] = 999
    yield "unbacked-current-root-version", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["scalar"] is not None, "scalar source")
    r["extra"]["planning"]["scalar"]["source"]["nextSeq"] += 1
    yield "stale-complete-scalar-source", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["scalar"] is not None, "scalar objective")
    r["extra"]["planning"]["scalar"]["weights"][0] += 1
    yield "changed-scalar-objective-weights", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["scalar"] is not None, "scalar sample score")
    r["extra"]["planning"]["scalar"]["values"][0]["profile"][0] += 1
    yield "changed-correlated-scalar-score", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["scalar"] is not None, "scalar source budget")
    r["extra"]["planning"]["scalar"]["remaining"] += 1
    yield "replenished-scalar-source-budget", i, r
    i, r = choose(lambda r: "planning_repair" in r["reply"]["observation"] and
                  r["reply"]["observation"]["planning_repair"]["policy_work"]["recomputed"] > 0,
                  "cold planning work")
    r["reply"]["observation"]["planning_repair"]["policy_work"]["recomputed"] = 0
    yield "erased-actual-planning-work", i, r
    i, r = choose(lambda r: "planning_repair" in r["reply"]["observation"] and
                  r["reply"]["observation"]["planning_repair"]["current_prepared_reused"],
                  "warm planning work")
    r["reply"]["observation"]["planning_repair"]["policy_work"]["local_checks"] = 1
    yield "fabricated-warm-signature-traversal", i, r
    i, r = choose(lambda r: bool(r["recipe"]), "accepted reconstruction recipe")
    r["recipe"].pop()
    yield "truncated-cache-reconstruction-recipe", i, r


def check(records, build, lean, temporary):
    result = adaptive.check(records, build, lean, temporary, corruption_cases=corruptions,
                            rejection_controls=(
                                ("no retained policy", "invalidated-policy-accepted"),
                                ("migration overhead", "unfunded-migration-accepted"),
                                ("stale systems sequence", "stale-cache-operation-accepted")))
    result["complete_policy_cache_and_scalar_source"] = True
    result["projection_shared_with_adaptive_receipts"] = True
    return result
