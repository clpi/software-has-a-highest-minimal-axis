#!/usr/bin/env python3
"""Adversarial native checks for shared finite-system planning repair.

Every accepted response is compared with independent exhaustive policy
enumeration and a separate archive-accounting oracle. Hand-computed resource
examples distinguish correlated minimax from coordinate envelopes, exercise
history reuse after source metadata changes, and detect state rollback.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

import adaptive_check as ac
import circuit_check
import reasoning
import systems_check as sc
import verify


ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    verify.need(condition, "systems repair: " + message)


def linear(*weights):
    return {"kind": "linear", "weights": list(weights)}


def prepared(campaign, *, scalar=False, capture=False):
    return campaign.exchange({"op": "scalar_prepare" if scalar else "frontier_prepare"}, capture=capture)


def receipt(observation):
    value = observation["planning_repair"]
    require(type(value["root_reused"]) is bool and type(value["current_prepared_reused"]) is bool,
            "reuse flags must be Booleans")
    for group in ("policy_work", "dominance_work"):
        require(all(type(number) is int and number >= 0 for number in value[group].values()),
                "work counts must be nonnegative integers")
    return value


def no_rebuild(observation, *, current=False):
    value = receipt(observation)
    require(value["root_reused"], "an unchanged historical policy root was not reused")
    require(value["policy_work"]["recomputed"] == 0 and value["policy_work"]["produced_policies"] == 0,
            "unchanged policy payloads were rebuilt")
    require(value["dominance_work"]["computed"] == 0, "unchanged dominance values were recomputed")
    if current:
        require(value["current_prepared_reused"], "current prepared source missed the direct reuse path")
        require(not any(value["policy_work"].values()) and not any(value["dominance_work"].values()),
                "current prepared reuse traversed signatures, cache entries, or dominance pairs")
    else:
        require(not value["current_prepared_reused"], "historical reuse was mislabeled current prepared reuse")
        require(value["policy_work"]["local_checks"] > 0,
                "historical signatures were reused without checking their current dependencies")
    return value


def refuse_without_mutation(campaign, request, *, capture=False):
    before = campaign.exchange({"op": "snapshot"})
    campaign.reject(request, capture=capture)
    after = campaign.exchange({"op": "snapshot"})
    sc.agree(after, before, "refused request changed state, work, retained policy, or accepted recipe")


def query(campaign, *weights):
    return campaign.exchange({"op": "joint_frontier", "preference": linear(*weights)})["joint_frontier"]


def correlated_model():
    # Root chooses A or B. A then has two environmental outcomes (0,10)
    # and (10,0); B deterministically yields (6,6). Both need two rounds.
    return sc.model([0, 1, 2, 3], [0, 1, 0, 0], [
        sc.edge(0, 0, [0, 0], 1), sc.edge(0, 1, [0, 0], 2),
        sc.edge(1, 0, [0, 10], 3), sc.edge(1, 1, [10, 0], 3),
        sc.edge(2, 0, [6, 6], 3),
    ])


def policy_label(value):
    return value["joint_policy"]["action"]["move"]["label"]


def campaigns(binary):
    report, transcript, records = {}, bytearray(), []
    baseline, cheap = sc.loop((10,)), sc.loop((1,))

    with ac.Campaign(binary, transcript, records, "current-metadata-and-ledger") as c:
        c.exchange(ac.start_request(baseline, horizon=2))
        c.exchange({"op": "migrate", **ac.candidate(cheap)})
        ac.adapt(c)
        first = receipt(prepared(c, capture=True))
        require(not first["root_reused"] and first["policy_work"]["recomputed"] > 0,
                "cold preparation falsely claimed history reuse")
        warm = no_rebuild(prepared(c, capture=True), current=True)
        require(warm["root_version"] == first["root_version"], "warm root identity changed")
        c.exchange({"op": "parameters", "horizon": 2, "weights": [1]})
        after_parameters = no_rebuild(prepared(c))
        require(after_parameters["root_version"] == first["root_version"],
                "sequence-only parameter mutation created a new historical root")
        c.exchange({"op": "compare", "before": sc.loop((4,)), "after": sc.loop((3,)), "cost_mode": True})
        metadata = no_rebuild(prepared(c, capture=True))
        require(metadata["root_version"] == first["root_version"],
                "unrelated evidence and clocks contaminated semantic cache identity")
        require(query(c, 1)["selected"]["profile"] == [2], "metadata edit changed resource promise")
        refuse_without_mutation(c, {"op": "frontier_prepare", "seq": 0})
        refuse_without_mutation(c, {"op": "joint_frontier_tick", "preference": linear(1), "outcome": 99},
                                capture=True)
        old = c.exchange({"op": "inspect"})
        tick = c.exchange({"op": "joint_frontier_tick", "preference": linear(1), "outcome": 0}, capture=True)
        require(tick["next_seq"] == old["next_seq"] + 1 and tick["epoch"] == old["epoch"],
                "cached execution restored historical sequence or epoch")
        require(tick["cumulative_queries"] == old["cumulative_queries"] + 1 and
                tick["archive_entries"] == old["archive_entries"],
                "cached execution replaced current evidence/accounting with old source metadata")
        require(tick["actual_cost"] == [1] and tick["reference_cost"] == [10],
                "cached execution did not use current cumulative ledgers")
        require(tick["adaptive"]["saved"]["original_point"]["profile"] == [2],
                "cached execution changed the retained original promise")
        retained_snapshot = c.exchange({"op": "snapshot"})["snapshot"]
        retained_suffix = [{"op": "joint_continue", "outcome": 0}, {"op": "inspect"}]
        retained_bytes = []
        for request in retained_suffix:
            c.exchange(request)
            retained_bytes.append(c.native.last_line)
        require(c.oracle.core["actualCost"] == [2] and c.oracle.core["referenceCost"] == [20],
                "retained continuation failed its original two-round ledger")
        report[c.name] = {**c.summary(), "cold": first, "current_reuse": warm,
                          "parameter_revalidation": after_parameters, "metadata_revalidation": metadata}

    with ac.Campaign(binary, transcript, records, "cached-retained-reconstruction") as c:
        c.exchange({"op": "restore", "snapshot": retained_snapshot}, capture=True)
        replayed = []
        for request in retained_suffix:
            c.exchange(request)
            replayed.append(c.native.last_line)
        require(replayed == retained_bytes, "retained cached suffix changed after complete recipe reconstruction")
        report[c.name] = c.summary()

    with ac.Campaign(binary, transcript, records, "scalar-correlation-and-weight-history") as c:
        c.exchange(ac.start_request(correlated_model(), horizon=2, weights=[1, 1]))
        ac.adapt(c)
        snapshot = c.exchange({"op": "snapshot"})
        cold_plan = c.exchange({"op": "joint_plan"})
        require(policy_label(cold_plan) == 0 and cold_plan["joint_policy"]["worst_final_value"] == 10,
                "scalar planning replaced correlated worst-case cost with coordinate envelope")
        sc.agree(c.exchange({"op": "snapshot"}), snapshot, "uncached scalar query persisted speculative repair")
        prepared(c)
        frontier = query(c, 1, 1)
        require(len(frontier["points"]) == 1 and frontier["selected"]["profile"] == [6, 6] and
                frontier["tree"]["action"]["move"]["label"] == 1,
                "coordinate frontier lost its distinct robust-envelope objective")
        scalar = receipt(prepared(c, scalar=True, capture=True))
        require(scalar["dominance_work"] == {"probes": 0, "reused": 0, "computed": 0},
                "scalar preparation built an irrelevant coordinate dominance table")
        first_scalar_version = scalar["root_version"]
        plan = c.exchange({"op": "joint_plan"}, capture=True)
        require(plan["joint_policy"] == cold_plan["joint_policy"], "scalar cache changed the exact minimax action/value")
        no_rebuild(prepared(c, scalar=True), current=True)
        refuse_without_mutation(c, {"op": "joint_frontier", "preference": linear(1, 1)})
        c.exchange({"op": "parameters", "horizon": 2, "weights": [1, 0]})
        changed = receipt(prepared(c, scalar=True))
        one_axis = c.exchange({"op": "joint_plan"})
        require(policy_label(one_axis) == 1 and one_axis["joint_policy"]["worst_final_value"] == 6,
                "weight edit reused an obsolete scalar objective")
        require(changed["root_version"] != first_scalar_version and changed["policy_work"]["recomputed"] > 0,
                "changed scalar leaf values did not propagate through parent signatures")
        c.exchange({"op": "parameters", "horizon": 2, "weights": [1, 1]})
        restored = no_rebuild(prepared(c, scalar=True, capture=True))
        require(restored["root_version"] == first_scalar_version, "scalar objective rollback missed its original root")
        before = c.exchange({"op": "snapshot"})
        c.exchange({"op": "joint_plan"})
        first_bytes = c.native.last_line
        c.exchange({"op": "joint_plan"})
        require(c.native.last_line == first_bytes, "prepared scalar query changed byte-exactly on repetition")
        sc.agree(c.exchange({"op": "snapshot"}), before, "prepared scalar query mutated cache or accepted recipe")
        refuse_without_mutation(c, {"op": "joint_tick", "outcome": 99}, capture=True)
        scalar_snapshot = c.exchange({"op": "snapshot"})["snapshot"]
        scalar_suffix = [{"op": "joint_plan"}, {"op": "joint_tick", "outcome": 0},
                         {"op": "joint_plan"}, {"op": "joint_tick", "outcome": 1}, {"op": "inspect"}]
        scalar_bytes = []
        for request in scalar_suffix:
            c.exchange(request)
            scalar_bytes.append(c.native.last_line)
        require(c.oracle.core["actualCost"] == [10, 0] and c.oracle.core["horizon"] == 0,
                "cached correlated policy did not execute the admitted environmental branch")
        report[c.name] = {**c.summary(), "resource_selected": frontier["selected"],
                          "scalar_initial": cold_plan["joint_policy"], "scalar_one_axis": one_axis["joint_policy"],
                          "initial_preparation": scalar, "changed_weights": changed, "weight_rollback": restored}

    with ac.Campaign(binary, transcript, records, "scalar-cache-reconstruction") as c:
        c.exchange({"op": "restore", "snapshot": scalar_snapshot}, capture=True)
        replayed = []
        for request in scalar_suffix:
            c.exchange(request)
            replayed.append(c.native.last_line)
        require(replayed == scalar_bytes, "scalar cache reconstruction changed the accepted execution suffix")
        report[c.name] = c.summary()

    with ac.Campaign(binary, transcript, records, "correlated-other-outcome") as c:
        c.exchange(ac.start_request(correlated_model(), horizon=2, weights=[1, 1]))
        ac.adapt(c)
        prepared(c, scalar=True)
        c.exchange({"op": "joint_tick", "outcome": 0})
        c.exchange({"op": "joint_tick", "outcome": 0})
        require(c.oracle.core["actualCost"] == [0, 10], "second environmental trace lost its correlated cost")
        report[c.name] = c.summary()

    with ac.Campaign(binary, transcript, records, "isolated-horizon-rollback-and-cold-query") as c:
        c.exchange(ac.start_request(correlated_model(), horizon=2, weights=[1, 1]))
        ac.adapt(c)
        initial = receipt(prepared(c, scalar=True))
        original = c.exchange({"op": "joint_plan"})["joint_policy"]
        require(original["worst_final_value"] == 10 and original["action"]["move"]["label"] == 0,
                "two-round scalar preparation started with the wrong correlated optimum")
        prepared(c)
        c.exchange({"op": "parameters", "horizon": 1, "weights": [1, 1]})
        c.reject({"op": "joint_frontier", "preference": linear(1, 1)})
        cold_one = c.exchange({"op": "joint_plan"})["joint_policy"]
        require(cold_one["worst_final_value"] == 0 and cold_one["action"]["move"]["label"] == 0,
                "horizon edit kept stale scalar preparation or changed first-action exact-tie selection")
        changed = receipt(prepared(c, scalar=True))
        require(c.exchange({"op": "joint_plan"})["joint_policy"] == cold_one,
                "prepared and Bellman scalar queries disagree on the one-round exact tie")
        c.exchange({"op": "parameters", "horizon": 2, "weights": [1, 1]})
        require(c.exchange({"op": "joint_plan"})["joint_policy"] == original,
                "cold query after horizon rollback retained the obsolete one-round scalar objective")
        restored = no_rebuild(prepared(c, scalar=True))
        require(restored["root_version"] == initial["root_version"] and
                c.exchange({"op": "joint_plan"})["joint_policy"] == original,
                "horizon rollback did not reuse the exact historical root and optimal action")
        report[c.name] = {**c.summary(), "two_round_plan": original, "one_round_cold_plan": cold_one,
                          "initial_preparation": initial, "one_round_preparation": changed,
                          "horizon_rollback": restored}

    candidates = [ac.candidate(sc.loop((4,))), ac.candidate(sc.loop((1,)), [2])]
    for budget, expected in ((2, 7), (1, 8)):
        with ac.Campaign(binary, transcript, records, "funded-lifetime-budget-" + str(budget)) as c:
            c.exchange(ac.start_request(baseline, horizon=2))
            ac.adapt(c, candidates, budget)
            prepared(c, scalar=True)
            plan = c.exchange({"op": "joint_plan"})
            require(plan["joint_policy"]["worst_final_value"] == expected and
                    plan["joint_policy"]["action"]["route"] == [0],
                    "joint repair ignored delayed funding or lifetime migration allowance")
            prepared(c)
            require(query(c, 1)["selected"]["profile"] == [expected],
                    "scalar and one-resource robust objective disagreed on funded migration")
            c.exchange({"op": "joint_frontier_tick", "preference": linear(1), "outcome": 0})
            require(c.oracle.core["actualCost"] == [4] and c.oracle.extra["remaining"] == budget - 1,
                    "first repaired route did not debit lifetime allowance exactly once")
            last = c.exchange({"op": "joint_continue", "outcome": 0})
            require(last["actual_cost"] == [expected] and last["reference_cost"] == [20] and
                    last["adaptive"]["migration_budget_remaining"] == 0,
                    "retained route lost migration overhead, reference credit, or remaining allowance")
            refuse_without_mutation(c, {"op": "migrate", **ac.candidate(sc.loop((1,)))})
            c.exchange({"op": "catalogue", "catalogue": candidates})
            require(c.oracle.extra["remaining"] == 0, "catalogue refresh replenished spent lifetime budget")
            report[c.name] = {**c.summary(), "initial_scalar_plan": plan["joint_policy"],
                              "retained_final_cost": last["actual_cost"]}

    with ac.Campaign(binary, transcript, records, "catalogue-edit-and-historical-root") as c:
        c.exchange(ac.start_request(baseline, horizon=2))
        original = [ac.candidate(sc.loop((4,)))]
        ac.adapt(c, original, 1)
        first = receipt(prepared(c))
        require(query(c, 1)["selected"]["profile"] == [8], "initial provider profile incorrect")
        c.exchange({"op": "catalogue", "catalogue": [ac.candidate(sc.loop((3,)))]})
        edit = receipt(prepared(c))
        require(edit["policy_work"]["recomputed"] > 0 and edit["policy_work"]["reused"] > 0,
                "one provider edit did not both rebuild affected and retain unaffected subproblems")
        require(query(c, 1)["selected"]["profile"] == [6], "provider edit left a stale optimum")
        c.exchange({"op": "catalogue", "catalogue": original})
        rollback = no_rebuild(prepared(c))
        require(rollback["root_version"] == first["root_version"], "provider rollback failed to recover its exact old root")
        require(query(c, 1)["selected"]["profile"] == [8], "historical provider root changed its semantics")
        report[c.name] = {**c.summary(), "initial_preparation": first, "provider_edit": edit,
                          "historical_rollback": rollback}

    with ac.Campaign(binary, transcript, records, "identity-reorder-reuses-dominance") as c:
        c.exchange(ac.start_request(baseline, horizon=1))
        original = [ac.candidate(sc.loop((4,))), ac.candidate(sc.loop((5,)))]
        ac.adapt(c, original, 1)
        prepared(c)
        before = query(c, 1)
        c.exchange({"op": "catalogue", "catalogue": list(reversed(original))})
        changed = receipt(prepared(c))
        after = query(c, 1)
        require(before["selected"]["profile"] == after["selected"]["profile"] == [4] and
                before["selected"]["id"] != after["selected"]["id"] and
                after["tree"]["action"]["route"] == [1],
                "reordered providers borrowed obsolete policy identity or route")
        require(changed["dominance_work"]["computed"] == 0 and changed["dominance_work"]["reused"] > 0,
                "policy identity reorder rebuilt existing profile comparisons")
        report[c.name] = {**c.summary(), "before": before["selected"], "after": after["selected"],
                          "reordered_preparation": changed}

    with ac.Campaign(binary, transcript, records, "off-path-model-edit-and-current-migration") as c:
        c.exchange(ac.start_request(baseline, horizon=2))
        ac.adapt(c, [ac.candidate(sc.loop((4,)))], 1)
        first = receipt(prepared(c))
        revised = sc.model([0, 99], [0, 0], [sc.edge(0, 0, [4], 0), sc.edge(1, 1, [123], 1)])
        c.exchange({"op": "catalogue", "catalogue": [ac.candidate(revised)]})
        changed = no_rebuild(prepared(c))
        require(changed["root_version"] == first["root_version"],
                "unreachable provider model edit invalidated every semantic child key")
        require(query(c, 1)["selected"]["profile"] == [8], "unreachable edit changed the exact resource optimum")
        committed = c.exchange({"op": "joint_frontier_tick", "preference": linear(1), "outcome": 0})
        require(committed["model"] == revised and committed["actual_cost"] == [4] and
                committed["adaptive"]["migration_budget_remaining"] == 0,
                "reused policy migrated to its historical provider model instead of the current provider")
        c.exchange({"op": "joint_continue", "outcome": 0})
        require(c.oracle.core["active"] == revised and c.oracle.core["actualCost"] == [8],
                "retained continuation lost the revised model or counted migration twice")
        report[c.name] = {**c.summary(), "initial_preparation": first, "off_path_revalidation": changed}

    with ac.Campaign(binary, transcript, records, "incurred-additive-and-peak") as c:
        c.exchange(ac.start_request(sc.loop((2, 7)), horizon=2, weights=[1, 1],
                                    context=sc.context(peaks=(False, True))))
        ac.adapt(c)
        prepared(c)
        require(query(c, 1, 1)["selected"]["profile"] == [4, 7], "initial mixed profile incorrect")
        c.exchange({"op": "joint_frontier_tick", "preference": linear(1, 1), "outcome": 0})
        c.exchange({"op": "parameters", "horizon": 2, "weights": [0, 1]})
        next_root = receipt(prepared(c))
        require(not next_root["root_reused"] and query(c, 0, 1)["selected"]["profile"] == [6, 7],
                "replanning reused pre-execution accumulated resources")
        prepared(c, scalar=True)
        require(c.exchange({"op": "joint_plan"})["joint_policy"]["worst_final_value"] == 7,
                "scalar repair added an already incurred peak resource twice")
        report[c.name] = c.summary()

    with ac.Campaign(binary, transcript, records, "empty-resource-zero-horizon") as c:
        c.exchange(ac.start_request(sc.model([0], [0], []), horizon=0, weights=[], context=sc.context(peaks=())))
        ac.adapt(c)
        prepared(c)
        no_rebuild(prepared(c), current=True)
        require(query(c)["selected"]["profile"] == [], "zero-dimensional resource policy disappeared")
        prepared(c, scalar=True)
        no_rebuild(prepared(c, scalar=True), current=True)
        refuse_without_mutation(c, {"op": "joint_plan"})
        report[c.name] = c.summary()

    report["scope"] = {
        "semantic_oracle": "all finite contingent policy identities, complete resource profiles, actual migration and execution interpreter",
        "scalar_oracle": "worst trace of weighted cumulative resources, preserving outcome correlation",
        "cache_oracle": "exact compact keys and ordered local signatures with immutable historical versions",
        "work_oracle": "exact probes, local checks, reused/recomputed subproblems and profile comparisons",
        "current_reuse": "zero signature traversal and zero dominance/archive probes for current prepared sources",
        "rejected_requests": "byte-equivalent snapshots preserve state, work, retained commitments, and accepted recipe",
        "reconstruction": "cached scalar and retained resource suffixes reproduce every native response byte",
    }
    return report, bytes(transcript), records


def kernel_campaigns(binary):
    """Small source prefixes retain every cache field without large replay terms."""
    transcript, records = bytearray(), []
    with ac.Campaign(binary, transcript, records, "kernel-small-cache-history") as c:
        c.exchange(ac.start_request(sc.loop((2,)), horizon=1))
        ac.adapt(c)
        prepared(c, capture=True)
        no_rebuild(prepared(c, capture=True), current=True)
        prepared(c, scalar=True, capture=True)
        snapshot = c.exchange({"op": "snapshot"})["snapshot"]
        c.exchange({"op": "parameters", "horizon": 1, "weights": [2]})
        prepared(c, scalar=True)
        c.exchange({"op": "parameters", "horizon": 1, "weights": [1]})
        no_rebuild(prepared(c, scalar=True, capture=True))
        c.reject({"op": "scalar_prepare", "seq": 0}, capture=True)
    with ac.Campaign(binary, transcript, records, "kernel-small-cache-reconstruction") as c:
        c.exchange({"op": "restore", "snapshot": snapshot}, capture=True)
    with ac.Campaign(binary, transcript, records, "kernel-correlated-scalar") as c:
        c.exchange(ac.start_request(correlated_model(), horizon=2, weights=[1, 1]))
        ac.adapt(c)
        prepared(c, scalar=True, capture=True)
    with ac.Campaign(binary, transcript, records, "kernel-invalidated-retained-policy") as c:
        c.exchange(ac.start_request(sc.loop((2,)), horizon=2))
        ac.adapt(c)
        prepared(c)
        c.exchange({"op": "joint_frontier_tick", "preference": linear(1), "outcome": 0})
        require(c.oracle.extra["saved"]["horizon"] == 1,
                "invalidation fixture needs a genuinely unfinished retained policy")
        c.exchange({"op": "parameters", "horizon": 1, "weights": [1]})
        refuse_without_mutation(c, {"op": "joint_continue", "outcome": 0}, capture=True)
    with ac.Campaign(binary, transcript, records, "kernel-unfunded-migration") as c:
        c.exchange(ac.start_request(sc.loop((2,)), horizon=1))
        candidate = ac.candidate(sc.loop((1,)), [1])
        ac.adapt(c, [candidate], 1)
        require(c.oracle.extra["remaining"] == 1,
                "funding fixture must have positive remaining lifetime allowance")
        refuse_without_mutation(c, {"op": "migrate", **candidate}, capture=True)
    return bytes(transcript), records


def false_claim_controls(records):
    for record in records:
        if record["reply"]["ok"] and "planning_repair" in record["reply"]["observation"]:
            original = record["reply"]
            for name in ("root_version", "policy_archive_entries"):
                altered = copy.deepcopy(original)
                altered["observation"]["planning_repair"][name] += 1
                try:
                    sc.agree(altered, original, "deliberately corrupted planning " + name)
                except verify.Rejected:
                    pass
                else:
                    raise verify.Rejected("systems repair: corrupted cache provenance escaped exact comparison")
            altered = copy.deepcopy(original)
            altered["observation"]["next_seq"] = True
            try:
                sc.agree(altered, original, "deliberately Boolean sequence")
            except verify.Rejected:
                return
            raise verify.Rejected("systems repair: Boolean sequence escaped typed exact comparison")
    raise verify.Rejected("systems repair: no captured preparation for false-claim controls")


def main():
    import systems_repair_certificates
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--binary", type=Path, default=os.environ.get("HMA_REASONING_BINARY"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hma-systems-repair-") as directory:
            temporary = Path(directory)
            build = args.lean_dir or temporary / "proof"
            if args.lean_dir is None:
                reasoning.cold_build(build, args.lean, ["systems"])
            binary = args.binary if args.binary is not None else reasoning.build_binary(
                build, args.lean, temporary / "native", ["systems"])
            first, raw, records = campaigns(binary)
            second, again, _ = campaigns(binary)
            require(first == second and raw == again, "independent native runs differ byte-exactly")
            false_claim_controls(records)
            circuit_check.trailing_output_control()
            kernel_raw, kernel_records = kernel_campaigns(binary)
            print("systems native PASS: " + str(len(first) - 1) + " scenarios, " +
                  str(len(raw.splitlines())) + " responses per run, " +
                  str(len(kernel_records)) + " complete-state kernel fixtures", flush=True)
            kernel = systems_repair_certificates.check(kernel_records, build, args.lean, temporary / "receipts")
            result = {"schema": 1, "status": "PASS", "campaigns": first, "scenario_groups": len(first) - 1,
                      "native_responses_per_run": len(raw.splitlines()), "native_byte_exact": True,
                      "native_sha256": hashlib.sha256(raw).hexdigest(),
                      "kernel_fixture_native_responses": len(kernel_raw.splitlines()), "kernel_receipts": kernel,
                      "native_trailing_output_rejected": True, "cache_provenance_corruption_rejected": True,
                      "typed_observation_corruption_rejected": True}
            destination = ROOT / "solver/results/systems-repair.json"
            if args.record:
                destination.write_text(verify.canonical(result))
            else:
                require(verify.canonical(verify.read_json(destination)) == verify.canonical(result),
                        "recorded systems repair validation differs")
            print("SYSTEMS REPAIR PASS: exact scalar/resource repair, history and current reuse, "
                  "funded migration, refusal atomicity, current-state commits and byte-exact replay")
            print(verify.canonical(result), end="")
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print("SYSTEMS REPAIR REJECTED: " + str(error))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
