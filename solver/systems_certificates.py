"""Ordinary-kernel checks of complete captured OnlineSystems transitions."""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from policy_certificate_check import lean_bool, lean_int, lean_json, lean_list
from circuit_certificates import _wire
import verify


HEADER = r'''import OnlineSystems
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace SystemsReceipt
open Lean

inductive Wire where
  | null
  | bool (value : Bool)
  | number (mantissa : Int) (exponent : Nat)
  | string (value : String)
  | arrayNil
  | arrayCons (head tail : Wire)
  | objectNil
  | objectCons (key : String) (value tail : Wire)
  deriving DecidableEq

def encode : Nat → Json → Option Wire
  | 0, _ => none
  | fuel + 1, value => do
      match value with
      | .null => pure .null
      | .bool value => pure (.bool value)
      | .num value => pure (.number value.mantissa value.exponent)
      | .str value => pure (.string value)
      | .arr values =>
          return (← values.toList.mapM (encode fuel)).foldr Wire.arrayCons Wire.arrayNil
      | .obj values =>
          let fields := values.fold (fun acc key value => acc ++ [(key,value)]) []
          return (← fields.mapM (fun (key,value) => return (key,← encode fuel value))).foldr
            (fun (key,value) tail => .objectCons key value tail) .objectNil

structure Carried where
  context : OnlineSystems.Context
  baseline : FiniteSystem.Model
  active : FiniteSystem.Model
  referenceNode : Nat
  node : Nat
  referenceCost : List Nat
  actualCost : List Nat
  word : List Nat
  moves : Nat
  migrations : Nat
  archive : List (OnlineSystems.Key × FiniteSystem.Run)
  counters : List Nat
  horizon : Nat
  weights : List Nat
  nextSeq : Nat
  epoch : Nat
  workloads : List (OnlineSystems.WorkloadKey × SystemWorkloads.Work)
  portfolioArchive : List (ParetoCircuit.Key × ParetoCircuit.Evaluation)
  portfolioWork : ParetoCircuit.Work
  recipe : Wire
  deriving DecidableEq

def carried (session : OnlineSystems.Session) : Option Carried := do
  let core := session.core
  let recipe ← encode 256 (toJson session.recipe)
  return ⟨core.context,core.baseline,core.active,core.referenceNode,core.node,
    core.referenceCost,core.actualCost,core.word,core.moves,core.migrations,
    core.archive.val.entries,
    [core.queries,core.evaluations,core.pairChecks,core.workloadQueries,
      core.workloadEvaluations,core.inspectedEdges,core.producedTransitions],
    core.horizon,core.weights,core.nextSeq,core.epoch,core.workloads.val.entries,
    core.portfolioArchive.val.entries,core.portfolioWork,recipe⟩

def preserve (old : Option OnlineSystems.Session)
    (reply : Except String (OnlineSystems.Session × Json)) : Option OnlineSystems.Session :=
  match reply with
  | .error _ => old
  | .ok (next,_) => some next

def trace (old : Option OnlineSystems.Session) :
    List Json → Option OnlineSystems.Session × Except String Json
  | [] => (old,.error "empty certificate prefix")
  | [request] =>
      let reply := OnlineSystems.step old request
      (preserve old reply,reply.map Prod.snd)
  | request :: next :: rest =>
      trace (preserve old (OnlineSystems.step old request)) (next :: rest)

inductive Result where
  | error (state : Option Carried) (message : String)
  | ok (state : Carried) (observation : Wire)
  | projectionError (message : String)
  deriving DecidableEq

def project (reply : Option OnlineSystems.Session × Except String Json) : Result :=
  let state := match reply.1 with
    | none => some none
    | some session => (carried session).map some
  match state,reply.2 with
  | none,_ => .projectionError "carried-state encoding depth exceeded"
  | some state,.error message => .error state message
  | some none,.ok _ => .projectionError "success without carried state"
  | some (some state),.ok observation =>
      match encode 256 observation with
      | some wire => .ok state wire
      | none => .projectionError "observation encoding depth exceeded"

def accepted (reply : Option OnlineSystems.Session × Except String Json) : Bool :=
  match reply.2 with
  | .error _ => false
  | .ok _ => true
'''


def string(value):
    verify.need(type(value) is str, "systems receipt string required")
    return json.dumps(value, ensure_ascii=False)


def pair(value, left=lean_int, right=lean_int):
    return "(" + left(value[0]) + "," + right(value[1]) + ")"


def metric(value):
    return "⟨" + string(value["name"]) + "," + string(value["unit"]) + "," + lean_bool(value["peak"]) + "⟩"


def context(value):
    return "⟨" + string(value["scope"]) + "," + lean_list(value["labels"], string) + "," + \
        lean_list(value["actors"], string) + "," + lean_list(value["metrics"], metric) + "⟩"


def edge(value):
    return "⟨" + lean_int(value["source"]) + "," + lean_int(value["label"]) + "," + \
        lean_list(value["cost"]) + "," + lean_int(value["target"]) + "⟩"


def model(value):
    return "⟨" + lean_list(value["observations"]) + "," + lean_list(value["owners"]) + "," + \
        lean_list(value["edges"], edge) + "⟩"


def relation_run(value):
    return "⟨" + lean_list(value["relation"], pair) + "," + lean_int(value["rounds"]) + "," + \
        lean_int(value["pair_checks"]) + "⟩"


def relation_entry(value):
    key = value["key"]
    encoded = "⟨" + context(key["context"]) + "," + lean_bool(key["cost_mode"]) + "," + \
        model(key["before"]) + "," + model(key["after"]) + "⟩"
    return "(" + encoded + "," + relation_run(value["value"]) + ")"


def execution(value):
    return "⟨" + lean_int(value["state"]) + "," + lean_list(value["cost"]) + "⟩"


def workload_entry(value):
    key, work = value["key"], value["value"]
    encoded = "⟨" + context(key["context"]) + "," + model(key["model"]) + "," + \
        lean_int(key["initial"]) + "," + lean_list(key["word"]) + "⟩"
    result = "⟨" + lean_list(work["executions"], execution) + "," + lean_bool(work["uniformly_enabled"]) + "," + \
        lean_int(work["inspected_edges"]) + "," + lean_int(work["produced_transitions"]) + "⟩"
    return "(" + encoded + "," + result + ")"


def circuit_entry(value):
    return "⟨" + lean_int(value["id"]) + "," + lean_list(value["boundary"], pair) + "," + \
        lean_list(value["profile"]) + "⟩"


def circuit_key(value):
    kind = value["kind"]
    dimensions = lean_int(value["dimensions"])
    if kind == "normalize":
        return ".normalize " + dimensions + " " + lean_int(value["capacity"]) + " " + lean_list(value["entries"], circuit_entry)
    if kind in ("join", "union"):
        return "." + kind + " " + dimensions + " " + lean_int(value["left_capacity"]) + " " + \
            lean_int(value["right_capacity"]) + " " + lean_list(value["left"], circuit_entry) + " " + \
            lean_list(value["right"], circuit_entry)
    verify.need(kind == "project", "unknown portfolio circuit key")
    return ".project " + dimensions + " " + lean_int(value["capacity"]) + " " + lean_list(value["keep"]) + " " + \
        lean_list(value["entries"], circuit_entry)


def portfolio_entry(value):
    result, table = value["value"], value["value"]["table"]
    encoded = "⟨⟨" + lean_int(table["capacity"]) + "," + lean_list(table["entries"], circuit_entry) + "⟩," + \
        lean_int(result["normalization_tests"]) + "," + lean_int(result["join_tests"]) + "," + \
        lean_int(result["normalizer_inputs"]) + "⟩"
    return "(" + circuit_key(value["key"]) + "," + encoded + ")"


def work(value):
    return "⟨" + ",".join(lean_int(value[k]) for k in
                           ("evaluations", "normalization_tests", "join_tests", "normalizer_inputs")) + "⟩"


def carried(record):
    value = record["core"]
    verify.need(value is not None, "missing expected carried systems state")
    fields = [context(value["context"]), model(value["baseline"]), model(value["active"]),
              lean_int(value["referenceNode"]), lean_int(value["node"]),
              lean_list(value["referenceCost"]), lean_list(value["actualCost"]), lean_list(value["word"]),
              lean_int(value["moves"]), lean_int(value["migrations"]),
              lean_list(value["archive"], relation_entry),
              lean_list([value[name] for name in ("queries", "evaluations", "pairChecks", "workloadQueries",
                        "workloadEvaluations", "inspectedEdges", "producedTransitions")]),
              lean_int(value["horizon"]), lean_list(value["weights"]), lean_int(value["nextSeq"]),
              lean_int(value["epoch"]), lean_list(value["workloads"], workload_entry),
              lean_list(value["portfolioArchive"], portfolio_entry), work(value["portfolioWork"]),
              "(" + _wire(record["recipe"]) + ")"]
    return "⟨" + ",".join(fields) + "⟩"


def expected(record):
    reply = record["reply"]
    if not reply["ok"]:
        state = "none" if record["core"] is None else "some (" + carried(record) + ")"
        return "Result.error (" + state + ") " + string(reply["error"])
    return "Result.ok (" + carried(record) + ") (" + _wire(reply["observation"]) + ")"


def name(index, record):
    return "r" + str(index).zfill(3) + "_" + re.sub(r"[^A-Za-z0-9_]", "_", record["case"])


def prefix(requests):
    verify.need(type(requests) is list and requests, "systems receipt prefix must be nonempty")
    return "[" + ",".join("(" + lean_json(r) + ")" for r in requests) + "]"


def audit(output, names):
    dependencies = {}
    for line in output.decode().splitlines():
        match = re.fullmatch(r"'SystemsReceipt\.(\w+)' depends on axioms: \[(.*)\]", line)
        if match:
            used = sorted(filter(None, (v.strip() for v in match[2].split(","))))
        else:
            match = re.fullmatch(r"'SystemsReceipt\.(\w+)' does not depend on any axioms", line)
            verify.need(match is not None, "unexpected systems kernel output: " + line)
            used = []
        verify.need(set(used) <= {"propext", "Classical.choice", "Quot.sound"}, "nonstandard systems receipt principle")
        verify.need(match[1] not in dependencies, "duplicate systems receipt audit")
        dependencies[match[1]] = used
    verify.need(set(dependencies) == names, "incomplete systems receipt principle audit")
    return dependencies


def corruptions(records):
    def choose(predicate, label):
        found = [(i, r) for i, r in enumerate(records) if r["reply"]["ok"] and predicate(r["reply"]["observation"])]
        verify.need(found, "missing systems negative control fixture: " + label)
        index, original = found[0]
        return index, copy.deepcopy(original)

    index, wrong = choose(lambda r: r["next_seq"] == 1, "typed clock")
    wrong["reply"]["observation"]["next_seq"] = True
    yield "boolean-clock", index, wrong

    index, wrong = choose(lambda r: r["cumulative_pair_checks"] > 0, "cumulative work")
    wrong["reply"]["observation"]["cumulative_pair_checks"] += 1
    yield "cumulative-pair-work", index, wrong

    index, wrong = choose(lambda r: True, "carried state")
    wrong["core"]["nextSeq"] += 1
    yield "typed-state-clock-only", index, wrong

    index, wrong = choose(lambda r: r["archive_entries"] > 0, "carried evidence")
    wrong["core"]["archive"].pop()
    yield "typed-state-evidence-omission", index, wrong

    index, wrong = choose(lambda r: bool(r.get("comparison", {}).get("relation")), "relation omission")
    wrong["reply"]["observation"]["comparison"]["relation"].pop()
    yield "greatest-relation-omission", index, wrong

    index, wrong = choose(lambda r: r["migrations"] > 0 and any(r["actual_cost"]), "migration cost")
    wrong["reply"]["observation"]["actual_cost"][0] += 1
    yield "migration-cost", index, wrong

    index, wrong = choose(lambda r: r.get("workload", {}).get("uniformly_enabled") is True and
                          len(r["workload"]["executions"]) > 1, "workload complete branches")
    wrong["reply"]["observation"]["workload"]["executions"].pop()
    yield "workload-branch-omission", index, wrong

    index, wrong = choose(lambda r: r.get("workload", {}).get("profile") and
                          any(r["workload"]["profile"]), "workload robust profile")
    wrong["reply"]["observation"]["workload"]["profile"][0] = 0
    yield "workload-optimistic-profile", index, wrong

    index, wrong = choose(lambda r: r.get("workload", {}).get("uniformly_enabled") is False,
                          "all-outcome enabledness")
    wrong["reply"]["observation"]["workload"]["uniformly_enabled"] = True
    yield "blocked-branch-admission", index, wrong

    index, wrong = choose(lambda r: r.get("policy", {}).get("action") is not None, "autonomous selected action")
    wrong["reply"]["observation"]["policy"]["action"] = None
    yield "autonomous-action", index, wrong

    index, wrong = choose(lambda r: r.get("policy", {}).get("worst_increment", 0) > 0, "global minimax value")
    wrong["reply"]["observation"]["policy"]["worst_increment"] = 0
    yield "optimistic-minimax-value", index, wrong

    index, wrong = choose(lambda r: r.get("restored") is True, "reconstruction work")
    wrong["reply"]["observation"]["replay_evaluations"] += 1
    yield "reconstruction-work", index, wrong

    index, wrong = choose(lambda r: bool(r.get("portfolio", {}).get("frontier")) and
                          len(r["portfolio"]["frontier"]) > 1, "portfolio equal-profile identity")
    value = wrong["reply"]["observation"]["portfolio"]
    selected = value["selected"]
    alternatives = [row for row in value["frontier"] if row["id"] != selected["id"] and
                    row["profile"] == selected["profile"]]
    verify.need(alternatives, "portfolio identity control is not an equal-profile tie")
    selected["id"] = alternatives[0]["id"]
    yield "portfolio-equal-profile-identity", index, wrong

    index, wrong = choose(lambda r: bool(r.get("portfolio", {}).get("qualified_offers")),
                          "measured portfolio profile")
    wrong["reply"]["observation"]["portfolio"]["qualified_offers"][0]["profile"][0] += 1
    yield "portfolio-fabricated-profile", index, wrong

    index, wrong = choose(lambda r: r["workload_archive_entries"] > 0, "carried workload evidence")
    wrong["core"]["workloads"][0]["value"]["inspected_edges"] += 1
    yield "typed-workload-evidence-only", index, wrong


def check(records, build: Path, lean: str, temporary: Path):
    verify.need(type(records) is list and records, "missing systems native receipts")
    build, temporary = Path(build).resolve(), Path(temporary).resolve()
    temporary.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(temporary) + os.pathsep + str(build))
    digest = hashlib.sha256()
    for record in records:
        data = record["raw_reply"].encode()
        verify.need(verify.canonical(json.loads(data)) == verify.canonical(record["reply"]),
                    "raw systems receipt differs from parsed reply")
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
    sources = {"SystemsCommon.lean": HEADER + "\nend SystemsReceipt\n"}
    expected_names = {}
    modules = []
    for index, record in enumerate(records):
        ident = name(index, record)
        module = "SystemsAccepted_" + str(index).zfill(3)
        sources[module + ".lean"] = ("import SystemsCommon\n"
            "set_option maxRecDepth 32768\nset_option maxHeartbeats 16000000\n"
            "namespace SystemsReceipt\nopen Lean\n"
            f"def prefix_{ident} : List Json := {prefix(record['prefix'])}\n"
            f"def reply_{ident} := trace none prefix_{ident}\n"
            f"theorem receipt_{ident} : project reply_{ident} = {expected(record)} := by decide\n"
            "end SystemsReceipt\n" + f"#print axioms SystemsReceipt.receipt_{ident}\n")
        expected_names[module + ".lean"] = {"receipt_" + ident}
        modules.append(module)
    sources["SystemsAccepted.lean"] = "import SystemsCommon\n" + "".join("import " + module + "\n" for module in modules)
    source_payload = json.dumps(list(sources.items()), ensure_ascii=False, separators=(",", ":")).encode()

    def compile_file(file, output=False):
        command = [str(lean), "-DwarningAsError=true", "--root=" + str(temporary)]
        if output:
            command.extend(("-o", str(file.with_suffix(".olean"))))
        command.append(str(file))
        return subprocess.run(command, env=env, capture_output=True, timeout=240)

    dependencies = {}
    for filename, source in sources.items():
        file = temporary / filename
        file.write_text(source)
        checked = compile_file(file, output=True)
        verify.need(checked.returncode == 0 and not checked.stderr,
                    "kernel rejected full systems receipt in " + filename + ":\n" +
                    (checked.stdout + checked.stderr).decode())
        if filename in expected_names:
            dependencies.update(audit(checked.stdout, expected_names[filename]))
            index = int(filename.removeprefix("SystemsAccepted_").removesuffix(".lean"))
            print("systems kernel PASS " + records[index]["case"], flush=True)
        else:
            verify.need(not checked.stdout, "unexpected systems receipt helper output")

    refused, rejected_sources = [], []
    negative_header = ("import SystemsAccepted\nset_option maxRecDepth 32768\n"
                       "set_option maxHeartbeats 16000000\nopen Lean SystemsReceipt\n")

    def reject(label, proposition, receipt=None):
        file = temporary / ("SystemsRejected_" + label.replace("-", "_") + ".lean")
        proof = "by\n  rw [" + receipt + "]\n  decide\n" if receipt else "by decide\n"
        source = negative_header + "theorem refused : " + proposition + " := " + proof
        file.write_text(source)
        rejected_sources.append((file.name, source))
        result = compile_file(file)
        diagnostic = (result.stdout + result.stderr).decode()
        errors = re.findall(r": error: ([^\n]*)", diagnostic)
        verify.need(result.returncode != 0 and len(errors) == 1 and
                    errors[0].startswith("tactic 'decide' proved that the proposition") and "is false" in diagnostic,
                    "false systems claim did not fail for the logical reason: " + label + "\n" + diagnostic)
        refused.append(label)

    for label, index, wrong in corruptions(records):
        ident = name(index, records[index])
        reject(label, "project reply_" + ident + " = " + expected(wrong), "receipt_" + ident)
    restoration = next((r for r in records if r["prefix"][-1].get("op") == "restore" and r["reply"]["ok"]), None)
    verify.need(restoration is not None, "missing systems reconstruction negative control")
    corrupt = copy.deepcopy(restoration["prefix"])
    recipe = corrupt[-1]["snapshot"]["recipe"]
    verify.need(len(recipe) > 1, "reconstruction control needs a nontrivial recipe")
    recipe[-1]["seq"] += 1
    reject("stale-reconstruction-acceptance", "accepted (trace none " + prefix(corrupt) + ") = true")
    return {"captured_runtime_receipts": len(records), "kernel_real_step_prefixes": len(records),
        "ordinary_kernel_reduction": True, "typed_complete_carried_state": True,
        "complete_observation_and_error_receipts": True, "atomic_error_state_checked": True,
        "cases": [r["case"] for r in records], "false_claims_refused": refused,
        "accepted_source_sha256": hashlib.sha256(source_payload).hexdigest(),
        "negative_source_sha256": hashlib.sha256(json.dumps(rejected_sources, ensure_ascii=False,
                                                             separators=(",", ":")).encode()).hexdigest(),
        "raw_receipts_sha256": digest.hexdigest(),
        "receipt_hash_scope": "actual native reply bytes, in capture order, framed by unsigned 64-bit big-endian lengths",
        "proof_dependencies": dependencies,
        "checked_carried_fields": ["context", "baseline", "active", "referenceNode", "node", "referenceCost",
            "actualCost", "word", "moves", "migrations", "complete relation archive", "all work counters",
            "horizon", "weights", "nextSeq", "epoch", "complete workload archive", "complete portfolio archive",
            "portfolioWork", "complete accepted recipe"],
        "scope": "finite captured real OnlineSystems.step prefixes; all emitted JSON fields and all carried data, including refusals"}
