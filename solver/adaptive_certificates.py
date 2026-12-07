"""Ordinary-kernel equality of captured adaptive replies and complete carried state."""
from __future__ import annotations
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import systems_certificates as base
import program_certificates as program
from policy_certificate_check import lean_bool, lean_int, lean_list
from circuit_certificates import _wire
import verify

PREFIX = base.HEADER.split("def preserve")[0].replace("import OnlineSystems", "import OnlineAdaptive")
PREFIX = PREFIX.replace("Carried", "LegacyData").replace("def carried", "def legacyData")
HEADER = PREFIX + r'''
structure TableData where
  axes : List Nat
  catalogue : List ParametricPareto.Point
  comparisons : List ParametricPareto.Cell
  deriving DecidableEq

structure PreparedData where
  providers : List AdaptiveSystem.Candidate
  horizon : Nat
  source : LegacyData
  remaining : Nat
  trees : List Wire
  table : TableData
  deriving DecidableEq

structure SelectionData where
  providers : List AdaptiveSystem.Candidate
  horizon : Nat
  source : LegacyData
  remaining : Nat
  tree : Wire
  entry : ParametricPareto.Point
  dimensions : Nat
  deriving DecidableEq

abbrev PolicySample := IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move
abbrev PolicyEntry := IncrementalPolicy.Entry IncrementalSystemPolicy.Key AdaptiveSystem.Action AdaptiveSystem.Move

structure ScalarData where
  providers : List AdaptiveSystem.Candidate
  weights : List Nat
  horizon : Nat
  source : LegacyData
  remaining : Nat
  samples : List PolicySample
  deriving DecidableEq

def preparedData (prepared : AdaptiveFrontier.Prepared) : Option PreparedData := do
  let source ← legacyData ⟨prepared.state.core,[]⟩
  let trees ← prepared.trees.mapM (fun tree => encode 256 (OnlineAdaptive.treeJson prepared.horizon tree))
  return ⟨prepared.providers,prepared.horizon,source,prepared.state.remaining,trees,
    ⟨prepared.table.axes,prepared.table.catalogue,prepared.table.comparisons⟩⟩

def selectionData (selected : AdaptiveFrontier.Selection) : Option SelectionData := do
  let source ← legacyData ⟨selected.state.core,[]⟩
  let tree ← encode 256 (OnlineAdaptive.treeJson selected.horizon selected.tree)
  return ⟨selected.providers,selected.horizon,source,selected.state.remaining,tree,selected.entry,selected.dimensions⟩

def scalarData (prepared : IncrementalSystemPolicy.ScalarPrepared) : Option ScalarData := do
  let source ← legacyData ⟨prepared.state.core,[]⟩
  return ⟨prepared.providers,prepared.weights,prepared.horizon,source,prepared.state.remaining,prepared.samples⟩

structure ExtraData where
  catalogue : List AdaptiveSystem.Candidate
  remaining : Nat
  granted : Nat
  current : Option (IncrementalSystem.Problem × List FiniteSystem.Pair)
  comparisons : List (IncrementalSystem.Problem × List FiniteSystem.Pair)
  explanations : List (IncrementalSystem.Problem × RefutationExtraction.Result)
  work : OnlineAdaptive.Work
  prepared : Option PreparedData
  saved : Option SelectionData
  policies : List PolicyEntry
  dominance : IncrementalDominance.Archive
  rootVersion : Option Nat
  scalar : Option ScalarData
  deriving DecidableEq

def extraData (extra : OnlineAdaptive.Extra) : Option ExtraData := do
  let prepared ← match extra.prepared with
    | none => pure none
    | some value => (preparedData value).map some
  let saved ← match extra.saved with
    | none => pure none
    | some value => (selectionData value).map some
  let scalar ← match extra.scalar with
    | none => pure none
    | some value => (scalarData value).map some
  return ⟨extra.catalogue,extra.remaining,extra.granted,
    extra.current.map (fun state => (state.problem,state.relation)),
    extra.comparisons.map (fun state => (state.problem,state.relation)),
    extra.explanations.map (fun saved => (saved.problem,saved.result)),
    extra.work,prepared,saved,extra.planning.policies.entries,extra.planning.dominance,
    extra.rootVersion.map (fun reference => reference.index),scalar⟩

structure Carried where
  legacy : LegacyData
  extra : Option ExtraData
  deriving DecidableEq

def carried (session : OnlineAdaptive.Session) : Option Carried := do
  let legacy ← legacyData ⟨session.body.core,session.recipe⟩
  let extra ← match session.body with
    | .legacy _ => pure none
    | .adaptive state => (extraData state.extra).map some
  return ⟨legacy,extra⟩

def preserve (old : Option OnlineAdaptive.Session)
    (reply : Except String (OnlineAdaptive.Session × Json)) : Option OnlineAdaptive.Session :=
  match reply with
  | .error _ => old
  | .ok (next,_) => some next

def trace (old : Option OnlineAdaptive.Session) :
    List Json → Option OnlineAdaptive.Session × Except String Json
  | [] => (old,.error "empty certificate prefix")
  | [request] =>
      let reply := OnlineAdaptive.step old request
      (preserve old reply,reply.map Prod.snd)
  | request :: next :: rest =>
      trace (preserve old (OnlineAdaptive.step old request)) (next :: rest)

inductive Result where
  | error (state : Option Carried) (message : String)
  | ok (state : Carried) (observation : Wire)
  | projectionError (message : String)
  deriving DecidableEq

def project (reply : Option OnlineAdaptive.Session × Except String Json) : Result :=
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

def accepted (reply : Option OnlineAdaptive.Session × Except String Json) : Bool :=
  match reply.2 with
  | .error _ => false
  | .ok _ => true

theorem rejection_from_receipt
    (reply : Option OnlineAdaptive.Session × Except String Json)
    (state : Option Carried) (message : String)
    (receipt : project reply = .error state message) : accepted reply = false := by
  rcases reply with ⟨old,result⟩
  cases result with
  | error failure => rfl
  | ok observation =>
      cases old with
      | none => simp [project] at receipt
      | some session =>
          cases carriedState : carried session <;>
            cases encoded : encode 256 observation <;>
              simp [project,carriedState,encoded] at receipt
'''


def candidate(value):
    return "⟨" + base.model(value["model"]) + "," + lean_int(value["state"]) + "," + lean_list(value["overhead"]) + "⟩"


def problem(value):
    return "⟨" + lean_bool(value["cost_mode"]) + "," + base.model(value["before"]) + "," + base.model(value["after"]) + "⟩"


def comparison(value):
    return "(" + problem(value["problem"]) + "," + lean_list(value["relation"], base.pair) + ")"


def explanation(value):
    result = value["result"]
    row = lambda r: "⟨" + base.pair(r["head"]) + "," + lean_list(r["premises"], base.pair) + "," + lean_bool(r["from_root"]) + "⟩"
    return "(" + problem(value["problem"]) + ",⟨" + lean_list(result["known"], base.pair) + "," + \
        lean_list(result["rows"], row) + "," + lean_int(result["rowTests"]) + "⟩)"


def prepared(value):
    table = value["table"]
    return "⟨" + ",".join((lean_list(value["providers"], candidate), lean_int(value["horizon"]),
        base.carried({"core": value["source"], "recipe": []}), lean_int(value["remaining"]),
        lean_list(value["trees"], _wire), "⟨" + lean_list(table["axes"]) + "," +
        lean_list(table["catalogue"], program.point) + "," +
        lean_list(table["comparisons"], program.cell) + "⟩")) + "⟩"


def selection(value):
    return "⟨" + ",".join((lean_list(value["providers"], candidate), lean_int(value["horizon"]),
        base.carried({"core": value["source"], "recipe": []}), lean_int(value["remaining"]),
        _wire(value["tree"]), program.point(value["entry"]), lean_int(value["dimensions"]))) + "⟩"


def optional(value, encoder=lean_int):
    return "none" if value is None else "(some " + encoder(value) + ")"


def move(value):
    return optional(value, base.edge)


def action(value):
    return "⟨" + lean_list(value["route"]) + "," + move(value["move"]) + "⟩"


def policy_tree(value):
    if "stop" in value:
        verify.need(value == {"stop": True}, "malformed system policy stop tree")
        return ".stop"
    return "(.step " + action(value["action"]) + " " + lean_list(value["branches"], lambda child:
        "(" + move(child["outcome"]) + "," + policy_tree(child["tree"]) + ")") + ")"


def policy_key(value):
    return "⟨" + ",".join((base.context(value["context"]),
        lean_int(value["referenceNode"]), lean_int(value["node"]),
        lean_list(value["referenceCost"]), lean_list(value["actualCost"]), lean_int(value["remaining"]))) + "⟩"


def policy_signature(value):
    if value["kind"] == "leaf":
        return "(.leaf " + lean_list(value["profile"]) + " " + lean_bool(value["feasible"]) + ")"
    branches = lean_list(value["branches"], lambda branch:
        "(" + action(branch["action"]) + "," + lean_list(branch["outcomes"], lambda child:
            "(" + move(child["outcome"]) + "," + lean_int(child["version"]) + ")") + ")")
    return "(.step " + lean_int(value["dimensions"]) + " " + branches + ")"


def policy_sample(value):
    return "⟨" + ",".join((policy_tree(value["tree"]), lean_list(value["profile"]),
                            lean_bool(value["feasible"]))) + "⟩"


def policy_entry(value):
    key = "⟨" + lean_int(value["key"]["horizon"]) + "," + policy_key(value["key"]["state"]) + "⟩"
    return "⟨" + ",".join((key, policy_signature(value["signature"]),
                            lean_list(value["values"], policy_sample))) + "⟩"


def dominance_entry(value):
    key = value["key"]
    return "⟨⟨" + ",".join(lean_list(key[name]) for name in ("axes", "left", "right")) + "⟩," + \
        lean_bool(value["value"]) + "⟩"


def scalar(value):
    return "⟨" + ",".join((lean_list(value["providers"], candidate), lean_list(value["weights"]),
        lean_int(value["horizon"]), base.carried({"core": value["source"], "recipe": []}),
        lean_int(value["remaining"]), lean_list(value["values"], policy_sample))) + "⟩"


def extra(value):
    from adaptive_check import WORK
    return "⟨" + ",".join((lean_list(value["catalogue"], candidate), lean_int(value["remaining"]),
        lean_int(value["granted"]), "none" if value["current"] is None else "some " + comparison(value["current"]),
        lean_list(value["comparisons"], comparison), lean_list(value["explanations"], explanation),
        "⟨" + ",".join(lean_int(value["work"][key]) for key in WORK) + "⟩",
        "none" if value["prepared"] is None else "some (" + prepared(value["prepared"]) + ")",
        "none" if value["saved"] is None else "some (" + selection(value["saved"]) + ")",
        lean_list(value["planning"]["archive"], policy_entry),
        lean_list(value["planning"]["dominance"], dominance_entry), optional(value["rootVersion"]),
        optional(value["planning"]["scalar"], scalar))) + "⟩"


def carried(record):
    return "⟨" + base.carried(record) + "," + (
        "none" if record["extra"] is None else "some (" + extra(record["extra"]) + ")") + "⟩"


def expected(record):
    if not record["reply"]["ok"]:
        state = "none" if record["core"] is None else "some (" + carried(record) + ")"
        return "Result.error (" + state + ") " + base.string(record["reply"]["error"])
    return "Result.ok (" + carried(record) + ") (" + _wire(record["reply"]["observation"]) + ")"


def corruptions(records):
    def choose(predicate, label):
        for index, record in enumerate(records):
            if record["reply"]["ok"] and predicate(record):
                return index, copy.deepcopy(record)
        raise verify.Rejected("missing adaptive false-claim fixture: " + label)

    i, r = choose(lambda r: True, "cost ledger")
    r["core"]["actualCost"] = [999]
    yield "altered-actual-cost", i, r
    i, r = choose(lambda r: True, "base proof archive")
    r["core"]["archive"].pop()
    yield "omitted-baseline-comparison", i, r
    i, r = choose(lambda r: True, "migration allowance")
    r["extra"]["remaining"] += 1
    yield "replenished-lifetime-budget", i, r
    i, r = choose(lambda r: True, "granted allowance")
    r["extra"]["granted"] += 1
    yield "altered-original-grant", i, r
    i, r = choose(lambda r: r["extra"]["current"] is not None, "incremental relation")
    r["extra"]["current"]["relation"].append([99, 99])
    yield "incorrect-repaired-relation", i, r
    i, r = choose(lambda r: r["extra"]["comparisons"], "comparison archive")
    r["extra"]["comparisons"][0]["relation"].append([99, 99])
    yield "corrupt-cached-relation", i, r
    i, r = choose(lambda r: r["extra"]["explanations"], "generated witnesses")
    r["extra"]["explanations"][0]["result"]["rows"].pop()
    yield "truncated-generated-witness", i, r
    i, r = choose(lambda r: r["extra"]["explanations"], "witness source")
    r["extra"]["explanations"][0]["problem"]["cost_mode"] = False
    yield "changed-witness-source", i, r
    i, r = choose(lambda r: "explanation" in r["reply"]["observation"], "refutation result")
    r["reply"]["observation"]["explanation"]["verified_rejection"] = False
    yield "rejected-pair-claimed-admitted", i, r
    i, r = choose(lambda r: r["extra"]["work"]["pair_checks"] > 0, "pair work")
    r["extra"]["work"]["pair_checks"] = 0
    yield "erased-comparison-work", i, r
    i, r = choose(lambda r: r["extra"]["prepared"] is not None, "full catalogue")
    r["extra"]["prepared"]["trees"].pop()
    yield "omitted-contingent-policy", i, r
    i, r = choose(lambda r: r["extra"]["prepared"] is not None, "prepared source")
    r["extra"]["prepared"]["source"]["queries"] += 1
    yield "stale-prepared-complete-source", i, r
    i, r = choose(lambda r: r["extra"]["prepared"] is not None, "prepared source budget")
    r["extra"]["prepared"]["remaining"] += 1
    yield "stale-prepared-migration-budget", i, r
    i, r = choose(lambda r: r["extra"]["prepared"] is not None, "table profiles")
    r["extra"]["prepared"]["table"]["catalogue"][0]["profile"][0] += 1
    yield "wrong-counterfactual-profile", i, r
    i, r = choose(lambda r: r["extra"]["prepared"] is not None, "dominance cells")
    r["extra"]["prepared"]["table"]["comparisons"][0]["value"] = True
    yield "false-self-dominance", i, r
    i, r = choose(lambda r: "joint_frontier" in r["reply"]["observation"], "selected identity")
    r["reply"]["observation"]["joint_frontier"]["selected"]["id"] = 999
    yield "unsupported-selected-identity", i, r
    i, r = choose(lambda r: r["extra"]["saved"] is not None, "original retained bound")
    r["extra"]["saved"]["entry"]["profile"][0] += 1
    yield "changed-original-policy-bound", i, r
    i, r = choose(lambda r: r["extra"]["saved"] is not None, "retained branch")
    r["extra"]["saved"]["tree"]["branches"] = []
    yield "missing-retained-outcome", i, r
    i, r = choose(lambda r: r["extra"]["saved"] is not None, "retained source")
    r["extra"]["saved"]["source"]["nextSeq"] += 1
    yield "stale-retained-complete-source", i, r
    i, r = choose(lambda r: "joint_frontier" in r["reply"]["observation"], "query work")
    r["reply"]["observation"]["adaptive"]["new_work"]["policy_roots"] = 1
    yield "query-rematerialization-claim", i, r
    i, r = choose(lambda r: True, "recipe")
    r["recipe"].pop()
    yield "truncated-reconstruction-recipe", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["archive"], "planning archive")
    r["extra"]["planning"]["archive"].pop()
    yield "omitted-planning-archive-entry", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["archive"], "planning key")
    r["extra"]["planning"]["archive"][0]["key"]["state"]["remaining"] += 1
    yield "planning-key-replenished-budget", i, r
    i, r = choose(lambda r: r["extra"]["rootVersion"] is not None, "planning root")
    r["extra"]["rootVersion"] = 999
    yield "unbacked-planning-root-version", i, r
    i, r = choose(lambda r: r["extra"]["planning"]["dominance"], "planning dominance")
    cell = r["extra"]["planning"]["dominance"][0]
    cell["value"] = not cell["value"]
    yield "corrupt-historical-dominance-value", i, r


def check(records, build: Path, lean: str, temporary: Path, *, corruption_cases=None,
          rejection_controls=None):
    verify.need(type(records) is list and records, "missing adaptive native receipts")
    build = Path(build).resolve()
    temporary = Path(os.environ.get("HMA_ADAPTIVE_RECEIPT_DIR", str(temporary))).resolve()
    temporary.mkdir(parents=True, exist_ok=True)
    (temporary / "captured-records.json").write_text(verify.canonical(records))
    env = dict(os.environ, LEAN_PATH=str(temporary) + os.pathsep + str(build))
    digest = hashlib.sha256()
    for record in records:
        raw = record["raw_reply"].encode()
        verify.need(verify.canonical(json.loads(raw)) == verify.canonical(record["reply"]),
                    "captured adaptive bytes differ from parsed observation")
        digest.update(len(raw).to_bytes(8, "big"))
        digest.update(raw)
    sources = {"AdaptiveCommon.lean": HEADER + "\nend SystemsReceipt\n" +
               "#print axioms SystemsReceipt.rejection_from_receipt\n"}
    names, modules = {"AdaptiveCommon.lean": {"rejection_from_receipt"}}, []
    for index, record in enumerate(records):
        ident = base.name(index, record)
        module = "AdaptiveAccepted_" + str(index).zfill(3)
        sources[module + ".lean"] = ("import AdaptiveCommon\n"
            "set_option Elab.async false\nset_option maxRecDepth 32768\nset_option maxHeartbeats 16000000\n"
            "namespace SystemsReceipt\nopen Lean\n"
            f"def prefix_{ident} : List Json := {base.prefix(record['prefix'])}\n"
            f"def reply_{ident} := trace none prefix_{ident}\n"
            f"theorem receipt_{ident} : project reply_{ident} = {expected(record)} := by decide +kernel\n"
            "end SystemsReceipt\n" + f"#print axioms SystemsReceipt.receipt_{ident}\n")
        names[module + ".lean"] = {"receipt_" + ident}
        modules.append(module)
    sources["AdaptiveAccepted.lean"] = "import AdaptiveCommon\n" + "".join("import " + name + "\n" for name in modules)

    def compile_file(file, output=False):
        command = [str(lean), "-DElab.async=false", "-DwarningAsError=true", "--root=" + str(temporary)]
        if output:
            command.extend(("-o", str(file.with_suffix(".olean"))))
        command.append(str(file))
        return subprocess.run(command, env=env, capture_output=True, timeout=240)

    dependencies = {}
    for filename, source in sources.items():
        (temporary / filename).write_text(source)
    for filename, source in sources.items():
        file = temporary / filename
        checked = compile_file(file, output=True)
        verify.need(checked.returncode == 0 and not checked.stderr,
            "kernel rejected actual adaptive prefix in " + filename +
            " (returncode=" + str(checked.returncode) + ", source_sha256=" +
            hashlib.sha256(source.encode()).hexdigest() + "):\n" +
            (checked.stdout + checked.stderr).decode())
        if filename in names:
            dependencies.update(program.audit(checked.stdout, names[filename]))
            if filename.startswith("AdaptiveAccepted_"):
                index = int(filename.removeprefix("AdaptiveAccepted_").removesuffix(".lean"))
                print("adaptive kernel PASS " + records[index]["case"], flush=True)
            else:
                print("adaptive kernel PASS rejection_from_receipt", flush=True)
        else:
            verify.need(not checked.stdout, "unexpected adaptive receipt helper output")
    refused, negative_sources = [], []
    header = ("import AdaptiveAccepted\nset_option Elab.async false\nset_option maxRecDepth 32768\n"
              "set_option maxHeartbeats 16000000\nopen Lean SystemsReceipt\n")

    def reject(label, proposition, receipt=None):
        file = temporary / ("AdaptiveRejected_" + label.replace("-", "_") + ".lean")
        proof = "by\n  rw [" + receipt + "]\n  decide\n" if receipt else "by decide\n"
        source = header + "theorem refused : " + proposition + " := " + proof
        file.write_text(source)
        negative_sources.append((file.name, source))
        checked = compile_file(file)
        diagnostic = (checked.stdout + checked.stderr).decode()
        errors = re.findall(r": error: ([^\n]*)", diagnostic)
        verify.need(checked.returncode != 0 and len(errors) == 1 and
            errors[0].startswith("tactic 'decide' proved that the proposition") and "is false" in diagnostic,
            "false adaptive claim did not fail for the logical reason: " + label +
            " (returncode=" + str(checked.returncode) + ", source_sha256=" +
            hashlib.sha256(source.encode()).hexdigest() + ")\n" + diagnostic)
        refused.append(label)

    for label, index, wrong in (corruption_cases or corruptions)(records):
        ident = base.name(index, records[index])
        reject(label, "project reply_" + ident + " = " + expected(wrong), "receipt_" + ident)
    if rejection_controls is None:
        rejection_controls = (("no retained policy", "invalidated-policy-accepted"),
                              ("migration overhead", "unfunded-migration-accepted"))
    for text, label in rejection_controls:
        found = next(((index,r) for index,r in enumerate(records)
                      if not r["reply"]["ok"] and text in r["reply"]["error"]), None)
        verify.need(found is not None, "missing adaptive refusal receipt " + label)
        index, record = found
        ident = base.name(index, record)
        reject(label, "accepted reply_" + ident + " = true",
               "rejection_from_receipt reply_" + ident + " _ _ receipt_" + ident)
    return {"captured_runtime_receipts": len(records), "kernel_actual_wrapper_prefixes": len(records),
        "ordinary_kernel_reduction": True, "complete_typed_carried_state": True,
        "complete_prepared_catalogue_and_retained_policy": True, "atomic_error_state_checked": True,
        "cases": [r["case"] for r in records], "false_claims_refused": refused,
        "accepted_source_sha256": hashlib.sha256(json.dumps(list(sources.items()), ensure_ascii=False,
            separators=(",", ":")).encode()).hexdigest(),
        "negative_source_sha256": hashlib.sha256(json.dumps(negative_sources, ensure_ascii=False,
            separators=(",", ":")).encode()).hexdigest(),
        "raw_receipts_sha256": digest.hexdigest(), "proof_dependencies": dependencies,
        "receipt_hash_scope": "actual native reply bytes in capture order, framed by unsigned 64-bit big-endian lengths",
        "checked_state": "all baseline state and archives, lifetime grant, comparison and witness archives, every planning cache key/signature/sample, entire dominance archive, shared root version, scalar prepared source/weights/samples, complete resource prepared and retained source cores, trees, profiles, cells, counters and accepted recipe",
        "limits": "ordinary-kernel source reduction of captured native outcomes; no native compiler or physical-model fidelity theorem"}
