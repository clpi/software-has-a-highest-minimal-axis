"""Ordinary-kernel checking of incremental native policy repair and all cache data."""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import systems_certificates as base
import program_certificates as pc
from policy_certificate_check import lean_bool, lean_int, lean_list
from circuit_certificates import _wire
import verify

HEADER = base.HEADER.split("structure Carried where")[0].replace(
    "import OnlineSystems", "import IncrementalProgramRuntime") + r'''
abbrev PolicyTree := AdaptiveFrontier.Tree GuardedProgram.Action GuardedProgram.Outcome
abbrev PolicyEntry := IncrementalPolicy.Entry GuardedProgram.State GuardedProgram.Action GuardedProgram.Outcome

structure TableData where
  axes : List Nat
  catalogue : List ParametricPareto.Point
  comparisons : List ParametricPareto.Cell
  deriving DecidableEq

structure PreparedData where
  program : GuardedProgram.Program
  horizon : Nat
  state : GuardedProgram.State
  trees : List PolicyTree
  table : TableData
  deriving DecidableEq

structure SelectionData where
  program : GuardedProgram.Program
  horizon : Nat
  state : GuardedProgram.State
  tree : PolicyTree
  entry : ParametricPareto.Point
  deriving DecidableEq

def preparedData (prepared : OnlineProgram.Prepared) : PreparedData :=
  ⟨prepared.program,prepared.horizon,prepared.state,prepared.trees,
    ⟨prepared.table.axes,prepared.table.catalogue,prepared.table.comparisons⟩⟩

def selectionData (selected : OnlineProgram.Selection) : SelectionData :=
  ⟨selected.program,selected.horizon,selected.state,selected.tree,selected.entry⟩

structure CoreData where
  program : GuardedProgram.Program
  state : GuardedProgram.State
  horizon : Nat
  prepared : Option PreparedData
  saved : Option SelectionData
  work : OnlineProgram.Work
  nextSeq : Nat
  epoch : Nat
  deriving DecidableEq

def coreData (core : OnlineProgram.Core) : CoreData :=
  ⟨core.program,core.state,core.horizon,core.prepared.map preparedData,core.saved.map selectionData,
    core.work,core.nextSeq,core.epoch⟩

structure ExtraData where
  entries : List PolicyEntry
  dominance : IncrementalDominance.Archive
  work : IncrementalProgramRuntime.Work
  rootVersion : Option Nat
  deriving DecidableEq

def extraData (extra : IncrementalProgramRuntime.Extra) : ExtraData :=
  ⟨extra.archive.entries,extra.dominance,extra.work,extra.rootVersion⟩

inductive Carried where
  | legacy (core : CoreData) (recipe : Wire)
  | incremental (core : CoreData) (extra : ExtraData) (recipe : Wire)
  deriving DecidableEq

def carried (session : IncrementalProgramRuntime.Session) : Option Carried := do
  let recipe ← encode 256 (toJson session.recipe)
  return match session.body with
    | .legacy core => .legacy (coreData core) recipe
    | .incremental state => .incremental (coreData state.core) (extraData state.extra) recipe

def preserve (old : Option IncrementalProgramRuntime.Session)
    (reply : Except String (IncrementalProgramRuntime.Session × Json)) :
    Option IncrementalProgramRuntime.Session :=
  match reply with
  | .error _ => old
  | .ok (next,_) => some next

def trace (old : Option IncrementalProgramRuntime.Session) :
    List Json → Option IncrementalProgramRuntime.Session × Except String Json
  | [] => (old,.error "empty certificate prefix")
  | [request] =>
      let reply := IncrementalProgramRuntime.step old request
      (preserve old reply,reply.map Prod.snd)
  | request :: next :: rest =>
      trace (preserve old (IncrementalProgramRuntime.step old request)) (next :: rest)

inductive Result where
  | error (state : Option Carried) (message : String)
  | ok (state : Carried) (observation : Wire)
  | projectionError (message : String)
  deriving DecidableEq

def project (reply : Option IncrementalProgramRuntime.Session × Except String Json) : Result :=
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

def accepted (reply : Option IncrementalProgramRuntime.Session × Except String Json) : Bool :=
  match reply.2 with
  | .error _ => false
  | .ok _ => true


theorem rejection_from_receipt
    (reply : Option IncrementalProgramRuntime.Session × Except String Json)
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


def optional(value, encoder=lean_int):
    return "none" if value is None else "(some " + encoder(value) + ")"


def tree(value):
    if "stop" in value:
        verify.need(value == {"stop": True}, "malformed literal stop tree")
        return ".stop"
    branches = lean_list(value["branches"], lambda child:
        "(" + optional(child["outcome"]) + "," + tree(child["tree"]) + ")")
    return "(.step " + optional(value["action"]) + " " + branches + ")"


def table(value):
    return "⟨" + ",".join((lean_list(value["axes"]), lean_list(value["catalogue"], pc.point),
                            lean_list(value["comparisons"], pc.cell))) + "⟩"


def prepared(value):
    return "⟨" + ",".join((pc.program(value["program"]), lean_int(value["horizon"]),
        pc.state(value["state"]), lean_list(value["trees"], tree), table(value["table"]))) + "⟩"


def selection(value):
    return "⟨" + ",".join((pc.program(value["program"]), lean_int(value["horizon"]),
        pc.state(value["state"]), tree(value["tree"]), pc.point(value["entry"]))) + "⟩"


def core(value):
    return "⟨" + ",".join((pc.program(value["program"]), pc.state(value["state"]),
        lean_int(value["horizon"]), optional(value["prepared"], prepared), optional(value["saved"], selection),
        "⟨" + ",".join(lean_int(value["work"][name]) for name in
            ("preparations", "materialized_policy_roots", "dominance_cells", "committed_steps")) + "⟩",
        lean_int(value["nextSeq"]), lean_int(value["epoch"]))) + "⟩"


def signature(value):
    if value["kind"] == "leaf":
        return "(.leaf " + lean_list(value["profile"]) + " " + lean_bool(value["feasible"]) + ")"
    branches = lean_list(value["branches"], lambda branch:
        "(" + optional(branch["action"]) + "," + lean_list(branch["outcomes"], lambda child:
            "(" + optional(child["outcome"]) + "," + lean_int(child["version"]) + ")") + ")")
    return "(.step " + lean_int(value["dimensions"]) + " " + branches + ")"


def sample(value):
    return "⟨" + ",".join((tree(value["tree"]), lean_list(value["profile"]), lean_bool(value["feasible"]))) + "⟩"


def entry(value):
    key = "⟨" + lean_int(value["key"]["horizon"]) + "," + pc.state(value["key"]["state"]) + "⟩"
    return "⟨" + ",".join((key, signature(value["signature"]), lean_list(value["values"], sample))) + "⟩"


def dominance_entry(value):
    key = value["key"]
    return "⟨⟨" + ",".join(lean_list(key[name]) for name in ("axes", "left", "right")) + "⟩," + \
        lean_bool(value["value"]) + "⟩"


def extra(value):
    return "⟨" + ",".join((lean_list(value["archive"], entry), lean_list(value["dominance"], dominance_entry),
        "⟨" + ",".join(lean_int(value["work"][name]) for name in
            ("cache_probes", "local_checks", "reused_subproblems", "recomputed_subproblems",
             "produced_policies", "dominance_probes", "reused_dominance_cells", "computed_dominance_cells")) + "⟩",
        optional(value["rootVersion"]))) + "⟩"


def carried(record):
    if record["extra"] is None:
        return "(Carried.legacy " + core(record["core"]) + " (" + _wire(record["recipe"]) + "))"
    return "(Carried.incremental " + core(record["core"]) + " " + extra(record["extra"]) + " (" + \
        _wire(record["recipe"]) + "))"


def expected(record):
    if not record["reply"]["ok"]:
        old = "none" if record["core"] is None else "some " + carried(record)
        return "Result.error (" + old + ") " + base.string(record["reply"]["error"])
    return "Result.ok " + carried(record) + " (" + _wire(record["reply"]["observation"]) + ")"


def inactive_versions(extra):
    if extra is None or extra["rootVersion"] is None:
        return []
    active = set()

    def visit(version):
        if version in active:
            return
        active.add(version)
        sig = extra["archive"][version]["signature"]
        if sig["kind"] == "step":
            for branch in sig["branches"]:
                for child in branch["outcomes"]:
                    visit(child["version"])

    visit(extra["rootVersion"])
    return [index for index in range(len(extra["archive"])) if index not in active]


def corruptions(records):
    def choose(predicate, label):
        for index, record in enumerate(records):
            if record["reply"]["ok"] and predicate(record):
                return index, copy.deepcopy(record)
        raise verify.Rejected("missing policy repair false-claim fixture: " + label)

    i, r = choose(lambda r: True, "decoded source")
    r["core"]["program"]["instructions"][0]["costs"][0] = {"const": 777}
    yield "changed-current-program", i, r
    i, r = choose(lambda r: r["core"]["state"]["registers"], "carried registers")
    r["core"]["state"]["registers"][0] += 1
    yield "changed-carried-register", i, r
    i, r = choose(lambda r: r["core"]["state"]["accumulated"], "carried resource")
    r["core"]["state"]["accumulated"][0] += 1
    yield "erased-incurred-resource", i, r
    i, r = choose(lambda r: r["extra"] and r["extra"]["archive"], "typed archive")
    r["extra"]["archive"][0]["key"]["horizon"] += 1
    yield "false-archived-horizon-key", i, r
    i, r = choose(lambda r: r["extra"] and r["extra"]["archive"], "typed state key")
    r["extra"]["archive"][0]["key"]["state"]["control"] += 1
    yield "false-archived-source-state", i, r
    i, r = choose(lambda r: r["extra"] and any(e["signature"]["kind"] == "leaf" for e in r["extra"]["archive"]),
                  "leaf signature")
    leaf = next(e for e in r["extra"]["archive"] if e["signature"]["kind"] == "leaf")
    leaf["signature"]["feasible"] = not leaf["signature"]["feasible"]
    yield "false-leaf-goal-signature", i, r
    i, r = choose(lambda r: r["extra"] and any(e["signature"]["kind"] == "step" for e in r["extra"]["archive"]),
                  "child version dependency")
    branch = next(e for e in r["extra"]["archive"] if e["signature"]["kind"] == "step")
    branch["signature"]["branches"][0]["outcomes"][0]["version"] += 1
    yield "stale-child-version-dependency", i, r
    i, r = choose(lambda r: r["extra"] and r["extra"]["archive"], "complete scored samples")
    r["extra"]["archive"][0]["values"].pop()
    yield "omitted-archived-policy-sample", i, r
    i, r = choose(lambda r: r["extra"] and any(e["signature"]["kind"] == "step" for e in r["extra"]["archive"]),
                  "actual typed tree")
    branch = next(e for e in r["extra"]["archive"] if e["signature"]["kind"] == "step")
    branch["values"][0]["tree"]["branches"] = []
    yield "corrupted-archived-contingent-tree", i, r
    i, r = choose(lambda r: bool(inactive_versions(r["extra"])), "inactive historical version")
    index = inactive_versions(r["extra"])[0]
    r["extra"]["archive"][index]["values"][0]["profile"][0] += 1
    yield "rewritten-inactive-historical-evidence", i, r
    i, r = choose(lambda r: r["extra"] and r["extra"]["rootVersion"] is not None, "root version")
    r["extra"]["rootVersion"] += 1
    yield "incorrect-current-root-version", i, r
    i, r = choose(lambda r: r["extra"] and r["extra"]["dominance"], "dominance key")
    r["extra"]["dominance"][0]["key"]["left"][0] += 1
    yield "incorrect-historical-dominance-key", i, r
    i, r = choose(lambda r: r["extra"] and r["extra"]["dominance"], "dominance value")
    r["extra"]["dominance"][0]["value"] = not r["extra"]["dominance"][0]["value"]
    yield "false-historical-comparison", i, r
    i, r = choose(lambda r: r["extra"] is not None, "cache counters")
    r["extra"]["work"]["recomputed_subproblems"] += 1
    yield "false-recomputation-count", i, r
    i, r = choose(lambda r: r["extra"] is not None, "cache probes")
    r["extra"]["work"]["cache_probes"] += 1
    yield "false-lookup-work", i, r
    i, r = choose(lambda r: r["core"]["prepared"] is not None, "complete prepared trees")
    r["core"]["prepared"]["trees"].pop()
    yield "incomplete-installed-policy-space", i, r
    i, r = choose(lambda r: r["core"]["prepared"] is not None, "prepared source")
    r["core"]["prepared"]["state"]["control"] += 1
    yield "stale-installed-source-frame", i, r
    i, r = choose(lambda r: r["core"]["prepared"] is not None and
                  r["core"]["prepared"]["table"]["catalogue"], "goal-filtered identities")
    r["core"]["prepared"]["table"]["catalogue"].pop()
    yield "omitted-feasible-policy-identity", i, r
    i, r = choose(lambda r: r["core"]["prepared"] is not None and
                  r["core"]["prepared"]["table"]["comparisons"], "complete ordered table")
    r["core"]["prepared"]["table"]["comparisons"][0]["value"] = True
    yield "false-current-self-dominance", i, r
    i, r = choose(lambda r: r["reply"]["observation"].get("frontier", {}).get("status") == "infeasible",
                  "uniform completion")
    r["reply"]["observation"]["frontier"]["status"] = "feasible"
    yield "unfinished-adversarial-policy-claimed-feasible", i, r
    i, r = choose(lambda r: r["core"]["saved"] is not None, "original commitment")
    r["core"]["saved"]["entry"]["profile"][0] += 1
    yield "changed-retained-original-profile", i, r
    i, r = choose(lambda r: r["core"]["saved"] is not None and r["core"]["saved"]["horizon"] > 0,
                  "retained branch")
    r["core"]["saved"]["tree"]["branches"] = []
    yield "omitted-retained-outcome", i, r
    i, r = choose(lambda r: r["prefix"][-1]["op"] == "frontier", "query work")
    r["reply"]["observation"]["incremental"]["new_work"]["produced_policies"] = 1
    yield "false-parameter-query-materialization", i, r
    i, r = choose(lambda r: len(r["recipe"]) > 2, "complete recipe")
    r["recipe"].pop()
    yield "truncated-reconstruction-recipe", i, r
    for index, record in enumerate(records):
        if not record["reply"]["ok"]:
            wrong = copy.deepcopy(record)
            wrong["core"]["nextSeq"] += 1
            yield "mutated-state-after-refusal", index, wrong
            break
    else:
        raise verify.Rejected("missing atomic refusal receipt")


def check(records, build: Path, lean: str, temporary: Path):
    verify.need(type(records) is list and records, "missing incremental policy native receipts")
    build, temporary = Path(build).resolve(), Path(temporary).resolve()
    temporary.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(temporary) + os.pathsep + str(build))
    digest = hashlib.sha256()
    for record in records:
        raw = record["raw_reply"].encode()
        verify.need(verify.canonical(json.loads(raw)) == verify.canonical(record["reply"]),
                    "captured cache bytes differ from parsed native observation")
        digest.update(len(raw).to_bytes(8, "big"))
        digest.update(raw)
    sources = {"RepairCommon.lean": HEADER + "\nend SystemsReceipt\n#print axioms SystemsReceipt.rejection_from_receipt\n"}
    names, modules = {"RepairCommon.lean": {"rejection_from_receipt"}}, []
    for index, record in enumerate(records):
        ident = base.name(index, record)
        module = "RepairAccepted_" + str(index).zfill(3)
        sources[module + ".lean"] = ("import RepairCommon\n"
            "set_option maxRecDepth 32768\nset_option maxHeartbeats 16000000\n"
            "namespace SystemsReceipt\nopen Lean\n"
            f"def prefix_{ident} : List Json := {base.prefix(record['prefix'])}\n"
            f"def reply_{ident} := trace none prefix_{ident}\n"
            f"theorem receipt_{ident} : project reply_{ident} = {expected(record)} := by decide +kernel\n"
            "end SystemsReceipt\n" + f"#print axioms SystemsReceipt.receipt_{ident}\n")
        names[module + ".lean"] = {"receipt_" + ident}
        modules.append(module)
    sources["RepairAccepted.lean"] = "import RepairCommon\n" + "".join("import " + name + "\n" for name in modules)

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
            "kernel rejected actual policy repair prefix in " + filename + " (exit " + str(checked.returncode) + "):\n" +
            (checked.stdout + checked.stderr).decode())
        if filename in names:
            dependencies.update(pc.audit(checked.stdout, names[filename]))
            if filename.startswith("RepairAccepted_"):
                index = int(filename.removeprefix("RepairAccepted_").removesuffix(".lean"))
                print("policy repair kernel PASS " + records[index]["case"], flush=True)
        else:
            verify.need(not checked.stdout, "unexpected policy repair receipt helper output")

    refused, negative_sources = [], []
    header = ("import RepairAccepted\nset_option maxRecDepth 32768\n"
              "set_option maxHeartbeats 16000000\nopen Lean SystemsReceipt\n")

    def reject(label, proposition, receipt=None):
        file = temporary / ("RepairRejected_" + label.replace("-", "_") + ".lean")
        proof = "by\n  rw [" + receipt + "]\n  decide\n" if receipt else "by decide\n"
        source = header + "theorem refused : " + proposition + " := " + proof
        file.write_text(source)
        negative_sources.append((file.name, source))
        checked = compile_file(file)
        diagnostic = (checked.stdout + checked.stderr).decode()
        errors = re.findall(r": error: ([^\n]*)", diagnostic)
        verify.need(checked.returncode != 0 and len(errors) == 1 and
            errors[0].startswith("tactic 'decide' proved that the proposition") and "is false" in diagnostic,
            "false policy repair claim did not fail for the logical reason: " + label + "\n" + diagnostic)
        refused.append(label)

    for label, index, wrong in corruptions(records):
        ident = base.name(index, records[index])
        reject(label, "project reply_" + ident + " = " + expected(wrong), "receipt_" + ident)
    for label, contains in (("infeasible-policy-accepted", "no policy satisfies"),
                            ("observed-charge-mismatch-accepted", "observed charge"),
                            ("stale-retained-continuation-accepted", "no retained policy"),
                            ("false-observation-replay-accepted", "observed charge")):
        match = next(((i, r) for i, r in enumerate(records) if not r["reply"]["ok"] and
                      contains in r["reply"]["error"] and
                      (label != "false-observation-replay-accepted" or r["prefix"][-1].get("op") == "restore")), None)
        verify.need(match is not None, "missing captured native refusal receipt: " + label)
        index, record = match
        ident = base.name(index, record)
        # The proposition still concerns the actual native prefix's source computation.
        # A proved full error receipt establishes its refusal, so the negative control
        # need not repeat expensive evaluation merely to derive false = true.
        reject(label, "accepted reply_" + ident + " = true",
               "rejection_from_receipt reply_" + ident + " _ _ receipt_" + ident)
    verify.need(any(r["prefix"][-1].get("op") == "restore" and r["reply"]["ok"] for r in records),
                "missing successful incremental reconstruction receipt")
    return {"captured_runtime_receipts": len(records), "kernel_actual_wrapper_prefixes": len(records),
        "ordinary_kernel_reduction": True, "complete_typed_carried_state": True,
        "actual_typed_trees_not_renderer_projections": True, "inactive_historical_entries_checked": True,
        "atomic_error_state_checked": True, "cases": [r["case"] for r in records], "false_claims_refused": refused,
        "accepted_source_sha256": hashlib.sha256(json.dumps(list(sources.items()), ensure_ascii=False,
            separators=(",", ":")).encode()).hexdigest(),
        "negative_source_sha256": hashlib.sha256(json.dumps(negative_sources, ensure_ascii=False,
            separators=(",", ":")).encode()).hexdigest(),
        "raw_receipts_sha256": digest.hexdigest(), "proof_dependencies": dependencies,
        "receipt_hash_scope": "actual native reply bytes in capture order, framed by unsigned 64-bit big-endian lengths",
        "checked_state": "complete current program/state/horizon/clocks/preparation/retained selection and counters; every historical policy key/signature/child-version/tree/profile/goal; full dominance archive/work/root version; full accepted recipe; complete emitted JSON",
        "limits": "ordinary-kernel source reduction of captured native outcomes; no verified native compiler, external sensor, physical-model fidelity, or whole-CPU speed claim"}
