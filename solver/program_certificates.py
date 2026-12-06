"""Kernel reduction of actual guarded-program native replies and carried states."""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import systems_certificates as base
from policy_certificate_check import lean_bool, lean_int, lean_list
from circuit_certificates import _wire
import verify

HEADER = base.HEADER.split("structure Carried where")[0].replace("import OnlineSystems", "import OnlineProgram") + r'''
structure TableData where
  axes : List Nat
  catalogue : List ParametricPareto.Point
  comparisons : List ParametricPareto.Cell
  deriving DecidableEq

structure PreparedData where
  program : GuardedProgram.Program
  horizon : Nat
  state : GuardedProgram.State
  trees : List Wire
  table : TableData
  deriving DecidableEq

structure SelectionData where
  program : GuardedProgram.Program
  horizon : Nat
  state : GuardedProgram.State
  tree : Wire
  entry : ParametricPareto.Point
  deriving DecidableEq

def preparedData (prepared : OnlineProgram.Prepared) : Option PreparedData := do
  let trees ← prepared.trees.mapM (fun tree => encode 256 (OnlineProgram.treeJson prepared.horizon tree))
  return ⟨prepared.program,prepared.horizon,prepared.state,trees,
    ⟨prepared.table.axes,prepared.table.catalogue,prepared.table.comparisons⟩⟩

def selectionData (selected : OnlineProgram.Selection) : Option SelectionData := do
  let tree ← encode 256 (OnlineProgram.treeJson selected.horizon selected.tree)
  return ⟨selected.program,selected.horizon,selected.state,tree,selected.entry⟩

structure Carried where
  program : GuardedProgram.Program
  state : GuardedProgram.State
  horizon : Nat
  prepared : Option PreparedData
  saved : Option SelectionData
  work : OnlineProgram.Work
  nextSeq : Nat
  epoch : Nat
  recipe : Wire
  deriving DecidableEq

def carried (session : OnlineProgram.Session) : Option Carried := do
  let core := session.core
  let prepared ← match core.prepared with
    | none => pure none
    | some prepared => (preparedData prepared).map some
  let saved ← match core.saved with
    | none => pure none
    | some selected => (selectionData selected).map some
  let recipe ← encode 256 (toJson session.recipe)
  return ⟨core.program,core.state,core.horizon,prepared,saved,core.work,core.nextSeq,core.epoch,recipe⟩

def preserve (old : Option OnlineProgram.Session)
    (reply : Except String (OnlineProgram.Session × Json)) : Option OnlineProgram.Session :=
  match reply with
  | .error _ => old
  | .ok (next,_) => some next

def trace (old : Option OnlineProgram.Session) :
    List Json → Option OnlineProgram.Session × Except String Json
  | [] => (old,.error "empty certificate prefix")
  | [request] =>
      let reply := OnlineProgram.step old request
      (preserve old reply,reply.map Prod.snd)
  | request :: next :: rest =>
      trace (preserve old (OnlineProgram.step old request)) (next :: rest)

inductive Result where
  | error (state : Option Carried) (message : String)
  | ok (state : Carried) (observation : Wire)
  | projectionError (message : String)
  deriving DecidableEq

def project (reply : Option OnlineProgram.Session × Except String Json) : Result :=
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

def accepted (reply : Option OnlineProgram.Session × Except String Json) : Bool :=
  match reply.2 with
  | .error _ => false
  | .ok _ => true
'''


def expression(value):
    if "const" in value:
        return "(.const " + lean_int(value["const"]) + ")"
    if "reg" in value:
        return "(.reg " + lean_int(value["reg"]) + ")"
    if "control" in value:
        return ".control"
    return "(." + value["op"] + " " + expression(value["left"]) + " " + expression(value["right"]) + ")"


def guard(value):
    if "true" in value:
        return ".truth"
    encoder = guard if value["op"] == "and" else expression
    return "(." + value["op"] + " " + encoder(value["left"]) + " " + encoder(value["right"]) + ")"


def instruction(value):
    return "⟨" + ",".join((lean_int(value["action"]), lean_int(value["outcome"]), guard(value["guard"]),
        expression(value["target"]), lean_list(value["updates"], lambda u: "(" + lean_int(u["register"]) + "," +
        expression(u["value"]) + ")"), lean_list(value["costs"], expression))) + "⟩"


def program(value):
    return "⟨" + ",".join((expression(value["owner"]), guard(value["goal"]),
        lean_list(value["modes"], lambda mode: "." + mode), lean_int(value["dimensions"]),
        lean_list(value["instructions"], instruction))) + "⟩"


def state(value):
    return "⟨" + ",".join((lean_int(value["control"]), lean_list(value["registers"]),
        lean_list(value["accumulated"]))) + "⟩"


def point(value):
    return "⟨" + lean_int(value["id"]) + "," + lean_list(value["profile"]) + "⟩"


def cell(value):
    return "⟨" + point(value["left"]) + "," + point(value["right"]) + "," + lean_bool(value["value"]) + "⟩"


def prepared(value):
    table = value["table"]
    return "⟨" + ",".join((program(value["program"]), lean_int(value["horizon"]), state(value["state"]),
        lean_list(value["trees"], _wire), "⟨" + lean_list(table["axes"]) + "," +
        lean_list(table["catalogue"], point) + "," +
        lean_list(table["comparisons"], cell) + "⟩")) + "⟩"


def selection(value):
    return "⟨" + ",".join((program(value["program"]), lean_int(value["horizon"]), state(value["state"]),
        _wire(value["tree"]), point(value["entry"]))) + "⟩"


def carried(record):
    c = record["core"]
    return "⟨" + ",".join((program(c["program"]), state(c["state"]), lean_int(c["horizon"]),
        "none" if c["prepared"] is None else "some (" + prepared(c["prepared"]) + ")",
        "none" if c["saved"] is None else "some (" + selection(c["saved"]) + ")",
        "⟨" + ",".join(lean_int(c["work"][name]) for name in
            ("preparations", "materialized_policy_roots", "dominance_cells", "committed_steps")) + "⟩",
        lean_int(c["nextSeq"]), lean_int(c["epoch"]), _wire(record["recipe"]))) + "⟩"


def expected(record):
    if not record["reply"]["ok"]:
        old = "none" if record["core"] is None else "some (" + carried(record) + ")"
        return "Result.error (" + old + ") " + base.string(record["reply"]["error"])
    return "Result.ok (" + carried(record) + ") (" + _wire(record["reply"]["observation"]) + ")"


def audit(output, names):
    text = output.decode()
    pattern = re.compile(r"'SystemsReceipt\.(\w+)' (?:depends on axioms: \[([\w.,\s]*)\]|does not depend on any axioms)")
    found, position = {}, 0
    for match in pattern.finditer(text):
        verify.need(not text[position:match.start()].strip(), "unexpected kernel audit output")
        used = sorted(filter(None, (value.strip() for value in (match[2] or "").split(","))))
        verify.need(set(used) <= {"propext", "Classical.choice", "Quot.sound"}, "nonstandard receipt principle")
        verify.need(match[1] not in found, "duplicate receipt audit")
        found[match[1]] = used
        position = match.end()
    verify.need(not text[position:].strip() and set(found) == names, "incomplete receipt principle audit")
    return found


def corruptions(records):
    def choose(predicate, label):
        for index, record in enumerate(records):
            if record["reply"]["ok"] and predicate(record):
                return index, copy.deepcopy(record)
        raise verify.Rejected("missing program false-claim fixture: " + label)

    i, r = choose(lambda r: True, "program cost expression")
    r["core"]["program"]["instructions"][0]["costs"][0] = {"const": 777}
    yield "changed-hidden-program-cost", i, r
    i, r = choose(lambda r: True, "goal predicate")
    r["core"]["program"]["goal"] = {"true": True}
    yield "weakened-hidden-goal", i, r
    i, r = choose(lambda r: r["core"]["state"]["registers"], "registers")
    r["core"]["state"]["registers"][0] += 1
    yield "incorrect-carried-register", i, r
    i, r = choose(lambda r: r["core"]["state"]["accumulated"], "resource ledger")
    r["core"]["state"]["accumulated"][0] += 1
    yield "incorrect-carried-resource", i, r
    i, r = choose(lambda r: r["core"]["prepared"] is not None, "prepared trees")
    r["core"]["prepared"]["trees"].pop()
    yield "incomplete-full-policy-catalogue", i, r
    i, r = choose(lambda r: r["core"]["prepared"] is not None, "prepared source")
    r["core"]["prepared"]["state"]["control"] += 1
    yield "stale-prepared-source-state", i, r
    i, r = choose(lambda r: r["core"]["prepared"] is not None and r["core"]["prepared"]["table"]["catalogue"], "feasible catalogue")
    r["core"]["prepared"]["table"]["catalogue"].pop()
    yield "omitted-feasible-identity", i, r
    i, r = choose(lambda r: r["core"]["prepared"] is not None and r["core"]["prepared"]["table"]["comparisons"], "dominance matrix")
    r["core"]["prepared"]["table"]["comparisons"][0]["value"] = True
    yield "false-self-dominance", i, r
    i, r = choose(lambda r: r["reply"]["observation"].get("frontier", {}).get("status") == "infeasible", "goal infeasibility")
    r["reply"]["observation"]["frontier"]["status"] = "feasible"
    yield "unfinished-outcome-claimed-feasible", i, r
    i, r = choose(lambda r: r["reply"]["observation"].get("frontier", {}).get("selected") is not None, "selection")
    r["reply"]["observation"]["frontier"]["selected"]["id"] = 99
    yield "unsupported-selected-identity", i, r
    i, r = choose(lambda r: r["core"]["saved"] is not None, "retained resource guarantee")
    r["core"]["saved"]["entry"]["profile"][0] += 1
    yield "changed-original-resource-bound", i, r
    i, r = choose(lambda r: r["core"]["saved"] is not None and r["core"]["saved"]["horizon"] > 0, "retained continuation")
    r["core"]["saved"]["tree"]["branches"] = []
    yield "missing-retained-outcome-branch", i, r
    i, r = choose(lambda r: r["core"]["saved"] is not None, "retained goal source")
    r["core"]["saved"]["program"]["goal"] = {"true": True}
    yield "changed-retained-completion-goal", i, r
    i, r = choose(lambda r: "execution" in r["reply"]["observation"], "measured charge")
    r["reply"]["observation"]["execution"]["charged"][0] += 1
    yield "wrong-observed-charge-accepted", i, r
    i, r = choose(lambda r: "frontier" in r["reply"]["observation"], "query work")
    r["reply"]["observation"]["new_work"]["materialized_policy_roots"] = 1
    yield "query-reenumeration-claim", i, r
    i, r = choose(lambda r: r["core"]["work"]["committed_steps"] > 0, "committed work")
    r["core"]["work"]["committed_steps"] = 0
    yield "erased-committed-work", i, r
    i, r = choose(lambda r: r["recipe"], "complete recipe")
    r["recipe"].pop()
    yield "truncated-reconstruction-recipe", i, r


def check(records, build: Path, lean: str, temporary: Path):
    verify.need(type(records) is list and records, "missing program native receipts")
    build, temporary = Path(build).resolve(), Path(temporary).resolve()
    temporary.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(temporary) + os.pathsep + str(build))
    digest = hashlib.sha256()
    for record in records:
        raw = record["raw_reply"].encode()
        verify.need(verify.canonical(json.loads(raw)) == verify.canonical(record["reply"]),
                    "captured program bytes differ from parsed observation")
        digest.update(len(raw).to_bytes(8, "big"))
        digest.update(raw)
    sources = {"ProgramCommon.lean": HEADER + "\nend SystemsReceipt\n"}
    names, modules = {}, []
    for index, record in enumerate(records):
        ident = base.name(index, record)
        module = "ProgramAccepted_" + str(index).zfill(3)
        sources[module + ".lean"] = ("import ProgramCommon\n"
            "set_option maxRecDepth 32768\nset_option maxHeartbeats 16000000\n"
            "namespace SystemsReceipt\nopen Lean\n"
            f"def prefix_{ident} : List Json := {base.prefix(record['prefix'])}\n"
            f"def reply_{ident} := trace none prefix_{ident}\n"
            f"theorem receipt_{ident} : project reply_{ident} = {expected(record)} := by decide\n"
            "end SystemsReceipt\n" + f"#print axioms SystemsReceipt.receipt_{ident}\n")
        names[module + ".lean"] = {"receipt_" + ident}
        modules.append(module)
    sources["ProgramAccepted.lean"] = "import ProgramCommon\n" + "".join("import " + name + "\n" for name in modules)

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
            "kernel rejected actual program prefix in " + filename + ":\n" + (checked.stdout + checked.stderr).decode())
        if filename in names:
            dependencies.update(audit(checked.stdout, names[filename]))
            index = int(filename.removeprefix("ProgramAccepted_").removesuffix(".lean"))
            print("program kernel PASS " + records[index]["case"], flush=True)
        else:
            verify.need(not checked.stdout, "unexpected program receipt helper output")

    refused, negative_sources = [], []
    header = ("import ProgramAccepted\nset_option maxRecDepth 32768\n"
              "set_option maxHeartbeats 16000000\nopen Lean SystemsReceipt\n")

    def reject(label, proposition, receipt=None):
        file = temporary / ("ProgramRejected_" + label.replace("-", "_") + ".lean")
        proof = "by\n  rw [" + receipt + "]\n  decide\n" if receipt else "by decide\n"
        source = header + "theorem refused : " + proposition + " := " + proof
        file.write_text(source)
        negative_sources.append((file.name, source))
        checked = compile_file(file)
        diagnostic = (checked.stdout + checked.stderr).decode()
        errors = re.findall(r": error: ([^\n]*)", diagnostic)
        verify.need(checked.returncode != 0 and len(errors) == 1 and
            errors[0].startswith("tactic 'decide' proved that the proposition") and "is false" in diagnostic,
            "false program claim did not fail for the logical reason: " + label + "\n" + diagnostic)
        refused.append(label)

    for label, index, wrong in corruptions(records):
        ident = base.name(index, records[index])
        reject(label, "project reply_" + ident + " = " + expected(wrong), "receipt_" + ident)
    rejected = next((r for r in records if not r["reply"]["ok"]), None)
    verify.need(rejected is not None, "missing program refusal receipt")
    reject("infeasible-goal-accepted", "accepted (trace none " + base.prefix(rejected["prefix"]) + ") = true")
    rejected_observation = next((r for r in records if not r["reply"]["ok"] and "observed charge" in r["reply"]["error"]), None)
    verify.need(rejected_observation is not None, "missing observation mismatch receipt")
    reject("observed-mismatch-accepted", "accepted (trace none " + base.prefix(rejected_observation["prefix"]) + ") = true")
    restoration = next((r for r in records if r["prefix"][-1].get("op") == "restore" and r["reply"]["ok"]), None)
    verify.need(restoration is not None, "missing program reconstruction receipt")
    corrupt = copy.deepcopy(restoration["prefix"])
    corrupt[-1]["snapshot"]["recipe"][-1]["observed"]["charged"][0] += 1
    reject("false-observation-reconstruction-accepted", "accepted (trace none " + base.prefix(corrupt) + ") = true")
    return {"captured_runtime_receipts": len(records), "kernel_actual_wrapper_prefixes": len(records),
        "ordinary_kernel_reduction": True, "complete_typed_carried_state": True,
        "complete_goal_feasible_catalogue_and_continuation": True, "atomic_error_state_checked": True,
        "cases": [r["case"] for r in records], "false_claims_refused": refused,
        "accepted_source_sha256": hashlib.sha256(json.dumps(list(sources.items()), ensure_ascii=False,
            separators=(",", ":")).encode()).hexdigest(),
        "negative_source_sha256": hashlib.sha256(json.dumps(negative_sources, ensure_ascii=False,
            separators=(",", ":")).encode()).hexdigest(),
        "raw_receipts_sha256": digest.hexdigest(), "proof_dependencies": dependencies,
        "receipt_hash_scope": "actual native reply bytes in capture order, framed by unsigned 64-bit big-endian lengths",
        "checked_state": "entire decoded program, state, clock, horizon, complete preparation source and trees and goal-feasible dominance table, retained source/tree/original profile, all counters, full accepted mutation recipe",
        "limits": "ordinary-kernel source reduction of captured native outcomes; no verified native compiler, external sensor, or physical-model fidelity claim"}
