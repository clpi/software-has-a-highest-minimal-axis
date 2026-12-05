"""Kernel-check captured native circuit replies against the real JSON transition.

The generated claims reduce ``OnlineCircuit.step`` through each supplied prefix.
They compare both the carried Lean state and every field of the emitted JSON.
Ordinary kernel reduction checks the claims; no compiled evaluator is used as a
proof rule. These finite receipts supplement the general circuit theorems.
"""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from policy_certificate_check import lean_bool, lean_int, lean_json, lean_list
import verify


HEADER = r'''import OnlineCircuit
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace CircuitReceipt
open Lean ParetoCircuit ParetoComposition

-- A total structural encoding, including every JSON field. Binary constructors
-- make ordinary decidable equality available without trusting JSON printing.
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
  current : String
  seq : Nat
  epoch : Nat
  dimensions : Nat
  frontier : Table
  selected : Option (Nat × List Int)
  realization : Option (Entry × List (Nat × Nat))
  preference : ParetoAspiration.Preference
  nodes : List Table
  archiveCount : Nat
  cumulative : Work
  verification : Work
  branches : List String
  deriving DecidableEq

def carried (state : OnlineCircuit.Session) : Except String Carried := do
  let branch ← OnlineCircuit.currentBranch state
  let selected := ParametricPareto.choose
    (branch.preference.ranking (List.range branch.program.dimensions))
    (points branch.view.frontier)
  let realization := selected.bind (fun p =>
    (realize (branch.program.nodes.length + 1) branch.program branch.view.values
      branch.program.root p.id).map (fun r => (r.entry,r.leaves)))
  return ⟨state.current,state.nextSeq,state.epoch,branch.program.dimensions,
    branch.view.frontier,selected.map (fun p => (p.id,p.profile)),realization,
    branch.preference,branch.view.values.toList,state.archive.val.entries.length,
    state.cumulative,state.verification,state.branches.map OnlineCircuit.Branch.name⟩

inductive Result where
  | error (message : String)
  | ok (state : Carried) (observation : Wire)
  | projectionError (message : String)
  deriving DecidableEq

def project (reply : Except String (OnlineCircuit.Session × Json)) : Result :=
  match reply with
  | .error message => .error message
  | .ok (state,observation) =>
      match carried state, encode 256 observation with
      | .ok value, some wire => .ok value wire
      | .error message, _ => .projectionError message
      | _, none => .projectionError "receipt JSON exceeded structural encoding depth"

def preserve (old : Option OnlineCircuit.Session)
    (reply : Except String (OnlineCircuit.Session × Json)) : Option OnlineCircuit.Session :=
  match reply with
  | .error _ => old
  | .ok (next,_) => some next

-- This is exactly the native loop's state retention rule on rejected requests.
def trace (old : Option OnlineCircuit.Session) :
    List Json → Except String (OnlineCircuit.Session × Json)
  | [] => .error "empty certificate prefix"
  | [request] => OnlineCircuit.step old request
  | request :: next :: rest =>
      trace (preserve old (OnlineCircuit.step old request)) (next :: rest)

def accepted (reply : Except String (OnlineCircuit.Session × Json)) : Bool :=
  match reply with
  | .error _ => false
  | .ok _ => true
'''

START_BRIDGE = r'''
-- Keep the decoder-to-transition link symbolic. Reducing the two complete
-- closed starts merely to compare their definitions would repeat the run.
def typedStart (program : Program) (preference : ParetoAspiration.Preference) :
    Except String (OnlineCircuit.Session × Json) := do
  let next := OnlineCircuit.start program preference
  return (next.1,← OnlineCircuit.observe next.1 next.2.1 next.2.2)

theorem start_step (programJson preferenceJson : Json) (program : Program)
    (preference : ParetoAspiration.Preference)
    (programDecoded : OnlineCircuit.decodeProgram programJson = .ok program)
    (preferenceDecoded : OnlinePareto.decodePreference program.dimensions preferenceJson = .ok preference) :
    OnlineCircuit.step none (Json.mkObj [("op",.str "start"),("program",programJson),
      ("preference",preferenceJson)]) = typedStart program preference := by
  change (do
    let p ← OnlineCircuit.decodeProgram programJson
    let pref ← OnlinePareto.decodePreference p.dimensions preferenceJson
    let next := OnlineCircuit.start p pref
    return (next.1,← OnlineCircuit.observe next.1 next.2.1 next.2.2)) = typedStart program preference
  rw [programDecoded]
  change (do
    let pref ← OnlinePareto.decodePreference program.dimensions preferenceJson
    let next := OnlineCircuit.start program pref
    return (next.1,← OnlineCircuit.observe next.1 next.2.1 next.2.2)) = typedStart program preference
  rw [preferenceDecoded]
  rfl
'''


def _string(value):
    verify.need(type(value) is str, "circuit receipt string required")
    return json.dumps(value, ensure_ascii=False)


def _pair(value):
    verify.need(type(value) in (list, tuple) and len(value) == 2,
                "circuit receipt pair required")
    return "(" + lean_int(value[0]) + "," + lean_int(value[1]) + ")"


def _entry(value):
    return "⟨" + lean_int(value["id"]) + "," + lean_list(value["boundary"], _pair) + "," + \
        lean_list(value["profile"]) + "⟩"


def _table(value):
    return "⟨" + lean_int(value["capacity"]) + "," + lean_list(value["entries"], _entry) + "⟩"


def _point(value):
    return "(" + lean_int(value["id"]) + "," + lean_list(value["profile"]) + ")"


def _realization(value):
    leaves = [(p["node"], p["id"]) for p in value["leaves"]]
    return "(" + _entry(value["entry"]) + "," + lean_list(leaves, _pair) + ")"


def _optional(value, encode):
    return "none" if value is None else "some (" + encode(value) + ")"


def _preference(value):
    if value["kind"] == "linear":
        return ".linear " + lean_list(value["weights"])
    verify.need(value["kind"] == "aspiration", "unknown circuit receipt preference")
    return ".aspiration ⟨" + lean_list(value["target"]) + "," + lean_list(value["scales"]) + "," + \
        lean_int(value["preferred"]) + "⟩"


def _work(value):
    return "⟨" + ",".join(lean_int(value[field]) for field in
                           ("evaluations", "normalization_tests", "join_tests", "normalizer_inputs")) + "⟩"


def _wire(value):
    """Literal tree; object enumeration matches Lean's sorted RBNode fold."""
    if value is None:
        return "Wire.null"
    if type(value) is bool:
        return "Wire.bool " + lean_bool(value)
    if type(value) is int:
        return "Wire.number " + lean_int(value) + " 0"
    if type(value) is str:
        return "Wire.string " + _string(value)
    if type(value) is list:
        result = "Wire.arrayNil"
        for item in reversed(value):
            result = "Wire.arrayCons (" + _wire(item) + ") (" + result + ")"
        return result
    verify.need(type(value) is dict, "unsupported circuit receipt JSON value")
    result = "Wire.objectNil"
    for key in reversed(sorted(value)):
        result = "Wire.objectCons " + _string(key) + " (" + _wire(value[key]) + ") (" + result + ")"
    return result


def _expected(reply):
    if not reply["ok"]:
        return "Result.error " + _string(reply["error"])
    value = reply["observation"]
    carried = [
        _string(value["current_branch"]), lean_int(value["next_seq"]), lean_int(value["epoch"]),
        lean_int(value["dimensions"]), _table({"capacity": value["capacity"], "entries": value["frontier"]}),
        _optional(value["selected"], _point), _optional(value["realization"], _realization),
        _preference(value["preference"]), lean_list(value["nodes"], _table), lean_int(value["archive_entries"]),
        _work(value["cumulative_work"]), _work(value["cumulative_verification"]),
        lean_list(value["branches"], _string),
    ]
    return "Result.ok ⟨" + ",".join(carried) + "⟩ (" + _wire(value) + ")"


def _name(index, record):
    # Case names are metadata, never injected into Lean syntax unchecked.
    case = re.sub(r"[^A-Za-z0-9_]", "_", record["case"])
    return f"r{index:03d}_{case}"


def _prefix(prefix):
    verify.need(type(prefix) is list and bool(prefix), "circuit certificate prefix must be nonempty")
    return "[" + ",".join("(" + lean_json(request) + ")" for request in prefix) + "]"


def _binary_index(record):
    """Recognize the proved family by exact input shape, never by case label."""
    if len(record["prefix"]) != 1 or not record["reply"]["ok"]:
        return None
    request = record["prefix"][0]
    if request.get("op") != "start" or not isinstance(request.get("program"), dict):
        return None
    nodes = request["program"].get("nodes")
    if not isinstance(nodes, list) or len(nodes) < 16:
        return None
    expected = {"dimensions": 1, "nodes": [
        {"kind": "leaf", "capacity": 2, "entries": [
            {"id": 0, "boundary": [], "profile": [0]},
            {"id": 1, "boundary": [], "profile": [1]}]}] + [
        {"kind": "join", "left": i - 1, "right": 0} for i in range(1, len(nodes))],
        "root": len(nodes) - 1}
    if json.dumps(request["program"], sort_keys=True) != json.dumps(expected, sort_keys=True):
        return None
    return len(nodes) - 1


def _declarations(index, record):
    name = _name(index, record)
    parts = [f"\ndef prefix_{name} : List Json := {_prefix(record['prefix'])}\n",
             f"def reply_{name} := trace none prefix_{name}\n"]
    names = {"receipt_" + name}
    n = _binary_index(record)
    if n is None:
        parts.append(f"theorem receipt_{name} : project reply_{name} = {_expected(record['reply'])} := by decide\n")
        return "".join(parts), names
    request = record["prefix"][0]
    preference = _preference(request["preference"])
    realized = record["reply"]["observation"]["realization"]
    verify.need(realized is not None, "binary-family realization receipt absent")
    leaves = [(p["node"], p["id"]) for p in realized["leaves"]]
    parts.extend([
        f"def input_program_{name} : Json := {lean_json(request['program'])}\n",
        f"def input_preference_{name} : Json := {lean_json(request['preference'])}\n",
        f"theorem decode_program_{name} : OnlineCircuit.decodeProgram input_program_{name} = "
        f".ok (BinaryCircuit.program {n}) := by rfl\n",
        f"theorem decode_preference_{name} : OnlinePareto.decodePreference 1 input_preference_{name} = "
        f".ok ({preference}) := by rfl\n",
        f"theorem start_{name} : reply_{name} = typedStart (BinaryCircuit.program {n}) ({preference}) :=\n"
        f"  start_step input_program_{name} input_preference_{name} (BinaryCircuit.program {n}) "
        f"({preference}) decode_program_{name} decode_preference_{name}\n",
        f"theorem realized_{name} : realize ((BinaryCircuit.program {n}).nodes.length + 1)\n"
        f"    (BinaryCircuit.program {n}) (BinaryCircuit.sequence BinaryCircuit.reducedTable {n})\n"
        f"    (BinaryCircuit.program {n}).root 0 = some ⟨{_entry(realized['entry'])},"
        f"{lean_list(leaves, _pair)}⟩ := by decide\n",
        f"theorem receipt_{name} : project reply_{name} = {_expected(record['reply'])} := by\n"
        f"  rw [start_{name}]\n"
        "  simp only [typedStart, OnlineCircuit.start, OnlineCircuit.evaluated, OnlineCircuit.viewOf,\n"
        "    BinaryCircuit.actual_values, BinaryCircuit.actual_frontier,\n"
        "    BinaryCircuit.exact_cold_work, BinaryCircuit.actual_calls]\n"
        "  simp only [OnlineCircuit.putBranch, List.any_nil, Bool.false_eq_true, if_false, List.nil_append]\n"
        "  simp only [project, OnlineCircuit.observe, carried, OnlineCircuit.currentBranch]\n"
        "  simp only [List.find?_cons, beq_self_eq_true, if_true, bind, pure, Except.bind, Except.pure,\n"
        "    points, BinaryCircuit.reducedTable, List.map_cons, List.map_nil, ParametricPareto.choose,\n"
        "    BinaryCircuit.cold_archive_size, BinaryCircuit.calls_length, List.length_append, List.length_singleton]\n"
        f"  simp only [point, BinaryCircuit.zero, realized_{name}]\n"
        f"  simp only [bind, pure, Except.bind, Except.pure, realized_{name}, point, BinaryCircuit.zero,\n"
        "    bne_self_eq_false, Bool.false_eq_true, if_false, project, carried, OnlineCircuit.currentBranch,\n"
        "    List.find?_cons, beq_self_eq_true, if_true, points, BinaryCircuit.reducedTable,\n"
        "    List.map_cons, List.map_nil, ParametricPareto.choose, BinaryCircuit.cold_archive_size]\n"
        f"  simp only [Option.bind, Option.map, realized_{name}]\n"
        "  decide\n",
    ])
    names.update(prefix + name for prefix in ("decode_program_", "decode_preference_", "start_", "realized_"))
    return "".join(parts), names


def _source(records):
    """Monolithic source for inspection; production compiles the same claims in shards."""
    header = HEADER
    if any(_binary_index(record) is not None for record in records):
        header = header.replace("import OnlineCircuit", "import OnlineCircuit\nimport BinaryCircuit")
    parts, names = [header, START_BRIDGE], {"start_step"}
    for index, record in enumerate(records):
        declarations, added = _declarations(index, record)
        parts.append(declarations)
        names.update(added)
    parts.append("\nend CircuitReceipt\n")
    parts.extend(f"#print axioms CircuitReceipt.{name}\n" for name in sorted(names))
    return "".join(parts)


def _audit(output, names):
    result = {}
    for line in output.decode().splitlines():
        match = re.fullmatch(r"'CircuitReceipt\.(\w+)' depends on axioms: \[(.*)\]", line)
        if match:
            dependencies = sorted(filter(None, (part.strip() for part in match[2].split(","))))
        else:
            match = re.fullmatch(r"'CircuitReceipt\.(\w+)' does not depend on any axioms", line)
            verify.need(match is not None, "unexpected circuit kernel output: " + line)
            dependencies = []
        verify.need(set(dependencies) <= {"propext", "Classical.choice", "Quot.sound"},
                    "unexpected circuit receipt dependency")
        verify.need(match[1] not in result, "duplicate circuit receipt dependency audit")
        result[match[1]] = dependencies
    verify.need(set(result) == names, "incomplete circuit receipt dependency audit")
    return result


def _wrong_receipts(records):
    accepted = [(i, r) for i, r in enumerate(records) if r["reply"]["ok"]]

    def first(predicate, label):
        candidates = [(i, r) for i, r in accepted if predicate(r["reply"]["observation"])]
        verify.need(bool(candidates), "missing nonvacuous circuit corruption control: " + label)
        return candidates[0]

    index, record = first(lambda v: bool(v["frontier"]), "frontier omission")
    wrong = copy.deepcopy(record["reply"])
    wrong["observation"]["frontier"].pop()
    yield "frontier-omission", index, record, wrong

    index, record = first(lambda v: v["selected"] is not None and any(
        p["id"] != v["selected"]["id"] and p["profile"] == v["selected"]["profile"]
        for p in v["frontier"]), "equal-profile identity")
    wrong = copy.deepcopy(record["reply"])
    value = wrong["observation"]
    value["selected"]["id"] = next(p["id"] for p in value["frontier"]
                                     if p["id"] != value["selected"]["id"] and
                                     p["profile"] == value["selected"]["profile"])
    yield "equal-profile-identity", index, record, wrong

    index, record = first(lambda v: any(p["profile"] for p in v["frontier"]), "cost mutation")
    wrong = copy.deepcopy(record["reply"])
    next(p for p in wrong["observation"]["frontier"] if p["profile"])["profile"][0] += 1
    yield "frontier-cost", index, record, wrong

    index, record = first(lambda v: True, "operation work")
    wrong = copy.deepcopy(record["reply"])
    wrong["observation"]["work"]["evaluations"] += 1
    yield "operation-work", index, record, wrong

    wrong = copy.deepcopy(record["reply"])
    wrong["observation"]["cumulative_work"]["evaluations"] += 1
    yield "cumulative-work", index, record, wrong

    index, record = first(lambda v: v["verification_work"]["evaluations"] > 0,
                          "external evidence verification work")
    wrong = copy.deepcopy(record["reply"])
    wrong["observation"]["verification_work"]["evaluations"] = 0
    yield "omitted-verification-work", index, record, wrong

    witness_target = None
    for index, record in accepted:
        value = record["reply"]["observation"]
        for witness in value["witnesses"]:
            target = value["nodes"][witness["node"]]
            for color in witness["colors"]:
                if color["status"] == "lawful" or any(e["id"] == color["id"] for e in target["entries"]):
                    continue
                candidates = [entry for table in value["nodes"][:witness["node"]]
                              for entry in table["entries"] if entry["id"] == color["id"]]
                if candidates:
                    witness_target = (index, record, witness["node"], candidates[-1])
                    break
            if witness_target:
                break
        if witness_target:
            break
    verify.need(witness_target is not None, "missing excluded witness admission control")
    index, record, node, entry = witness_target
    wrong = copy.deepcopy(record["reply"])
    wrong["observation"]["nodes"][node]["entries"].append(copy.deepcopy(entry))
    yield "unqualified-witness-admission", index, record, wrong


def _wrong_cache_prefixes(records):
    for operation in ("restore", "import"):
        candidates = [(record, len(record["prefix"]) - 1) for record in records
                      if record["reply"]["ok"]
                      for request in [record["prefix"][-1]]
                      if request.get("op") == operation and
                      (request["snapshot"]["archive"] if operation == "restore" else request["archive"])]
        verify.need(bool(candidates), "missing external evidence control: " + operation)
        record, index = candidates[0]
        prefix = copy.deepcopy(record["prefix"][:index + 1])
        request = prefix[-1]
        archive = request["snapshot"]["archive"] if operation == "restore" else request["archive"]
        # The shape remains a valid decoded archive; only its claimed evaluation
        # changes. The actual evaluator equality must reject it.
        entry = next((e for e in archive if any(p["profile"] for p in e["value"]["table"]["entries"])), None)
        if entry is None:
            archive[0]["value"]["normalization_tests"] += 1
        else:
            next(p for p in entry["value"]["table"]["entries"] if p["profile"])["profile"][0] += 1
        yield "corrupt-cache-" + operation + "-acceptance", prefix


def _receipt_digest(records):
    raw = []
    for record in records:
        value = record.get("raw_reply")
        if value is None:
            return {"canonical_receipts_sha256": hashlib.sha256(json.dumps(
                [{"case": r["case"], "prefix": r["prefix"], "reply": r["reply"]} for r in records],
                sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest(),
                "receipt_hash_scope": "canonical parsed request prefixes and native replies; raw bytes unavailable"}
        verify.need(isinstance(value, (str, bytes)), "raw circuit receipt must be text or bytes")
        data = value.encode() if isinstance(value, str) else value
        verify.need(json.dumps(json.loads(data), sort_keys=True, separators=(",", ":")) ==
                    json.dumps(record["reply"], sort_keys=True, separators=(",", ":")),
                    "raw circuit receipt disagrees with parsed reply")
        raw.append(data)
    # Length framing preserves the boundary between separately captured lines.
    digest = hashlib.sha256()
    for data in raw:
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
    return {"raw_receipts_sha256": digest.hexdigest(),
            "receipt_hash_scope": "native reply bytes in record order, framed by unsigned 64-bit big-endian length"}


def check(records, build: Path, lean: str, temporary: Path) -> dict:
    """Fail closed unless all captured receipts and required negative controls hold."""
    verify.need(type(records) is list and bool(records), "no circuit kernel receipts supplied")
    build, temporary = Path(build), Path(temporary)
    temporary.mkdir(parents=True, exist_ok=True)
    receipt_hash = _receipt_digest(records)
    env = dict(os.environ, LEAN_PATH=str(temporary.resolve()) + os.pathsep + str(build.resolve()))

    # Each theorem still states the complete receipt equality. Separate modules
    # bound one kernel job instead of imposing one timeout on every independent
    # proof combined. No compiled result is reused from a preceding check.
    sources = {"CircuitCommon.lean": HEADER + START_BRIDGE + "\nend CircuitReceipt\n"
               "#print axioms CircuitReceipt.start_step\n"}
    expected = {"CircuitCommon.lean": {"start_step"}}
    options = "set_option maxRecDepth 32768\nset_option maxHeartbeats 16000000\n"
    modules = []
    for index, record in enumerate(records):
        module = f"CircuitAccepted_{index:03d}"
        declarations, names = _declarations(index, record)
        extra = "import BinaryCircuit\n" if _binary_index(record) is not None else ""
        sources[module + ".lean"] = ("import CircuitCommon\n" + extra + options +
            "namespace CircuitReceipt\nopen Lean ParetoCircuit ParetoComposition\n" + declarations +
            "end CircuitReceipt\n" + "".join(f"#print axioms CircuitReceipt.{name}\n" for name in sorted(names)))
        expected[module + ".lean"] = names
        modules.append(module)
    sources["CircuitAccepted.lean"] = "import CircuitCommon\n" + "".join(
        f"import {module}\n" for module in modules)
    source_payload = json.dumps([{"module": name, "source": source} for name, source in sources.items()],
                                ensure_ascii=False, separators=(",", ":")).encode()
    for name, source in sources.items():
        (temporary / name).write_text(source)

    def compile_file(file, output=False):
        command = [str(lean), "-DwarningAsError=true", "--root=" + str(temporary.resolve())]
        if output:
            command.extend(["-o", str(file.with_suffix(".olean"))])
        command.append(str(file))
        return subprocess.run(command, env=env, capture_output=True, timeout=240)

    dependencies = {}
    for name in sources:
        checked = compile_file(temporary / name, output=True)
        verify.need(checked.returncode == 0 and not checked.stderr,
                    "kernel rejected captured circuit receipts in " + name + ":\n" +
                    (checked.stdout + checked.stderr).decode())
        if name in expected:
            audited = _audit(checked.stdout, expected[name])
            verify.need(not set(audited).intersection(dependencies), "duplicate sharded receipt proof")
            dependencies.update(audited)
        else:
            verify.need(not checked.stdout, "unexpected circuit import-module output")
        if name.startswith("CircuitAccepted_"):
            index = int(name.removeprefix("CircuitAccepted_").removesuffix(".lean"))
            print("circuit kernel PASS " + records[index]["case"], flush=True)
    refused = []
    rejection_header = ("import CircuitAccepted\nset_option maxRecDepth 32768\n"
                        "set_option maxHeartbeats 16000000\nopen Lean CircuitReceipt\n")

    def reject(label, proposition, receipt=None):
        file = temporary / ("CircuitRejected_" + label.replace("-", "_") + ".lean")
        proof = "by\n  rw [" + receipt + "]\n  decide\n" if receipt is not None else "by decide\n"
        file.write_text(rejection_header + "theorem refused : " + proposition + " := " + proof)
        result = compile_file(file)
        diagnostic = (result.stdout + result.stderr).decode()
        errors = re.findall(r": error: ([^\n]*)", diagnostic)
        verify.need(result.returncode != 0 and len(errors) == 1
                    and errors[0].startswith("tactic 'decide' proved that the proposition")
                    and "is false" in diagnostic,
                    "corrupt circuit claim did not fail for the expected logical reason: " + label + "\n" + diagnostic)
        refused.append(label)

    for label, index, record, wrong in _wrong_receipts(records):
        name = _name(index, record)
        reject(label, "project reply_" + name + " = " + _expected(wrong), "receipt_" + name)
    for label, prefix in _wrong_cache_prefixes(records):
        reject(label, "accepted (trace none " + _prefix(prefix) + ") = true")

    return {"captured_runtime_receipts": len(records),
            "kernel_real_step_prefixes": len(records),
            "cases": [record["case"] for record in records],
            "ordinary_kernel_reduction": True,
            "typed_carried_state_and_complete_observation": True,
            "accepted_proof_modules": len(modules),
            "theorem_normalized_binary_prefixes": [r["case"] for r in records if _binary_index(r) is not None],
            "false_receipts_refused": refused,
            "source_sha256": hashlib.sha256(source_payload).hexdigest(),
            "source_hash_scope": "canonical ordered array of accepted module names and complete accepted proof sources",
            **receipt_hash,
            "proof_dependencies": dependencies,
            "checked_fields": ["current_branch", "next_seq", "epoch", "dimensions", "capacity",
                               "nodes", "frontier", "selected", "realization", "preference", "witnesses",
                               "archive_entries", "requests", "hits", "work", "cumulative_work",
                               "verification_work", "cumulative_verification", "branches", "work_scope",
                               "all additional emitted fields including snapshot and restore flags"],
            "scope": "finite captured OnlineCircuit.step prefixes; source-level proofs are audited separately"}
