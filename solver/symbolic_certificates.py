"""Kernel receipts for complete, actually captured native symbolic replies.

These finite checks reduce the real ``OnlineSymbolic.step`` decoder and state
transition through each submitted prefix. They supplement, rather than replace,
the generic family and source-projection theorems. The compiled executable and
the external JSON transport are not used as proof rules.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import re

import certificate_check as kernel
from policy_certificate_check import lean_bool, lean_int, lean_json, lean_list
import verify


REQUIRED_CORRUPTIONS = {
    "family-count", "original-rank", "goal-qualification",
    "actual-successor", "scalar-correlation",
}

# Independent obligations: deriving this list from supplied records would let
# an omitted after-refusal or retained-outcome claim silently disappear.
REQUIRED_CASES = [
    "kernel-program-projection", "kernel-program-family", "kernel-program-selected",
    "kernel-program-rejected-observation", "kernel-program-after-refusal",
    "kernel-program-committed", "kernel-systems-projection", "kernel-systems-scalar",
    "kernel-systems-first-step", "kernel-systems-observed-outcome",
]

CONTROL_TARGETS = {
    "family-count": ("kernel-program-family", ["observation", "qualified"]),
    "original-rank": ("kernel-program-selected", ["observation", "selected", "id"]),
    "actual-successor": ("kernel-program-committed", ["observation", "source", "state", "control"]),
    "scalar-correlation": ("kernel-systems-scalar", ["observation", "optimum"]),
}

HEADER = r'''import OnlineSymbolic
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace SymbolicReceipt
open Lean

-- Preserve every JSON field. This structural encoding has ordinary decidable
-- equality and does not depend on trusting a JSON pretty printer.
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

-- The exact native reply function owns envelope construction and rejected
-- request retention. Neither is reconstructed from a foreign expected value.
def trace (old : Option OnlineSymbolic.Session) :
    List Json → Option OnlineSymbolic.Session × Json
  | [] => (old,.null)
  | [request] => OnlineSymbolic.reply old request
  | request :: next :: rest =>
      trace (OnlineSymbolic.reply old request).1 (next :: rest)

def observe (reply : Option OnlineSymbolic.Session × Json) : Option Wire :=
  encode 256 reply.2
'''


def _string(value):
    verify.need(type(value) is str, "symbolic certificate string required")
    return json.dumps(value, ensure_ascii=False)


def _wire(value):
    """Literal JSON tree; object ordering matches Lean's sorted RBNode fold."""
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
    verify.need(type(value) is dict and all(type(key) is str for key in value),
                "unsupported symbolic certificate JSON value")
    result = "Wire.objectNil"
    for key in reversed(sorted(value)):
        result = "Wire.objectCons " + _string(key) + " (" + _wire(value[key]) + ") (" + result + ")"
    return result


def _name(index, record):
    return f"r{index:03d}_" + re.sub(r"[^A-Za-z0-9_]", "_", record["case"])


def _payload(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def _mutated(reply, control):
    verify.need(type(control) is dict and set(control) == {"label", "path", "value"},
                "invalid symbolic corruption control")
    verify.need(control["label"] in REQUIRED_CORRUPTIONS,
                "unexpected symbolic corruption label")
    path = control["path"]
    verify.need(type(path) is list and bool(path), "missing symbolic corruption path")
    result = copy.deepcopy(reply)
    parent = result
    for part in path[:-1]:
        verify.need((type(parent) is dict and type(part) is str and part in parent) or
                    (type(parent) is list and type(part) is int and 0 <= part < len(parent)),
                    "invalid symbolic corruption path")
        parent = parent[part]
    part = path[-1]
    verify.need((type(parent) is dict and type(part) is str and part in parent) or
                (type(parent) is list and type(part) is int and 0 <= part < len(parent)),
                "invalid symbolic corruption target")
    verify.need(_payload(parent[part]) != _payload(control["value"]),
                "symbolic corruption did not change the captured value")
    parent[part] = copy.deepcopy(control["value"])
    return result


def check(records, build: Path, lean: str, temporary: Path) -> dict:
    """Check actual native prefixes and strictly reject each false receipt."""
    verify.need(type(records) is list and bool(records), "no symbolic kernel receipts supplied")
    verify.need(all(type(record) is dict and type(record.get("case")) is str and
                    type(record.get("prefix")) is list and bool(record["prefix"]) and
                    type(record.get("reply")) is dict and type(record["reply"].get("ok")) is bool
                    for record in records), "malformed symbolic kernel receipt")
    verify.need([record["case"] for record in records] == REQUIRED_CASES,
                "symbolic captured-case obligation inventory mismatch")
    verify.need({record["prefix"][0].get("source") for record in records} >= {"program", "systems"},
                "symbolic receipts must cover both native source adapters")
    verify.need(any(not record["reply"]["ok"] for record in records),
                "symbolic receipts omitted an actual refused request")
    controls = [(index, control) for index, record in enumerate(records)
                for control in record.get("corruptions", [])]
    labels = [control.get("label") for _, control in controls]
    verify.need(len(labels) == len(set(labels)) and set(labels) == REQUIRED_CORRUPTIONS,
                "symbolic corruption obligation inventory mismatch")
    for index, control in controls:
        label, path = control["label"], control["path"]
        if label == "goal-qualification":
            verify.need(records[index]["case"] == "kernel-program-projection" and
                        type(path) is list and len(path) == 5 and
                        path[:3] == ["observation", "projection", "nodes"] and
                        type(path[3]) is int and path[3] >= 0 and path[4] == "terminal",
                        "goal corruption does not target a projected terminal")
        else:
            verify.need((records[index]["case"], path) == CONTROL_TARGETS[label],
                        "symbolic corruption targets the wrong obligation")

    build, temporary = Path(build), Path(temporary)
    temporary.mkdir(parents=True, exist_ok=True)
    options = "set_option maxRecDepth 32768\nset_option maxHeartbeats 16000000\n"
    sources = {"SymbolicReceiptCommon.lean": HEADER + "\nend SymbolicReceipt\n"}
    expected = {"SymbolicReceiptCommon.lean": []}
    modules = []
    for index, record in enumerate(records):
        name = _name(index, record)
        module = f"SymbolicAccepted_{index:03d}"
        sources[module + ".lean"] = (
            "import SymbolicReceiptCommon\n" + options + "namespace SymbolicReceipt\nopen Lean\n" +
            f"def reply_{name} := trace none " + lean_list(record["prefix"], lean_json) + "\n" +
            f"theorem receipt_{name} : observe reply_{name} = some (" + _wire(record["reply"]) +
            ") := by decide +kernel\nend SymbolicReceipt\n" +
            f"#print axioms SymbolicReceipt.receipt_{name}\n")
        expected[module + ".lean"] = ["SymbolicReceipt.receipt_" + name]
        modules.append(module)
    sources["SymbolicAccepted.lean"] = "import SymbolicReceiptCommon\n" + "".join(
        "import " + module + "\n" for module in modules)
    expected["SymbolicAccepted.lean"] = []
    source_payload = _payload([{"module": name, "source": source} for name, source in sources.items()])

    dependencies = {}
    for filename, source in sources.items():
        index = (int(filename.removeprefix("SymbolicAccepted_").removesuffix(".lean"))
                 if filename.startswith("SymbolicAccepted_") else None)
        case = records[index]["case"] if index is not None else Path(filename).stem
        audited, _ = kernel.run_lean(source, temporary, Path(filename).stem,
            build=build, lean=str(lean), expected_proofs=expected[filename],
            case="symbolic/" + case, timeout=240)
        verify.need(not set(audited).intersection(dependencies), "duplicate symbolic receipt theorem")
        dependencies.update(audited)
        if index is not None:
            print("symbolic kernel PASS " + case, flush=True)

    rejected_sources, rejections = [], []
    for index, control in controls:
        record = records[index]
        name = _name(index, record)
        wrong = _mutated(record["reply"], control)
        filename = "SymbolicRejected_" + control["label"].replace("-", "_")
        source = ("import SymbolicAccepted\n" + options + "open Lean SymbolicReceipt\n" +
            f"theorem refused : observe reply_{name} = some (" + _wire(wrong) + ") := by\n" +
            f"  rw [receipt_{name}]\n  decide\n")
        kernel.run_lean(source, temporary, filename, build=build, lean=str(lean),
            expected_proofs=["refused"], negative_proof="refused", expect_success=False,
            case="symbolic/corruption/" + control["label"], timeout=240)
        rejected_sources.append({"module": filename + ".lean", "source": source})
        rejections.append({"label": control["label"], "case": record["case"], "path": control["path"]})

    canonical_receipts = [{"case": record["case"], "prefix": record["prefix"], "reply": record["reply"]}
                          for record in records]
    return {
        "captured_runtime_receipts": len(records),
        "kernel_actual_step_prefixes": len(records),
        "cases": [record["case"] for record in records],
        "ordinary_kernel_reduction": True,
        "complete_emitted_json": True,
        "rejected_requests_preserve_prior_session": True,
        "accepted_proof_modules": len(modules),
        "proof_dependencies": dependencies,
        "false_receipts_refused": rejections,
        "source_sha256": hashlib.sha256(source_payload).hexdigest(),
        "negative_source_sha256": hashlib.sha256(_payload(rejected_sources)).hexdigest(),
        "captured_receipts_sha256": hashlib.sha256(_payload(canonical_receipts)).hexdigest(),
        "scope": "ordinary kernel reduction of complete captured OnlineSymbolic.step replies; "
                 "generic family, checked projection and source continuation theorems are audited separately; "
                 "no verified native compiler or external measurement claim",
    }
