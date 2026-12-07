#!/usr/bin/env python3
"""Kernel certificates for carried incremental witnesses and complete outcomes.

Each prefix supplies a literal active-row list and sparse histogram. Lean checks
only the incident-pair update against the previous materialized histogram and
transports its previously established invariant. It does not recompute the
full row-pair definition at every prefix. The complete supplied outcome is then
checked against the executable renderer whose correctness follows from that
invariant. Ordinary kernel reduction checks the finite equalities.

These are concrete certificates for the decoded inputs, not a proof of the
Python decoder, serializer, or every execution of the Python materializer.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import sys
import tempfile
from typing import Any

import incremental
import solve
import verify

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

# Load the same strict census/axiom parser as the cold gate from this checkout.
# The solver also has a gate.py, so an unqualified import is ambiguous.
_audit_spec = importlib.util.spec_from_file_location("hma_certificate_source_audit", ROOT / "proof/source_audit.py")
if _audit_spec is None or _audit_spec.loader is None:
    raise RuntimeError("certificate: cannot load source audit")
source_audit = importlib.util.module_from_spec(_audit_spec)
_audit_spec.loader.exec_module(source_audit)


def need(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def audit_source_inventory(source: str, expected_proofs: list[str], context: str) -> list[str]:
    """Match an independently specified obligation inventory before compiling."""
    need(len(expected_proofs) == len(set(expected_proofs)), context + ": duplicate expected proof names")
    code = source_audit.code_only(source)
    escape = source_audit.ESCAPES.search(code)
    need(escape is None, context + ": forbidden proof escape: " + (escape[0] if escape else ""))
    names = source_audit.declarations(source, Path(context))
    need(len(names) == len(set(names)), context + ": duplicate generated theorem declaration")
    need(set(names) == set(expected_proofs), context + ": generated theorem inventory mismatch; " +
         "missing=" + repr(sorted(set(expected_proofs) - set(names))) +
         "; extra=" + repr(sorted(set(names) - set(expected_proofs))))
    return names


def expected_generated_proofs(operations: list[tuple[str, dict]]) -> list[str]:
    """Every obligation required by the protocol, independently of emitted text."""
    names = ["distinct0", "computedValid0", "carryRows0", "carryHistogram0",
             "valid0", "rendered0", "outcome0"]
    for prefix, (operation, _) in enumerate(operations, 1):
        need(operation in {"append", "remove"}, "unsupported certificate operation")
        transition = ["computedValid", "fresh"] if operation == "append" else ["removed", "computedValid"]
        names.extend(stem + str(prefix) for stem in
                     ["distinct", "sequence", *transition, "carryRows", "incident", "delta",
                      "carryHistogram", "valid", "rendered", "outcome"])
    return names


def encoded(value: Any) -> bytes:
    return verify.canonical(value).encode("utf-8")


def digest(value: Any) -> str:
    return hashlib.sha256(encoded(value)).hexdigest()


def nat(value: Any) -> int:
    need(type(value) is int and value >= 0, "certificate: expected natural number")
    return value


def boolean(value: Any) -> str:
    need(type(value) is bool, "certificate: expected boolean")
    return "true" if value else "false"


def lst(parts) -> str:
    return "[" + ",".join(parts) + "]"


def number_list(values) -> str:
    return lst(str(nat(value)) for value in values)


def fin(value: int) -> str:
    return "⟨" + str(nat(value)) + ",by decide⟩"


def fin_list(values) -> str:
    return lst(fin(value) for value in values)


def sublist_order(size: int) -> list[int]:
    if size == 0:
        return [0]
    return [sum(((mask >> i) & 1) << (size - 1 - i) for i in range(size))
            for mask in range(1 << size)]


def rendered_literal(result: Any, data: dict, rows: int) -> str:
    """Validate all JSON framing, then embed its semantic fields without repair.

    The Lean renderer enumerates Hma.sublists order; the JSON contract uses
    numeric mask order. This adapter first checks the entire original order and
    cross-field consistency before applying that fixed permutation.
    """
    verify.obj(result, {"schema", "name", "axes", "components", "chosen", "full",
                        "minimal", "dispositions", "counts", "subsets"}, "output")
    axes, comps = data["axes"], data["components"]
    n, m = len(axes), len(comps)
    need(type(result["schema"]) is int and result["schema"] == 1, "output schema")
    need(result["name"] == data["name"] and result["axes"] == axes and
         result["components"] == comps, "output identity or column order")
    expected_counts = {"axes": n, "components": m, "contract_rows": rows,
                       "hyperedges": len(data["edges"]), "subsets": 1 << n,
                       "row_pairs": rows * (rows - 1) // 2}
    need(encoded(result["counts"]) == encoded(expected_counts), "output search counts")
    ai, bi = {name: i for i, name in enumerate(axes)}, {name: i for i, name in enumerate(comps)}
    weights = {tuple(edge): weight for edge, weight in data["edges"]}

    def ids(names: Any, index: dict) -> list[int]:
        need(type(names) is list and all(type(name) is str and name in index for name in names),
             "output contains unknown names")
        values = [index[name] for name in names]
        need(values == sorted(set(values)), "noncanonical named set")
        return values

    def snapshot(live: Any, edges: Any, measure: Any) -> str:
        live_ids = ids(live, bi)
        need(type(edges) is list, "output edge list")
        edge_ids = []
        for edge in edges:
            verify.obj(edge, {"components", "weight"}, "output edge")
            key = tuple(ids(edge["components"], bi))
            need(key in weights and type(edge["weight"]) is int and edge["weight"] == weights[key],
                 "output edge weight or identity")
            edge_ids.append(key)
        need(edge_ids == sorted(set(edge_ids)), "output edge ordering")
        need(type(measure) is list and len(measure) == 2, "output rho")
        mu, lam = (nat(value) for value in measure)
        return ("{live := " + fin_list(live_ids) + ",edges := " +
                lst(fin_list(edge) for edge in edge_ids) + ",measure := (" +
                str(mu) + "," + str(lam) + ")}")

    need(type(result["subsets"]) is list and len(result["subsets"]) == 1 << n,
         "output subset coverage")
    classified = []
    actual_minima = []
    highest = []
    for mask, row in enumerate(result["subsets"]):
        verify.obj(row, {"axes", "rho", "live", "engaged", "sufficient", "minimal", "highest"},
                   "output subset")
        selected = ids(row["axes"], ai)
        need(selected == [i for i in range(n) if mask & (1 << i)], "output subset ordering")
        flags = [boolean(row[key]) for key in ("sufficient", "minimal", "highest")]
        value = snapshot(row["live"], row["engaged"], row["rho"])
        classified.append("{axes := " + fin_list(selected) + ",value := " + value +
                          ",sufficient := " + flags[0] + ",minimal := " + flags[1] +
                          ",highest := " + flags[2] + "}")
        if row["minimal"]:
            actual_minima.append({"axes": row["axes"], "rho": row["rho"]})
        if row["highest"]:
            highest.append(selected)
    need(encoded(result["minimal"]) == encoded(sorted(actual_minima, key=lambda r: r["axes"])),
         "full minimal list disagrees with supplied flags")
    verify.obj(result["chosen"], {"axes", "rho"}, "output chosen")
    chosen = ids(result["chosen"]["axes"], ai)
    chosen_mask = sum(1 << i for i in chosen)
    need(encoded(result["chosen"]["rho"]) == encoded(result["subsets"][chosen_mask]["rho"]),
         "chosen rho disagrees with supplied table")
    verify.obj(result["full"], {"mu", "live", "engaged"}, "output full")
    full_row = result["subsets"][-1]
    need(encoded(result["full"]) == encoded({"mu": full_row["rho"][0],
         "live": full_row["live"], "engaged": full_row["engaged"]}), "full output cross fields")
    full = snapshot(result["full"]["live"], result["full"]["engaged"], full_row["rho"])
    need(type(result["dispositions"]) is list and len(result["dispositions"]) == n,
         "output disposition coverage")
    dispositions = []
    for i, value in enumerate(result["dispositions"]):
        verify.obj(value, {"axis", "membership", "emergent_dead"}, "output disposition")
        need(value["axis"] == axes[i] and value["membership"] in {"chosen", "alternative", "none"},
             "output disposition identity or class")
        dispositions.append("{axis := " + fin(i) + ",membership := ." + value["membership"] +
                            ",emergentDead := " + boolean(value["emergent_dead"]) + "}")
    order = sublist_order(n)
    minimum_lists = [ids(result["subsets"][mask]["axes"], ai) for mask in order
                     if result["subsets"][mask]["minimal"]]
    highest_lists = [ids(result["subsets"][mask]["axes"], ai) for mask in order
                    if result["subsets"][mask]["highest"]]
    return ("{full := " + full + ",subsets := " + lst(classified[mask] for mask in order) +
            ",minimal := " + lst(fin_list(value) for value in minimum_lists) +
            ",highest := " + lst(fin_list(value) for value in highest_lists) +
            ",chosen := some " + fin_list(chosen) + ",dispositions := " + lst(dispositions) + "}")


def histogram_literal(hist: dict[tuple[int, int], int], axes: int) -> str:
    entries = []
    for (mask, component), count in sorted(hist.items()):
        need(type(mask) is int and 0 <= mask < 1 << axes and nat(count) > 0,
             "invalid sparse histogram entry")
        entries.append("((" + fin_list(i for i in range(axes) if mask & (1 << i)) +
                       "," + fin(component) + ")," + str(count) + ")")
    return lst(entries)


def template(data: dict) -> str:
    source = verify.lean_source(data).split("def numbers", 1)[0]
    start, end = source.index("def behavior"), source.index("def input")
    parameter = "configuration" if data["rows"] else "_configuration"
    lookup = "def behavior (" + parameter + " : List Nat) : Array Nat :=\n  "
    lookup += "".join("if configuration = " + number_list(axes) + " then #" + number_list(values) + " else\n  "
                      for axes, values in data["rows"])
    lookup += "#[]\n\n"
    source = (source[:start] + lookup + source[end:]).replace(
        "behavior.getD (List.ofFn x) #[]", "behavior (List.ofFn x)")
    return ("import CertificateMaterialization\nimport CertifiedTable\n" + source +
            "\nopen HmaExecutable HmaCertified HmaIncremental HmaCertificate\n" +
            "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n" +
            "abbrev WitnessState := HmaExecutable.State Axis Nat Component\n" +
            "def preference := HmaCertified.finLexPrefer (n := " + str(len(data["axes"])) + ")\n")


MODULE_CONTEXT = ("open HmaExecutable HmaCertified HmaIncremental HmaCertificate\n"
                  "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")


def generate(instance: dict, operations: list[tuple[str, dict]], *, mutant: str | None = None,
             modules: dict[str, str] | None = None) -> tuple[str, dict]:
    """Emit closed proofs for literal snapshots, never recursively defined caches."""
    full = solve.normalize(instance)
    data = verify.decode(full)
    base_parts = [template(data)]
    row_ids = {}
    for i, (axes, _) in enumerate(data["rows"]):
        row_ids[tuple(axes)] = i
        base_parts.append(f"def row{i} : Axis → Nat := fun a => ((#{number_list(axes)})[a.val]?).getD 0\n")
    parts = list(base_parts)
    chunks = [("CertificateBase", None, "\n".join(base_parts), [])]
    initial = copy.deepcopy(full)
    initial["contract"] = []
    state = incremental.Incremental(initial)
    retained: list[int] = []
    proofs = []
    summaries = []

    def row_id(row):
        return row_ids[tuple(data["codes"][verify.label(value)] for value in row["axes"])]

    for prefix in range(len(operations) + 1):
        state_parts = []
        op, row = ("initial", None) if prefix == 0 else operations[prefix - 1]
        previous_rows = retained[:]
        if op == "append":
            rid = row_id(row)
            state.append_rows([row])
            retained.insert(0, rid)
        elif op == "remove":
            rid = row_id(row)
            state.remove_rows([row["axes"]])
            retained.remove(rid)
        elif op != "initial":
            raise RuntimeError("unsupported certificate operation")
        histogram = dict(state._exact)
        output = state.observe()
        if prefix == len(operations) and mutant == "latent-support":
            need(bool(histogram), "latent support mutant needs nonempty state")
            key = next(iter(sorted(histogram)))
            histogram[key] += 1
        if prefix == len(operations) and mutant == "missing-delta":
            need(bool(histogram), "delta mutant needs nonempty state")
            del histogram[next(iter(sorted(histogram)))]
        if prefix == len(operations) and mutant == "wrong-dead":
            output["dispositions"][0]["emergent_dead"] = not output["dispositions"][0]["emergent_dead"]
        if prefix == len(operations) and mutant == "wrong-chosen":
            candidates = [value for value in output["subsets"] if value["axes"] != output["chosen"]["axes"]]
            selected = candidates[-1]
            output["chosen"] = {"axes": selected["axes"], "rho": selected["rho"]}
        if prefix == len(operations) and mutant == "wrong-minimal":
            output["subsets"][0]["minimal"] = not output["subsets"][0]["minimal"]
            output["minimal"] = sorted(({"axes": value["axes"], "rho": value["rho"]}
                                        for value in output["subsets"] if value["minimal"]), key=lambda v: v["axes"])
        rows_literal = lst(f"row{i}" for i in retained)
        state_parts.append(f"def entries{prefix} : List (Key Axis Component × Nat) := " +
                     histogram_literal(histogram, len(data["axes"])) + "\n" +
                     f"theorem distinct{prefix} : entries{prefix}.Pairwise (fun p q => (p.1 == q.1) = false) := by decide\n" +
                     f"def state{prefix} : WitnessState :=\n  ⟨{rows_literal}, Std.HashMap.ofList entries{prefix}⟩\n")
        seq = prefix
        if prefix == len(operations) and mutant == "stale-sequence":
            seq -= 1
        if prefix:
            state_parts.append(f"theorem sequence{prefix} : ({seq} : Nat) = {prefix} := by decide\n")
            if op == "append":
                state_parts.append(f"def computed{prefix} := HmaExecutable.append input state{prefix - 1} row{rid}\n"
                             f"theorem computedValid{prefix} : Valid input computed{prefix} :=\n"
                             f"  append_valid input state{prefix - 1} valid{prefix - 1} row{rid}\n")
                state_parts.append(f"theorem fresh{prefix} : row{rid} ∉ state{prefix - 1}.rows := by\n"
                             f"  intro h\n  have hh := List.mem_map_of_mem (f := fun x : Axis → Nat => List.ofFn x) h\n"
                             "  have impossible : ¬ List.ofFn row" + str(rid) + " ∈ (state" + str(prefix - 1) +
                             ".rows.map (fun x : Axis → Nat => List.ofFn x)) := by decide\n  exact impossible hh\n")
            else:
                state_parts.append(f"def computed{prefix} : WitnessState :=\n  ⟨{rows_literal}, " +
                             f"removeKeys state{prefix - 1}.hist (rowKeys input row{rid} {rows_literal})⟩\n" +
                             f"theorem removed{prefix} : HmaExecutable.remove input state{prefix - 1} row{rid} = some computed{prefix} := by rfl\n" +
                             f"theorem computedValid{prefix} : Valid input computed{prefix} :=\n" +
                             f"  remove_valid input state{prefix - 1} computed{prefix} valid{prefix - 1} row{rid} removed{prefix}\n")
        else:
            state_parts.append("def computed0 : WitnessState := HmaExecutable.empty\n"
                         "theorem computedValid0 : Valid input computed0 := empty_valid input (by decide)\n")
        state_parts.append(f"theorem carryRows{prefix} : computed{prefix}.rows = state{prefix}.rows := by rfl\n")
        if prefix:
            opposite = previous_rows if op == "append" else retained
            keys = []
            xs, ys = data["rows"][rid]
            for other in opposite:
                xo, yo = data["rows"][other]
                diff = [i for i, (x, y) in enumerate(zip(xs, xo)) if x != y]
                for component, (x, y) in enumerate(zip(ys, yo)):
                    if x != y:
                        keys.append("(" + fin_list(diff) + "," + fin(component) + ")")
            removed = op == "remove"
            contributing = f"state{prefix - 1}.rows" if not removed else rows_literal
            state_parts.append(f"def deltaKeys{prefix} : List (Key Axis Component) := " + lst(keys) + "\n" +
                         f"theorem incident{prefix} : rowKeys input row{rid} {contributing} = deltaKeys{prefix} := by decide\n" +
                         f"theorem delta{prefix} : acceptsDelta entries{prefix - 1} entries{prefix} deltaKeys{prefix} {str(removed).lower()} = true := by decide\n" +
                         f"theorem carryHistogram{prefix} : ∀ key, read computed{prefix}.hist key = read state{prefix}.hist key := by\n" +
                         f"  intro key\n  change read ({'removeKeys' if removed else 'addKeys'} (Std.HashMap.ofList entries{prefix - 1}) (rowKeys input row{rid} {contributing})) key = read (Std.HashMap.ofList entries{prefix}) key\n" +
                         f"  rw [incident{prefix}]\n" +
                         f"  exact {'checked_remove' if removed else 'checked_add'} entries{prefix - 1} entries{prefix} deltaKeys{prefix} distinct{prefix - 1} distinct{prefix} delta{prefix} key\n")
        else:
            state_parts.append("theorem carryHistogram0 : ∀ key, read computed0.hist key = read state0.hist key := by\n" +
                         "  intro key\n  change read (∅ : Histogram (Key Axis Component)) key = read (Std.HashMap.ofList entries0) key\n" +
                         "  rw [read_empty, read_ofList entries0 distinct0]\n  rfl\n")
        state_parts.append(f"theorem valid{prefix} : Valid input state{prefix} :=\n"
                     f"  valid_transport_read input computed{prefix} state{prefix} computedValid{prefix} carryRows{prefix}\n"
                     f"    (sparse_ofList entries{prefix} distinct{prefix} (by decide)) carryHistogram{prefix}\n")
        outcome_parts = [f"def current{prefix} := withContract input state{prefix}.rows\n"
                     f"def supplied{prefix} : Rendered Axis Component :=\n  " +
                     rendered_literal(output, data, len(retained)) + "\n"
                     f"theorem rendered{prefix} : render current{prefix} (liveList input state{prefix}) preference = supplied{prefix} := by\n"
                     f"  rw [liveEntries_eq input state{prefix} entries{prefix} rfl distinct{prefix}]\n"
                     "  decide +kernel\n"
                     f"theorem outcome{prefix} : RenderCorrect current{prefix} supplied{prefix} := by\n"
                     f"  rw [← rendered{prefix}]\n"
                     f"  exact render_correct current{prefix} (liveList input state{prefix}) (liveList_exact input state{prefix} valid{prefix}) preference\n"]
        parts.extend(state_parts)
        parts.extend(outcome_parts)
        state_name = f"CertificateState_{prefix:03d}"
        previous_name = f"CertificateState_{prefix - 1:03d}" if prefix else "CertificateBase"
        required = expected_generated_proofs(operations[:prefix])[-11:] if prefix else expected_generated_proofs([])
        state_proofs = [name for name in required if name not in {f"rendered{prefix}", f"outcome{prefix}"}]
        chunks.append((state_name, previous_name, "\n".join(state_parts), state_proofs))
        chunks.append((f"CertificateOutcome_{prefix:03d}", state_name, "\n".join(outcome_parts),
                       [f"rendered{prefix}", f"outcome{prefix}"]))
        proofs.extend([f"valid{prefix}", f"outcome{prefix}"])
        pairs = 0 if prefix == 0 else len(previous_rows) if op == "append" else len(retained)
        need(state.diagnostics()["last"]["pair_evaluations"] == pairs, "delta pair accounting changed")
        summaries.append({"prefix": prefix, "operation": op, "active_rows": len(retained),
                          "pair_delta": pairs, "histogram_cells": len(histogram),
                          "output_sha256": digest(output), "proof": f"outcome{prefix}",
                          "histogram_sha256": digest([[mask, component, count]
                              for (mask, component), count in sorted(histogram.items())])})
    body = "\n".join(parts)
    need(body == "\n".join(chunk[2] for chunk in chunks), "certificate module reconstruction mismatch")
    generated_proofs = expected_generated_proofs(operations)
    audit_source_inventory(body, generated_proofs, "canonical certificate")
    source = body
    if mutant is None:
        source += "\n" + "\n".join("#print axioms " + proof + "\n" for proof in generated_proofs)
    manifest = []
    emitted_modules = {}
    emitted_proofs = []
    for name, dependency, chunk, own_proofs in chunks:
        module_source = (f"import {dependency}\n" + MODULE_CONTEXT if dependency else "") + chunk
        module_source += "\n" + "\n".join("#print axioms " + proof + "\n" for proof in own_proofs)
        audit_source_inventory(module_source, own_proofs, name)
        imports = [value for line in module_source.splitlines() if line.startswith("import ")
                   for value in line.removeprefix("import ").split()]
        manifest.append({"module": name, "imports": imports, "own_proofs": own_proofs,
                         "source_sha256": hashlib.sha256(module_source.encode()).hexdigest()})
        emitted_proofs.extend(own_proofs)
        need(name not in emitted_modules, "duplicate certificate module name")
        emitted_modules[name] = module_source
    need(emitted_proofs == generated_proofs, "certificate module obligation inventory mismatch")
    record = {"prefixes": summaries, "proofs": proofs, "generated_proofs": generated_proofs,
              "modules": manifest, "modules_sha256": digest(manifest),
              "source_sha256": hashlib.sha256(source.encode()).hexdigest()}
    if mutant is None:
        validate_module_partition(source, operations, emitted_modules, record)
    if modules is not None:
        need(not modules, "certificate module destination must be empty")
        modules.update(emitted_modules)
    return source, record


def validate_module_partition(source: str, operations: list[tuple[str, dict]],
                              modules: dict[str, str], record: dict) -> None:
    """Check coverage, dependencies and exact reconstruction without running Lean."""
    expected = expected_generated_proofs(operations)
    audit_source_inventory(source, expected, "complete canonical certificate")
    need(record["generated_proofs"] == expected, "certificate generated obligation inventory mismatch")
    need(record["proofs"] == [stem + str(prefix) for prefix in range(len(operations) + 1)
                              for stem in ("valid", "outcome")], "certificate main proof inventory mismatch")
    layout = [("CertificateBase", None, [])]
    for prefix in range(len(operations) + 1):
        required = expected_generated_proofs(operations[:prefix])[-11:] if prefix else expected_generated_proofs([])
        state_name = f"CertificateState_{prefix:03d}"
        previous_name = f"CertificateState_{prefix - 1:03d}" if prefix else "CertificateBase"
        outcome_proofs = [f"rendered{prefix}", f"outcome{prefix}"]
        layout.append((state_name, previous_name, [name for name in required if name not in outcome_proofs]))
        layout.append((f"CertificateOutcome_{prefix:03d}", state_name, outcome_proofs))
    expected_modules = [name for name, _, _ in layout]
    need(list(modules) == expected_modules, "certificate module inventory or order mismatch")
    need([item["module"] for item in record["modules"]] == expected_modules,
         "certificate module manifest inventory or order mismatch")
    need(digest(record["modules"]) == record["modules_sha256"], "certificate module manifest digest mismatch")
    bodies = []
    for (name, dependency, own_proofs), item in zip(layout, record["modules"]):
        module_source = modules[name]
        need(item["own_proofs"] == own_proofs, "certificate module proof inventory mismatch: " + name)
        audit_source_inventory(module_source, own_proofs, name)
        need(hashlib.sha256(module_source.encode()).hexdigest() == item["source_sha256"],
             "certificate module source digest mismatch: " + name)
        imports = [value for line in module_source.splitlines() if line.startswith("import ")
                   for value in line.removeprefix("import ").split()]
        need(item["imports"] == imports, "certificate module import manifest mismatch: " + name)
        header = f"import {dependency}\n" + MODULE_CONTEXT if dependency else ""
        need(module_source.startswith(header), "certificate module dependency mismatch: " + name)
        if dependency:
            need(imports == [dependency], "certificate module has an unexpected dependency: " + name)
        suffix = "\n" + "\n".join("#print axioms " + proof + "\n" for proof in own_proofs)
        need(module_source.endswith(suffix), "certificate module audit suffix mismatch: " + name)
        bodies.append(module_source[len(header):-len(suffix)])
    canonical = "\n".join(bodies) + "\n" + "\n".join("#print axioms " + proof + "\n" for proof in expected)
    need(source == canonical, "certificate module reconstruction mismatch")
    need(hashlib.sha256(source.encode()).hexdigest() == record["source_sha256"],
         "canonical certificate source digest mismatch")


def output_text(value: str | bytes | None) -> str:
    return value.decode(errors="replace") if isinstance(value, bytes) else value or ""


def command_context(command: list[str], case: str, returncode: int | None = None) -> str:
    context = "case=" + case + "; command=" + shlex.join(command)
    if returncode is not None:
        context += "; exit=" + str(returncode)
        if returncode < 0:
            try:
                reason = signal.Signals(-returncode).name
            except ValueError:
                reason = str(-returncode)
            context += "; signal=" + reason
    return context


def run_command(command: list[str], *, case: str, timeout: float, **kwargs) -> subprocess.CompletedProcess:
    try:
        return subprocess.run(command, timeout=timeout, check=False, **kwargs)
    except subprocess.TimeoutExpired as error:
        raise RuntimeError(command_context(command, case) + "; timeout=" + str(timeout) + "s\n" +
                           output_text(error.stdout) + output_text(error.stderr)) from error
    except OSError as error:
        raise RuntimeError(command_context(command, case) + "; could not execute: " + str(error)) from error


def parse_axiom_inventory(output: str, expected_proofs: list[str], context: str) -> dict[str, list[str]]:
    need(len(expected_proofs) == len(set(expected_proofs)), context + ": duplicate expected proof names")
    try:
        audit = source_audit.axiom_printouts(output)
    except RuntimeError as error:
        raise RuntimeError(context + ": " + str(error)) from error
    need(set(audit) == set(expected_proofs), context + ": certificate axiom inventory mismatch; " +
         "missing=" + repr(sorted(set(expected_proofs) - set(audit))) +
         "; extra=" + repr(sorted(set(audit) - set(expected_proofs))))
    return audit


def theorem_span(source: str, proof: str) -> tuple[int, int]:
    """Locate the named generated theorem, stopping before the next command."""
    lines = source_audit.code_only(source).splitlines()
    declaration = re.compile(r"\s*(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+" + re.escape(proof) + r"\b")
    starts = [index for index, line in enumerate(lines) if declaration.match(line)]
    need(len(starts) == 1, "negative proof must name exactly one generated theorem: " + proof)
    start = starts[0]
    indent = len(lines[start]) - len(lines[start].lstrip())
    end = next((index for index in range(start + 1, len(lines))
                if lines[index].strip() and len(lines[index]) - len(lines[index].lstrip()) <= indent), len(lines))
    return start + 1, end


def negative_challenge(source: str, generated_proofs: list[str], negative_proof: str) -> tuple[str, dict]:
    """Keep every byte through the intended false theorem, before any cascade."""
    audit_source_inventory(source, generated_proofs, "complete corrupted certificate")
    need(negative_proof in generated_proofs, "missing intended negative theorem")
    _, end = theorem_span(source, negative_proof)
    challenge = "".join(source.splitlines(keepends=True)[:end])
    expected = generated_proofs[:generated_proofs.index(negative_proof) + 1]
    audit_source_inventory(challenge, expected, "corrupted certificate challenge")
    need(source.startswith(challenge), "negative challenge changed its source prefix")
    return challenge, {"target_theorem": negative_proof, "checked_proofs": expected,
                       "full_mutant_source_sha256": hashlib.sha256(source.encode()).hexdigest(),
                       "challenge_source_sha256": hashlib.sha256(challenge.encode()).hexdigest()}


def require_logical_rejection(process: subprocess.CompletedProcess, source: str, path: Path,
                              negative_proof: str, context: str) -> None:
    """Only the intended closed false proposition is a successful negative."""
    transcript = output_text(process.stdout) + output_text(process.stderr)
    need(process.returncode == 1 and not process.stderr,
         context + ": negative control did not produce an ordinary logical rejection:\n" + transcript)
    errors = re.findall(r"(?m)^.*:\d+:\d+: (?:error|warning|information):", transcript)
    diagnostic = re.fullmatch(re.escape(str(path)) +
        r":(\d+):(\d+): error: tactic 'decide' proved that the proposition\n(.+)\nis false\s*",
        process.stdout, flags=re.DOTALL)
    need(len(errors) == 1 and diagnostic is not None,
         context + ": expected exactly one decide-false diagnostic for " + negative_proof + ":\n" + transcript)
    start, end = theorem_span(source, negative_proof)
    need(start <= int(diagnostic[1]) <= end,
         context + ": logical rejection occurred outside expected theorem " + negative_proof + ":\n" + transcript)


def run_lean(source: str, directory: Path, name: str, *, build: Path, lean: str,
             expected_proofs: list[str], negative_proof: str | None = None, case: str | None = None,
             expect_success: bool = True, timeout: float = 600) -> tuple[dict, str]:
    directory = directory.resolve()
    path = directory / (name + ".lean")
    command = [lean, "-DwarningAsError=true", "--root=" + str(directory),
               "-o", str(directory / (name + ".olean")), str(path)]
    label = case or name
    context = command_context(command, label)
    audit_source_inventory(source, expected_proofs, context)
    need((expect_success and negative_proof is None) or
         (not expect_success and negative_proof in expected_proofs),
         context + ": negative control must identify its expected theorem")
    path.write_text(source, encoding="utf-8")
    process = run_command(command, case=label, timeout=timeout,
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), str(build.resolve())])),
        capture_output=True, text=True)
    transcript = output_text(process.stdout) + output_text(process.stderr)
    context = command_context(command, label, process.returncode)
    if not expect_success:
        require_logical_rejection(process, source, path, negative_proof, context)
        return {}, transcript
    need(process.returncode == 0 and not process.stderr,
         context + ": certificate kernel check failed:\n" + transcript)
    return parse_axiom_inventory(process.stdout, expected_proofs, context), transcript


def compile_modules(modules: dict[str, str], record: dict, directory: Path, *,
                    source: str, operations: list[tuple[str, dict]],
                    build: Path, lean: str, case: str) -> dict[str, list[str]]:
    """Check each fresh state module, then its independent full outcome module."""
    validate_module_partition(source, operations, modules, record)
    directory.mkdir()
    audit = {}
    for item in record["modules"]:
        name, source = item["module"], modules[item["module"]]
        need(hashlib.sha256(source.encode()).hexdigest() == item["source_sha256"],
             "certificate module source digest mismatch: " + name)
        checked, _ = run_lean(source, directory, name, build=build, lean=lean,
                             expected_proofs=item["own_proofs"], case=case + "/" + name)
        need(not set(audit).intersection(checked), "duplicate certificate theorem across modules")
        audit.update(checked)
    need(set(audit) == set(record["generated_proofs"]), "complete certificate proof inventory mismatch")
    return audit


def exponential(groups: int) -> dict:
    axes = [{"name": f"a{i}{side}", "values": [0, 1]}
            for i in range(groups) for side in range(2)]
    components = [f"b{i}{side}" for i in range(groups) for side in range(2)]
    rows = [{"axes": [0] * (2 * groups), "behavior": [0] * (2 * groups)}]
    for axis in range(2 * groups):
        vector, behavior = [0] * (2 * groups), [0] * (2 * groups)
        vector[axis] = 1
        behavior[2 * (axis // 2)] = behavior[2 * (axis // 2) + 1] = 1
        rows.append({"axes": vector, "behavior": behavior})
    return {"schema": 1, "name": f"exponential-{groups}", "axes": axes, "components": components,
            "contract": rows, "hyperedges": [{"components": components[2 * i:2 * i + 2], "weight": 1}
                                             for i in range(groups)]}


def cases() -> dict[str, tuple[dict, list[tuple[str, dict]]]]:
    result = {}
    for name in ("X", "D", "E-empty", "E-singleton", "tie", "typed-weighted"):
        data = solve.load(HERE / "instances" / (name + ".json"))
        rows = data["contract"]
        operations = [("append", row) for row in rows]
        if rows:
            operations += [("remove", rows[0]), ("append", rows[0])]
        result[name] = (data, operations)
    data = solve.normalize(exponential(3))
    result["exponential-3"] = (data, [("append", row) for row in data["contract"]] +
                                [("remove", data["contract"][0]), ("append", data["contract"][0])])
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--emit-dir", type=Path, help="retain reproducible generated proof sources")
    parser.add_argument("--case", help="develop one named case; never writes the standing receipt")
    source_options = parser.add_mutually_exclusive_group()
    source_options.add_argument("--source-case", help="emit one generated source; does not validate or record")
    source_options.add_argument("--source-bundle-case", help="emit canonical source and fresh-module sources as JSON")
    args = parser.parse_args()
    temporary_build = None
    try:
        if args.source_case or args.source_bundle_case:
            catalog = cases()
            name = args.source_case or args.source_bundle_case
            need(name in catalog, "unknown source case")
            modules = {}
            source, _ = generate(*catalog[name], modules=modules)
            sys.stdout.buffer.write(encoded({"source": source, "modules": modules})
                                    if args.source_bundle_case else source.encode("utf-8"))
            return 0
        lean = os.environ.get("LEAN", "lean")
        if os.environ.get("HMA_BUILD_DIR"):
            build = Path(os.environ["HMA_BUILD_DIR"]).resolve()
        else:
            # A standalone certificate/emit invocation gets its own cold build;
            # the standing gate supplies an already cold-audited import path.
            import certified
            temporary_build = tempfile.TemporaryDirectory(prefix="hma-certificate-build-")
            build = Path(temporary_build.name) / "proof"
            certified.cold_build(build, lean)
            module = "CertificateMaterialization"
            copied = build / (module + ".lean")
            copied.write_bytes((ROOT / "proof" / copied.name).read_bytes())
            command = [lean, "-DwarningAsError=true", "-o", module + ".olean", copied.name]
            compiled = run_command(command, case="dependency/" + module, timeout=120,
                cwd=build, env=dict(os.environ, LEAN_PATH=str(build)), text=True, capture_output=True)
            need(compiled.returncode == 0 and not compiled.stderr,
                 command_context(command, "dependency/" + module, compiled.returncode) +
                 ": certificate dependency failed to compile:\n" + compiled.stdout + compiled.stderr)
        for module in ("ExecutableWitness", "CertifiedTable", "CertificateMaterialization"):
            need((build / (module + ".olean")).is_file(), "missing compiled " + module)
        report = {"schema": 1, "mode": "kernel-carried-state-certificates", "cases": {},
                  "rejections": [], "rejection_checks": {}}
        with tempfile.TemporaryDirectory(prefix="hma-certificates-") as temporary:
            work = Path(temporary)
            for name, (data, operations) in cases().items():
                if args.case and args.case != name:
                    continue
                modules = {}
                source, record = generate(data, operations, modules=modules)
                executions = []
                for seed in (1, 2):
                    command = [sys.executable, str(Path(__file__).resolve()), "--source-bundle-case", name]
                    process = run_command(command, case=name + "/source-seed-" + str(seed), timeout=60,
                        env=dict(os.environ, PYTHONHASHSEED=str(seed)), capture_output=True)
                    need(process.returncode == 0 and not process.stderr,
                         command_context(command, name + "/source-seed-" + str(seed), process.returncode) +
                         ": certificate generation process failed:\n" + output_text(process.stdout) + output_text(process.stderr))
                    executions.append(process.stdout)
                need(encoded({"source": source, "modules": modules}) == executions[0] == executions[1],
                     "certificate canonical/module source bytes differ across two processes")
                record["two_process_source_bytes"] = "EXACT"
                record["two_process_module_bytes"] = "EXACT"
                audit = compile_modules(modules, record, work / name, source=source, operations=operations,
                                        build=build, lean=lean, case=name)
                record["axioms"] = {proof: audit[proof] for proof in record["proofs"]}
                record["generated_axioms"] = audit
                report["cases"][name] = record
                if args.emit_dir:
                    args.emit_dir.mkdir(parents=True, exist_ok=True)
                    (args.emit_dir / (name + ".lean")).write_text(source, encoding="utf-8")
                    destination = args.emit_dir / name
                    destination.mkdir(exist_ok=True)
                    for module, module_source in modules.items():
                        (destination / (module + ".lean")).write_text(module_source, encoding="utf-8")
                    (destination / "manifest.json").write_bytes(encoded(record["modules"]))
                print(f"KERNEL CERTIFICATE {name}: PASS; prefixes={len(record['prefixes'])}; "
                      f"main proofs={len(record['proofs'])}; all generated proofs={len(audit)}; "
                      f"fresh modules={len(modules)}; materialized carry=CHECKED; delta-only pairs=CHECKED; "
                      "full outcome=PROVED; canonical/module source bytes=EXACT", flush=True)
            if args.case:
                need(bool(report["cases"]), "unknown certificate case")
                return 0
            fixture = solve.load(HERE / "instances/X.json")
            # Keep this proof challenge small while retaining a genuinely
            # redundant positive support whose current Boolean view is unchanged.
            operations = [("append", row) for row in fixture["contract"][:3]]
            good, control = generate(fixture, operations)
            run_lean(good, work, "Control", build=build, lean=lean,
                     expected_proofs=control["generated_proofs"], case="corruption-control")
            for mutant in ("latent-support", "missing-delta", "wrong-dead", "wrong-chosen", "wrong-minimal", "stale-sequence"):
                bad, rejected = generate(fixture, operations, mutant=mutant)
                stem = "delta" if mutant in {"latent-support", "missing-delta"} else (
                    "sequence" if mutant == "stale-sequence" else "rendered")
                expected = expected_generated_proofs(operations)
                need(rejected["generated_proofs"] == expected, "corrupted certificate obligation inventory mismatch")
                challenge, negative_record = negative_challenge(bad, expected, stem + str(len(operations)))
                run_lean(challenge, work, "Rejected", build=build, lean=lean, expect_success=False,
                         expected_proofs=negative_record["checked_proofs"], negative_proof=negative_record["target_theorem"],
                         case="corruption/" + mutant)
                report["rejections"].append(mutant)
                report["rejection_checks"][mutant] = negative_record
                print("KERNEL REJECTION " + mutant + ": PASS", flush=True)
        record_path = HERE / "results/certificates.json"
        if args.record:
            record_path.write_bytes(encoded(report))
        need(record_path.is_file() and record_path.read_bytes() == encoded(report),
             "kernel certificate receipt missing or stale")
        print(f"CERTIFICATE GATE PASS: {len(report['cases'])} campaigns; "
              f"{sum(len(case['prefixes']) for case in report['cases'].values())} certified prefixes; "
              f"{len(report['rejections'])} rejected corrupt certificates", flush=True)
        return 0
    except (RuntimeError, ValueError, OSError, subprocess.SubprocessError) as error:
        print("CERTIFICATE REJECTED: " + str(error), file=sys.stderr, flush=True)
        return 1
    finally:
        if temporary_build is not None:
            temporary_build.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
