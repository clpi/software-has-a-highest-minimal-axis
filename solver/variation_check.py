#!/usr/bin/env python3
"""Fail-closed section 5 implementation agreement with the original Lean model."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import check
import variations
import verify

ROOT = Path(__file__).resolve().parents[1]


def scalar_order(value):
    if value is None:
        return (0, 0)
    if type(value) is bool:
        return (1, int(value))
    if type(value) is int:
        return (2, value)
    return (3, value)


def ordered_data(source):
    data = verify.decode(source)
    inverse = {code: json.loads(label) for label, code in data["codes"].items()}

    data["rows"].sort(key=lambda row: tuple(scalar_order(inverse[x]) for x in row[0]))
    return data, inverse


def reference_metadata(data, inverse, axes):
    rows = [{"axes": [inverse[x] for x in config], "behavior": [inverse[x] for x in behavior]}
            for config, behavior in data["rows"]]
    normalized = {"schema": 1, "name": data["name"],
        "axes": [{"name": name, "values": sorted((json.loads(label) for label in domain), key=scalar_order)}
                 for name, domain in zip(data["axes"], data["domains"])],
        "components": data["components"], "contract": rows,
        "hyperedges": [{"components": [data["components"][i] for i in members], "weight": weight}
                       for members, weight in data["edges"]]}
    return {"schema": 1, "instance_sha256": hashlib.sha256(verify.canonical(normalized).encode()).hexdigest(),
        "axes": axes, "axis_order": data["axes"], "component_order": data["components"],
        "rows": [{"id": i, "configuration": row["axes"], "behavior": row["behavior"]}
                 for i, row in enumerate(rows)]}


def source_prefix(data):
    source = verify.lean_source(data).split("def main : IO Unit := do", 1)[0]
    first, tail = source.split("def behavior : Std.HashMap", 1)
    _, remainder = tail.split("def input :", 1)
    source = first + '''def behaviorRows : List (List Nat × List Nat) → List Nat → List Nat
  | [], _ => []
  | (config,value) :: rest, x => if config = x then value else behaviorRows rest x

def input :''' + remainder
    source = source.replace("((behavior.getD (List.ofFn x) #[])[b.val]?).getD 0",
        "((behaviorRows (raw.toList.map (fun row => (row.1.toList,row.2.toList))) (List.ofFn x))[b.val]?).getD 0")
    return "import LawfulVariation\n" + source


def runner(data, subsets):
    groups = "[" + ",".join(verify.lean_list(subset) for subset in subsets) + "]"
    return source_prefix(data) + f'''
def selectedSets : List (List Nat) := {groups}

def main : IO Unit := do
  for selected in selectedSets do
    let axes : Axis → Bool := fun a => decide (a.val ∈ selected)
    let pairs := LawfulVariation.enumerate input axes
    IO.println ("S " ++ numbers selected)
    for pair in pairs do
      match LawfulVariation.image input axes pair with
      | none => throw (IO.userError "enumeration produced an invalid image")
      | some endpoints =>
          IO.println (groups [[pair.1,pair.2],endpoints.1,endpoints.2])
'''


def run_reference(data, subsets, lean, build, work):
    path = work / "VariationReference.lean"
    path.write_text(runner(data, subsets))
    env = dict(os.environ, LEAN_PATH=str(build))
    if len(data["rows"]) <= 32:
        command = [lean, "-DwarningAsError=true", "--run", str(path)]
    else:
        prefix = subprocess.run([lean, "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
        leanc = str(Path(prefix) / "bin/leanc")
        objects = []
        for module in ["Hma", "FiniteCheck", "LawfulVariation"]:
            module_path = build / (module + ".lean")
            cfile, obj = work / (module + ".c"), work / (module + ".o")
            for command in ([lean, "-DwarningAsError=true", "--root=" + str(build), "-c", str(cfile), str(module_path)],
                            [leanc, "-O2", "-c", "-o", str(obj), str(cfile)]):
                result = subprocess.run(command, env=env, capture_output=True, text=True, timeout=180)
                verify.need(result.returncode == 0, result.stdout + result.stderr)
            objects.append(str(obj))
        cfile, binary = work / "VariationReference.c", work / "variation-reference"
        for command in ([lean, "-DwarningAsError=true", "--root=" + str(work), "-c", str(cfile), str(path)],
                        [leanc, "-O2", "-o", str(binary), str(cfile), *objects]):
            result = subprocess.run(command, env=env, capture_output=True, text=True, timeout=180)
            verify.need(result.returncode == 0, result.stdout + result.stderr)
        command = [str(binary)]
    result = subprocess.run(command, env=env, capture_output=True, text=True, timeout=180)
    verify.need(result.returncode == 0 and not result.stderr, result.stdout + result.stderr)
    answer, current = {}, None
    for line in result.stdout.splitlines():
        if line.startswith("S "):
            current = tuple(json.loads(line[2:]))
            verify.need(current not in answer, "duplicate reference subset")
            answer[current] = []
        else:
            verify.need(current is not None, "reference output has no subset")
            pair, left, right = json.loads(line)
            answer[current].append((pair, left, right))
    verify.need(set(answer) == {tuple(s) for s in subsets}, "incomplete reference output")
    return answer


def invoke(instance, request, work, seed):
    path, command = work / "instance.json", work / "request.json"
    path.write_text(verify.canonical(instance))
    command.write_text(verify.canonical(request))
    result = subprocess.run([sys.executable, str(ROOT / "solver/variations.py"), str(path), str(command)],
                            env=dict(os.environ, PYTHONHASHSEED=str(seed)), capture_output=True, timeout=60)
    verify.need(result.returncode == 0 and not result.stderr, result.stderr.decode(errors="replace"))
    return result.stdout


def kernel_check(data, subsets, actual, lean, build, work):
    lines = [source_prefix(data)]
    names = []
    for i, subset in enumerate(subsets):
        axes = verify.lean_list(subset)
        pairs = "[" + ",".join(f"({p[0]},{p[1]})" for p, _, _ in actual[tuple(subset)]) + "]"
        images = "[" + ",".join("some (" + verify.lean_list(left) + "," + verify.lean_list(right) + ")"
                                for _, left, right in actual[tuple(subset)]) + "]"
        lines += [f"def selected{i} : Axis → Bool := fun a => decide (a.val ∈ ({axes} : List Nat))",
                  f"theorem receipt{i} : LawfulVariation.enumerate input selected{i} = {pairs} := by decide",
                  f"theorem imageReceipt{i} : (LawfulVariation.enumerate input selected{i}).map (LawfulVariation.image input selected{i}) = {images} := by decide"]
        names += [f"receipt{i}", f"imageReceipt{i}"]
    lines += [f"#print axioms {name}" for name in names]
    path = work / "VariationReceipt.lean"
    path.write_text("\n".join(lines) + "\n")
    env = dict(os.environ, LEAN_PATH=str(build))
    result = subprocess.run([lean, "-DwarningAsError=true", str(path)], env=env,
                            capture_output=True, text=True, timeout=120)
    verify.need(result.returncode == 0 and not result.stderr, result.stdout + result.stderr)
    sys.path.insert(0, str(ROOT / "proof"))
    import gate
    verify.need(set(gate.axiom_printouts(result.stdout)) == set(names), "variation kernel audit incomplete")
    # An omitted identity is mathematically false, rather than an import error.
    if data["rows"]:
        corrupted = source_prefix(data) + "\nexample : LawfulVariation.enumerate input (fun _ => false) = [] := by decide\n"
        path.write_text(corrupted)
        bad = subprocess.run([lean, "-DwarningAsError=true", str(path)], env=env,
                             capture_output=True, text=True, timeout=60)
        diagnostic = bad.stdout + bad.stderr
        errors = re.findall(r": error: ([^\n]*)", diagnostic)
        verify.need(bad.returncode != 0 and len(errors) == 1 and
                    errors[0].startswith("tactic 'decide' proved that the proposition") and
                    "is false" in diagnostic, "false variation control was not logically rejected: " + diagnostic)
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--lean-dir", type=Path, default=os.environ.get("HMA_BUILD_DIR"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    try:
        verify.need(lean is not None and args.lean_dir is not None, "requires the cold Lean proof closure")
        build = args.lean_dir.resolve()
        verify.need((build / "LawfulVariation.olean").is_file(), "missing variation proof module")
        report = {"schema": 1, "status": "PASS", "instances": {}, "source_predicate": "Hma.variation",
                  "source_transform": "Hma.trans", "kernel_receipts": 0, "composition_checks": 0,
                  "byte_exact_two_processes": True, "declaration_order_invariant": True,
                  "standalone_cli_agreement": "independent Lean-validated endpoints",
                  "complete_typed_response_comparison": True}
        with tempfile.TemporaryDirectory(prefix="hma-variations-") as temporary:
            work = Path(temporary)
            for name in sorted(check.REQUIRED):
                original = verify.read_json(ROOT / "solver/instances" / (name + ".json"))
                data, inverse = ordered_data(original)
                if name == "arena":
                    subsets = [[], [data["axes"].index("count")]]
                else:
                    subsets = [[i for i in range(len(data["axes"])) if mask & (1 << i)]
                               for mask in range(1 << len(data["axes"]))]
                expected = run_reference(data, subsets, lean, build, work)
                total, hashes = 0, []
                actual_encoded = {}
                for subset in subsets:
                    axes = [data["axes"][i] for i in subset]
                    request = {"op": "enumerate", "axes": axes}
                    first = invoke(original, request, work, 1)
                    verify.need(first == invoke(original, request, work, 2), "variation bytes changed between runs")
                    verify.need(first == invoke(check.permute(original), request, work, 3), "variation identities changed with declaration order")
                    output = json.loads(first)
                    verify.obj(output, {"schema", "instance_sha256", "axes", "axis_order", "component_order",
                                        "rows", "variations", "count"}, "variation output")
                    verify.need(type(output["schema"]) is int and output["schema"] == 1, "incorrect output schema")
                    verify.need(first == verify.canonical(output).encode(), "noncanonical variation response")
                    reference = [{"pair": pair, "source": [inverse[x] for x in left],
                                  "target": [inverse[x] for x in right]} for pair, left, right in expected[tuple(subset)]]
                    metadata = reference_metadata(data, inverse, axes)
                    verify.compare_result(dict(metadata, variations=reference, count=len(reference)), output)
                    total += len(reference)
                    hashes.append(hashlib.sha256(first).hexdigest())
                    actual_encoded[tuple(subset)] = [(row["pair"],
                        [data["codes"][verify.label(value)] for value in row["source"]],
                        [data["codes"][verify.label(value)] for value in row["target"]]) for row in output["variations"]]
                    space = variations.Space(original, axes)
                    pairs = space.enumerate()
                    compositions = [(p, q) for p in pairs for q in pairs] if len(pairs) <= 64 else [
                        (p, [p[1], p[0]]) for p in pairs[:32]]
                    for p, q in compositions:
                        report["composition_checks"] += 1
                        if p[1] == q[0]:
                            result = space.compose(p, q)
                            verify.compare_result(space.image([p[0], q[1]]), result)
                            verify.compare_result(space.image(p)["source"], result["source"])
                            verify.compare_result(space.image(q)["target"], result["target"])
                        else:
                            try:
                                space.compose(p, q)
                            except ValueError:
                                pass
                            else:
                                raise verify.Rejected("composition accepted different configuration endpoints")
                    if pairs:
                        p = next((pair for pair in pairs if pair[0] != pair[1]), pairs[0])
                        indexed = {tuple(row["pair"]): row for row in reference}
                        for operation in ({"op": "image", "axes": axes, "pair": p},
                                          {"op": "compose", "axes": axes, "first": p, "second": [p[1],p[0]]}):
                            emitted = invoke(original, operation, work, 1)
                            verify.need(emitted == invoke(original, operation, work, 2), "operation bytes changed")
                            if operation["op"] == "image":
                                expected_operation = dict(metadata, variation=indexed[tuple(p)])
                            else:
                                expected_operation = dict(metadata, first=indexed[tuple(p)],
                                    second=indexed[(p[1],p[0])], composite=indexed[(p[0],p[0])])
                            verify.compare_result(expected_operation, json.loads(emitted))
                            verify.need(emitted == verify.canonical(expected_operation).encode(),
                                        "noncanonical standalone variation response")
                if name != "arena":
                    report["kernel_receipts"] += kernel_check(data, subsets, actual_encoded, lean, build, work)
                report["instances"][name] = {"subsets": len(subsets), "ordered_variations": total,
                    "transcript_sha256": hashlib.sha256("".join(hashes).encode()).hexdigest()}
                print(f"VARIATIONS {name}: PASS; subsets={len(subsets)}; ordered variations={total}; original Lean definitions=AGREE; bytes=EXACT", flush=True)
            source = verify.read_json(ROOT / "solver/instances/X.json")
            bad = [{"op": "image", "axes": [], "pair": [0,1]},
                   {"op": "image", "axes": ["a"], "pair": [False,0]},
                   {"op": "image", "axes": ["a"], "pair": [-1,0]},
                   {"op": "image", "axes": ["a"], "pair": [0,8]},
                   {"op": "enumerate", "axes": ["a","a"]},
                   {"op": "enumerate", "axes": ["absent"]},
                   {"op": "enumerate", "axes": [], "unchecked": True},
                   {"op": "compose", "axes": [], "first": [0,0], "second": [1,1]}]
            for request in bad:
                try:
                    variations.dispatch(source, request)
                except ValueError:
                    continue
                raise verify.Rejected("invalid variation request accepted")
            report["invalid_requests_refused"] = len(bad)
        recorded = ROOT / "solver/results/variations.json"
        encoded = verify.canonical(report)
        if args.record:
            recorded.write_text(encoded)
        else:
            verify.need(recorded.is_file() and recorded.read_text() == encoded, "variation report missing or stale")
        print("VARIATION GATE PASS: complete ordered variation enumeration, original induced transformation, lawful composition, kernel receipts, byte-exact determinism", flush=True)
        print(encoded, end="")
        return 0
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as error:
        print("VARIATION GATE REJECTED: " + str(error), file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
