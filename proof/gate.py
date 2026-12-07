#!/usr/bin/env python3
"""Cold compilation, complete theorem audit, and executable validation gate."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

import environment

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ESCAPES = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|partial|run_elab|run_meta|run_tac|elab|macro|syntax|initialize|builtin_initialize)\b|debug\.skipKernelTC")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def axiom_printouts(output: str) -> dict[str, list[str]]:
    """Parse complete records, allowing Lean to wrap a principle list only."""
    pattern = re.compile(r"'([^']+)' (?:depends on axioms: \[([\w.,\s]*)\]|does not depend on any axioms)")
    principles: dict[str, list[str]] = {}
    position = 0
    for match in pattern.finditer(output):
        require(not output[position:match.start()].strip(), "Unexpected axiom audit output: " + output[position:match.start()])
        name = match[1]
        used = sorted(filter(None, (value.strip() for value in (match[2] or "").split(","))))
        require(name not in principles, f"Duplicate axiom audit record: {name}")
        require(set(used) <= ALLOWED, f"Nonstandard principle for {name}: {used}")
        principles[name] = used
        position = match.end()
    require(not output[position:].strip(), "Unexpected axiom audit output: " + output[position:])
    return principles


def code_only(source: str) -> str:
    """Blank comments/strings for the restricted, fail-closed declaration census."""
    result = list(source)
    i, depth = 0, 0
    string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                result[i:i + 2] = "  "
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                result[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if source[i] != "\n":
                    result[i] = " "
                i += 1
        elif string:
            char = source[i]
            if char != "\n":
                result[i] = " "
            if char == "\\" and i + 1 < len(source):
                result[i + 1] = " "
                i += 2
            else:
                if char == '"':
                    string = False
                i += 1
        elif source.startswith("/-", i):
            result[i:i + 2] = "  "
            depth = 1
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                result[i] = " "
                i += 1
        elif source[i] == '"':
            result[i] = " "
            string = True
            i += 1
        else:
            i += 1
    require(not depth and not string, "Unterminated comment/string in Lean census")
    return "".join(result)


def declarations(source: str, path: Path) -> list[str]:
    names: list[str] = []
    scope: list[tuple[str, str]] = []
    for line in code_only(source).splitlines():
        namespace = re.fullmatch(r"\s*namespace\s+([\w.']+)\s*", line)
        section = re.fullmatch(r"\s*section(?:\s+([\w.']+))?\s*", line)
        mutual = re.fullmatch(r"\s*mutual\s*", line)
        ending = re.fullmatch(r"\s*end(?:\s+([\w.']+))?\s*", line)
        declaration = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(theorem|lemma)\s+([\w.']+)\b", line)
        if namespace:
            scope.append(("namespace", namespace[1]))
        elif section:
            scope.append(("section", section[1] or ""))
        elif mutual:
            scope.append(("mutual", ""))
        elif ending:
            require(bool(scope), f"Unbalanced scope in {path}")
            _, name = scope.pop()
            require(not ending[1] or ending[1] == name, f"Unrecognized scope ending in {path}")
        elif declaration:
            names.append(".".join([name for kind, name in scope if kind == "namespace"] + [declaration[2]]))
        elif re.search(r"\b(theorem|lemma)\b", line):
            raise RuntimeError(f"Unrecognized theorem declaration in {path}: {line.strip()}")
    require(not scope, f"Unclosed scope in {path}")
    return names


def input_manifest() -> dict[str, str]:
    # Match the source census exactly, including sources outside proof/ and
    # sources in a directory named results. No compiled source is unbound.
    entries = {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
               for path in ROOT.rglob("*.lean") if ".git" not in path.relative_to(ROOT).parts}
    for directory in (ROOT / "proof", ROOT / "solver", ROOT / ".github"):
        if not directory.exists():
            continue
        for path in directory.rglob("*"):
            if (not path.is_file() or "__pycache__" in path.parts
                    or (path.is_relative_to(ROOT / "solver/results") and path.suffix == ".json")
                    or path == ROOT / "proof/receipt.json"):
                continue
            if path.suffix not in {".lean", ".py", ".sh", ".json", ".cjs", ".yml"} and path.name != "lean-toolchain":
                continue
            entries[path.relative_to(ROOT).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    return dict(sorted(entries.items()))


def manifest_digest(entries: dict[str, str]) -> str:
    payload = "".join(f"{path}\0{sha}\n" for path, sha in sorted(entries.items())).encode()
    return hashlib.sha256(payload).hexdigest()


def digest_inputs() -> str:
    return manifest_digest(input_manifest())


def report_manifest() -> dict[str, str]:
    return {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted((ROOT / "solver/results").rglob("*.json"))}


def compilation_order(modules: dict[str, Path]) -> list[str]:
    """Compile the complete cold closure once; external imports remain Lean's job."""
    dependencies: dict[str, set[str]] = {}
    for module, path in modules.items():
        dependencies[module] = set()
        clean = code_only(path.read_text())
        imports = re.findall(r"\bimport\s+(?:runtime\s+)?([A-Za-z_][\w.']*)", clean)
        require(len(imports) == len(re.findall(r"\bimport\b", clean)),
                f"Unrecognized import syntax in {path}")
        dependencies[module].update(imported for imported in imports if imported in modules)
    ordered: list[str] = []
    active: list[str] = []
    completed: set[str] = set()

    def visit(module: str) -> None:
        require(module not in active, "Cyclic proof imports: " + " -> ".join(active + [module]))
        if module in completed:
            return
        active.append(module)
        for dependency in sorted(dependencies[module]):
            visit(dependency)
        active.pop()
        completed.add(module)
        ordered.append(module)

    for module in sorted(modules):
        visit(module)
    require(len(ordered) == len(modules) and set(ordered) == set(modules),
            "Incomplete cold compilation schedule")
    return ordered


def write_receipt(receipt: dict) -> None:
    path = ROOT / "proof/receipt.json"
    pending = path.with_suffix(".tmp")
    pending.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    pending.replace(path)


def main() -> int:
    log = (ROOT / "proof/CHECK.log").open("w", encoding="utf-8")
    started = time.monotonic()
    receipt: dict = {"schema": 1, "status": "RUNNING", "checks": []}
    write_receipt(receipt)

    def emit(message: str) -> None:
        print(message, flush=True)
        log.write(message + "\n")
        log.flush()

    try:
        require(len(sys.argv) == 1, "Usage: proof/check.sh (no options; proof and solver gates both required)")
        executable = os.environ.get("LEAN", "lean")
        lean = shutil.which(executable)
        require(lean is not None, f"Lean executable unavailable: {executable}")
        version = subprocess.run([lean, "--version"], text=True, capture_output=True, check=True).stdout.strip()
        require("version 4.19.0," in version, f"Wrong Lean version: {version}")
        require((ROOT / "proof/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0", "Unexpected toolchain pin")
        emit(version)
        inputs = input_manifest()
        reports = report_manifest()
        input_digest = manifest_digest(inputs)
        receipt.update(input_sha256=input_digest, inputs=inputs, expected_reports=reports,
                       lean_version=version, lean_sha256=hashlib.sha256(Path(lean).read_bytes()).hexdigest())
        write_receipt(receipt)
        emit("Gate input sha256: " + input_digest)
        baseline = json.loads((ROOT / "proof/baseline.json").read_text())
        require(baseline["commit"] == "63d9d3fdce1f81c81cd5cda2bd9850b0c1494646", "Unexpected baseline pin")
        require(len(baseline["theorems"]) == 58, "Baseline must contain exactly 58 theorems")
        require(set(baseline["source_sha256"]) == {"proof/Hma.lean", "proof/Controls.lean"}, "Incomplete original-source baseline")
        for path, digest in baseline["source_sha256"].items():
            require(hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest, f"Baseline proof source changed: {path}")
        upstream = json.loads((ROOT / "proof/upstream.json").read_text())
        require(upstream["repository"] == "clpi/software-optimality" and
                upstream["commit"] == "0bbc1f3b8aa38afe17e02ccbd7ddd0e7722b3cb0" and
                upstream["toolchain"] == "leanprover/lean4:v4.19.0", "Unexpected hypergraph source pin")
        require(set(upstream["files"]) == {"Qualification.lean", "FiniteFrontier.lean",
                "ExecutableClosure.lean", "HypergraphIncremental.lean"}, "Incomplete hypergraph import closure")
        for filename, entry in upstream["files"].items():
            require(entry["source_path"] == filename and hashlib.sha256(
                    (ROOT / "proof" / filename).read_bytes()).hexdigest() == entry["sha256"],
                    "Pinned hypergraph module changed: " + filename)
        emit("Hypergraph source pin: PASS (4 byte-identical modules at software-optimality@0bbc1f3b8aa3)")
        sources = sorted(path for path in ROOT.rglob("*.lean") if ".git" not in path.relative_to(ROOT).parts)
        require(bool(sources), "No Lean source files")
        census: dict[str, Path] = {}
        modules: dict[str, Path] = {}
        for path in sources:
            source = path.read_text()
            require(not ESCAPES.search(source), f"Prohibited proof escape in {path.relative_to(ROOT)}")
            for name in declarations(source, path.relative_to(ROOT)):
                require(name not in census, f"Duplicate theorem census name: {name}")
                census[name] = path
            relative = path.relative_to(ROOT)
            # The legacy cone gate imports HmaJoin by its standalone module
            # name. Copy every source into the isolated flat module directory,
            # rejecting collisions instead of silently skipping nested proofs.
            module = path.stem
            require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module) is not None,
                    f"Unsupported Lean module path: {relative}")
            require(module not in modules, f"Duplicate Lean module name: {module}")
            modules[module] = path
        require(set(baseline["theorems"]) <= set(census), "An original theorem is missing")
        emit(f"Source coverage: {len(sources)} Lean files; {len(census)} theorem/lemma declarations; escape scan PASS")

        with tempfile.TemporaryDirectory(prefix="hma-cold-") as temporary:
            build = Path(temporary)
            env = dict(os.environ, LEAN_PATH=str(build), LEAN=lean, HMA_BUILD_DIR=str(build), PYTHONDONTWRITEBYTECODE="1")
            for module, source in modules.items():
                destination = build.joinpath(*module.split(".")).with_suffix(".lean")
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, destination)
            ordered = compilation_order(modules)
            for module in ordered:
                path = build.joinpath(*module.split(".")).with_suffix(".lean")
                result = subprocess.run([lean, "-DwarningAsError=true", "-o", str(path.with_suffix(".olean")), str(path)], cwd=build, env=env, text=True, capture_output=True)
                output = result.stdout + result.stderr
                require(result.returncode == 0, f"Lean compilation failed in {module}:\n{output}")
                require(not re.search(r"\b(error|warning):|sorryAx", output), f"Checker diagnostics in {module}: {output}")
            receipt.update(compilation_order=ordered, lean_sources=len(sources), named_declarations=len(census))
            emit(f"Cold compilation: PASS ({len(ordered)} invocations; every Lean source exactly once; warnings as errors; isolated import path)")
            audit = build / "GateAudit.lean"
            audit.write_text("\n".join([*("import " + module for module in sorted(modules)),
                "set_option format.width 10000", "", *("#print axioms " + name for name in sorted(census))]) + "\n")
            result = subprocess.run([lean, "-DwarningAsError=true", str(audit)], cwd=build, env=env, text=True, capture_output=True)
            require(result.returncode == 0, "Axiom audit did not compile:\n" + result.stdout + result.stderr)
            principles = axiom_printouts(result.stdout)
            for name, used in principles.items():
                emit(f"'{name}' depends on axioms: [{', '.join(used)}]" if used else
                     f"'{name}' does not depend on any axioms")
            require(set(principles) == set(census), "Theorem census and axiom printouts disagree")
            for name, used in baseline["theorems"].items():
                require(principles[name] == used, f"Axiom state changed for {name}")
            emit("Original proof baseline: PASS (58/58; Hma.lean and Controls.lean byte-identical; per-theorem axioms unchanged)")
            emit(f"Axiom subset check: PASS ({len(principles)}/{len(census)}; subset of {{propext, Classical.choice, Quot.sound}})")
            actual = environment.audit(lean, build, modules, census, env)
            for name, used in principles.items():
                require(actual["theorems"][name] == used, f"Environment and printout audit disagree: {name}")
            emit(f"Environment audit: PASS ({actual['actual_theorems']} theorem constants including {len(actual['generated_helpers'])} generated helpers; zero custom logical axioms)")
            emit(f"Compiler metadata: {len(actual['compiler_placeholders'])} generated unsafe placeholders; none in theorem dependencies")
            receipt.update(theorems={name: {"source": census[name].relative_to(ROOT).as_posix(),
                                            "axioms": used} for name, used in sorted(principles.items())},
                           environment_theorems=actual["actual_theorems"],
                           generated_helpers=len(actual["generated_helpers"]),
                           custom_logical_axioms=0, original_baseline_preserved=58)
            environment.attack_selftest(lean, env)
            emit("GATE ATTACK CONTROL: PASS (unused metaprogram-generated logical axiom rejected)")
            commands = [
                [sys.executable, str(ROOT / "solver/transport_check.py")],
                [sys.executable, str(ROOT / "solver/check.py")],
                [sys.executable, str(ROOT / "solver/validate.py"), "--lean", lean, "--proof-dir", str(build)],
                [sys.executable, str(ROOT / "solver/variation_check.py"), "--lean", lean, "--lean-dir", str(build)],
                [sys.executable, str(ROOT / "solver/incremental_check.py")],
                [sys.executable, str(ROOT / "solver/certified_check.py")],
                [sys.executable, str(ROOT / "solver/certificate_check.py")],
                [sys.executable, str(ROOT / "solver/incremental/gate.py"), "s3", str(ROOT / "solver")],
                [sys.executable, str(ROOT / "solver/incremental/boundary_check.py")],
                [sys.executable, str(ROOT / "solver/incremental/fuzz/fuzz_s3.py"), str(ROOT / "solver"), "300", "100"],
            ]
            for command in commands:
                with subprocess.Popen(command, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, bufsize=1) as process:
                    require(process.stdout is not None, "Missing validation output stream")
                    for line in process.stdout:
                        emit(line.rstrip("\n"))
                    require(process.wait() == 0, "Solver validation gate failed: " + Path(command[1]).name)
                receipt["checks"].append({"name": Path(command[1]).name, "status": "PASS"})

            # One fixed executable is compiled before any online request is read.
            # Every lane shares this exact executable and the cold proof closure.
            native = build / "reasoning-native"
            native.mkdir()
            builder = subprocess.run([sys.executable, str(ROOT / "solver/reasoning.py"),
                "hma", "--lean", lean, "--lean-dir", str(build), "--build-only", str(native)],
                cwd=ROOT, env=env, text=True, capture_output=True, timeout=900)
            require(builder.returncode == 0, "Fixed online executable build failed:\n" +
                    builder.stdout + builder.stderr)
            binary = native / "hma-reasoning"
            require(binary.is_file() and builder.stdout.strip() == str(binary),
                    "Unexpected online executable receipt")
            env["HMA_REASONING_BINARY"] = str(binary)
            binary_sha256 = hashlib.sha256(binary.read_bytes()).hexdigest()
            receipt["native_binary_sha256"] = binary_sha256
            emit("ONLINE EXECUTABLE: PASS (one fixed binary; runtime inputs; no campaign-specific compilation)")
            emit("ONLINE EXECUTABLE sha256: " + binary_sha256)
            for filename in ("online_check.py", "admission_check.py", "pareto_check.py", "aspiration_check.py",
                             "controller_check.py", "policy_check.py", "policy_certificate_check.py", "autonomous_check.py",
                             "qualification_check.py", "reasoning_certificate_check.py",
                             "streaming_check.py", "circuit_check.py", "systems_check.py",
                             "adaptive_check.py", "program_check.py", "policy_repair_check.py",
                             "systems_repair_check.py"):
                command = [sys.executable, str(ROOT / "solver" / filename)]
                with subprocess.Popen(command, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, bufsize=1) as process:
                    require(process.stdout is not None, "Missing online validation stream")
                    for line in process.stdout:
                        emit(line.rstrip("\n"))
                    require(process.wait() == 0, "Online reasoning gate failed: " + filename)
                receipt["checks"].append({"name": filename, "status": "PASS"})
                require(hashlib.sha256(binary.read_bytes()).hexdigest() == binary_sha256,
                        "Shared native executable changed during validation")

        require(input_manifest() == inputs, "Gate inputs changed during validation")
        require(report_manifest() == reports, "Expected validation reports changed during validation")
        emit("GATE PASS: original proof baseline, exact HMA admission and complete original-definition rendering, kernel-checked incremental certificates, hypergraph/replay/counting proofs, complete parametric Pareto identity coverage, retained adaptive-policy atlas, globally optimal bounded controllers, streaming native select/execute/measure/admit qualification, exact compositional circuits and selected derivations, cumulative semantic evidence across branches and revisions, conflict-aware witnesses, arbitrary-state machine and resource semantics, exact finite machine comparison and hypergraph refutations, robust workload measurement, complete capability portfolios, state-preserving funded migrations, final-resource minimax control, reconstruction, exponential controls, actual affected-region relation repair, generated verified refutations, joint funded migration and execution, complete contingent-policy Pareto catalogues, retained original resource bounds, arbitrary-state semantic policy transport, guarded natural-state programs and universal terminal goals, observed state and charge admission, captured native kernel receipts, incremental scored policy repair across semantic revisions, profile-keyed dominance reuse, canonical hypergraph support and cumulative reconstruction, ordered lawful variations and induced composition, and byte-exact determinism")
        receipt.update(status="PASS", elapsed_seconds=round(time.monotonic() - started, 3),
                       check_log_sha256=hashlib.sha256((ROOT / "proof/CHECK.log").read_bytes()).hexdigest(),
                       reports_unchanged=True, inputs_unchanged=True, native_binary_unchanged=True)
        write_receipt(receipt)
        return 0
    except (RuntimeError, OSError, ValueError, subprocess.SubprocessError) as error:
        emit("REJECTED: " + str(error))
        receipt.update(status="REJECTED", error=str(error), elapsed_seconds=round(time.monotonic() - started, 3),
                       check_log_sha256=hashlib.sha256((ROOT / "proof/CHECK.log").read_bytes()).hexdigest())
        write_receipt(receipt)
        return 2 if len(sys.argv) != 1 else 1
    finally:
        log.close()


if __name__ == "__main__":
    raise SystemExit(main())
