#!/usr/bin/env python3
"""Adversarial checks of the actual generated-certificate runner.

Controlled subprocess results challenge diagnostic and axiom attribution. Two
real, hermetic fake-Lean children exercise SIGKILL and timeout/reaping. These
checks qualify the runner boundary; the separate certificate gate still checks
all genuine positive certificates and all six false certificates with Lean.
"""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
from unittest.mock import patch

import certificate_check as certificate


POSITIVE_SOURCE = """theorem left : True := by trivial
theorem right : True := by trivial
#print axioms left
#print axioms right
"""
POSITIVE_PROOFS = ["left", "right"]
ZERO_AXIOMS = ("'left' does not depend on any axioms\n"
               "'right' does not depend on any axioms\n")
ALLOWED_AXIOMS = ("'left' depends on axioms: [propext, Quot.sound, Classical.choice]\n"
                  "'right' depends on axioms: [propext]\n")
NEGATIVE_SOURCE = """theorem before : True := by trivial
theorem target : False := by decide
theorem after : True := by trivial
"""
NEGATIVE_PROOFS = ["before", "target", "after"]
LOGICAL_FALSE = ("@FILE@:2:28: error: tactic 'decide' proved that the proposition\n"
                 "  False\nis false\n")


class ControlFailure(Exception):
    """A failed control must never masquerade as a runner refusal."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ControlFailure(message)


def refused(name: str, action, markers: tuple[str, ...] = ()) -> str:
    try:
        action()
    except RuntimeError as error:
        message = str(error)
        require(bool(message.strip()), name + ": runner refusal has no diagnostic")
        require(not markers or any(marker.lower() in message.lower() for marker in markers),
                name + ": refusal lost its actual failure reason: " + message)
        return message
    raise ControlFailure(name + ": runner accepted invalid evidence")


def simulated(directory: Path, case: str, *, stdout: str = ZERO_AXIOMS,
              stderr: str = "", returncode: int = 0, negative: bool = False,
              source: str | None = None, expected: list[str] | None = None,
              timeout: bool = False, preflight: bool = False):
    """Use the public runner, replacing only its subprocess outcome."""
    source = (NEGATIVE_SOURCE if negative else POSITIVE_SOURCE) if source is None else source
    expected = (NEGATIVE_PROOFS if negative else POSITIVE_PROOFS) if expected is None else expected

    def completed(command, **options):
        path = Path(command[-1])
        require(path.read_text() == source, case + ": runner changed the checked source")
        output = stdout.replace("@FILE@", str(path))
        errors = stderr.replace("@FILE@", str(path))
        if timeout:
            # Python can attach bytes to TimeoutExpired even with text=True.
            raise subprocess.TimeoutExpired(command, options["timeout"],
                output=output.encode() if output else None,
                stderr=errors.encode() if errors else None)
        return subprocess.CompletedProcess(command, returncode, output, errors)

    with patch.object(certificate.subprocess, "run", side_effect=completed) as process:
        try:
            return certificate.run_lean(source, directory, "RunnerProbe", build=directory,
                lean="controlled-lean", expected_proofs=list(expected), case=case,
                expect_success=not negative, negative_proof="target" if negative else None,
                timeout=0.5)
        finally:
            if not preflight:
                require(process.call_count == 1,
                        case + ": control did not exercise the subprocess-result boundary")


def inventory_controls(directory: Path) -> tuple[int, int]:
    audit, transcript = simulated(directory, "exact-zero-axiom-form")
    require(audit == {"left": [], "right": []} and transcript == ZERO_AXIOMS,
            "exact zero-axiom form was not preserved")
    audit, transcript = simulated(directory, "standard-three", stdout=ALLOWED_AXIOMS)
    require(audit == {"left": ["Classical.choice", "Quot.sound", "propext"],
                      "right": ["propext"]} and transcript == ALLOWED_AXIOMS,
            "complete standard-axiom inventory changed")
    audit, transcript = simulated(directory, "definition-only-base", source="def base : Nat := 0\n",
                                  expected=[], stdout="")
    require(audit == {} and transcript == "", "definition-only module required invented proof records")
    audit, _ = simulated(directory, "empty-bracket-axioms", stdout=
                         "'left' depends on axioms: []\n'right' depends on axioms: [ ]\n")
    require(audit == {"left": [], "right": []}, "empty axiom lists were not accepted exactly")

    invalid = [
        ("missing-proof-record", "'left' does not depend on any axioms\n"),
        ("empty-proof-inventory", ""),
        ("duplicate-proof-record", ZERO_AXIOMS + "'left' does not depend on any axioms\n"),
        ("duplicate-proof-conflict", ZERO_AXIOMS + "'left' depends on axioms: [propext]\n"),
        ("extra-proof-record", ZERO_AXIOMS + "'unrequested' does not depend on any axioms\n"),
        ("renamed-proof-record", ZERO_AXIOMS.replace("'right'", "'different'")),
        ("nonstandard-axiom", ZERO_AXIOMS.replace("'left' does not depend on any axioms",
                                                "'left' depends on axioms: [Injected]")),
        ("proof-escape-axiom", ZERO_AXIOMS.replace("'left' does not depend on any axioms",
                                                 "'left' depends on axioms: [sorryAx]")),
        ("duplicate-principle", ZERO_AXIOMS.replace("'left' does not depend on any axioms",
                                                   "'left' depends on axioms: [propext, propext]")),
        ("empty-principle-between-commas", ZERO_AXIOMS.replace("'left' does not depend on any axioms",
                                                             "'left' depends on axioms: [propext,,]")),
        ("leading-empty-principle", ZERO_AXIOMS.replace("'left' does not depend on any axioms",
                                                       "'left' depends on axioms: [,propext]")),
        ("only-empty-principles", ZERO_AXIOMS.replace("'left' does not depend on any axioms",
                                                     "'left' depends on axioms: [,]")),
        ("malformed-record-suffix", ZERO_AXIOMS.replace("any axioms\n", "any axioms trailing\n", 1)),
        ("unrelated-stdout", "unattributed output\n" + ZERO_AXIOMS),
        ("warning-with-valid-audits", ZERO_AXIOMS + "@FILE@:1:0: warning: unchecked output\n"),
    ]
    for name, output in invalid:
        refused(name, lambda name=name, output=output:
                simulated(directory, name, stdout=output))
    refused("unexpected-stderr", lambda: simulated(directory, "unexpected-stderr", stderr="diagnostic\n"))
    refused("extra-proof-in-definition-only-base", lambda: simulated(directory,
        "extra-proof-in-definition-only-base", source="def base : Nat := 0\n", expected=[],
        stdout="'unexpected' does not depend on any axioms\n"))

    # These sources leave the theorem inventory and fake successful audit intact.
    # The source checks themselves must detect unused logical assumptions/escapes.
    for name, addition in (
        ("unused-custom-axiom", "axiom unused : False\n"),
        ("unused-unsafe-definition", "unsafe def unused : Nat := 0\n"),
    ):
        refused(name, lambda name=name, addition=addition: simulated(directory, name,
            source=POSITIVE_SOURCE + addition, preflight=True))
    refused("proof-escape-in-declared-theorem", lambda: simulated(directory,
        "proof-escape-in-declared-theorem", source=POSITIVE_SOURCE.replace(
            "theorem left : True := by trivial", "theorem left : True := by sorry"), preflight=True))
    refused("omitted-source-theorem", lambda: simulated(directory, "omitted-source-theorem",
        source=POSITIVE_SOURCE + "theorem unreported : True := by trivial\n", preflight=True))
    refused("duplicate-requested-proof", lambda: simulated(directory, "duplicate-requested-proof",
        expected=["left", "right", "right"], preflight=True))
    return 4, len(invalid) + 7


def logical_controls(directory: Path) -> tuple[int, int]:
    audit, transcript = simulated(directory, "actual-logical-refusal", negative=True,
                                  returncode=1, stdout=LOGICAL_FALSE)
    require(audit == {} and "tactic 'decide' proved that the proposition" in transcript,
            "properly attributed logical refusal was not accepted")
    unrelated = {
        "syntax-error-containing-decide": "unexpected token 'decide'; expected term",
        "import-error-containing-decide": "unknown module prefix 'decide'",
        "unknown-name-containing-decide": "unknown identifier 'decide_missing'",
        "type-error-containing-decide": "type mismatch\n  decide\nhas type Bool but is expected to have type False",
        "quoted-logical-error-in-type-error": "type mismatch\n  \"tactic 'decide' proved that the proposition is false\"",
        "recursion-error-containing-decide": "maximum recursion depth has been reached while evaluating decide",
        "heartbeat-error-containing-decide": "maximum number of heartbeats has been reached while evaluating decide",
        "allocation-error-containing-decide": "out of memory while evaluating decide",
    }
    for name, diagnostic in unrelated.items():
        refused(name, lambda name=name, diagnostic=diagnostic: simulated(directory, name,
            negative=True, returncode=1, stdout="@FILE@:2:28: error: " + diagnostic + "\n"))

    mixtures = {
        "logical-plus-unrelated-error": LOGICAL_FALSE + "@FILE@:1:1: error: unknown identifier 'decide_missing'\n",
        "unrelated-error-plus-logical": "@FILE@:1:1: error: type mismatch\n" + LOGICAL_FALSE,
        "two-logical-failures": LOGICAL_FALSE + LOGICAL_FALSE.replace(":2:28:", ":3:28:"),
        "logical-plus-warning": LOGICAL_FALSE + "@FILE@:1:1: warning: unrelated diagnostic\n",
        "logical-plus-unattributed-text": LOGICAL_FALSE + "unexpected trailing diagnostic\n",
        "logical-failure-in-earlier-theorem": LOGICAL_FALSE.replace(":2:28:", ":1:28:"),
        "logical-failure-in-later-theorem": LOGICAL_FALSE.replace(":2:28:", ":3:28:"),
        "logical-failure-in-another-file": LOGICAL_FALSE.replace("@FILE@:", "@FILE@.unrelated:"),
        "logical-message-without-location": LOGICAL_FALSE.split("error: ", 1)[1],
        "unfinished-logical-diagnostic": LOGICAL_FALSE.removesuffix("is false\n"),
    }
    for name, diagnostic in mixtures.items():
        refused(name, lambda name=name, diagnostic=diagnostic: simulated(directory, name,
            negative=True, returncode=1, stdout=diagnostic))
    refused("logical-plus-stderr", lambda: simulated(directory, "logical-plus-stderr",
        negative=True, returncode=1, stdout=LOGICAL_FALSE, stderr="unrelated failure in decide\n"))
    refused("success-is-not-refutation", lambda: simulated(directory, "success-is-not-refutation",
        negative=True, returncode=0, stdout=LOGICAL_FALSE))
    refused("wrong-exit-is-not-refutation", lambda: simulated(directory, "wrong-exit-is-not-refutation",
        negative=True, returncode=2, stdout=LOGICAL_FALSE))
    refused("empty-error-is-not-refutation", lambda: simulated(directory, "empty-error-is-not-refutation",
        negative=True, returncode=1, stdout=""))
    refused("successful-audits-after-signal", lambda: simulated(directory, "successful-audits-after-signal",
        returncode=-signal.SIGKILL), ("-9", "SIGKILL"))
    refused("logical-output-before-signal", lambda: simulated(directory, "logical-output-before-signal",
        negative=True, returncode=-signal.SIGKILL, stdout=LOGICAL_FALSE), ("-9", "SIGKILL"))
    for name, output in (("timeout-before-output", ""), ("timeout-after-logical-output", LOGICAL_FALSE)):
        refused(name, lambda name=name, output=output: simulated(directory, name,
            negative=True, stdout=output, timeout=True), ("timeout", "timed out"))
    return 1, len(unrelated) + len(mixtures) + 8


def without_theorem(source: str, proof: str) -> str:
    """Remove one fixture theorem and its audit command, preserving other text."""
    lines = source.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if line.startswith("theorem " + proof + " ")]
    require(len(starts) == 1, "omission fixture did not identify exactly one theorem: " + proof)
    start = starts[0]
    end = next((i for i in range(start + 1, len(lines))
                if lines[i].strip() and not lines[i][0].isspace()), len(lines))
    return "".join(line for line in lines[:start] + lines[end:]
                   if line != "#print axioms " + proof + "\n")


def partition_controls() -> tuple[int, int]:
    """Challenge the operation-derived inventory even with rehashed evidence."""
    fixture = certificate.exponential(1)
    row = fixture["contract"][0]
    operations = [("append", row), ("remove", row)]
    modules: dict[str, str] = {}
    source, record = certificate.generate(fixture, operations, modules=modules)
    require(len(modules) == 7 and len(record["generated_proofs"]) == 29,
            "append/remove partition fixture has an unexpected size")
    require({"sequence1", "fresh1", "sequence2", "removed2"} <= set(record["generated_proofs"]),
            "partition fixture lacks independent sequence/transition obligations")
    certificate.validate_module_partition(source, operations, modules, record)

    def bundle():
        return {"source": source, "modules": dict(modules), "record": copy.deepcopy(record)}

    def refresh(value):
        # Deliberately repair all attacker-controlled integrity metadata. The
        # semantic inventory/dependency checks must still reject the mutation.
        for item in value["record"]["modules"]:
            text = value["modules"][item["module"]]
            item["source_sha256"] = hashlib.sha256(text.encode()).hexdigest()
            item["imports"] = [name for line in text.splitlines() if line.startswith("import ")
                               for name in line.removeprefix("import ").split()]
        value["record"]["modules_sha256"] = certificate.digest(value["record"]["modules"])
        value["record"]["source_sha256"] = hashlib.sha256(value["source"].encode()).hexdigest()

    def check(name, value):
        refused(name, lambda: certificate.validate_module_partition(
            value["source"], operations, value["modules"], value["record"]))

    count = 0
    for proof in ("sequence1", "fresh1"):
        value = bundle()
        value["source"] = without_theorem(value["source"], proof)
        value["record"]["generated_proofs"].remove(proof)
        for item in value["record"]["modules"]:
            if proof in item["own_proofs"]:
                item["own_proofs"].remove(proof)
                value["modules"][item["module"]] = without_theorem(value["modules"][item["module"]], proof)
        refresh(value)
        check("coherent-omission-of-" + proof, value)
        count += 1

    value = bundle()
    del value["modules"]["CertificateOutcome_001"]
    value["record"]["modules"] = [item for item in value["record"]["modules"]
                                   if item["module"] != "CertificateOutcome_001"]
    refresh(value)
    check("omitted-outcome-module", value)
    count += 1

    value = bundle()
    value["record"]["modules"].append(copy.deepcopy(value["record"]["modules"][-1]))
    refresh(value)
    check("duplicate-module-manifest-entry", value)
    count += 1

    value = bundle()
    value["modules"]["UnexpectedAlias"] = value["modules"]["CertificateOutcome_002"]
    alias = copy.deepcopy(value["record"]["modules"][-1])
    alias["module"] = "UnexpectedAlias"
    value["record"]["modules"].append(alias)
    refresh(value)
    check("extra-aliased-module", value)
    count += 1

    value = bundle()
    value["modules"] = dict(reversed(list(value["modules"].items())))
    value["record"]["modules"].reverse()
    refresh(value)
    check("reordered-module-dependencies", value)
    count += 1

    for name, module, old, new in (
        ("rewritten-state-dependency", "CertificateState_002", "import CertificateState_001\n",
         "import CertificateOutcome_001\n"),
        ("cyclic-state-dependency", "CertificateState_001", "import CertificateState_000\n",
         "import CertificateState_002\n"),
        ("cumulative-outcome-dependency", "CertificateOutcome_002", "import CertificateState_002\n",
         "import CertificateState_002\nimport CertificateOutcome_001\n"),
    ):
        value = bundle()
        require(old in value["modules"][module], name + ": dependency fixture did not match")
        value["modules"][module] = value["modules"][module].replace(old, new, 1)
        refresh(value)
        check(name, value)
        count += 1

    value = bundle()
    value["modules"]["CertificateState_001"] += "\n-- changed after hashing\n"
    check("module-bytes-differ-from-manifest", value)
    count += 1

    value = bundle()
    value["source"] += "\n-- canonical bytes changed independently\n"
    refresh(value)
    check("canonical-source-differs-from-module-reconstruction", value)
    count += 1

    value = bundle()
    value["record"]["source_sha256"] = "0" * 64
    check("stale-canonical-source-digest", value)
    count += 1

    value = bundle()
    value["modules"]["CertificateState_001"] = value["modules"]["CertificateState_001"].replace(
        "#print axioms fresh1\n", "")
    refresh(value)
    check("unprinted-module-helper-theorem", value)
    count += 1

    value = bundle()
    state = next(item for item in value["record"]["modules"] if item["module"] == "CertificateState_001")
    state["own_proofs"].remove("fresh1")
    refresh(value)
    check("omitted-module-helper-inventory", value)
    count += 1

    return 1, count


def process_reaped(pid: int) -> bool:
    """Check our child was already waited for; clean it up if the runner failed."""
    try:
        waited, _ = os.waitpid(pid, os.WNOHANG)
    except ChildProcessError:
        return True
    if waited == 0:
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        os.waitpid(pid, 0)
    return False


def process_controls(directory: Path) -> int:
    for mode in ("signal", "timeout"):
        executable = directory / ("fake-lean-" + mode)
        pid_path = executable.with_suffix(".pid")
        configuration = executable.with_suffix(".json")
        configuration.write_text(json.dumps({"mode": mode, "pid": str(pid_path),
                                             "stdout": LOGICAL_FALSE}))
        executable.write_text("#!" + sys.executable + "\n" + r'''import json,os,pathlib,signal,sys,time
configuration = json.loads(pathlib.Path(__file__).with_suffix(".json").read_text())
pathlib.Path(configuration["pid"]).write_text(str(os.getpid()))
sys.stdout.write(configuration["stdout"].replace("@FILE@",sys.argv[-1]))
sys.stdout.flush()
if configuration["mode"] == "signal":
    os.kill(os.getpid(),signal.SIGKILL)
else:
    time.sleep(5)
    raise SystemExit(1)
''')
        executable.chmod(0o700)
        started = time.monotonic()
        reaped = False
        try:
            refused("real-" + mode, lambda: certificate.run_lean(NEGATIVE_SOURCE, directory,
                "RunnerProbe", build=directory, lean=str(executable), expected_proofs=NEGATIVE_PROOFS,
                negative_proof="target", case="real-" + mode, expect_success=False, timeout=0.5),
                ("-9", "SIGKILL") if mode == "signal" else ("timeout", "timed out"))
        finally:
            if pid_path.is_file():
                reaped = process_reaped(int(pid_path.read_text()))
        require(pid_path.is_file(), "real-" + mode + ": compiler fixture did not start")
        require(reaped, "real-" + mode + ": runner did not reap its failed compiler")
        # The timeout fixture waits five seconds. Allow scheduling overhead while
        # detecting a missing subprocess deadline; this is not a speed benchmark.
        require(time.monotonic() - started < 3,
                "real-" + mode + ": compiler deadline failed to bound the run")
    return 2


def main() -> int:
    try:
        with tempfile.TemporaryDirectory(prefix="hma-certificate-runner-") as temporary:
            directory = Path(temporary)
            inventory_positive, inventory_refused = inventory_controls(directory)
            logical_positive, logical_refused = logical_controls(directory)
            partition_positive, partition_refused = partition_controls()
            real_processes = process_controls(directory)
        print("CERTIFICATE RUNNER PASS: "
              f"{inventory_positive + logical_positive + partition_positive} positive controls; "
              f"{inventory_refused + logical_refused} invalid source/audit/diagnostic/process results refused; "
              f"{partition_refused} invalid certificate module partitions refused; "
              f"{real_processes} real killed/timed-out compiler peers refused and reaped; "
              "complete identities, exact zero-axiom form, source escapes, and logical-failure attribution checked")
        return 0
    except Exception as error:
        print("CERTIFICATE RUNNER REJECTED: " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
