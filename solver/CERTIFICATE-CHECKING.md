# Kernel checking of incremental certificates

`certificate_check.py` checks the actual materialized state and complete HMA
outcome at every recorded prefix. The suite retains **7 campaigns, 53 certified
prefixes, 106 original state/outcome proofs, and 6 corrupt-certificate controls**.
It explicitly audits all **555 generated named obligations** across **113
modules**, including independent freshness and sequence obligations. The larger
`exponential-3` campaign includes all 10 prefixes and the complete table of
64 axis subsets at every prefix.

## Final execution and audit architecture

The integrated checker preserves the stronger state/outcome architecture and
strict auditor landed in PR #13. Each campaign has a base module, one state
module per prefix, and one independent outcome module per prefix. State modules
import the previous certified state. Outcome modules import only their
corresponding state, so later outcomes do not retain earlier outcome-checking
environments. Every module runs in a fresh Lean process.

The exact declaration fragments must reconstruct the canonical complete source.
The manifest must match the operation-derived proof inventory and dependency
order. Every generated named theorem receives an explicit axiom audit. Missing,
duplicate or extra records, malformed principles, source escapes and incorrect
module partitions reject the check. A failed module cannot be replaced by an
older compiled result or counted as a pass.

The carried-state obligations retain the incident-pair delta, materialized
histogram, active rows and invariant. The renderer theorem still equates the
entire rendered result with the supplied value: snapshot, complete subset table,
canonical lists, classifications, deterministic choice and dispositions.
`decide +kernel` reduces that full proposition in the ordinary Lean kernel;
`render_correct` establishes the original `RenderCorrect` conclusion. No native
proof shortcut or subset of output fields substitutes for that equality.

Source census and axiom parsing share the repository-wide strict implementation.
The mandatory runner tests include six positive controls, 48 invalid source,
audit, diagnostic or process results, 14 invalid module partitions, and two
actual killed or timed-out peers whose rejection and cleanup are checked.

## Preserved evidence and claim boundary

Every original semantic prefix record remains identical, including output and
histogram hashes, active-row counts, operations and incident-pair counts. All
106 original proof roots and their individual axiom sets remain unchanged.
The receipt additionally binds the complete generated-proof inventory,
canonical source, ordered modules and exact negative-proof probes. The frozen
`Hma.lean` and `Controls.lean` sources remain byte-identical.

All six original corruptions remain: `latent-support`, `missing-delta`,
`wrong-dead`, `wrong-chosen`, `wrong-minimal`, and `stale-sequence`. A negative
must fail at its designated false proposition. A signal, timeout, parser/import
error, unrelated diagnostic or extra error cannot satisfy that requirement.
Each valid companion checks the full certificate; the altered probe stops at
the designated false theorem to avoid secondary errors from that failure.

These are concrete certificates for decoded inputs, carried states and supplied
outcomes. They do not prove every execution of the Python decoder, serializer or
materializer. Larger prefixes can still require more resources. Module isolation
and the observations below do not prove a universal memory bound.

## Final checker: observed bounded measurement

The complete final checker passed locally with the exact generator, runner,
source auditor, generic proof dependency and standing certificate report from
`5371511e2ecfb86b470bf154896e38f57d8958b8`. All 113 positive modules returned 0;
all six corruption probes returned 1 with their intended logical-false diagnostic.
All 53 semantic prefixes, 106 original roots and 555 generated theorem audits
were retained.

| Scope | Completed work | Observed time | Peak child RSS |
| --- | --- | --- | --- |
| Complete final suite | 7 campaigns, 113 positive modules, 6 corruption probes | 388.433 s wall; 380.848 s summed Lean child time | 1,088,708 KiB (about 1.04 GiB) |
| Final `exponential-3` | Base, 10 state and 10 outcome modules | 207.322 s summed Lean child time | Included in the suite peak above |

The measurement harness imposed `RLIMIT_AS = 2 GiB` per Lean child, one worker
(`-j1`), and disabled asynchronous elaboration (`-DElab.async=false`). These
settings did not alter repository source or the standing gate. Two initial
capped attempts without the complete worker configuration failed early at low
resident-memory readings; they are preserved as failures, not successful checks.
The [complete hosted gate](VALIDATION.md#recorded-qualification) also passed
under its ordinary settings, without the diagnostic address-space cap or worker
overrides.

[The complete measurement log](measurements/certificate-final-kernel.log) includes
tool paths, settings, return codes and timings; attempted-source hashes;
every canonical/module identity and proof audit; and both failed attempts.
Its RSS samples are cumulative `RUSAGE_CHILDREN` maxima after each child, not
independent per-child peak measurements. The final aggregate maximum is valid.
These observations do not prove a universal memory bound or wall-time speedup.

## Historical development measurements

The following measurements describe an earlier development variant using a
linked prefix chain, sparse liveness and staged renderer equalities. It was
superseded during integration by the stronger state/outcome auditor above.
These are preserved experimental observations, **not measurements of the final
checker**. The unused generic sparse/staged helper additions were removed from
the integrated source.

| Run | Result | Time | Maximum child RSS |
| --- | --- | --- | --- |
| Original `exponential-3`, one Lean worker | SIGKILL, return code -9 | 211.245 s before termination | 3,137,004 KiB |
| Development `exponential-3`, 12 modules | All modules passed | 201.338 s summed Lean child time | 854,632 KiB |
| Complete development suite | All 7 campaigns and 6 corruptions passed | 365.735 s wall; 363.957 s summed Lean child time | 854,632 KiB |

The successful development measurement imposed an OS `RLIMIT_AS` limit of
2 GiB on each Lean child and disabled asynchronous elaboration. This was a
measurement configuration, not a standing gate default. Lean advertised
`--memory` but rejected the option with an unknown `max_memory` configuration
error; that attempt was not counted as validation. These are observations from
one workspace, not universal bounds or a controlled cross-host speed benchmark.

The final architecture's earlier recorded tradeoff is documented in
[CERTIFIED-EXECUTION.md](CERTIFIED-EXECUTION.md#observed-resource-tradeoff).
The archived [development measurements](measurements/certificate-prefixes.json)
and [measured log](measurements/certificate-prefixes.log) bind the earlier
experiment to its generator and generic proof source hashes. The
[original failed run](measurements/certificate-baseline-single-worker.log)
preserves its SIGKILL and peak-memory evidence.

## Reproduce the standing check

From the repository root, use the pinned Lean 4.19.0 toolchain:

```sh
LEAN=/path/to/lean-4.19.0/bin/lean \
  python3 solver/certificate_check.py --emit-dir /tmp/hma-certificate-sources
```

This builds the dependency closure when `HMA_BUILD_DIR` is omitted, then verifies
the standing receipt without rewriting it. `--case exponential-3` checks one
campaign and never writes the standing receipt. `--record` deliberately
regenerates the receipt and requires review of the semantic and proof-inventory
comparison.

The emitted directory contains each successfully checked campaign's canonical
source and exact compiled modules. Its manifest supplies compile order,
individual theorem inventory, imports and SHA-256 hashes. The standing checker
emits this bundle after the campaign succeeds; a separate measurement harness
can retain each attempted module before execution for failure diagnosis.

A bounded POSIX diagnostic measurement can wrap Lean child processes with
`RLIMIT_AS`, a single Lean worker (`-j1`), and disabled asynchronous elaboration
(`-DElab.async=false`). These settings must be recorded explicitly: a virtual
address-space cap can reject a worker configuration before high resident-memory
use. The ordinary full gate runs the checker's defaults without that cap.
Diagnostic time/RSS measurements remain separate from the deterministic receipt.
