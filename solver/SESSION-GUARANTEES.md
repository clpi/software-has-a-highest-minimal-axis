# Complete program sessions: proofs, execution and validation

The program repair interface now has proofs over complete request histories.
`IncrementalProgramSession.lean` connects the actual `step`, transition,
preparation and replay functions across every finite sequence of parsed JSON
requests. The sequence results complement the finite captured native receipts;
they are not limited to those examples.

## What follows from execution

| Result | Conclusion | Load-bearing assumptions and boundary |
| --- | --- | --- |
| `every_trace_reconstructs` | Starting with no session, the final accepted recipe reconstructs the complete final body, including historical archives, current program/state, preparation, continuation and counters. | Any finite list of parsed `Lean.Json` values. The theorem follows actual success/error branches; it does not assume that the resulting session is recorded. Physical parsing and IO remain outside this theorem. |
| `rejected_atomic` | Any source-level error leaves the entire prior session unchanged. | The transition returned an error. This does not assert that a partially transmitted native request can be retried safely. |
| `every_trace_root_supported` | Every reached marked root has canonical hypergraph support, an installed current preparation, exact archived/fresh policy trees and the complete current fresh goal-feasible table. | The final body is incremental and has a root marker. This is a one-way invariant for marked roots, not a claim that every preparation must have a marker. |
| `every_later_trace_retains_evidence` | Later arbitrary requests preserve the support and exact payload of every previous supported policy version and extend the dominance archive. | The earlier body is incremental. Historical support certifies construction; current applicability still requires signature checking and fresh-equivalence proofs. |
| `tick_establishes_retained` | Actual accepted selection/execution establishes the retained program and original selected point. | A successful actual `tick`; supplied state and charge must pass the existing interpreter checks. |
| `retained_trace_original_bound` | The same original selected point bounds every remaining execution branch, and every such branch completes the declared goal. | A retained selection established by execution, followed by finite `continue`, read-only or snapshot requests. Refusals in those routes retain it. Successful `prepare`, `replan` and `revise` can abandon that commitment. |

`accepted_step_recorded` proves preservation for all successful dispatcher
operations, including both legacy and incremental restore. `legacy_replay`
derives the legacy embedding. `runRequests` implements the run loop's pure
state update: commit on success and retain on error. Induction over this actual
update establishes the sequence results.

## Repair is exact, with explicit costs

The earlier repair chain remains the computation underneath the session proofs:

- `IncrementalPolicy.repair_values`, `repair_trees` and `repair_catalogue`
  derive the computed archive payload from the recursive repair and connect it
  to fresh enumeration and goal filtering.
- `IncrementalPolicyReuse` proves warm and footprint-preserving reuse, actual
  archive growth and actual produced-policy counts.
- `IncrementalDominance` proves that assembling the current ordered table from
  archived profile comparisons equals fresh `ParametricPareto.build`.
- `IncrementalPolicyEvidence` uses the pinned canonical hypergraph definitions.
  Its derivability theorem is construction provenance. Semantic applicability
  comes from the repair equalities, not from provenance alone.

The generic repair works over arbitrary decidably equal state/action/outcome
types with finite local menus and a finite horizon. Its catalogue bridge uses
the existing default-action assumption; resource coordinates are natural
numbers. The state carrier itself need not be finite. Complete identity output,
reachable dependency visits, archive search and current comparison-table
assembly still cost work. The system does not claim optimal whole-machine
time or memory, or that enumerated policies are all possible external designs.

## The actual transport boundary

The Python wrapper serializes each request before interacting with the native
process. Invalid UTF-8 scalar strings, unsupported Python values, nonfinite
numbers and encoder-capacity failures cannot mutate the running session or
fabricate a response. Decoder-capacity failures are ordinary refusals.

Nonblocking pipes and one monotonic deadline cover both the full request write
and the complete response line. Shutdown drains output before waiting for exit.
Malformed, incomplete, diagnostic and trailing output reject, and failed peers
are terminated and reaped. A failure after transmission makes the wrapper
unusable, because it cannot infer whether the native side committed a request.

The mandatory `transport_check.py` uses hostile subprocesses to exercise those
failure paths and a fragmented multi-megabyte UTF-8 exchange to check exact
reply bytes, response counts and transcript digests. These are executable
transport tests; the transport and native compiler are not Lean-verified.

## Evidence tied to the checked inputs

The cold gate compiles every repository Lean source exactly once in dependency
order, with warnings as errors and an isolated import path. It audits every
named theorem and the actual loaded environment, including generated theorem
helpers. The original 58 theorem declarations, source bytes and individual
axiom sets remain pinned. The unused injected logical-axiom control must fail
for the intended reason.

`proof/receipt.json` records per-file executable-input hashes, expected report
hashes, source/declaration census, named theorem source paths and axiom sets,
the exact native binary hash, and each required check outcome. The gate checks
that executable inputs, expected reports and the shared native binary remain
unchanged. Its own receipt is excluded from its input hash to avoid a circular
hash. A fresh invocation replaces any old pass with `RUNNING`; failure produces
`REJECTED`, and only complete success produces `PASS`. CI initializes evidence
before toolchain installation and preserves the log, receipt and reports in a
commit-labelled artifact even on failure.

The input digest identifies executable inputs rather than a self-referential
Git commit containing its own generated receipt. A receipt-only commit is not
new qualification of modified source; the file hashes must still agree, and
the hosted check identifies the exact PR revision it executed.

The report evidence includes 17 incremental-policy scenario groups, 189 native
responses per fresh run, 13 complete typed kernel receipts and 29 logically
false claims that must be rejected. Every prior lane remains mandatory. The
complete commands and current outcomes are recorded in `proof/CHECK.log`.

## A separately checked semantic limit

`VariationControls.highest_not_joint_behavior_coverage` proves that preserving
the engaged edge set does not preserve every joint behavior pair. With
`p = a xor c`, `q = a`, the highest-minimal `{a}` preserves the engaged edge
`{p,q}`, but varying `c` alone produces a behavior change unavailable to `{a}`.
The SPEC section 5 API exposes the real pairs, and the specification now states
this distinction explicitly. The original HMA theorem is preserved; the stronger
joint-behavior claim is refuted by an ordinary-kernel control.
