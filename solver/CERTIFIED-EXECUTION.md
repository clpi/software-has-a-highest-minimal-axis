# Executable witness maintenance and incremental certification

The Python solver remains an **implementation checked against the proved
definitions**. This addition also supplies a Lean implementation whose actual
materialized transitions and complete result renderer have correctness proofs.
It closes the previous gap between the abstract function-valued cache and the
executed counting representation. It does not turn the Python decoder, Python
materializer, JSON serialization, Lean compiler, or operating system into
kernel-verified programs.

## The actual carried invariant

[`ExecutableWitness.lean`](../proof/ExecutableWitness.lean) uses `Std.HashMap`
with keys `(difference-list, component)` and natural-number multiplicities.
The state contains current configuration rows and this finite map. It contains
no prior state, event journal, individual pair records, or chain of delayed
counting functions.

For every key `(D,b)`, `Valid I state` establishes

\[
\operatorname{read}(state.hist,(D,b))=
\#\{\{x,y\}\subseteq state.rows:
  D(x,y)=D\ \land\ I.beh(x,b)\ne I.beh(y,b)\},
\]

for declared components, and zero for undeclared components. Every stored cell
is positive. The component list must contain no duplicates, matching the JSON
set contract. The proofs use the standard library's hash-map lookup/update
lemmas; hash buckets are not assumed to have informal dictionary semantics.

`append` computes only the new row's incident pairs and updates their cells.
`remove` locates the active row and subtracts exactly its incident support.
`append_valid` and `remove_valid` prove the resulting concrete map valid.
`replay_valid` and `every_prefix_exact` extend this to accepted mixed prefixes.
`liveList_exact` identifies the executable map query with **the original
`Hma.livelist`**, through the already proved exact-difference witness reading.

`stored_cells_bound` proves that the number of materialized cells is at most
`length(sublists axes) * length(comps)`, hence `2^n * m`. The bound depends on
the current finite universe, not elapsed event history. Current rows remain
necessary input unless an equivalent reconstruction mechanism is supplied.

## Behavior changes and schema changes

[`CertifiedReplay.lean`](../proof/CertifiedReplay.lean) carries a subtype pairing
each actual map with its `Valid` proof. Its executed `reconcile` function:

1. Removes withdrawn rows and rows whose observed behavior changes, using the
   old behavior function.
2. Checks equal axis/component lists and equality of behavior on every retained
   row/component. `compatible_valid` transfers the existing materialized map
   to the new instance under those finite premises.
3. Adds new/replaced rows using the new behavior function.

There is no recomputation of retained-to-retained row pairs. Edge and weight
changes need no pair update; the result renderer reads the new declarations.
`Session.advance` checks the next sequence number and epoch. A rejected pure
transition returns no successor and cannot mutate its input value.

`rebase` permits a different axis, value, component, and behavior carrier type.
It rebuilds the new instance and advances the epoch. It carries the sequence
boundary across the change and does not reuse positional masks from another
axis universe. This is an explicit reconstruction boundary.

Before exposing an observation, `finish` checks `RowsMatch`: the active rows
and requested instance contract have the same membership. It then returns an
`Output I` whose fields include the actual rendered value and
`HmaCertified.RenderCorrect I value`. The result cannot be certified merely
because a cache is internally consistent with a different input.

`ReconcileTotality.lean` now derives this coverage check. Pure reconciliation
succeeds if and only if the ordered axis and component lists agree. The
clocked advance theorem adds exactly the current sequence/epoch requirement.
It requires a valid carried map but does not assume prior row coverage,
successful reconciliation, successful lookup or successful finish. It derives
the exact resulting rows, complete output equality with a fresh solve, and
cumulative pair balance. Row uniqueness is a separate preservation theorem.

`OnlineHmaTotality.lean` bridges those results to actual native operations:
stable dimensions, scope and domains plus the current clock derive successful
advance and observation, whose entire JSON `result` field equals the fresh
batch rendering. Rebase and checkpoint have corresponding acceptance results.
`solve_original_value` makes the equality endpoint explicit as rendering with
the original `Hma.livelist`. Typed JSON parsing remains a checked boundary.

## Complete output, including the tie-break

[`CertifiedTable.lean`](../proof/CertifiedTable.lean) implements the finite
subset enumeration and complete output. `render_correct` and the accompanying
ordering and uniqueness theorems prove these facts about the actual returned
structure:

| Returned field | Proved meaning |
| --- | --- |
| Full-axis snapshot | Original live list, engaged edges and `rho` |
| Every subset and its flags | Original `sufficient`, `minimal`, `highest` |
| Complete minimal/highest lists | Membership iff the original predicate, with coverage and no duplicate axis keys |
| Chosen vector | Exists and satisfies original `Hma.highest` |
| Tie-break using `finLexPrefer` | No lexicographically smaller highest candidate |
| Axis dispositions | Membership in the chosen/minimal families, separately from original `Hma.dead` |

The adapter assigns `Fin` indices in sorted axis-name order, so numeric
lexicographic order implements SPEC's sorted-name tie-break. That assignment
is an explicitly checked encoding boundary. All selections and dispositions
are computed in Lean; the adapter only translates the verified fields back to
their external names and checks that every translation agrees.

`HmaReplay.certified_hypergraph` connects the executed live-list query directly
to `HypergraphIncremental.derives (HmaGraph.graph I S) (.live b)`. The graph uses
the pinned existing all-premise closure. All differing-axis premises and both
row premises are required; ordinary pairwise reachability is not substituted
for hypergraph derivability.

## Incremental kernel certificates

[`certificate_check.py`](certificate_check.py) generates named certificates
for concrete carried states and complete supplied outcomes. The previous
certified state is materialized as literal current rows and support entries.
A subsequent certificate checks the incident-row contribution against that
previous materialization. It does not unfold the entire historical update
chain or redo all previous row-pair searches.

The kernel reduces finite serialized entries, key equality, support arithmetic
and the supplied result checks. Proved `Std.HashMap` lookup lemmas connect those
finite checks to the actual executable map. The gate does not use native proof
evaluation or pretend that executing the compiled hash table is itself a
kernel proof of a particular output. Invalid multiplicities and output claims
must fail compilation of the corresponding claimed certificate.

The generator retains a canonical complete source and a deterministic module
manifest. A base module defines the input. Each state module imports its
predecessor's certified state; each independent outcome module imports only
its corresponding state module. Every module is compiled in a fresh Lean
process, and the emitted declaration fragments must reconstruct the entire
canonical declaration body exactly. Earlier outcome proofs are not imported
into later outcomes, so their accumulated elaboration state is released
between prefixes.

The expensive renderer equality uses ordinary-kernel `decide +kernel`. The
proposition still equates the entire `render` result with the supplied value,
including every subset, canonical list order, chosen vector and disposition.
The implementation does not replace that equality with the weaker
`RenderCorrect` predicate or a subset of output fields.

The theorem inventory is independently determined by the operation sequence:
seven initial obligations and eleven for every append or removal. Every named
generated theorem receives an explicit axiom audit, including freshness and
sequence checks that are not dependencies of the main `validN` and `outcomeN`
results. The seven standing campaigns contain 555 such declarations; the
exponential case contains 106 across all ten prefixes. Missing, duplicate or
extra declarations and malformed axiom reports reject the run.

Process failure remains distinct from a logical refutation. Errors identify
the checked module, command, exit status and terminating signal or timeout.
The six corrupt-certificate controls must reach their intended false
propositions. Signals, timeouts, parser/import errors and unrelated diagnostics
cannot satisfy those controls. The mandatory
[`certificate_runner_check.py`](certificate_runner_check.py) exercises this
boundary with hostile process outcomes and malformed evidence.

Each negative control first generates and validates the complete altered
certificate. Its checked probe retains the exact declaration prefix through
the designated false theorem, stopping there to avoid downstream errors from
the already-failed obligation. The complete valid companion separately checks
all forty declarations. The report records the target theorem, full altered
source hash, checked probe hash and checked declaration inventory, so the
negative evidence states precisely which proposition the kernel rejected.

This execution structure releases expensive outcome-checking state between
prefixes; it does not establish a universal constant-memory bound. The state
proof dependency chain remains, and an individual complete output grows with
the instance. The full cold gate continues to check every standing case.

### Observed resource tradeoff

On the local Lean 4.19.0 validation host, the complete ten-prefix
`exponential-3` case passed in both of these ordinary-kernel configurations.
Both retained all 106 theorem declarations and the exact full renderer
equalities. The module execution additionally printed and checked the axiom
sets of all 106 declarations; the monolithic prototype printed the 20 main
validity/outcome records.

| Execution | Elapsed seconds | Peak child RSS, KiB | Explicit axiom records |
| --- | ---: | ---: | ---: |
| Monolithic source with `decide +kernel` | 121.218 | 2,770,340 | 20 |
| Independent state/outcome modules | 228.490 | 1,204,040 | 106 |

These observations show a 56.5% lower peak child RSS with a runtime tradeoff
for this case. They do not establish a general speedup or memory bound.
The measured monolithic source SHA-256 was
`22f5ba384390f261373952e7b82509262aa9a613d2e29fa24e7552eacb46cd94`;
the module run's canonical source SHA-256 was
`0bb713a52b538397792c77f6428c5193f450fe93ba1fbde048b32e3fe45523d1`
and its module-manifest SHA-256 was
`dc96747ab6018cc60b8ded4c02321c6aa1f0d9fa4beb2c36ff7eb6a8f7b318ab`.
The standing certificate report records the same canonical/module identities.

[`certified.py`](certified.py) is the separately executed Lean backend. Its
generated program carries the proved states through an entire campaign in one
process and uses `finish` at each prefix. It does not invoke the original full
pair-search checker anew at every update. The gate compares every positive
support cell and every output field with the Python materializer. A hidden
positive-count error is therefore rejected immediately, even if current live
bits and selected output still happen to agree. `occupancy_exact` also connects
the reference's occupied-difference counts to the original `occupiedCount`;
every Python subset-support count and live bit is checked against that output.
The independently replayed current input is compared with both Python copies
of retained row data, so a hidden row-map error is rejected at the same prefix.

## Circuit receipt execution

[`circuit_certificates.py`](circuit_certificates.py) checks 25 captured native
`OnlineCircuit.step` prefixes in independent receipt modules. It retains all
30 named proofs and nine false-claim controls. Each receipt equates the defined
`Carried` projection and the entire structurally encoded JSON observation with
the captured values. The projection includes the current branch and clocks,
node tables, frontier, selected entry and realization, preference, archive
count, cumulative work and verification work, and branch names. Snapshots expose
additional archived evidence and branch definitions through the complete
observation. These claims do not equate every internal `Session` field on every
request.

The expensive complete receipt reductions use ordinary-kernel `decide +kernel`.
The special binary-family derivation retains its decoder and startup bridges,
general reduction theorems, concrete realization and complete final observation
equality. Only the reduction tactic changes; no field, prefix, proposition or
negative control is removed.

The common module, each receipt module and the final import aggregator pass
through the same strict runner used for incremental certificates. Expected
proof names are independently derived from the receipt family, then compared
with both the generated source census and the complete axiom printouts. The
aggregator must contain no new declarations or audit output. All nine negative
controls must produce ordinary exit code 1, empty stderr and exactly one
logical-false diagnostic within their intended theorem. A signal, timeout or
unrelated diagnostic is a failed check, with the case, module, command and
process outcome retained in the diagnostic.

### Retained circuit validation observations

A full local gate at `5371511e2ecfb86b470bf154896e38f57d8958b8` stopped at
`CircuitAccepted_011.lean` (`witness-11`) after 22 completed checks. Its old
circuit diagnostic omitted the compiler return code and contained no compiler
output, so the underlying process failure remains unattributed. An isolated
reproduction of the exact original source subsequently passed with exit code 0
and the original axiom set. It did not reproduce a signal or timeout.

| Retained run | Outcome | Observed elapsed seconds |
| --- | --- | ---: |
| Original isolated `witness-11` compiler | PASS; exact original source | 190.944 |
| Revised isolated `witness-11` shared runner | PASS; same proposition and axiom set | 11.530 |
| Revised complete production circuit campaign | PASS; both native runs, 25 receipts, 30 audited proofs, nine logical rejections and both output controls | 204.247 |

The original and revised source bundles are byte-identical after normalizing
only `decide +kernel` to `decide`. The report changes only the accepted source
hash, from `ed2c5bb6dafb774c81758239a5a01af8221c19d96fcd1f3dde918f719087e199`
to `4ff6b40e6ed41b4580ea8397cd91a6c5afab986366ba3aec57c9ce104afb8362`.
All 30 axiom maps, case identities, native bytes and negative claims remain
unchanged. Every compiler invocation retained its existing 240-second timeout
and warnings-as-errors setting.

The [retained comparison log](measurements/circuit-kernel-comparison.log)
contains the rejected-run identity, exact commands, sources' hashes, complete
compiler outputs, import-source manifest and measurements. The isolated timing
boundaries differ: the original times subprocess execution, while the revised
runner also includes source and output auditing. The complete run's child RSS
maximum was 1,761,852 KiB across input derivation, native runs and compiler
children. These observations establish successful concrete checks; they do not
establish the cause of the earlier failure or a universal speed or memory bound.

The complete cold gate for this source subsequently passed in both hosted runs,
including all 28 mandatory commands. The exact receipts and the separately
recorded local infrastructure interruption are described in
[VALIDATION.md](VALIDATION.md#recorded-qualification).

## Reconstruction, cumulative work, and exponential size

`checkpoint_replay` proves future mixed-event equivalence after rebuilding a
valid concrete map from retained current rows. Equality is extensional: active
rows and all support counts agree, regardless of hash-bucket layout. Past
provenance is not a premise. A different mechanism that reconstructs the same
current semantic input can discharge the same requirement.

For pure append growth, each unordered pair is introduced exactly once, giving
`m(m-1)/2` pairs cumulatively. Removing and restoring a row can legitimately
evaluate its incident pairs again. Counters distinguish these cumulative
evaluations from current storage. They do not count all validation, lookup,
copying, rendering, compilation or serialization work.

The independent exponential construction remains an actual HMA family:
`2k` axes, `2k+1` distinct rows and exactly `2^k` highest minimal vectors.
The explicit subset renderer emits `2^n` subsets. Incremental maintenance does
not erase these output costs or establish a universal wall-time speedup.

## Running and reviewing

Run the complete gate with `LEAN=lean sh proof/check.sh`. It cold-compiles and
audits all modules, preserves the original 58 proofs and exact axiom states,
runs the original definition checker, executes the proved backend, checks
kernel certificates, and runs the incremental engine merged on main.

The executable backend can also run a single instance or an ordered campaign.
It cold-builds its dependency closure automatically; `--lean-dir` optionally
uses a separately cold-built module directory:

```sh
LEAN=lean python3 solver/certified.py solver/instances/arena.json
LEAN=lean python3 solver/certified.py campaign.json --campaign
LEAN=lean python3 solver/certificate_check.py --emit-dir /tmp/hma-certificate-sources
```

The compiled program runs twice in independent processes and its complete
output must agree byte for byte. The campaign gate covers X/D/E, the arena,
mixed behavior/edge updates, schema changes and the exponential controls.
Selected checkpoints are rebuilt inside the Lean execution and their suffix
receipts must agree. The existing Python gate still reconstructs every tested
checkpoint and checks every future suffix independently against HMA.

The source/campaign execution digests and per-prefix results are recorded in
[`results/certified.json`](results/certified.json); concrete certificate results
are recorded in [`results/certificates.json`](results/certificates.json).
The certificate gate covers 7 campaigns and 53 prefixes, retaining all 106
main validity/outcome proofs and auditing all 555 generated named theorems.
It generates no closed kernel theorem for the full
arena result: arena evidence is execution of the proved backend plus the
independent original-definition checker. The complete cold receipt is
[`proof/CHECK.log`](../proof/CHECK.log). The final gate also rejects any change
to its input files during validation.

## Remaining boundaries

The universal theorems concern the actual Lean pure functions and their stated
finite-input premises. Python execution and byte encoding remain checked
implementations. The older `certified.py` command compiles a supplied finite
campaign ahead of execution, including its input tables. Its state-storage
theorem does not bound that whole generated binary or Python staging process
by current-state size. The additional fixed executable in
[PARAMETRIC-REASONING.md](PARAMETRIC-REASONING.md) accepts online requests after
compilation and carries the same certified current state without receiving
future campaign inputs. Arena output is
evidence for the pinned executable model and
specified instance, not physical-world or all-seed validity. Reconstruction
does not authenticate invented measurements or recover discarded historical
prefixes. The ordered adapter does not implement distributed merge, permanent
identity tombstones, durable storage or crash recovery. A separate variation
composition API is still outside SPEC section 7's solver output contract.
There is no general theorem that every schema-compatible reconciliation is
accepted; every accepted Lean output is certified, and `solve` is total for
its stated finite-input premises. General delivery fencing is established by
the Session proofs and runtime checks. The certificate gate's stale-sequence
attack separately checks rejection of a false closed sequence assertion.
