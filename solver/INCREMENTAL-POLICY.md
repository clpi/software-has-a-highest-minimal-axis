# Incremental policy synthesis across semantic revisions

The `program` lane supports repair of complete goal-feasible policy catalogues
after changes to a guarded program, planning horizon, or actual execution state.
It retains exact subproblem evidence across revisions and repairs the ordered
dominance table from an independent archive of profile comparisons.

The central correctness statements are equalities with the existing fresh
definitions: ordered policy trees equal `AdaptiveFrontier.enumerate`, the
scored goal-feasible catalogue equals `GoalFrontier.catalogue`, and the repaired
comparison table equals `ParametricPareto.build`. Every existing preference
selector therefore returns the same result it would return after a fresh solve.

## Runtime protocol

Start a guarded program using the ordinary `program` protocol. Enable repair
using the current sequence and epoch:

```json
{"op":"incremental","seq":1,"epoch":0}
```

Activation preserves the program, control/register state, horizon, incurred
resource ledger, and existing cumulative execution counters. It clears any
old preparation or retained policy, creates empty repair archives, and advances
both clocks. It can be performed once per session. Before activation, legacy
operations and schema-1 snapshots without a `kind` field delegate to the
previous implementation with unchanged output bytes. The new snapshot-tag
dispatcher can produce different refusal messages for requests containing an
invalid `kind` field.

The normal `prepare`, `frontier`, `tick`, `continue`, `replan`, `inspect`, and
`snapshot` operations remain available. Revision adds this request form:

```json
{"op":"revise","seq":2,"epoch":1,"program":{"dimensions":1,"modes":["additive"],"owner":{"const":0},"goal":{"true":true},"instructions":[]}}
```

`revise` accepts a valid guarded program with the same resource dimensions and
accumulation modes. It preserves the actual control/register state, incurred
resources, and current horizon. It retains both archives, clears preparation
and retention, and advances both clocks. The next `prepare` computes the new
problem using those archives. No arbitrary replacement state or initial credit
is accepted. Unsupported resource-schema changes are rejected atomically.
This schema check fixes the coordinate count and additive/peak modes. The
format has no physical-unit metadata; preserving a coordinate's external
meaning remains an obligation of the model provider.

Revision changes the planning contract. It does not prove that the new program
has the same behavior or completion goal as the old one. The old commitment is
invalidated; new guarantees are established for the revised semantics. A
contract-preserving optimization still needs its refinement or semantic adapter
proof, as described in [PROGRAM-REASONING.md](PROGRAM-REASONING.md).

## Subproblem evidence

A subproblem is identified by its remaining horizon and complete state. Its
local signature records either the terminal resource profile and goal result,
or the ordered action menu with each outcome's child-version references.
Those references are obtained by visiting the actual successor states under
the current semantics. Altering an action, outcome, successor, guard, resource
charge, or goal can therefore change the required child or local signature.

Each archive row contains the key, local signature, and ordered list of scored
policy trees. A score includes both the complete resource profile and universal
terminal-goal feasibility. Every child reference is to a strictly older row.
The archive invariant derives a row's payload by the local compositional
evaluator applied to those referenced children. The initial archive is empty;
the implemented append operation establishes the invariant for each new row.

Repair visits the required finite dependency tree. It searches for an exact
key/signature match only after obtaining the current child references. On a
hit, it reuses the stored policy trees, profiles, and goal results. On a miss,
it evaluates the local Cartesian products and appends the computed row.
Complete old program equality is not required: an edit outside the bounded
semantic footprint can reuse all payloads. A changed deep successor must be
repaired even if the root's immediate action names are unchanged.

The archive is append-only, so returning to an earlier semantic problem can
recover its prior versions. This property is scoped to the exact state and
remaining horizon: preserving only action names or a numeric policy ID would
not justify reuse. New state types do not need a finite global carrier. The
generic algorithm requires decidable equality and finite local menus, with a
finite horizon ensuring termination.
The catalogue/selection bridge also uses the original default-action instance.
Resource coordinates in this repair interface are natural numbers.

These signatures follow the terminal-resource semantics of
`AdaptiveFrontier` and `GoalFrontier`. They do not inspect the separate
`OptimalController.Model.cost` stage-cost field, because those frontiers take
maxima of terminal coordinates. The guarded interpreter charges each transition
into the accumulated state; a charge edit therefore changes the corresponding
successor/terminal observations. The repair theorem is not a theorem about an
unrelated stage-plus-terminal objective.

## Pareto comparison evidence

The dominance archive uses the exact key
`(objective axes, left resource profile, right resource profile)`.
Policy IDs are excluded because the existing strict dominance predicate depends
only on the profiles. This permits reuse after enumeration IDs shift, as well
as reuse between distinct policy identities with equal profiles. The complete
current catalogue still retains those distinct identities.

Each successful miss computes the actual strict dominance predicate and appends
its Boolean result. Hits reuse the prior value. The current ordered table is
assembled with current policy identities and is proved equal to a fresh table.
Changing or removing points does not delete historical comparisons. No stale
comparison with a different resource profile or objective-axis list is reused.

For `[0,5]`, `[3,3]`, `[5,0]`, `[3,3]`, a cold four-identity table needs nine
unique profile comparisons; seven of its sixteen cells reuse earlier values
within the same construction. Renaming all identities requires zero new
comparisons. Changing only the final profile to `[2,4]` computes seven new
comparisons and reuses nine. These are executable Lean proofs in
[IncrementalDominance.lean](../proof/IncrementalDominance.lean).

## Counters and computational limits

Incremental observations expose `incremental.cumulative_work` and
`incremental.new_work`:

| Counter | Precisely counted operation |
|---|---|
| `cache_probes` | Archive entries inspected for exact subproblem key/signature agreement |
| `local_checks` | Subproblem visits, including cache hits and repeated shared-child visits |
| `reused_subproblems` | Visits whose scored policy payload came from an existing row |
| `recomputed_subproblems` | Newly evaluated and appended local policy payloads |
| `produced_policies` | Scored policy roots produced across newly evaluated subproblems |
| `dominance_probes` | Profile-comparison archive entries inspected |
| `reused_dominance_cells` | Current cells whose Boolean value was reused |
| `computed_dominance_cells` | New strict-dominance evaluations appended to the archive |

Search returns the value and probe count in one traversal. There is no separate
archive scan solely to manufacture a work count. Key comparisons themselves
may inspect long structures; a probe is not a constant-time CPU instruction.

A repeated `prepare` with an already-current prepared object reuses it directly.
A no-op `revise` invalidates that object, so its next preparation actually checks
the dependencies; successful payload reuse does not mean zero traversal work.
The generic recursion can revisit a shared child and counts those visits.

The original `materialized_policy_roots` counter adds root policies only when
the root version is new; `dominance_cells` adds newly evaluated values. These
incremental meanings are separate from the legacy protocol's cold materialized
cell count. The complete ordered table still has the square of the feasible
catalogue size, regardless of how many Boolean evaluations are reused.

The method does not avoid explicit policy output size, comparison-table storage,
archive search, serialization, or the doubly exponential policy family already
proved in `PolicySpace`. It establishes exact reuse and exact results, rather
than a universal optimal implementation time or memory bound.

## Continuation and reconstruction

Selection and execution use the unchanged proof-carrying `OnlineProgram`
preparation/selection types. Their source equalities are obtained from the
repair theorems, not from a second informal policy interpretation. The actual
interpreter, mandatory observed-state/charge checks, universal completion goal,
and retained original resource bounds therefore remain in force.

Ordinary accepted execution clears the preparation/root marker and retains the
selected continuation. Both evidence archives remain available for later
preparation at the new state and horizon. Explicit revision or replanning
abandons the old continuation before selecting a new one.

Incremental snapshots use schema 2 with the explicit `kind` tag
`"incremental-program"` and replay accepted mutating requests,
including activation, revision, preparation, and observed execution. Restoration
reconstructs the complete current state, both archives, work counters, clocks,
and any retained commitment. It does not accept caller-supplied proof fields or
cached results. Legacy schema-1 snapshots continue through the original path.
An untagged schema-2 object retains the old unknown-schema refusal; the new
format cannot silently reinterpret a previously invalid legacy snapshot.

Replay recomputes work. Returned semantic counters describe the reconstructed
session; they do not claim restoration was free or authenticate external
observations.

## Evidence and scope

[SESSION-GUARANTEES.md](SESSION-GUARANTEES.md) gives the complete request-history
proofs. `IncrementalProgramSession.every_trace_reconstructs` proves full replay
for every finite mixed request trace from no session;
`every_trace_root_supported` connects each reached marked root to the current
fresh table; `every_later_trace_retains_evidence` preserves historical payloads
and support through arbitrary later requests. The retained continuation theorem
preserves the original selected bound through continuation, read-only and
snapshot sequences. Explicit revision or replanning starts a new commitment.

The proof chain is explicit:

| Module | Established result |
|---|---|
| `IncrementalPolicy` | Repair's ordered trees, full scores and goal-feasible catalogue equal the original fresh definitions; exact frontier and preference results follow |
| `IncrementalPolicyReuse` | Warm reuse survives later archive appends; unchanged bounded semantic footprints reuse prior versions; archive growth equals recomputed nodes and stored payload growth equals produced policies |
| `IncrementalPolicyEvidence` | Actual child-version lists instantiate the pinned `HypergraphIncremental.Hypergraph`; every stored version has all-premise support, append preserves it, and repaired catalogue equality is packaged with canonical support |
| `IncrementalDominance` | Repaired ordered tables equal fresh construction; repeat queries need no new comparisons; append-only storage growth equals actual comparator misses |
| `IncrementalProgramRuntime` and its proof module | Runtime frames, new preparation source equalities, optimum selection, observed execution, retained guarantees, legacy delegation and tagged reconstruction |
| `IncrementalProgramSession` | Every finite mixed-request trace reconstructs; marked roots link to current fresh preparations; arbitrary later requests retain historical evidence; continuation traces retain the original selected bound |

Hypergraph support records how a stored payload was constructed. Its validity
for the current model additionally comes from the local signature checks and
the repair-to-fresh equality. Historical support alone cannot certify a stale
payload for new semantics.

`policy_repair_check.py` is part of the mandatory cold gate. It compares the
actual native runtime with a fresh exhaustive policy oracle and an independent
archive/work interpreter. Complete captured prefixes are reduced by the ordinary
Lean kernel, including output JSON and hidden caches, signatures, child versions,
payloads, preparations, retained bounds, and accepted replay recipes. Negative
claims must fail logically; unrelated compiler/import failures fail the gate.
Two complete native runs must agree byte for byte.

The generic proofs apply across model revisions under the declared interfaces.
The guarded-program and funded-system frontends share the recursive repair
engine. The systems path repairs complete resource preparations and offers
explicit scalar preparation; ordinary unprepared scalar queries retain their
Bellman calculation. See [SYSTEMS-REPAIR.md](SYSTEMS-REPAIR.md) for the keyed
bridge, sequence-preserving warm reuse and exact accounting. The repair does not discover
missing alternatives, prove arbitrary edits preserve the old task, authenticate
measurements, or establish infinite-horizon or all-systems performance dominance.
