# Incremental planning for funded finite systems

The adaptive `systems` lane uses the same scored-policy repair recursion as
the guarded `program` lane. `frontier_prepare` repairs the complete ordered
contingent-policy catalogue and Pareto comparisons. `scalar_prepare` explicitly
prepares scalar-scored policies in that archive. Existing unprepared scalar
queries retain their Bellman calculation, avoiding the cost of enumerating
every policy when the caller only needs one scalar action.

## Shared computation and current execution

`IncrementalPolicy.repairCoreBy` separates runtime states from cache keys. The
original program entry point is its identity-key specialization.
`IncrementalPolicyKeyed` proves equality to fresh ordered trees, scores and
goal-filtered catalogues for an arbitrary key projection. The projection needs
no injectivity or semantic-equivalence assumption.

A key narrows lookup; it does not establish applicability. A historical hit
also matches a freshly validated local signature. Leaves record current
terminal resources and goal feasibility. Internal signatures record dimensions,
ordered actions, every distinct admitted outcome, and the exact archived child
version. Children are checked before the parent. Stored payloads carry proofs
of their construction from those older child versions.

The systems key retains the declared context, current/reference node IDs,
current/reference accumulated resources and remaining migration budget. It
omits full transition tables, session clocks, evidence, history and counters.
Omitting full models enables reuse across edits outside the reached behavior;
the actual current models still determine every migration, action, outcome and
successor during validation. Constant-key cost and goal controls deliberately
force collisions to test this distinction.

`IncrementalSystemPolicy.prepare` constructs the existing
`AdaptiveFrontier.Prepared` from repaired trees and the existing
`IncrementalDominance` archive. Its complete ordered trees and comparison table
are proved equal to fresh construction. Selection and continuation retain the
funded-migration, reference-correspondence and resource-bound proofs. Cached
entries never substitute an old runtime `Core` for the live execution source.
The installed root is a bounded reference into the actual policy archive.

## Protocol and reuse

After the existing `start` and `adapt`, these mutating operations advance the
sequence once and leave the epoch unchanged:

```json
{"op":"frontier_prepare","seq":2,"epoch":0}
```

prepares the coordinatewise resource frontier for `joint_frontier`,
`joint_frontier_tick` and `joint_continue`.

```json
{"op":"scalar_prepare","seq":2,"epoch":0}
```

prepares the current scalar objective for `joint_plan` and `joint_tick`. The
scalar source must still match the live source, providers, horizon, budget and
weights. Unprepared scalar queries keep the existing Bellman path.

Preparation replaces the current preparation and retained selection. Archives
survive invalidation for later repair or rollback. Read-only requests do not
mutate caches or the accepted recipe; refused requests retain the prior
session. Existing schema-3 snapshots reconstruct the session by replaying
accepted mutations, including hidden cache entries and versions. They do not
accept caller-supplied proof payloads.

A consecutive repeated preparation takes a stronger path than historical
reuse. `AdaptiveSequence` proves that increasing only the sequence commutes
with migration, execution, action/outcome generation and successors. Policy
enumeration, resource profiles, complete Pareto tables and scalar samples are
unchanged. `advancePrepared` and `advanceScalar` transport the proved result
to the new sequence without policy traversal or cache searches.

Historical repair still validates reachable signatures after invalidation. It
can reuse every payload while performing local checks and archive probes.
The two cases are reported separately. Even the current-prepared path still
compares source objects and serializes responses and recipes; zero solver
traversal is not a claim of zero CPU work or constant-time whole-call cost.

## Scalar minimax preserves outcome correlation

Scalar minimax applies weights to each final outcome before maximizing over
outcomes. A Pareto resource profile instead takes a separate maximum for each
coordinate. Those operations do not commute.

With weights `[1,1]`, outcomes `[0,10]` and `[10,0]` have scalar worst value 10
and coordinate envelope `[10,10]`. A deterministic `[6,6]` policy has scalar
value 12 and envelope `[6,6]`. Scalar minimax chooses the former; weighting the
envelopes would choose the latter.

The scalar bridge uses a one-dimensional terminal objective within the same
repair engine: its terminal value is already the weighted resource sum.
`queryScalar_value` proves equality to the original `AdaptiveSystem.value`, and
`queryScalar_all_policies` establishes global finite-horizon minimax optimality.
It never uses a weighted coordinate envelope as a substitute objective.

`AdaptiveRuntimeProofs.scalar_query_root_minimax` also proves that extracting
the root action from a selected positive-horizon sample gives an admitted
action whose Bellman score is the minimum. The current-source guard identifies
the live Core, providers, weights, budget and horizon, and derives successful
packing of that state. `native_cached_joint_plan_correct` connects this result
to the complete JSON policy returned by the actual dispatcher branch.
`native_cached_joint_tick_correct` identifies the actual current-state commit,
successor, cleared scalar cache and lifetime-budget conservation for an accepted
cached tick. These are source-level runtime theorems; they do not verify the
native compiler or physical IO.

Explicit scalar preparation retains complete policy identities and can be
expensive. It enables prepared queries and revision reuse, not a claimed cold
scalar speedup. There is no new retained scalar continuation protocol.

## Exact work accounting

Each preparation returns `planning_repair`:

| Field | Meaning |
| --- | --- |
| `root_reused` | The selected version existed before this request. |
| `current_prepared_reused` | The sequence-transport fast path reused the current preparation. |
| `root_version` | Index of the bounded reference into the shared policy archive. |
| `policy_archive_entries` | Retained scored-policy versions. |
| `dominance_archive_entries` | Retained profile-comparison results. |
| `policy_work.probes` | Archive entries inspected. |
| `policy_work.local_checks` | Reached subproblems whose current signatures were validated. |
| `policy_work.reused` | Subproblems with matching stored signatures. |
| `policy_work.recomputed` | Newly constructed scored payloads. |
| `policy_work.produced_policies` | Samples in those newly constructed payloads. |
| `dominance_work.probes` | Comparison-cache entries inspected. |
| `dominance_work.reused` | Current cells supplied by existing comparisons. |
| `dominance_work.computed` | New profile comparisons evaluated. |

The older adaptive `preparations`, `policy_roots` and `dominance_cells` retain
logical result-size accounting. They do not count newly computed CPU work.
The new counters do not count every allocation, relation operation or machine
instruction either; local checks include current transition validation.

## Validation and limits

The mandatory `systems_repair_check.py` compares the native runtime with an
independent exhaustive policy interpreter and a separate archive/work oracle.
Cases cover direct warm reuse, historical validation, off-path edits and
rollback, changed catalogue ordering, mixed additive/peak resources, funded
multi-step migration, scalar outcome correlation, rejected transitions and
restored suffixes. Two complete native runs must match byte for byte.

Captured ordinary-kernel receipts check complete output and carried state,
including keys, signatures, child versions, cached samples, dominance entries,
bounded root indices, scalar source and reconstruction recipes. Nearby false
claims must fail for a logical reason; compiler or import failure does not
count as rejection evidence.

[results/systems-repair.json](results/systems-repair.json) records 13 scenario
groups and 157 responses in each of two byte-identical native runs. An additional
31 fixture responses supply nine complete carried-state kernel receipts and
18 logically false claims. The latter include admitting an invalidated retained
policy, admitting an unfunded migration with positive remaining allowance, and
admitting a stale sequence, alongside 15 cache, source, work and recipe mutations.
Accepted equalities use direct ordinary-kernel reduction of the full proposition;
refusal controls reuse those proved error receipts.

| Recorded case | Recomputed subproblems | New profile comparisons | Remaining validation work |
| --- | ---: | ---: | --- |
| Simple cold preparation | 3 | 1 | 3 local signature checks |
| Consecutive current preparation | 0 | 0 | No signature traversal or archive probes |
| Change one provider's reached cost | 5 | 8 | 6 local checks; 1 payload and 1 comparison reused |
| Restore that provider | 0 | 0 | 6 local checks; 9 current comparisons reused |
| Edit an unreachable model region | 0 | 0 | 6 local checks; execution retains the edited model |
| Restore horizon 2 after horizon 1 | 0 | 0 | 6 local checks; the original scalar root is restored |

The horizon-only case also queries before preparation at both horizons, checking
the Bellman fallback and exact tie behavior. The funded execution controls finish
at cost 7 with two lifetime migrations and cost 8 with one; neither execution
replenishes the allowance. These are results for the recorded finite instances.

These are finite-horizon guarantees over the declared model, resource meanings
and supplied providers. They do not infer missing alternatives, authenticate
physical measurements, or prove unrestricted trace equivalence or globally
minimal machine time. Complete policy output can be exponential and the
ordered comparison table quadratic. Generic repair and typed continuation
proofs apply to arbitrary inputs under their stated assumptions; concrete
dispatcher receipts are not a universal theorem over every systems session.
