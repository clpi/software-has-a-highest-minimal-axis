# Stateful adaptive planning, exact repair, and retained policies

The `systems` lane combines three executable mechanisms: exact incremental
comparison of finite machines, extraction of checked explanations for rejected
state pairs, and joint planning over live implementation changes and execution
steps. A decision carries the actual current machine state, the accumulated
resources, the original baseline correspondence, and a remaining **total**
migration budget. It does not restart each implementation from a free initial
state.

This document covers the adaptive extension implemented by
[OnlineAdaptive.lean](../proof/OnlineAdaptive.lean). The underlying machine,
workload, and independent capability-portfolio interfaces are described in
[SYSTEMS-REASONING.md](SYSTEMS-REASONING.md). The
[program lane](PROGRAM-REASONING.md) supplies a separate guarded-register
interpreter over unbounded natural-number states and explicit completion goals.
These interfaces share the policy and Pareto kernels; their input contracts
and guarantees remain distinct.

## Run a complete funded migration schedule

Use the pinned Lean toolchain and the repository driver:

```sh
python3 solver/reasoning.py systems < adaptive.jsonl
```

The driver compiles a fixed program and feeds requests at runtime. A previously
built binary can be supplied with `--binary`; no campaign or future request
sequence is part of compilation.

Save the following as `adaptive.jsonl`. The one-state baseline charges ten
units per execution. Candidate 0 charges four with no migration fee.
Candidate 1 charges one but requires a two-unit migration fee. The session
permits two migrations in total and plans two execution rounds.

```jsonl
{"op":"start","context":{"scope":"funded-adaptation","labels":["work"],"actors":["system","environment"],"metrics":[{"name":"units","unit":"declared","peak":false}]},"model":{"observations":[0],"owners":[0],"edges":[{"source":0,"label":0,"cost":[10],"target":0}]},"state":0,"horizon":2,"weights":[1]}
{"op":"adapt","seq":1,"epoch":0,"catalogue":[{"model":{"observations":[0],"owners":[0],"edges":[{"source":0,"label":0,"cost":[4],"target":0}]},"state":0,"overhead":[0]},{"model":{"observations":[0],"owners":[0],"edges":[{"source":0,"label":0,"cost":[1],"target":0}]},"state":0,"overhead":[2]}],"migration_budget":2}
{"op":"comparison_start","seq":2,"epoch":0,"before":{"observations":[0],"owners":[0],"edges":[{"source":0,"label":0,"cost":[10],"target":0}]},"after":{"observations":[0],"owners":[0],"edges":[{"source":0,"label":0,"cost":[11],"target":0}]},"cost_mode":true}
{"op":"explain","seq":3,"epoch":0,"pair":[0,0]}
{"op":"comparison_edit","seq":4,"epoch":0,"before":{"observations":[0],"owners":[0],"edges":[{"source":0,"label":0,"cost":[10],"target":0}]},"after":{"observations":[0],"owners":[0],"edges":[{"source":0,"label":0,"cost":[4],"target":0}]},"cost_mode":true}
{"op":"explain","seq":5,"epoch":0,"pair":[0,0]}
{"op":"joint_plan","seq":6,"epoch":0}
{"op":"frontier_prepare","seq":6,"epoch":0}
{"op":"joint_frontier","seq":7,"epoch":0,"preference":{"kind":"linear","weights":[1]}}
{"op":"joint_frontier_tick","seq":7,"epoch":0,"preference":{"kind":"linear","weights":[1]},"outcome":0}
{"op":"joint_continue","seq":9,"epoch":1,"outcome":0}
{"op":"snapshot","seq":11,"epoch":2}
```

The first comparison rejects `(0,0)`: eleven is not bounded by ten.
Its explanation contains a checked refutation. Editing the candidate charge
to four restores the pair, and the next explanation reports acceptance rather
than a verified rejection. These comparison requests do not replace the active
machine.

The selected joint policy first migrates to candidate 0 and executes, producing
actual cost four and baseline cost ten. It then pays the two-unit fee, migrates
to candidate 1, and executes again. Final actual cost is seven; the matched
baseline cost is twenty. Both migrations are charged against the same budget,
which ends at zero. The two-unit fee is initially unfunded, so directly taking
candidate 1 at the first round is rejected. With a total migration budget of one,
the optimum for this example is eight.

These numerical results also appear as ordinary-kernel executable controls in
[AdaptiveSystem.lean](../proof/AdaptiveSystem.lean). The documented example
does not claim a physical timing result: the numbers are exact declared charges
of its transition models.

## Input and state contract

A machine contains observations, owners, and an ordered edge list. Each edge
has a source state, visible label, natural-number cost vector, and target state.
The context supplies the alphabet, actor names, metric names and units, and
whether each coordinate is additive or peak. The public decoder checks all
indices, vector widths, and duplicate edge records.

Owner zero gives the controller a choice of outgoing edges. A nonzero owner
puts all outgoing edges under an adversarial outcome choice. Equality of owner
values remains part of machine comparison. This abstraction gives robust
guarantees over admitted outcomes; it does not model outcome probabilities or
infer a real system's scheduler.

A migration candidate contains a complete machine, an explicit destination
state, and an overhead vector. Different candidates may use the same machine
with different destination states or fees. Catalogue order defines route IDs.
A candidate's presence does not certify that it can be reached: every proposed
hop must pass the actual live migration guards at the state where it is used.

The carried core retains both the active state and its current reference state
in the original baseline. Its actual and reference resource totals survive
execution, migration, parameter changes, and reconstruction. Additive metrics
sum execution and fee events; peak metrics take their maximum. Already incurred
resources are included when evaluating future decisions.

`adapt` grants a migration budget once. Repeating it in an adapted session is
an error. `catalogue` can replace the available candidates, but cannot replenish
the budget. Direct legacy `migrate` requests also consume the same remaining
budget after adaptation. A new session is a new planning problem, rather than
a continuation with an erased history.

## The actual joint decision space

For remaining budget $b$ and $k$ catalogue entries,
`AdaptiveSystem.routes` enumerates every ID sequence of length at most $b$,
including the empty sequence and repeated IDs. There are
$\sum_{i=0}^{b} k^i$ syntactic routes. The interpreter attempts each route
through `follow`, which calls the existing `OnlineSystems.migrate` at every
hop. Failed routes do not enter the action menu.

For every successful route, the menu contains each available execution action
at the destination. An action therefore includes the full route and its
execution choice. The outcome list retains the actual destination edges,
including every environmental alternative. The finite contingent-policy
enumerator recursively branches on these outcomes, using each successor's
remaining budget, state, savings, and accumulated costs.

The horizon counts execution rounds. A round can contain several paid,
budgeted migrations followed by one execution. If the destination has no
outgoing edge, the explicit `null` move denotes terminal padding; it leaves the
semantic state unchanged while consuming one horizon round. A live state cannot
choose a free halt. At horizon zero, the policy ends without another execution.

The adaptive interface has no task-goal predicate. It optimizes the declared
number of rounds under the machine's enabled choices. A self-loop can therefore
be a legitimate selected execution if the supplied model permits it. Use the
program lane's all-outcome terminal goal when completion of particular work
must constrain the policy space.

The proofs make the connection to executable admission explicit:

- `schedules_complete` covers exactly every bounded catalogue-ID route;
  `successful_schedule_complete` shows that successful interpretation cannot
  hide an additional route outside that enumeration.
- `actions_exact` connects the action list to successful routes and destination
  execution menus.
- `commit_total` and `next_commit` prove that every listed action/outcome
  commits through the actual interpreter. The total model's fallback state is
  unreachable on admitted choices.
- `commit_chain` connects successful rounds to real migration and execution
  steps, and `runs_reference` carries their cumulative baseline obligation
  across any finite accepted history.
- `runs_budget` proves that final remaining budget plus all route lengths
  equals the originally supplied remaining budget.

Optimality is consequently over complete guarded routes and contingent
execution schedules in this declared catalogue, horizon, and budget. An
unlisted implementation or a migration rejected by these guards is outside
that feasible space.

## Strict migration and the baseline obligation

The current migration criterion is deliberately precise. It requires a
cost-improvement correspondence from the **current active state** to the
proposed destination and another from the **current baseline reference state**
to that destination. Both are observation-and-owner-preserving two-way
transition correspondences, with the proposed charge bounded coordinatewise
by its matching predecessor charge. Labels and successor correspondence must
be preserved in both directions.

The fee is then composed with the already accumulated actual resources and
must fit inside the already accumulated baseline resources. Future possible
savings cannot pay an immediately due fee. Successful execution chooses a
matching baseline edge and extends both resource histories. The original
baseline machine is retained throughout.

This rule can reject a switch that trades one performance axis for another
even if the destination remains safe against the original baseline. A looser
baseline-safe migration operation, permitting such a tradeoff against the
current implementation, is not implemented. Pareto completeness is relative to
the strict admitted migration space.

The all-length machine relation and cumulative execution theorems are separate
from planning depth. A successful comparison supplies path correspondence for
every finite trace length. The planner still optimizes only the requested finite
horizon. Strong bisimulation-style correspondence is sufficient for the stated
behavior preservation; rejection is not a general decision procedure for weak
or nondeterministic trace-language equivalence.

## Two objectives, two public planning paths

The scalar path uses `joint_plan` and `joint_tick`. For nonnegative weights
$w$, it minimizes

$
\min_\pi\;\max_{\rho\in\mathrm{Exec}(\pi)}
  \sum_i w_i\,C_i(\rho),
$

where $C(\rho)$ is the final accumulated resource vector, including inherited
costs and migration fees. `value_all_policies`, `optimum_attained`, and the
selected-outcome bound connect the executable Bellman choice to every admitted
finite contingent policy. Fixed ordering makes ties deterministic.
`joint_plan` is read-only; `joint_tick` takes an outcome index and commits the
selected round. Each call currently recomputes this scalar search.

The Pareto path first computes, for every complete contingent policy,

$
P_i(\pi)=\max_{\rho\in\mathrm{Exec}(\pi)} C_i(\rho).
$

It retains every nondominated identity under coordinatewise minimization,
including distinct policies with equal profiles. The profile is a robust
envelope. Its different coordinates may be attained on different executions.

A weighted query on this frontier minimizes $\sum_i w_iP_i(\pi)$, which can
differ from the scalar objective above. For example, environmental outcomes
$(0,10)$ and $(10,0)$ have worst weighted cost ten under weights $(1,1)$,
but their robust profile has weighted cost twenty. A policy with only outcome
$(6,6)$ reverses that ordering. The interface reports which profile scope it
uses.

`AdaptiveFrontier.enumerate_complete` covers every admitted policy through its
finite reachable tree representation; `catalogue_complete` identifies its
actual terminal profile. The frontier is computed from that complete
catalogue. Linear preferences select supported optima, while the aspiration
family also reaches unsupported frontier points. The identity reachability
theorems preserve ties rather than silently identifying equal-profile
implementations. IDs are local to the fixed enumeration and its source state. A linear preference
has the shape `{"kind":"linear","weights":[1,0]}`. An aspiration preference has
the shape `{"kind":"aspiration","target":[7,4],"scales":[1,1],"preferred":0}`:
target and scale vectors must match the metric width, and `preferred` supplies
an identity tie preference. These two-coordinate shapes illustrate the schema;
the one-coordinate example above uses one-element vectors.

## Prepared queries and retained execution

The preparation and continuation protocol is:

| Operation | Effect |
| --- | --- |
| `frontier_prepare` | Enumerate complete policy trees; calculate all profiles and comparison cells; retain the exact source state; clear any old retained selection |
| `joint_frontier` | Query the retained table using a linear or aspiration preference; return frontier, selected identity, and its actual tree |
| `joint_frontier_tick` | Select from that table and commit the requested admitted outcome of its first round |
| `joint_continue` | Follow the retained conditional child for an admitted outcome and commit that actual round |

Repeated `joint_frontier` queries can vary preference without reenumbering
policies or rebuilding their profiles or pair comparisons. They still perform
parameter evaluation, table lookup, frontier selection, tree access, and JSON
construction. They are not zero-CPU operations.

A prepared object contains the full source core, remaining migration budget,
catalogue, and horizon. The runtime compares every one of those components
before using it. This includes clocks, caches, and other carried fields, rather
than only the visible machine state. A selection carries the same source fence,
its actual conditional tree, and its original selected profile.

After a committed outcome, the retained child is proved to belong to the
successor's policy enumeration. Every later terminal execution of that child
remains bounded by the **original** selected profile. This avoids a subtle
error: repeatedly selecting a fresh policy after each observation can abandon
a previously promised coordinatewise bound, even when each new selection is
locally optimal.

The continuation guarantee applies while following that retained selection.
A successful unrelated mutation invalidates both prepared and retained
objects. This includes `parameters`, `catalogue`, comparison/explanation
requests, legacy execution, and direct migration. Fresh `frontier_prepare`
also deliberately clears a retained selection. These operations preserve the
core's original baseline obligation, but do not promise the old selection's
tighter profile. Read-only queries and snapshots preserve the objects.
Rejected requests preserve the entire session.

## Exact incremental comparison and append-only evidence

`comparison_start` and `comparison_edit` take the full new `before`,
`after`, and Boolean `cost_mode`. The edit operation requires a current
comparison. These operations compare machine pairs; they do not change the live
implementation or silently grant migration.

[IncrementalSystem.lean](../proof/IncrementalSystem.lean) derives the canonical
refutation hypergraph from each semantic problem. Vertices are state pairs;
roots encode observation/owner mismatches; all-premise rules encode failure to
match a transition. The update computes changes to the carrier, roots, and
rules, then the downstream dependency cone across the old and new graphs.
Outside that cone, the original pinned hypergraph theorem justifies reuse.
Inside it, compatible pairs are reset and refined again.

`repair_correct` proves exact ordered-list equality with a cold
`FiniteSystem.solve` for the new problem. The repair is not merely a
deletion-only filter: added matching edges can restore previously rejected
pairs. Both positive and negative changes are covered. The algorithm still
constructs and examines dependency data; a small repaired region does not
imply that all processing was local.

The session stores complete typed comparison states in an append-only archive.
An exact earlier problem can be reused after intervening edits or a branch
revisit. Equality includes both complete machine records and cost mode within
the unchanged session context. A hit reuses the certified relation; it does
not run the cold solver or dependency repair.

`explain` uses [RefutationExtraction.lean](../proof/RefutationExtraction.lean)
to generate an ordered witness sequence for the current problem. Each emitted
row is a genuine root or rule, and every rule premise must already be known.
`extract_replays` proves generated rows replay successfully;
`extract_verified` connects their verification to actual rejection. A bounded
rejected pair therefore has a generated finite explanation, including
empty-premise transition failures. A rootless circular argument cannot create
a rejection.

Extraction results are cached by the complete problem. Querying another pair
can reuse the same result; verification still scans its rows. The runtime
checks that acceptance and verified rejection disagree exactly, and fails if
the generated result disagrees with the proved relation.

Append-only storage refers to retained, scoped evidence. It does not assert
that rejection stays true after arbitrary model edits. An added matching
transition can invalidate an old refutation. Old rows remain evidence for
their original problem, not certificates for a changed one.

## Clocks, rejection, and reconstruction

After `start`, each request supplies the returned `next_seq` and `epoch`.
A joint committed round advances sequence by its route length plus one, and
epoch by its route length. Every actual migration advances epoch; the execution
round decreases horizon once. Administrative mutations normally advance
sequence once. Read-only requests leave clocks unchanged. In a round with two
migrations, advancing sequence three times is intentional.

The JSON loop changes its stored session only after a successful pure
transition. Invalid indices, stale clocks, malformed vectors, infeasible
migration routes, unavailable outcomes, and stale prepared sources therefore
reject without partial state or budget changes.

Legacy sessions retain snapshot schema 1. Adapted sessions use schema 3,
containing the ordered recipe of accepted mutations. Schema 2 remains rejected.
`restore` requires a fresh process/session, replays the recipe through the
actual dispatcher, and reconstructs comparison archives, extracted evidence,
prepared trees, retained continuations, counters, and clocks. Read-only,
snapshot, and nested restore requests cannot appear in the mutation recipe.

Reconstruction is computational work. Replayed counters describe the
reconstructed logical history; they do not imply that restoring used no CPU.
The schema is a reconstruction contract, not a promise to preserve every
incidental log. A caller must retain enough accepted inputs to replay the
state whose guarantees it wants to carry forward.

## What the counters and validation establish

Adaptive work reports separate cold runs, repair runs, exact-key probes,
problem equality tests, delta membership tests, dependency-row tests,
compatibility pair checks, refinement rounds, extraction runs/row tests,
witness verification rows, frontier preparations, policy roots, and dominance
cells. The underlying core separately reports committed comparison, workload,
and portfolio work.

These are counts of named source operations. They exclude many costs:
list equality can inspect substantial data; one compatibility check can scan
many transitions; complete witness construction, memory allocation, scalar
search, speculative migration checks, serialization, and I/O have additional
costs. Speculative planner branches do not add their private core counters to
the live session. Zero new reported comparisons on a prepared query is a
specific reuse claim, not an end-to-end speed or memory claim.

The gate combines independent Python execution with ordinary-kernel checks of
captured native replies and carried state. Kernel receipts must include hidden
prepared trees, table cells, source cores, retained trees, and original bounds,
as well as the complete emitted JSON. A matching second informal
implementation alone would not establish agreement with these definitions.
False-claim controls must fail for the false proposition they assert, and
two independent complete runs must agree byte for byte. Fresh reconstruction
and suffix replay exercise the persistent-state contract. Published gate
results, counts, and pins belong in [VALIDATION.md](VALIDATION.md); this document
does not substitute a prior run for validation of changed sources.

## Coverage and remaining limits

The original HMA solver contract and its X/D/E/arena checks remain inherited
from the repository. The original Python solver is an implementation checked
against the proved HMA definitions at the validated pin, not a universal
correctness theorem about arbitrary Python execution. The original 58
theorems and their principle state remain a separate regression gate.

The new generic policy/frontier layer quantifies over arbitrary state and
action types with finite runtime menus and a chosen finite horizon. The native
adaptive adapter instantiates it with explicit finite machines and the actual
migration/execution interpreter. The guarded-program adapter expands the
executable state family without requiring a global finite state table.
Application to another semantics still requires a proved adapter and faithful
resource interpretation.

The implementation does not establish:

- Global superiority over all real implementations, hardware, workloads, or
  performance capabilities; catalogue completeness is declared, not discovered.
- Authenticated measurements from running external systems. Adaptive outcomes
  select declared model edges; they are not a telemetry attestation.
- Infinite-horizon optimal control, stochastic expectations, fairness, weak
  equivalence, or complete nondeterministic trace-language equivalence.
- A migration that relaxes current-to-new cost refinement while retaining only
  original-baseline safety.
- Unconditional reuse of the current preparation or selected continuation after
  unrelated model, horizon, catalogue, or live-state mutations. These invalidate
  the current objects while retaining the policy and dominance archives for
  explicit `frontier_prepare` or `scalar_prepare`. Historical repair checks the
  current dependencies before reusing archived results; consecutive current
  preparations use the proved sequence-only transport. See
  [SYSTEMS-REPAIR.md](SYSTEMS-REPAIR.md) for that implemented repair lifecycle.
- A polynomial policy enumeration algorithm or a claimed cold scalar speedup.
  `scalar_prepare` supplies cached policies for `joint_plan` and `joint_tick`;
  unprepared scalar queries retain their Bellman computation. An accepted scalar
  tick clears its preparation, and no retained scalar continuation protocol is
  supplied.

Finite completeness has a real cost.
[PolicySpace.lean](../proof/PolicySpace.lean) proves the exact generic count:
each action contributes the product of its distinct outcomes' continuation
counts, and the full menu contributes the sum of those products. With unique
action menus, the emitted trees have no duplicates.

For a stationary one-state model with two actions and two outcomes, the same
source definitions satisfy $N(0)=1$ and $N(h+1)=2N(h)^2$. The kernel derives the
closed form $N(h)=2^{2^h-1}$, as well as the weaker bound $N(h)\geq 2^h$.
Giving every policy the same zero terminal profile makes the actual frontier
equal the entire catalogue: all $N(h)$ distinct tree identities survive and
remain individually reachable by aspiration preference. The implemented
complete comparison table then has exactly $N(h)^2$ cells.

This is a parametric result about this enumerator, its explicit output, and
its identity-preserving frontier contract. It is not a wall-clock lower bound
for every representation or algorithm: symbolic sharing, compressed answers,
or a contract that returns only one policy have different output requirements.
Route enumeration additionally grows as the sum of catalogue-size powers up
to the total migration budget. Exact reuse avoids identified repeated work;
it does not remove the initial combinatorial space.
