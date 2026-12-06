# Machines, capability portfolios, and cumulative improvement

The `systems` lane generalizes the existing HMA, Pareto, policy, and hypergraph
machinery to explicit transition systems. It compares behavior, measures complete
finite workloads, synthesizes compatible cross-provider portfolios, and executes
finite-horizon decisions while retaining live state and accumulated resources.
Its implementation and proofs use the same definitions.

The model-level results quantify over arbitrary state, label, and resource types.
The executable adapter accepts finite machines and exact integer resource vectors.
Faithful extraction from an external system, discovery of its implementations,
and physical performance validation remain separate obligations.

## One semantic interface

`SystemSemantics.Machine S L C` is a relation `S → L → C → S → Prop`.
Neither `S` nor `L` must be finite. Deterministic, nondeterministic, and Mealy
adapters use this interface. `OwnedLabel` retains an actor with its visible event.

`Resource C` supplies a zero, associative composition, a preorder, and monotonicity
of composition. Commutativity is not required: the generic theorems preserve
execution order. The concrete adapter mixes additive and peak coordinates, such
as total operations and maximum live storage. Missing internal list coordinates
denote zero; the public decoder requires exact vector widths.

An `Improves` certificate matches every old transition with a new transition,
and every new transition with an old transition, preserving labels and related
successor states. In both directions the new charge is bounded by the matched
old charge. The kernel proves:

- `path_forth` and `path_back`: correspondence for **every finite execution**,
  with no fixed length bound, including the accumulated resource inequality.
- `traces_exact`: equality of finite visible trace sets from related states.
- History, safety, and budget transfer under the stated resource order.
- `improves_trans`: composition through different state representations.
- Synchronous and asynchronous product preservation in `SystemComposition.lean`.
- An infinite-state counter refinement from `Nat` to a representation using
  `Nat × Nat`, for arbitrary mixed accumulation modes and every finite word.

These are general Lean theorems. Labels, observer, and resource interpretation
are comparison premises. Probability distributions, fairness, schedulers, or
strategic quantifiers cannot be discarded and then claimed preserved by an
ordinary trace theorem.

## Exact finite machine comparison

The native model is:

```json
{"observations":[0],"owners":[0],"edges":[
  {"source":0,"label":0,"cost":[3,8],"target":0}
]}
```

State IDs index `observations` and `owners`. The decoder checks endpoint, label,
and owner bounds, natural costs, exact vector widths, and duplicate edge records.
Empty machines can be compared; starting or measuring one requires a valid state.
The context supplies label and actor names, metric names and units, and the
additive/peak interpretation. Its exact value participates in cache keys.

`FiniteSystem.solve` starts with observation-and-owner-compatible pairs and
removes pairs unable to match transitions in both directions. `cost_mode` adds
the coordinatewise new-cost bound. `solve_fixed`, `solve_greatest`, and
`accepts_exact` prove that the result is exactly the greatest relation satisfying
those clauses. Its bridge to `SystemSemantics.Improves` supplies all-length path
guarantees. The instrumented `evaluate` returns the same relation. Strict
refinement rounds are bounded by the initial pair count; measured pair checks
are bounded by its square. Each pair check still scans matching transitions.

Behavior mode checks observation-and-owner-preserving strong bisimulation.
It is sufficient for the stated trace correspondence, but not complete for
nondeterministic trace-language equivalence. Rejection means that no relation
of the checked kind exists.

### Canonical incremental hypergraph connection

`SystemRefutation.lean` connects this descending fixed point to the repository's
pinned all-premise hypergraph closure. Vertices are state pairs. Observation or
owner mismatches are initially bad. For each transition, a rule concludes its
source pair is bad when **all** eligible matching successor pairs are bad. No
eligible match gives an empty-premise rule. Both transition directions have rules.

For valid finite models, `solve_iff_not_derivable` proves that a bounded pair
is in the actual solver result exactly when it is not derivable in the canonical
`Qualification.Derives` graph. `incremental_acceptance_exact` instantiates the
existing `HypergraphIncremental.incremental_exact`; the unaffected-region
theorems justify reuse outside its dependency cone. Adding a matching transition
can invalidate an old refutation: a machine append does not automatically extend
its old negative evidence monotonically.

The executable `verify` checks finite append-only `WitnessRow` sequences. Each
premise must already be available and each root/rule must be genuine.
`finite_witness_exact` proves a bounded pair is rejected exactly when a checked
finite witness exists. Circular and forged witnesses reject.
`RefutationExtraction.extract` now constructs a complete ordered witness and
proves agreement with this verifier. `IncrementalSystem.repair` executes the
affected-region update and proves exact list equality with a fresh solve.
The `comparison_start`, `comparison_edit`, and `explain` operations expose
those paths after `adapt`; their full protocol and work accounting are in
[ADAPTIVE-SYSTEMS.md](ADAPTIVE-SYSTEMS.md). `badFast` remains the solver
complement and `bad` remains the exponential closed-set reference.

## Complete workloads and cross-provider portfolios

A capability has an ID, contract machine, initial state, and input word. An
offer has its own machine and initial state, provider/implementation/capability
IDs, and declared boundary bindings. Qualification checks its contract in
behavior mode. Measurement executes the word through **every** reachable
matching transition. If any reachable branch cannot process an input, the
workload is not uniformly enabled. A successful branch cannot hide a blocked one.

`SystemWorkloads.lean` proves exact path coverage and the uniform-enablement
criterion. The robust profile is the coordinatewise maximum of terminal
execution costs under mixed accumulation. `evaluate_budget_exact` proves a
component budget contains that profile exactly when it contains every execution.
Different coordinates may reach their maxima on different paths. The profile is
a bound, not a fabricated jointly attaining execution. `improvement_profile`
transfers a comparison certificate to these profiles. Executions and measured
edge-inspection counts can grow exponentially with word length.

The native `portfolio` operation **does not accept an offer profile from the
caller**. It constructs it from complete workload evaluations and retains
positive and negative comparison evidence. These are executions of the explicit
finite model, not physical timings of external implementations. A supplied word
is a condition of the measurement; it is not proved enforceable against an
environment controller.
`portfolio_frame` proves that the actual successful operation preserves context,
both models and states, both accumulated costs, executed word, move/migration
counts, horizon, weights, and epoch, while advancing its sequence once.
`portfolio_valid` and `transition_portfolio_valid` derive invariant preservation
through the actual native operation and its JSON dispatch branch.

`CapabilityPortfolio.lean` enumerates every compatible assignment of qualified
offers to the requested capability sequence, including repeated capabilities.
Every choice has an actual provider witness. Missing capability cannot be a
zero-cost dummy. Shared boundary variables must agree; these bindings are
declared metadata, not inferred semantic facts about the offered machines.

| Route | Choices | Overhead events |
| --- | --- | --- |
| Direct | One provider supplies the entire request | None: this route bypasses the dispatcher |
| Hybrid | Compatible offers from any providers | One dispatch per invocation; one switch per provider change |

Fees are nonnegative vectors. Additive coordinates sum actual offer and fee
events; peak coordinates take their maximum. Budgets filter complete plans.
The frontier preserves every nondominated identity, including equal-profile
alternatives. A feasible direct provider remains a baseline even when dominated;
global selection need not choose it. The Lean API also defines fixed-provider
frontiers.

Thus each complete single-provider capability set is a special case of the
portfolio space. `mixed_portfolio_lower_bound` proves every feasible imported
baseline has a frontier plan weakly no worse on every axis. For a fixed request,
aggregation modes, and budget, appending to the already qualified offer catalogue
retains old feasible plans and weakly improves their Pareto envelope.
`charged_mixed_dispatch_dominates` proves that compatible hybrids are weakly no
worse than a fixed provider when the stated local savings cover actual fees. That condition
is sufficient, not necessary. High fees can correctly favor direct routes.

`PortfolioSynthesis.lean` lowers the **complete feasible plan list** into the
existing Pareto circuit. `lowering_exact` equates both frontiers;
`native_witness` and `selected_witness` recover actual plans with exact costs.
`selectable_iff_frontier` proves the aspiration parameter family can select
exactly every frontier identity, including unsupported points and profile ties.

The reference lowering enumerates full plans before constructing one circuit
leaf. It does not claim compact factorization or polynomial complexity. Warm
circuit reuse eliminates the named circuit work; enumeration, lookup, recovery,
serialization, and output construction still cost work. Peak aggregation occurs
before pruning, preserving distinct identities that become tied at the final peak.

## Live replacement preserves the cumulative obligation

A session retains a fixed baseline, current machine, corresponding states,
executed word, actual and baseline accumulated resources, and migration charges.
`perform` executes an enabled current edge and finds its matching baseline edge
using the computed relation. Both costs advance. `perform_total` derives
availability of the reference witness from the invariant, without assuming a
caller supplied a successful witness.

`migrate` requires computed improvement from the **current active state** to the
destination state and correspondence with the current baseline state. It composes
the explicit fee with existing actual resources, requiring the result to fit
under resources already accumulated by the baseline. Future savings cannot pay
an unfunded fee. Past states, word, and charges are not reset.

`improving_migration_total` proves acceptance for a valid destination, a
current-state improvement, and a funded fee. The baseline correspondence follows
by composition. `migration_charges_preserved` proves the exact retained and
changed fields. `transition_advance_valid` and `transition_migrate_valid`
connect invariant preservation to those actual JSON transition branches.

`SystemRuntimeProofs.compounding_endpoint` covers any finite chain of actual
typed `perform`, `migrate`, `resolve`, and `resolveWorkload` calls. For every
finite future execution of the final active machine, it constructs a path in
the original baseline with the whole executed-plus-future word and bounds actual
cumulative resources, **including migration fees**, by that baseline path.
The path theorem has no horizon cutoff. Its typed-operation chain does not yet
cover every arbitrary JSON transition in a single universal theorem; concrete
native campaigns and kernel receipts check that integration.

## Autonomous control of final mixed resources

Owner `0` is the system: the controller chooses an outgoing edge. Every other
owner is treated as one adversarial side choosing among outgoing edges. Distinct
owner IDs are still preserved by machine comparison. Dead ends have an explicit
halt outcome.

Policy state includes **accumulated resources**, not just the node. With natural
weights, `potential` is their dot product with the resource vector. A transition
is charged the potential increase after mixed composition. A peak already reached
is not charged a second time. `worst_telescopes` equates total increments plus
initial potential with worst-case final potential. `final_policy_optimal` proves
the selected finite-horizon policy minimizes that final objective over every
admissible adaptive policy. The gate's independent oracle enumerates complete
contingent policy trees and their final costs instead of copying Bellman recursion.

`plan` exposes the chosen action, outcomes, and worst incremental value. `tick`
chooses internally, accepts an outcome index, executes it, and checks its actual
successor and charge. Callers cannot inject an action, measured cost, or successor.
`parameters` changes weights/horizon while retaining state and accumulated cost.
The native `transition_tick_valid`, `transition_tick_successor`, and
`transition_tick_minimax_bound` theorems cover the actual successful JSON tick
transition: its returned state preserves the baseline invariant, is a legal
selected successor, and satisfies the accumulated-plus-remaining minimax bound.

The legacy `plan` and `tick` commands prove scalar minimax for execution in the
active machine. The `joint_*` and `frontier_*` commands in
[ADAPTIVE-SYSTEMS.md](ADAPTIVE-SYSTEMS.md) add funded migration schedules and
complete contingent-policy frontiers. There is no infinite-horizon, learned-model,
probabilistic, or physical reward guarantee. Planning work is outside the legacy
comparison/workload cache counters.

## Run and reconstruct

```sh
LEAN=lean python3 solver/reasoning.py systems < requests.jsonl
```

The fixed binary supports all eight lanes and is compiled before requests arrive.
A minimal session is:

```json
{"op":"start","context":{"scope":"example","labels":["step"],"actors":["system","environment"],"metrics":[{"name":"work","unit":"operations","peak":false},{"name":"storage","unit":"cells","peak":true}]},"model":{"observations":[0],"owners":[0],"edges":[{"source":0,"label":0,"cost":[3,8],"target":0}]},"state":0,"horizon":2,"weights":[1,1]}
{"op":"plan","seq":1,"epoch":0}
{"op":"tick","seq":1,"epoch":0,"outcome":0}
{"op":"tick","seq":2,"epoch":0,"outcome":0}
```

The accumulated vectors are `[3,8]`, then `[6,8]`; initial two-step final potential
is `14`. These are declared-model costs, not timings of the host. Complete native
examples, including portfolios, are executable fixtures in `systems_check.py`.

| Operation | Payload after common clock | Effect |
| --- | --- | --- |
| `compare` | `before`, `after`, `cost_mode` | Full relation with exact cache reuse |
| `workload` | `model`, `state`, `word` | Robust measurement or explicit disabled result |
| `advance` | `edge` index | Execute enabled edge and baseline witness |
| `migrate` | `model`, `state`, `overhead` | Funded live replacement; advance epoch |
| `parameters` | `horizon`, `weights` | Replan from retained state/costs |
| `plan` | None | Read finite-horizon decision |
| `tick` | `outcome` index | Select, execute, measure, check |
| `portfolio` | `capabilities`, `offers`, `request`, `preference` | Qualify/measure offers; complete frontier and witnesses |
| `inspect`, `evidence` | None | Current state or comparison archive |
| `snapshot` | None | Reconstruction schema and accepted mutation recipe |
| `restore` | `snapshot`, on fresh session | Replay and rebuild the complete core |

After `start`, requests use the next `seq` and current `epoch`. Accepted
mutations advance `seq`; reads preserve it. Rejections preserve the previous
session, including caches/counters. Failed requests may compute and discard work;
accepted-operation counters do not claim total attempted work or CPU time.

Capability objects have `id`, `contract`, `state`, `word`. Offers have `provider`,
`implementation`, `capability`, `boundary`, `model`, `state`. The nested portfolio
request has `capabilities`, `dispatch`, `switching`, `budget` (`null` or a vector).
Preference syntax is shared with `pareto`. Plans concern independent capability
invocations; synthesis does not install a plan into `Core.active`. Stateful
replacement uses `migrate`.

Snapshots retain accepted mutation requests and replay the actual transition.
They do not accept claimed caches, derived outputs, or accumulated costs as
authority. `recorded_replays` proves exact reconstruction of the entire `Core`
for every finite successful recordable mutation sequence, including archives
and counters. Queries that affected counters are retained. This is sufficient
reconstruction state, not minimum checkpoint size or historical authentication.

## Evidence and remaining work

`proof/check.sh` cold-compiles every proof, audits all theorem dependencies,
preserves both original source files and all 58 theorem dependency sets, builds the fixed executable, and
runs `systems_check.py` with all previous gates. Stale recorded reports fail.
`systems_certificates.py` checks captured native replies and complete carried
source-level states against actual Lean transitions using ordinary kernel
reduction; false claims must fail for the expected logical reason. The compiled
process's hidden heap is not separately inspected or proved equivalent to Lean
by a verified compiler. Its emitted behavior and reconstruction are checked.

Two fresh native runs are compared byte for byte, including checkpoint suffix
replay. Independent oracles cover relations, workload branches, adaptive policies,
all compatible portfolio assignments, fees, mixed resources, frontiers, witnesses,
archives, and clocks. [results/systems.json](results/systems.json) is the concrete
receipt; [VALIDATION.md](VALIDATION.md) describes integrated evidence.

The adaptive extension now implements generated refutation witnesses, native
affected-region machine edits, and joint optimization over funded live migration
choices. [PROGRAM-REASONING.md](PROGRAM-REASONING.md) adds guarded programs with
unbounded natural state and explicit completion goals. Its `PolicyTransport`
layer proves transfer from local semantic obligations and includes a concrete
finite-table compiler.

Still absent: a universal extractor, authenticated physical benchmarks,
probabilistic or continuous-time semantics, unrestricted strategic refinements,
and compact mixed-resource portfolio factorization. The theorems apply under
their stated model/admissibility/coverage hypotheses and finite horizons.
They do not establish unrestricted optimality across every external system.
