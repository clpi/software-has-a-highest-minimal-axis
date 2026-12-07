# Guarded programs: goal-constrained parametric reasoning

The `program` lane executes finite guarded register programs whose register values
and control locations are unbounded natural numbers. It computes the complete
Pareto frontier of finite-horizon contingent policies that finish the declared
goal under every supported outcome. A policy includes the controller's future
decisions after observing those outcomes. The interpreter evaluates guards,
updates, and resource expressions at the states actually reached; it does not
require an enumerated table of all possible states.

This is a specific executable model with general proofs over its inputs. The
generic policy kernel and transport theorems also apply to other models when
their stated obligations are proved. Neither interface establishes that an
arbitrary physical system has been modeled accurately. The operational
definitions are in [GuardedProgram.lean](../proof/GuardedProgram.lean), the complete
goal-feasible catalogue is in [GoalFrontier.lean](../proof/GoalFrontier.lean), and
the persistent protocol is in [OnlineProgram.lean](../proof/OnlineProgram.lean).

## Run a complete workload

From the repository root, with the pinned Lean 4.19.0 toolchain available, save
the following block as `program-example.jsonl` and run:

```sh
python3 solver/reasoning.py program < program-example.jsonl
```

The wrapper builds a fixed native executable before submitting runtime requests.
To retain that executable for subsequent sessions:

```sh
python3 solver/reasoning.py program --build-only /tmp/hma-program-native
python3 solver/reasoning.py program --binary /tmp/hma-program-native/hma-reasoning < program-example.jsonl
```

The example finishes three jobs. Register 0 counts completed jobs; register 1
records whether specialization setup has been performed. Ordinary execution
costs `[7,1]` per job. Setup costs `[10,4]` and completes no job. Specialized
execution costs `[1,2]` per job. The first coordinate accumulates by addition;
the second records the maximum charge. These are declared cost units, not a
claim about measured processor time or memory.

Each line below is a complete JSON request:

```jsonl
{"op":"start","program":{"dimensions":2,"modes":["additive","peak"],"owner":{"const":0},"goal":{"op":"le","left":{"const":3},"right":{"reg":0}},"instructions":[{"action":0,"outcome":0,"guard":{"true":true},"target":{"control":true},"updates":[{"register":0,"value":{"op":"add","left":{"reg":0},"right":{"const":1}}}],"costs":[{"const":7},{"const":1}]},{"action":1,"outcome":1,"guard":{"op":"eq","left":{"reg":1},"right":{"const":0}},"target":{"control":true},"updates":[{"register":1,"value":{"const":1}}],"costs":[{"const":10},{"const":4}]},{"action":2,"outcome":2,"guard":{"op":"eq","left":{"reg":1},"right":{"const":1}},"target":{"control":true},"updates":[{"register":0,"value":{"op":"add","left":{"reg":0},"right":{"const":1}}}],"costs":[{"const":1},{"const":2}]}]},"initial":{"control":0,"registers":[0,0]},"horizon":4}
{"op":"prepare","seq":1,"epoch":0}
{"op":"frontier","seq":2,"epoch":0,"preference":{"kind":"linear","weights":[1,0]}}
{"op":"frontier","seq":2,"epoch":0,"preference":{"kind":"linear","weights":[0,1]}}
{"op":"tick","seq":2,"epoch":0,"preference":{"kind":"linear","weights":[1,0]},"outcome":1,"observed":{"control":0,"registers":[0,1],"accumulated":[10,4],"charged":[10,4]}}
{"op":"continue","seq":3,"epoch":1,"outcome":2,"observed":{"control":0,"registers":[1,1],"accumulated":[11,4],"charged":[1,2]}}
{"op":"continue","seq":4,"epoch":2,"outcome":2,"observed":{"control":0,"registers":[2,1],"accumulated":[12,4],"charged":[1,2]}}
{"op":"continue","seq":5,"epoch":3,"outcome":2,"observed":{"control":0,"registers":[3,1],"accumulated":[13,4],"charged":[1,2]}}
{"op":"snapshot","seq":6,"epoch":4}
```

The two queries select profiles `[13,4]` and `[21,1]`, respectively, from the same
prepared frontier. The `tick` request explicitly chooses the first preference
and commits setup. The three continuations complete the jobs, ending with
`goal: true`, `terminal: "goal"`, and accumulated resources `[13,4]`. A horizon
of three excludes setup followed by three jobs; its best completing policy
uses ordinary execution. The goal prevents setup with unfinished work from
being counted as a cheap solution. The corresponding native campaigns are in
[program_check.py](program_check.py).

Success replies have the form `{"ok":true,"observation":...}`. Refusals have
`{"ok":false,"error":"..."}`. Read the returned clocks instead of assuming
that every request advances them.

## Program and state semantics

A program contains `dimensions`, `modes`, `owner`, `goal`, and `instructions`.
Each instruction has `action`, `outcome`, `guard`, `target`, `updates`, and
`costs`. All object fields are checked; unknown or missing fields are rejected.
The public JSON-lines wrapper also rejects duplicate object keys and floating
point numbers. Numeric program data are natural integers, with Boolean markers
used only where the grammar calls for them.

| Expression | JSON encoding | Meaning |
|---|---|---|
| Constant | `{"const":7}` | Natural literal |
| Register | `{"reg":0}` | Old register value; absent indices read as zero |
| Control | `{"control":true}` | Old control location |
| Binary arithmetic | `{"op":"add","left":E,"right":E}` | `add`, `mul`, `sub`, or `max`; subtraction truncates at zero |

| Guard | JSON encoding | Meaning |
|---|---|---|
| True | `{"true":true}` | Always enabled |
| Comparison | `{"op":"lt","left":E,"right":E}` | `eq`, `le`, or `lt` on expressions |
| Conjunction | `{"op":"and","left":G,"right":G}` | Both guards hold |

Here `E` and `G` denote recursively encoded expressions and guards, not literal
JSON tokens. There is no division, indirect register addressing, floating point
arithmetic, or general-purpose host-language evaluation in this grammar.

An update is `{"register":i,"value":E}`. Targets are literal natural indices.
Writing beyond the register list extends it and fills untouched gaps with
zeros. All update expressions, the target location, and the charge expressions
evaluate against the same old state. Thus assigning register 0 from register 1
and register 1 from register 0 performs a simultaneous swap. Duplicate update
targets within one instruction are rejected.

The `modes` list and every instruction's `costs` list must have exactly
`dimensions` elements. A successful instruction updates resource coordinate
`i` from `a` and declared charge `c` to `a+c` in `additive` mode or `max(a,c)`
in `peak` mode. These rules include previously accumulated costs. Expressions
read control and registers, not the resource ledger. The public `start` request
accepts only initial control and registers and creates a zero resource vector;
it does not accept caller-supplied initial accumulated costs. These statements
are implemented and related to listed transitions by `execute_listed`,
`advance_frame`, and `execute_resource` in
[GuardedProgram.lean](../proof/GuardedProgram.lean).

### Ownership, outcomes, and completion

The `owner` expression is reevaluated at each state. Value zero gives the
controller the choice of an enabled action ID. All enabled instructions with
that action ID remain possible outcomes, so one controlled action can still
be nondeterministic. A nonzero owner provides one environmental action,
encoded as `null`, whose outcomes include every enabled instruction. A policy
must handle every outcome of whichever action it takes.

Instruction outcome IDs must be globally unique; action IDs may repeat.
Outcome IDs identify instructions, not their positions in a returned array.
Menu and policy order are deterministic from the instruction list. Complete
policy IDs belong to that particular program, source state, and horizon;
they are not stable semantic identifiers across changed planning problems.

The goal guard is evaluated before ordinary instruction admission. Once it is
true, the state absorbs: only action `null` and outcome `null` are available,
the state remains unchanged, and the charge is a zero vector. A non-goal state
with no enabled instruction has the same padding transition but is reported
as `"deadend"`; it cannot satisfy a false goal merely by waiting. A live
non-goal state cannot take this idle transition.

The horizon counts interpreter transitions, including setup and terminal
padding. At horizon zero the final state must already meet the goal. Reaching
the goal early is permitted because its remaining padding preserves it. The
frontier retains a policy only when **every terminal outcome leaf** meets the
goal. An action that succeeds on one outcome and leaves work unfinished on
another is infeasible. `GoalFrontier.infeasible_exact` proves that an empty
feasible catalogue means no admissible completing policy exists for that
model, state, and horizon.

## What the frontier optimizes

For policy `π`, let `C_i(e)` be coordinate `i` of the final accumulated resources
of an actual outcome execution `e`. The reported profile is

\[
P_i(\pi)=\max_{e\text{ supported by }\pi} C_i(e).
\]

Each maximum is attained by an execution. Different coordinates can attain
their maxima on different executions; the whole vector need not occur on a
single path. `profile_execution_bound` and `profile_execution_attained` connect
this profile directly to actual interpreter executions.

Dominance requires being no worse on every coordinate and strictly better on
at least one. The frontier includes every nondominated feasible policy identity,
including distinct policies with equal profiles. Enumeration covers complete
contingent policies, not just fixed action sequences or a heuristic menu of
candidate schedules. [AdaptiveFrontier.lean](../proof/AdaptiveFrontier.lean)
proves enumeration completeness; `GoalFrontier.frontier_exact` restricts that
claim to the universally completing policies.

Two preference forms select from the stored frontier:

```json
{"kind":"linear","weights":[1,0]}
```

Linear preference minimizes `Σᵢ wᵢ Pᵢ(π)` with natural, possibly zero weights.
This differs from minimizing `maxₑ Σᵢ wᵢ Cᵢ(e)`. For outcomes `[0,10]` and
`[10,0]`, the robust profile is `[10,10]`; equal weights score it as 20 even
though every weighted path costs 10. A safe policy with profile `[6,6]` wins
under this lane's robust-profile objective. The separate scalar controller
results elsewhere in the repository must not be substituted for this objective.

```json
{"kind":"aspiration","target":[13,4],"scales":[1,1],"preferred":0}
```

Aspiration minimizes `max(0, maxᵢ sᵢ(Pᵢ−tᵢ))`. Targets are signed integers;
scales are natural integers. Both selectors break objective ties using total
profile sum, then a deterministic identity ranking. Aspiration's final identity
ranking favors `preferred`. To select a particular frontier point, use its
profile as `target`, all-one scales, and its ID as `preferred`. This construction
reaches every frontier identity, including unsupported points that linear
weights never choose and duplicates with equal profiles. The proofs and exact
tie rules are in [ParetoAspiration.lean](../proof/ParetoAspiration.lean).

## Stateful protocol and retained guarantees

After `start`, requests use the returned `next_seq` and `epoch`. The following
table describes successful operations; all refusals preserve the session.

| Operation | Required payload beyond clocks | State effect |
|---|---|---|
| `start` | `program`, `initial`, `horizon`; no clocks | Starts a fresh session at sequence 1, epoch 0 |
| `prepare` | None | Builds or reuses preparation; clears any retained policy; advances sequence only |
| `frontier` | `preference` | Queries existing preparation; no clock or state change |
| `tick` | `preference`, `outcome`, `observed` | Selects from preparation and commits its first transition |
| `continue` | `outcome`, `observed` | Commits the matching branch of the retained policy |
| `replan` | `horizon` | Changes the horizon, clears preparation and retention, advances both clocks |
| `inspect` | None | Returns current state without mutation |
| `snapshot` | None | Returns a reconstruction recipe without mutation |
| `restore` | `snapshot`; no clocks | Replays into a fresh session only |

Each successful `tick` or `continue` decreases the horizon by one and advances
both clocks by one. It clears preparation and stores the selected residual
policy. The request's `outcome` must occur in that policy's branch list. The
`observed` object must contain exactly `control`, `registers`, `accumulated`,
and `charged`, matching the interpreter's successor and evaluated charge.
Malformed data, unsupported outcomes, stale clocks, or mismatched observations
produce an error before the new session is installed.

The process does not invoke a remote actuator or authenticate a sensor. It
validates the caller's supplied observation against the declared program. A
matching invented observation would pass this interface; application adapters
must supply trustworthy observations when physical execution matters.

A retained policy carries its original selected point, universal completion
proof, and coordinate bounds. `continue` follows its observed branch without
selecting a new policy. Every remaining execution still finishes the goal and
stays within that original final-resource bound. The runtime proof bridge is
in [ProgramRuntimeProofs.lean](../proof/ProgramRuntimeProofs.lean), including
`selection_actual_goal_bound`, `continueSelected_accepts`, and
`commitSelected_actual`.

Changing preference through `frontier` is read-only; `tick` uses the preference
supplied in that request, which may differ from the last query. To choose again
after execution, call `prepare` at the remaining horizon, or `replan` followed
by `prepare` for a different horizon. Both paths abandon the old retained
policy. The new planning problem includes the current registers and all incurred
resources, but it is not constrained by the abandoned point's original bound.
`replan` cannot erase accumulated charges or undo setup. The opt-in
`incremental` mode adds `revise`, which replaces the program while preserving
current state and incurred resources, invalidates the old commitment, and
retains the repair archives. Resource dimensions and accumulation modes must
stay unchanged. [INCREMENTAL-POLICY.md](INCREMENTAL-POLICY.md) specifies the
revision protocol and its proof boundary. Arbitrary state injection remains
unsupported.

## Reuse, work accounting, and reconstruction

Preparation stores all enumerated policy trees plus the goal-feasible catalogue
and its complete dominance table. Queries vary parameters on this stored data.
The preparation's program, full state, and horizon must exactly match the live
source. Execution invalidates preparation; subsequent `continue` uses only
the retained child and the actual interpreter transition.

The following counters describe the legacy protocol, before incremental
activation. The incremental mode adds exact subproblem and comparator reuse
counters and counts only newly computed root policies and dominance values.

| Counter | Counted work |
|---|---|
| `preparations` | New preparations constructed |
| `materialized_policy_roots` | Complete root policies stored, including goal-infeasible policies |
| `dominance_cells` | Stored ordered pair comparisons over feasible policies |
| `committed_steps` | Accepted execution transitions, including terminal padding |

For `F` feasible policies, a cold preparation builds `F²` dominance cells.
Parameter queries and a repeated unchanged preparation add no policy roots or
cells. A retained continuation increments only `committed_steps`. These claims
do not imply zero CPU work: decoding, source checks, preference ranking, table
scanning, interpreter evaluation, and JSON serialization still run. Policy-root
counts do not measure all recursive tree nodes or guard evaluations. Preparation
can require exponential or greater branching-dependent work as the horizon
grows; no polynomial runtime bound is claimed.

Program snapshots have schema `1` and contain accepted mutating requests.
They include preparation and execution requests, including supplied observations;
they exclude frontier queries, inspections, snapshots, refusals, and nested
restores. Restore reruns those requests to reconstruct the program, state,
preparation or retained continuation, original bound, counters, and clocks.
Invalid replay fails atomically. These snapshots belong to the `program` lane;
they are not interchangeable with another lane's schema-1 snapshots.

Replay performs computation again. Its returned counters describe the
reconstructed logical session, not the additional CPU spent restoring it.
`first_mutation_replays`, `mutation_step_replays`,
`readOnly_preserves_recording`, and `restore_reconstructs` establish source-level
reconstruction; the native campaigns compare subsequent replies byte for byte
between the original producer and a fresh restored consumer.

## Reusing the proofs for other models

[PolicyTransport.lean](../proof/PolicyTransport.lean) defines adapters between
`OptimalController.Model` instances over arbitrary state, action, outcome, and
parameter types. State spaces need not be finite. Each reached state's menus
are finite, and a particular transported policy has a finite horizon.

An adapter supplies a related-state predicate, a state-dependent action map,
and a map from target outcomes to source outcomes. Its proofs must show that
source-admissible actions become target-admissible actions, every target outcome
maps to a legal source outcome, and the resulting successor states remain
related. `Adapter.transport` then constructs the target contingent policy
recursively, without enumerating all target policies.

The conclusions depend on the additional obligations discharged:

| Obligations | Established conclusion |
|---|---|
| Adapter plus per-step and terminal cost inequalities | Transported policy is admissible and has no greater worst scalar cost |
| Cost equality plus coverage of every source outcome | Exact worst scalar cost for the transported policy |
| Two adapters with converse state relations and cost inequalities both ways | Equal finite-horizon optimum values; transport of an optimum remains optimal |
| Two-way terminal resource bounds and goal implications | Complete feasible Pareto-profile coverage, equal selected objective values, and equivalent infeasibility |

Outcome coverage prevents equality claims from silently dropping an expensive
or unsuccessful branch. Goal implications prevent a resource-preserving map
from redefining what counts as completed work. Profile coverage preserves
resource vectors; policy IDs remain local to each model's enumeration.
The adapter obligations are proofs to provide, not properties the native lane
automatically infers for arbitrary applications.

There is a concrete Lean frontend, `PolicyTransport.Tables.program`, for
indexed finite-table control/resource behavior. It compiles each table edge to
an instruction with action and outcome equal to the edge index, a source-control
guard, constant target and charge expressions, and an update of register 0 to
the destination owner's value. `Tables.lift` establishes the corresponding
initial state; extra registers are permitted. A selected goal node absorbs in
both models. Uniform edge-cost width establishes program validity.

The frontend proves exact enabled menus, actual execution correspondence,
goal preservation, policy-profile preservation, frontier coverage, parameter
objective equality, and equivalent infeasibility. It does not separately prove
preservation of the original transition system's external label traces: its
control outcomes are edge indices. It is currently a Lean-level constructor,
not a `compile_table` JSON command. Arbitrary system adapters still require
their own relation and cost/goal proofs.

## Evidence and limits

[program_check.py](program_check.py) independently enumerates small complete
contingent-policy spaces and checks native session replies, costs, goals,
preferences, invalidation, refusals, work accounting, and replay. It runs entire
campaigns twice and compares raw response bytes. For selected captured prefixes,
[program_certificates.py](program_certificates.py) also reduces the actual
`OnlineProgram.step` transitions in the ordinary Lean kernel. Those certificates
check full emitted JSON and typed carried data, including hidden prepared trees,
comparison cells, retained source and original point, counters, and recipe.
Corrupted claims must fail because their proposition is false. This separates
kernel agreement from agreement with the Python oracle alone.

The implementation does not establish infinite-horizon optimality, a universal
decision procedure for program equivalence, Turing universality, stochastic
expectation optimization, continuous dynamics, authenticated measurements, or
physical cost calibration. Unbounded mathematical naturals do not promise
unlimited memory on a host machine. Exhaustive preparation is finite but can
be impractical. Opt-in incremental repair reuses exact subproblem and dominance
evidence across edits; it still materializes the complete current catalogue
and ordered comparison table. The new lane does not supersede the original HMA specification
or turn its Python implementation into a universally verified theorem. Its
original contract, instances, and implementation-check boundary remain described
in [VALIDATION.md](VALIDATION.md); this layer adds the guarded interpreter,
goal-feasible policy reasoning, and explicitly conditional model transport.
