# Compositional and cumulative reasoning

The `circuit` lane computes a complete Pareto frontier over an explicitly
declared finite decision graph. It prunes intermediate alternatives only when a
retained alternative strictly dominates them under the same unresolved boundary
assignment. The actual evaluator is proved to return exactly the frontier of
the graph's exhaustive semantics. Selection also reconstructs the contributing
leaf choices. An archive of certified semantic evaluations survives model
revisions, parameter changes and compatible branches.

The `qualification` lane now accepts new corpus suffixes and reconstructible
checkpoints. It continues the original select/execute/measure/admit loop over
the actual HMA witness materializer. Arrival preserves the accumulated witness
state and starts an explicit new finite commitment.

These two additions close different gaps. Circuits avoid enumerating every
combination when compositional dominance permits pruning. Streaming
qualification admits new observations while retaining the work already done.
The original SPEC solver remains an **implementation checked against the proved
definitions**. These additions do not change highest-minimal semantics.

## A graph is the declared problem

A graph declares its cost dimension count, an ordered list of nodes, and a
root. Every dependency refers to an earlier node. Profiles contain exact
integers, including negative integers; every coordinate is minimized. An entry
contains an integer identity, a profile, and a boundary assignment represented
by sorted unique `[variable,value]` pairs.

| Node | Exhaustive semantics | Identity and boundary behavior |
| --- | --- | --- |
| `leaf` | All supplied entries | IDs are unique and below its declared capacity |
| `union` | Either child's alternatives | Right IDs are shifted by the left capacity |
| `join` | All compatible child pairs, with coordinatewise addition | Shared variables must agree; ID is `left_id * right_capacity + right_id` |
| `project` | Remove the explicitly omitted boundary bindings | IDs and profiles remain unchanged |
| `witness` | Admit entries whose declared scope has positive evidence and no negative evidence | Missing, unknown, unlawful and conflicting qualifications are refused |

Capacities describe the syntactic identity space, including excluded or pruned
identities. They are not materialized frontier lengths. They make a surviving
identity reconstructible after pruning. The selected derivation records each
contributing `(node,id)` leaf occurrence, including repeated use of a shared
leaf. It checks every join compatibility and witness qualification along that
derivation.

An arbitrary finite interaction can be represented by a factor whose entries
list the allowed joint boundary assignments. Such a factor can involve three,
four, or more components. The gate contains a three-component interaction that
permits at most one component to be active; separately feasible component
choices do not imply joint feasibility.

The representation does not discover the factorization or construct an optimal
elimination order. A factor table itself can be exponentially large. Explicit
projection is a semantic operation: forgetting a variable that a later factor
needs can change the problem. The theorem compares execution with the exhaustive
semantics of the actual supplied graph, including its projections. It does not
certify an unstated interpretation of that graph.

### Why intermediate pruning is sound

Let `F` be an unpruned intermediate catalogue and `R` its retained catalogue.
The proof derives this property of the actual finite frontier operation:

\[
R\subseteq F,\qquad
\forall x\in F,\quad x\in R\;\lor\;
  \exists y\in R:\; b(y)=b(x)\land c(y)\prec c(x).
\]

Here `b` is the full retained boundary, and `prec` is strict Pareto dominance.
The premise is derived by finite descent, not supplied as an assertion that
pruning was already correct. Compatible additive joins preserve the strict
improvement and keep the omitted alternative's interactions available through
its retained representative. Union, projection and boundary-dependent
qualification have corresponding preservation proofs.

`ParetoCircuitSemantics.run_frontier_exact` lifts those operator proofs through
the actual whole graph and certified archive. Membership in the returned global
frontier is equivalent to membership in the exhaustive global frontier. Every
omitted full candidate has a strictly dominating retained witness. Equal-cost
identities are retained individually.

`run_selection_ranking_global` establishes the complete deterministic ranking
over the exhaustive universe. `every_exhaustive_frontier_identity_reachable`
provides a constructive preference for every frontier identity.
`ParetoCircuitRealization.selected_derivation` connects the actual selected
point to a valid derivation and its declared leaf members. Its premises are the
structural bounds checked at input: backward references, bounded unique leaf
IDs, and an in-range root. Table consistency is derived from execution.

Two counterexamples prevent unsound generalization. Pruning across different
boundary assignments can remove the only compatible choice. Replacing additive
composition with a coordinatewise maximum can erase a strict difference and
resurrect a previously discarded identity. The existing complete adaptive-policy
atlas therefore retains its own full policy semantics; this circuit optimization
is not silently applied to every worst-case controller.

### The same canonical hypergraph

`CircuitHypergraph.lean` connects the graph to the pinned `Qualification` and
`HypergraphIncremental` modules. Its atoms are `(node,entry)` choices. Leaves
provide roots, while joins have a finite-premise edge requiring both child
choices and their compatibility. Projection, union and witness nodes have their
corresponding actual guards. This is an interpretation in the existing closure
relation, not a second closure algorithm.

`qualified_root_exact` proves canonical root derivability equivalent to the
exhaustive root catalogue, deriving the table and capacity equations from
the backward-reference topology and in-range root.
`returned_frontier_qualified_exact` and
`selected_ranking_over_qualified` therefore characterize the actual output and
selection over the entire canonically qualified universe. No assumed
universe-equivalence premise supplies the conclusion.

The module also instantiates the pinned incremental-closure and unaffected
support theorems for arbitrary old/new circuit models. Its fixed-rule
compounding theorem includes deductions that require premises from different
inputs. A permanent control proves that a two-premise join can be absent from
both isolated closures and present after their support is combined. The native
gate exercises the same practical distinction: two branches each have an empty
answer frontier; merging their complementary witness evidence creates a joint
solution, using two new semantic evaluations. A later conflicting witness
withdraws that solution while reusing the already-known empty result.

These are semantic integration theorems. The native engine executes the
compositional evaluator and exact-key archive, not a separate hypergraph
worklist. Append-only positive/negative knowledge can change eligibility; the
incremental hypergraph relation accounts for those changed guards.

## Parameters select every frontier identity

The public preference has either of these forms:

```json
{"kind":"linear","weights":[1,0]}
```

```json
{"kind":"aspiration","target":[3,2],"scales":[1,1],"preferred":4}
```

Linear selection minimizes the weighted sum, then the full coordinate sum,
then the numeric identity. Aspiration selection minimizes

\[
\max\left(0,\max_i s_i(c_i-t_i)\right),
\]

then the full coordinate sum, then a rank preferring the requested identity.
Weights and scales are natural numbers; targets and profiles are integers.
For any frontier entry, its own profile, unit scales and its own ID select that
identity. This includes points that no positive linear scalarization selects
and distinct identities with the same profile.

A preference request uses the retained frontier. It performs no new graph
normalization or compatibility evaluation. Ranking and output generation still
cost work; the zero counters do not claim zero CPU time.

## Evidence compounds across revisions

The archive key contains the complete semantic operands: operation, dimension
count, capacities, profiles, identities and boundary data. A projection also
includes its retained variable list. Keys omit node addresses, branch names,
clocks and preferences because these are not operands of the evaluation. No
digest or caller-supplied identifier substitutes for semantic equality.

Witness filtering produces the same normalization key as its admitted entries.
A duplicate witness, an irrelevant witness or a changed hidden candidate whose
frontier is unchanged can therefore leave downstream keys unchanged. A full
model revision may request old keys again; A-to-B-to-A retains the evidence from
A instead of retaining only the immediately preceding model.

`EvidenceArchive` is generic in an exact evaluator `K -> V`.
`ParetoCircuitWork` connects its theorems to the actual graph evaluator. For a
finite sequence of graph evaluations, with no intervening compaction or external
archive imports:

\[
\text{new evaluations}
=\left|\text{distinct requested semantic keys}\setminus
         \text{initial archive keys}\right|.
\]

The proofs cover request-order independence of this count, exact cumulative
charges, zero recomputation of every previously evaluated version, and
extensionally commutative/associative/idempotent archive merging. Equal outputs
for different keys are not conflated.

The measured counters are:

| Field | What is counted |
| --- | --- |
| `evaluations` | Missing semantic keys actually evaluated |
| `normalization_tests` | Actual dominance-predicate calls, including short-circuit behavior |
| `join_tests` | Child pairs visited for compatibility at freshly evaluated joins |
| `normalizer_inputs` | Candidate entries passed to freshly evaluated normalization |

These are exact operation counts. The evaluator still traverses graph nodes to
construct keys and uses list-based archive lookup. Counts exclude those scans,
witness classification, ranking, allocation, serialization, compiler costs and
work discarded by rejected requests. No globally optimal execution time or
memory usage is claimed.

### Branches, witnesses and compaction

`fork` copies a current problem view and changes the current branch. All branches
share the archive. `switch` selects an existing view. `merge` combines positive
and negative witness sets only when both branches have the same non-witness
graph, dimensions, root and witness scopes. Incompatible structures reject.
General model edits use `replace` or `revise`, which advance the model epoch.

Within a witness epoch, positive and negative knowledge only accumulates.
Admission need not grow: a new negative fact can turn a previously lawful
assignment into a conflict. Opposing facts from branches also yield conflict;
merge never chooses the convenient side. The merge laws concern semantic set
membership, not identical physical insertion order or identical JSON bytes
under different arrival orders.

`compact` retains archive keys needed by every current branch view and forgets
other evaluations. Correctness survives compaction. Reopening a forgotten
historical model can then require recomputation, and the counters report it.
Retaining all provenance is not a correctness requirement.

## Reconstructible snapshots

A circuit `snapshot` retains current branch programs, preferences, clocks and
certified archive entries. It omits derived node views and historical process
work counters. `restore` in a fresh process validates every archive entry by
executing its exact semantic evaluator, refuses duplicate or wrong entries,
and reconstructs the branch views. `import` performs the same validation before
merging externally supplied evidence into a live archive.

Verification work is reported separately. Restored process totals begin with
the work of that process; the reply explicitly sets
`historical_work_retained:false`. The circuit promise is exact reconstructed
semantic behavior and byte-exact behavior across identical restored executions.
It does not pretend to preserve discarded process counters or authenticate the
history that produced a snapshot.

Streaming qualification has a stronger suffix promise because its counted
history affects current commitments. Its checkpoint preserves the current
corpus, minimal prior/current batch witnesses, initial/current preference,
horizon and clocks. It stores no materialized HMA witness map, cached policy
atlas or claimed accumulated-work fields. Restore reexecutes the batch
witnesses, derives their costs and reconstructs the policy commitment. The gate
checks complete producer-to-restored suffix replies byte-for-byte at all 46
recorded checkpoint restoration points.

## Streaming autonomous qualification

The existing `start`, `tick`, `parameters` and `inspect` requests remain
compatible. The extended lane additionally accepts:

```json
{"op":"append","seq":4,"epoch":0,"instance":{"axes":0,"components":0,"scope":"example","domains":[],"rows":[[[],[]]],"edges":[]},"horizon":1}
```

This is a protocol-shape example, not a standalone valid continuation. Supply
the complete extended instance in the existing `online.encode` native format,
with the entire previous row list as an exact prefix. Axes, component schema,
scope, domains and edges must agree. Optional weights or preference choose the
new commitment. The response reports retained rows, new rows, zero pair work
for the append itself and an explicit new commitment epoch.

The new suffix remains unprocessed until `tick`. A tick autonomously selects a
batch, executes the actual witness insertion once, checks its measured cost and
successor, and admits that outcome. External actions, costs and outcomes remain
unacceptable through this lane. New arrivals preserve previously processed
rows and cumulative work. Split versus combined arrivals have a general typed
extension law; actual native campaigns also vary arrival and batch segmentation.

The local batch metrics are unordered incident row-pair evaluations, nonempty
batch submissions and the declared square-of-batch-size tariff. The tariff is
an objective definition, not a measured latency. A fresh arrival begins a new
finite-horizon commitment; it does not retroactively make a previous schedule
optimal with knowledge of future arrivals.

## Execute and validate

This complete two-request circuit example keeps both tradeoffs. The second
request selects identity 1 without new graph evaluations:

```jsonl
{"op":"start","program":{"dimensions":2,"nodes":[{"kind":"leaf","capacity":2,"entries":[{"id":0,"boundary":[],"profile":[0,3]},{"id":1,"boundary":[],"profile":[2,1]}]}],"root":0},"preference":{"kind":"linear","weights":[1,1]}}
{"op":"preference","seq":1,"epoch":0,"preference":{"kind":"aspiration","target":[2,1],"scales":[1,1],"preferred":1}}
```

Use the returned `next_seq` and `epoch` for the next live request. All request
objects reject unknown fields. Read operations preserve clocks; accepted
mutations advance `next_seq`. The public driver also rejects duplicate JSON
keys, floating-point numbers and non-JSON constants before forwarding a request.

| Operation | Additional fields after `op`, `seq`, `epoch` |
| --- | --- |
| `inspect`, `snapshot`, `compact` | None |
| `preference` | `preference` |
| `replace` | `index`, `node` |
| `revise` | `program`, `preference` |
| `witness` | `index`, Boolean `positive`, `fact` boundary bindings |
| `fork`, `switch`, `merge` | `name` |
| `import` | `archive` in snapshot archive format |

`start` instead takes only `op`, `program`, `preference`. A fresh-process
`restore` takes only `op`, `snapshot`. `replace` and `revise` also advance the
model epoch. Parameter changes and witness appends do not. An unsuccessful
request leaves the process state and its clocks unchanged.

```sh
LEAN=lean python3 solver/reasoning.py circuit < circuit-requests.jsonl
LEAN=lean python3 solver/reasoning.py qualification < qualification-requests.jsonl
LEAN=lean sh proof/check.sh
```

One fixed native executable supports all six lanes. Compilation receives no
campaign input. `circuit_check.py` and `streaming_check.py` are mandatory stages
of the same cold gate; they cannot be skipped while obtaining `GATE PASS`.
Normal validation refuses stale recorded results rather than overwriting them.

The circuit gate compares every node and root with an unpruned independent
Cartesian calculation on small graphs, checks all emitted fields and measured
work, and checks HMA-derived candidates for X/D/E/arena against fresh evaluations
of the original Lean definitions. It also captures actual native JSON requests
and replies: ordinary `by decide` reduces `OnlineCircuit.step` over those exact
prefixes, checking both the typed carried-state projection and the entire structurally encoded
observation. Nearby false receipts must fail specifically because the claimed
proposition is false. A type error or missing import cannot satisfy a negative
control. Every accepted certificate's axiom dependencies are audited.
Receipt modules compile separately. The 64-factor receipt uses proved decoder
and actual-start bridges plus the general binary-family equations before
ordinary reduction checks its complete observation and realization. This
avoids repeatedly expanding an already-proved execution without omitting any
captured output fields.

The HMA circuit view uses profiles `(axis_count, -lambda, declared_resource)`
over the complete original-definition minimal list. Its resource tradeoffs are
separate from SPEC's highest-minimal ranking. The X control gives its two minima
different resources so both tradeoffs remain reachable; the arena control gives
its four minima equal resources and requires all four identities to survive.

The 64-factor binary campaign represents `2^64` syntactic choices, returns the
single optimal identity, reconstructs all 64 leaves and uses 65 distinct
semantic evaluations, 67 dominance tests and 63 compatibility tests. Small
instances are also exhaustively compared. `BinaryCircuit.lean` proves the
corresponding family cardinality and result for arbitrary size. This is a family
where pruning succeeds, not a polynomial bound for arbitrary graphs. An
eight-factor equal-profile campaign must retain all 256 identities.

Two independent fresh processes run each complete campaign and their raw reply
bytes must agree. Streaming qualification additionally restores every captured
checkpoint into a fresh process and compares its entire raw suffix. The
recorded results are [results/circuit.json](results/circuit.json) and
[results/streaming.json](results/streaming.json).

## What is not claimed

The universal theorems concern the declared finite semantics and the actual
pure Lean evaluators. Concrete kernel captures and native execution checks cover
the external protocol/toolchain boundary at their recorded inputs. They are not
a universal compiler, parser, serializer or machine-code correctness theorem.

Externally supplied witness facts are assertions in the declared model. This
lane does not establish their physical authenticity. The autonomous HMA lane
does validate the outcome of its own executed witness-materialization work.
Neither lane infers an arbitrary real-world causal model from observations.

Arbitrary unbounded objectives, optimal behavior under unknown future arrivals,
automatic software-to-factor extraction, universal graph-factorization quality,
non-additive safe pruning, distributed durable transactions and crash-consistent
storage remain outside this implementation. The complete frontier can be
exponential. These limits do not weaken the original finite SPEC contract or
the exact finite-model results stated above.
