# Exact symbolic policy families

The symbolic lane represents the ordered finite-horizon policy catalogue as a
shared graph of alternatives and outcome products. It supports exact family
counts, original policy identities, selection, inverse ranks, terminal
constraints, every scalar-optimal identity, and retained continuation. The same
source projection applies to guarded programs and funded adaptive systems.

Native projection derives the graph from the existing source semantics. The
Node client can inspect that graph and propose a rank. Native admission checks
the proposal against its current source and qualification predicate before
retaining or executing it.

## What changes

An explicit policy tree contains a continuation for every possible outcome at
every step. Distinct trees can grow doubly exponentially in the horizon even
when the reachable state/depth graph is small. The new interface stores that
graph and exact counts. It materializes one selected action and its immediate
continuation references when needed.

Coordinate profile histograms are a separate, demand-driven query. The new
`compile`, `compile_dag`, `structure`, `follow`, `qualify`, `select_qualified`,
`rank_qualified`, and `optimal` client operations avoid histogram construction.
The compatibility `prepare`, `summary`, `inspect`, profile `select`, and
`optimize` interfaces request histograms, including `optimize` with scalar kind.

| Value | Meaning |
| --- | --- |
| Original rank | Position in the complete ordered `AdaptiveFrontier.enumerate` catalogue, including infeasible policies |
| Qualified ordinal | Position among policies accepted by the predicate, in original catalogue order |
| Node version | Immutable, process-local structural reference used by the Node client |
| Native generation and sequence | Binding to the current native source session and accepted transitions |

Filtering never renumbers original ranks. Relaxing a predicate can admit an
additional policy without changing its original identity. Action and outcome
order is part of the catalogue definition.

## Run

The public native JSON Lines entry point is:

```sh
python3 solver/reasoning.py symbolic --lean /path/to/lean-4.19.0/bin/lean
```

`reasoning.py` builds the fixed native executable before reading requests. The
`symbolic` lane shares that executable with all existing reasoning lanes. The
examples exercise actual source projection, selection, and observed continuation:

```sh
python3 solver/reasoning.py symbolic --lean /path/to/lean-4.19.0/bin/lean --build-only /tmp/hma-native
python3 solver/reasoning.py symbolic --binary /tmp/hma-native/hma-reasoning < solver/examples/symbolic-program.jsonl
python3 solver/reasoning.py symbolic --binary /tmp/hma-native/hma-reasoning < solver/examples/symbolic-systems.jsonl
```

The standalone projection client is:

```sh
node solver/symbolic_cli.cjs
```

It accepts an explicit finite state model or a native exported DAG. For example,
this stationary binary model has two actions, each with two outcomes returning
to the same state:

```json
{"op":"compile","model":{"dimensions":2,"states":[{"terminal":[0,0],"actions":[{"id":"a","outcomes":[{"id":0,"next":0},{"id":1,"next":0}]},{"id":"b","outcomes":[{"id":0,"next":0},{"id":1,"next":0}]}]}]},"state":0,"horizon":4}
```

The reply supplies the root `version`, total `policies`, goal-feasible count,
and structural work counters. Subsequent requests use that returned version:

```json
{"op":"qualify","version":4,"predicate":{"op":"caps","values":[0,null]}}
{"op":"select_qualified","version":4,"predicate":{"op":"true"},"ordinal":"7"}
{"op":"rank_qualified","version":4,"predicate":{"op":"true"},"id":"7"}
{"op":"optimal","version":4,"weights":[1,1],"ordinal":"0"}
```

In a fresh process this example's root is version 4. In general, use the returned
value. Counts, ranks, ordinals, scalar scores, and resource values are returned
as canonical decimal strings. Inputs accept safe nonnegative JSON integers or
canonical decimal strings; values above JavaScript's exact integer range must
be strings.

`compile_dag` accepts the `projection` returned by native `project`. The client
validates topological child references and one-step horizon decreases.
`structure` and `follow` remain structural queries. `follow` returns one policy
layer without calculating its coordinate profile.

### Terminal predicates

A predicate is evaluated independently on each terminal resource vector. A
policy qualifies exactly when every terminal outcome satisfies the predicate
and the source's existing goal.

| Predicate | Meaning at one terminal vector |
| --- | --- |
| `{"op":"true"}` | No additional restriction |
| `{"op":"false"}` | Reject the terminal |
| `{"op":"caps","values":[limit,null,...]}` | Coordinate upper bounds; `null` leaves a coordinate unrestricted |
| `{"op":"linear","weights":[...],"bound":limit}` | Nonnegative weighted sum is at most the bound |
| `{"op":"and","args":[...]}` | All argument predicates hold |
| `{"op":"or","args":[...]}` | At least one argument predicate holds |
| `{"op":"not","arg":...}` | Negate the additional terminal predicate |

An empty `and` is true; an empty `or` is false. Weights and bounds are exact
nonnegative integers. Width must match the model dimensions. Negation cannot
turn a failed source goal into a qualified terminal.

The placement of universal quantification matters. Terminal `or` permits
different outcomes to satisfy different alternatives. It expresses
`every leaf satisfies A or B`; it does not require either `every leaf satisfies
A` or `every leaf satisfies B`. The executable campaign distinguishes these
cases.

`qualify` is count-only by default. Optional `"bounds":true` also asks for the
first and last original ranks. `select_qualified` takes a qualified ordinal and
returns its original rank plus one continuation layer. `rank_qualified` takes
an original rank and returns its qualified ordinal, or `qualified:false` and a
null ordinal when the original policy fails the predicate.

### All scalar optima

`optimal` minimizes the maximum weighted terminal cost over feasible policies.
The weighted sum is computed at each actual terminal before taking the maximum,
so mutually exclusive expensive resources remain correlated correctly.

The optimizer proposes a minimax bound. Qualification then uses that single
root bound at every terminal. It retains every globally optimal original
identity, including continuations that are worse than their local optimum but
still within the root bound. The Node client's reply includes the optimal
score, exact number of optimal identities, earliest original identity, chosen
qualified ordinal, and selected one-layer policy.

In the Node client, optional `ordinal` selects any member of the optimal family. Optional
`preferred` requests an original rank and is honored if it is globally optimal;
otherwise the earliest optimum is selected. These options are mutually
exclusive. The reply is null when no policy satisfies both the source goal and
the additional predicate.

Native `optimal` requires `predicate`, `weights`, and `ordinal`. It returns the
selected original identity without a separate earliest-identity field, has no
`preferred` option, and refuses an empty qualified family.

The native lane independently validates the proposed bound using exact family
counts: at least one policy must qualify at the bound, and, unless the bound is
zero, none may qualify at the bound minus one. For natural-valued objectives,
these facts establish global minimality. The checker reuses the same
source-bound counting algebra instead of trusting the optimizer's proposal.

## Native source and continuation boundary

Native `project` takes `source:"program"` or `source:"systems"`, a source
`recipe`, and a reachable-node `limit`. Recipe entries use the existing source
decoder and transition authority, with a preflight that permits source updates
and refuses legacy policy-materializing operations before replay:

| Source | Permitted recipe operations |
| --- | --- |
| Program | `start`, `incremental`, `revise`, `replan` |
| Systems | `start`, `adapt`, `catalogue`, `advance`, `migrate`, `parameters` |

Historical program recipes containing legacy `prepare`, `tick`, or `continue`
are not imported by this lane. Native symbolic continuations execute through
the new retained cursor. Systems `advance` and `migrate` recipe entries still
reconstruct their actual source state and remaining budget.

Projection builds only states reachable
within the current finite horizon. Memoization compares the full state and
remaining depth. A cache-key hint cannot identify a source state by itself.

Every projected node is independently checked against the source:

- At a leaf, the complete terminal resource vector and source goal agree.
- At an internal node, the ordered actions and distinct ordered outcomes agree.
- Every child precedes its parent and has the actual source successor state at
  one less remaining step.
- The root identifies the current full state and horizon.

These checks preserve accumulated resources, the original comparison baseline,
active models, and the remaining lifetime migration budget. Typed actions and
outcomes receive canonical positional encodings in the wire graph.

Requests after projection carry the returned `generation` and `seq`.
`qualify` and `inspect` read the current projection. `select` chooses a qualified
ordinal, `accept` checks a proposed original rank, and `optimal` selects from the
checked optimal family. Accepted selection updates the native cursor and
sequence. Stale source bindings and infeasible proposals are refused.
A new `select`, `accept`, or `optimal` request establishes a new commitment at
the current state; read-only queries preserve the retained commitment.

`continue` identifies the realized local outcome. The native source computes
the selected action's successor, checks the corresponding projected child,
and retains its continuation rank with the original predicate and scalar bound.
Programs additionally require the observed state and charge prescribed by the
existing program interface. A refused request leaves the accepted session
available for subsequent requests.

The Node client never supplies a new source goal, accumulated cost, baseline,
migration budget, or authoritative successor. An exported graph is an
inspection and proposal interface; native state remains execution authority.

## Why the representation is exact

A leaf has one original identity and zero or one qualified identity. Ordered
alternatives concatenate their catalogues. Distinct outcomes form an ordered
Cartesian product of continuations. For total count `T` and qualified count `Q`:

```text
T(choice X Y)  = T(X) + T(Y)
Q(choice X Y)  = Q(X) + Q(Y)
T(product X Y) = T(X) * T(Y)
Q(product X Y) = Q(X) * Q(Y)
```

Product selection decomposes the qualified ordinal using qualified-count
radices, then recombines the selected child original ranks using total-count
radices. Using qualified radices for that second step would erase infeasible
holes and change original identities.

`SymbolicFamily.lean` proves counts, exact selection, boundedness, completeness,
inverse positions, and uniqueness. It connects the denotation to
`AdaptiveFrontier.enumerate` and `GoalFrontier.feasible` through the existing
`IncrementalPolicy.fresh_exact` theorem. Source theorems cover admissibility,
universal terminal goals, retained outcomes, predicate relaxation, the checked
optimum boundary, and all original scalar-optimal identities.

`SymbolicProjection.lean` checks finite source-local facts and proves that an
accepted graph unfolds to the authoritative source family. Its reference
unfolding is separate from runtime count storage. `SymbolicDAG.lean` supplies the
shared cached recurrence and validates actual inverse-rank memo transcripts.
`SymbolicDecode.lean` checks one-layer action order, child bounds, and original
rank recomposition. It proves that the child identity is the selected parent's
exact outcome continuation. `OnlineSymbolic.lean` uses these proof-producing
checks to construct its graph-indexed cursor and execute the certified action
for both existing source backends.

The JavaScript implementation is independently exercised against explicit
enumeration and the native adapter. Compatibility histograms and weighted
profile selectors remain executable algorithms with oracle evidence. This
change does not claim a universal Lean theorem about JavaScript execution or
every histogram query.

## Validation and practical limits

`symbolic_native_check.py` is mandatory in the complete cold gate. It runs the
actual Node CLI, independent ordered-tree oracles, both native source adapters,
refused requests, retained continuations, and complete captured replies checked
by ordinary Lean kernel reduction. Mutated count, rank, goal, successor, and
correlated-objective receipts must fail at the intended false proposition. A
timeout, crash, missing import, or unrelated diagnostic fails the check.

The deterministic report is `solver/results/symbolic-native.json`. The full
gate reruns every prior campaign, audits all source and generated theorem
axioms, preserves the original 58-theorem baseline, and binds the unchanged
shared binary, executable inputs, example bytes, and expected reports.

### Recorded execution

The complete symbolic campaign runs the actual Node protocol twice and the
actual native protocol twice, requiring byte-identical replies within each
pair. The report records 27,081 Node replies per run and 595 native replies per
run, with another 608 native-to-Node bridge replies. Independent small-tree
oracles check 1,282 ordered identities, 210 predicate families, 12,820 inverse
ranks, 6,793 qualified selections, and 5,026 optimal selections.

| Actual case | Shared source graph | Exact policy family | Observed result |
| --- | --- | --- | --- |
| Program diagonal, depth 28 | 58 nodes, 84 edges | 268,435,456 scalar-optimal original identities | Selects the last identity and executes two observed continuations |
| Program binary, horizon 16 | 17 nodes, 64 edges | `2^65535` identities | Executes all 16 observed continuations to the source goal |
| Program correlated, horizon 16 | 49 nodes, 276 edges | `3^65535` total; `2^65535` scalar-optimal | Optimum 10; executes all 16 observed continuations |
| Masked child choice | Small explicit source | Both globally optimal identities retained | Original ID 1 keeps a cost-2 child despite a local cost-1 alternative |
| Funded migration | Existing adaptive-system source | Selected funded continuation | Actual cost 1, reference cost 10, remaining migration budget 0 |

These large-family lazy queries construct zero coordinate histograms, profile
products, or dominance comparisons. The separate measured depth-12 coordinate
baseline constructs 4,096 profiles, performs 8,214 profile products, and makes
8,415,254 dominance comparisons. The depth-28 coordinate histogram was not
constructed; this is a measured smaller baseline and an actual larger lazy
execution, not a same-size elapsed-time comparison.

For the correlated horizon-16 case, original-rank selection and inverse-rank
admission each record 63 rank-transform visits, including 30 memo hits. These
counters measure the named transformers; independent certificate validation is
additional work. The total policy count has 103,871 bits and 31,269 decimal
digits. Exact arithmetic is also exercised with native 81-bit terminal values
and 161-bit weighted scores. Both 1,024-argument AND and OR predicates survive
selection and observed continuation.

Ten complete captured native replies receive ordinary-kernel equality proofs.
Five deliberately false receipts test count, rank, goal, successor, and scalar
correlation. These finite receipts complement the general source and rank
theorems; the full gate status is recorded in [VALIDATION.md](VALIDATION.md).

Structural sharing does not make every problem small. Reachable source states
can grow exponentially, coordinate histograms can have exponentially many
distinct profiles, and count/rank integers have real bit complexity. Arbitrary
rank traversal can require many distinct `(node,rank)` pairs. Explicit node,
edge, count-bit, predicate, and optional histogram budgets apply in the Node
client. Native projection separately bounds source nodes, count bits, rank
visits, JSON input, and funded routes. It refuses more than 100,000 routes or
100,000 total route entries before materializing them; accepted lifetime
migration budgets are preserved exactly. The horizon cap alone is not a
resource guarantee.

This is exact finite-horizon reasoning over the supplied semantics. Generic
proofs permit arbitrary state carriers; current native wire adapters use the
existing program and funded-systems recipes. There is no claim of automatic
program extraction, stochastic or infinite-horizon optimality, durable or
authenticated Node versions, verified machine-code compilation, physical
observation fidelity, or a universal polynomial-time bound.

## Demand-driven Pareto pages

`frontier` accepts a client version, optional terminal predicate, and page
limit (1..1000). `frontier_next` accepts the returned cursor and an optional
limit. Each page returns nondominated coordinate profiles, exact identity
multiplicities, first and last original ranks, and the terminal qualification
predicate for that entire profile family. A non-null cursor identifies an
immutable, process-local remaining search; old cursors may be replayed even
after another source revision. An empty remaining box set is the completeness
criterion. Cursors are not persistent or authenticated.

The algorithm first collects the finite sorted domains of reachable terminal
coordinates. Each feasible policy profile is a coordinatewise maximum of
terminal vectors, hence lies in those domains. The upper box of domain
maxima covers every feasible profile. Each query for a box is the existing
universal terminal predicate conjoined with coordinate caps. An upper box
has a policy precisely when that exact family count is nonzero.

In any nonempty upper box, successive coordinate bisection finds its
lexicographically minimal feasible profile p. Every strict dominator of p
would also be in that box and lexicographically smaller. Thus p is globally
nondominated among policies satisfying the base predicate. The exact family
count at p equals its multiplicity, since no smaller feasible profile exists.
The existing family rank selector recovers all original identities, even
where local child dominance is masked by another outcome. The predicate
can be sent directly to native qualify/accept for source-bound admission.

Remove the upward orthant of p from every remaining box. For each coordinate
whose index in p is positive, intersect the box with the preceding coordinate
domain bound; the union is precisely the box minus the orthant. Empty boxes
are discarded by exact qualification and subsumed boxes are removed. This
maintains the invariant that the remaining union covers exactly the feasible
profiles not weakly dominated by a previously emitted point. Consequently a
completed page sequence is exhaustive and emits no duplicates. An incomplete
page never asserts completeness. This argument is not a new Lean proof of the
box algorithm; native family counts and rank checks retain their existing
proved semantics.

The client uses the same shared DAG and predicate counts as scalar reasoning;
it does not construct a histogram or explicit policy trees. Bisection is over
distinct reachable coordinate values, not integer bit ranges. The new
`symbolic_frontier_check.cjs` compares every emitted point, multiplicity,
rank and paginated coverage with an independent explicit-tree oracle, and
includes a 32-axis example with 2^32 distinct profiles but one Pareto profile.
This is not a polynomial bound: a frontier itself may be exponentially large,
and the number of overlapping residual boxes and exact count queries may grow.
Cursor and query work budgets are explicit; no physical memory/time guarantee
or native proof of page completeness is claimed.

### Independent source-bound frontier verification

`symbolic_frontier_verify.py` accepts a proposed sequence of points and a
completion claim, and only needs the existing exact native family count and
selection operations as its authority. It starts from an **unbounded** box,
not the client's claimed coordinate domain. For every point it checks exact
multiplicity, both original-rank endpoints, the canonical predicate, and
absence of a strictly dominating profile (one strict coordinate cap per
positive coordinate). It independently subtracts the emitted orthants and
checks whether any feasible box remains. It refuses duplicates, omissions,
false counts/ranks/predicates and false completion. Work exhaustion is a
refusal, not evidence. This is an executable verifier over the Lean-owned
family oracle; the Python orchestration itself is not kernel verified.
The native gate campaign covers both actual source adapters, goal failure,
masked child ties, and a 32-axis source program.
