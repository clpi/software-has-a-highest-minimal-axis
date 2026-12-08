# Symbolic policy projection (experimental)

This executable is a finite-horizon projection of the ordered enumeration in
`AdaptiveFrontier.enumerate` and its profile in `AdaptiveFrontier.profile`.
It is **not** a substitute for the Lean-owned admission rules, native
`OnlineAdaptive` interpreter or its proof certificates. A future adapter must
derive the ordered menus and terminal resources from that existing authority,
including accumulated costs, original baseline, migration budget and goals.
No migration, execution, external measurement, or release admission is performed here.

## Contract

`node solver/symbolic_policy.cjs` executes the independent explicit-oracle
campaign. `node solver/symbolic_cli.cjs` accepts JSON Lines. Prepare takes a
finite, explicit state table, unique ordered action and outcome identities
(strings or safe nonnegative integers), nonempty menus, a root state index
and a horizon in 0..512. Terminal resources are nonnegative integers, supplied
as safe JSON numbers or canonical decimal strings; null denotes an infeasible
terminal goal. An infeasible tree retains its original catalogue ordinal but
is excluded from feasible profiles. Edges do not add costs: the state must
carry all accumulated resource facts, exactly as the cited AdaptiveFrontier
terminal profile does. All result counts and ranks use decimal strings.

Example:
```json
{"op":"prepare","model":{"dimensions":2,"states":[{"terminal":[0,0],"actions":[{"id":"a","outcomes":[{"id":0,"next":0},{"id":1,"next":0}]},{"id":"b","outcomes":[{"id":0,"next":0},{"id":1,"next":0}]}]}]},"state":0,"horizon":4}
```
The root version is returned, along with exact profile counts, smallest
enumeration ordinal per profile, and nondominated profile buckets.
`inspect` takes version/id and returns one layer of the policy with exact
continuation references. `select` takes version/profile/ordinal and selects
the ordinal-th member of that profile bucket in original catalogue order.
`summary` takes version. `optimize` takes version/weights and kind
(envelope or scalar); envelope restricts to frontier identities and optionally
honors a preferred globally ranked identity on a tied optimum. Scalar returns
a minimax witness, not necessarily the earliest global identity among all
minimax ties. Old versions remain queryable in the same process; prepare on
an earlier model reuses exact signatures. Versions are process-scoped,
not semantic identities, not persistent or remotely authenticated.

## Derivation

For a subproblem (state,remaining), let T be the number of all ordered
trees, H(p) the count of feasible trees with coordinatewise terminal maximum p,
and R(p) the first original ordinal with that profile. At a leaf T=1;
H is one at the terminal vector (or zero everywhere for an infeasible goal).
At an action, trees are the ordered Cartesian product of the distinct outcome
continuations. For successive factors X,Y, their product obeys

    T(XY) = T(X) T(Y)
    H_XY(p) = sum_{max(x,y)=p} H_X(x) H_Y(y)
    R_XY(p) = min_{max(x,y)=p} (R_X(x) T(Y) + R_Y(y)).

Alternatives concatenate: sum their counts, sum the histograms, and shift
their first ranks by the total counts of preceding actions. Induction on
horizon and on outcome list length establishes these equations: the map
(i,j) -> i*T(Y)+j is a bijection from the ordered product to its ordinal
interval, and every pair has exactly one componentwise maximum. Filtering
root profiles by strict coordinate dominance is equivalent to filtering
all feasible identities, since dominance depends only on profile, and
equal profiles never strictly dominate. Do NOT prune dominated child
profiles before convolution: a worse child can become tied at a parent.

For order statistics, give each policy with profile p an integer multiplicity
w(p). Choose the first action whose weighted interval contains the ordinal.
Given the already chosen prefix profile x, a candidate child profile y has
weight sum_z H_suffix(z)*w(max(x,y,z)). Recursing on the child selects its
global ordinal and a residual ordinal within its weight. Pass that residual
to the suffix. Induction on factors and horizon proves this traverses the
same ordered multiset as explicit enumeration. Set w=1 at a requested
profile and 0 elsewhere for exact bucket selection. If all identities have
one profile and are feasible, direct division gives rank and residual
without expanding a tree.

Signatures contain state index, remaining horizon, dimensions and either
the terminal vector/goal or the entire ordered action/outcome structure
with exact archived child version references. No hash is treated as identity.
Children are resolved from the current input before parent lookup.
Induction on horizon establishes same signature implies same ordered
policy structure and histogram; old version references are immutable within
the process. This is a mathematical argument, **not a Lean theorem**.

Scalar minimax uses the weighted terminal vectors and a separate dynamic
program over these same child references: max over outcome minima, then min
over actions. It is deliberately not derived from coordinate envelopes,
which destroy correlations. Neither algorithm certifies model faithfulness.

## Evidence and limits

The embedded campaign compares all identities, all profile bucket ordinals,
root frontiers, recursive selected continuations and both objectives against
an independently enumerated oracle; it edits and restores input models.
There are explicit correlation and masked-dominance controls. The stationary
binary example at horizon 16 represents 2^65535 policies and their exact
equal-profile frontier using 17 versions. It checks selected ordinals
including the final identity without enumerating trees. Counts have real
bit complexity (the count itself may need exponentially many bits in horizon).
General histogram products can still grow combinatorially in distinct profiles.
Pair comparisons are over profile buckets, not policy identities; no claim
of worst-case polynomial complexity or physical end-to-end speedup is made.
Deterministic work and integer-width guards refuse oversized operations; they are not physical memory or time guarantees. Arbitrary input size and retained archives still require operational controls. There is no durable archive, authenticated proof receipt, native
adapter, stochastic/infinite horizon, or complete automated program extraction.
The next admission boundary is a kernel-checked histogram and weighted rank
theorem against AdaptiveFrontier plus a native adapter and full frozen gate.

## Demand-driven threshold projection

Prepare with `"mode":"count"` builds the same ordered version graph without
constructing any histogram. Each node retains total/feasible count and the
coordinatewise minimum and maximum feasible profiles. A histogram is computed
only when requested by summary, exact profile selection, or envelope weighting.
All version references remain the same across the modes.

For upper bound b define C(s,h,b) as the number of original policy identities
whose every terminal leaf is feasible and coordinatewise <= b. For a leaf
it is 0 or 1. For an internal node the exact recurrence is

    C(s,h,b) = sum_a product_o C(next(s,a,o),h-1,b).

A child bound is the same b because profiles combine by componentwise maximum.
There is no need to enumerate profiles at all. Memoize exact (version,b)
queries and shortcut by the coordinate extrema. This is an exact threshold
count, not a heuristic. `count_under` queries it; `select_under` takes
a bound and an ordinal in the filtered ordered space and recovers the original
global rank by the same ordered action intervals and mixed radices, but uses
C for filtered radices. Infeasible branches retain their original rank gaps.

`frontier_points` computes a deterministic prefix of the distinct exact
frontier, with profile multiplicity and first rank, without materializing
dominated profiles. Begin with the upper box of coordinate maxima. Find a
feasible lexicographically minimal point by successively bisecting each
coordinate with the threshold oracle. Any strict dominator would be in the
same box and lexicographically smaller, which is impossible. Remove the
point's weakly dominated orthant from **all** remaining boxes by replacing
each box b with the union of boxes whose i-th bound is min(b_i,p_i-1),
for every positive p_i. Remove empty and subsumed boxes. This is exact set
subtraction; overlapping boxes do not duplicate an emitted point because its
whole dominated orthant is removed globally. Each emitted nondominated point
has C(p) identities, since a strictly smaller feasible profile would dominate
it. Empty boxes establish completion; a limit returns an explicit incomplete
prefix, never a falsely complete frontier. Repeated calls currently restart
box enumeration. No persistent cursor is claimed.

There are guards for input dimensions/menu sizes, exact integer width
(262144 bits), reachable work, histogram products and comparisons,
bounded search and selection. Failed preparation does not publish partially
constructed graph versions; derived caches on old nodes may be populated.
This does not enforce a physical memory/time cap. A count of 2^65535 still
fits, while the horizon-20 binary count is refused before multiplication.

The additional 32-dimensional adversary has 2^32 distinct profiles, of which
one is nondominated. The count-only preparation and exact frontier query
construct no profile histogram. This distinguishes threshold projection from
merely grouping equal profiles. Worst-case output and threshold/box complexity
remain large. This is still an experimental JavaScript implementation; the
new arguments require kernel proofs and a faithful native adapter before
admission.
