# Ordered lawful variations and induced behavior changes

`variations.py` implements the public operations described by SPEC section 5.
The finite-table HMA solver continues to implement section 7. Both interfaces
use the same validated schema-1 input table and typed scalar equality.

## Commands

Write a request object to a JSON file and supply it after the instance path:

```sh
python3 solver/variations.py solver/instances/X.json request.json
```

The three request forms are:

```json
{"op":"enumerate","axes":["a"]}
```

```json
{"op":"image","axes":["a"],"pair":[0,4]}
```

```json
{"op":"compose","axes":["a"],"first":[0,4],"second":[4,0]}
```

The Python API is `Space(instance, axes)` with `enumerate`, `lawful`, `image`,
`compose`, and `export`. The command dispatcher is `dispatch(instance, request)`.
Unknown fields, duplicate axes, unknown axes, invalid row indices, Boolean row
indices, unlawful endpoint pairs, and noncomposable pairs are rejected.

Every response includes the canonical axis/component order, the canonical rows,
selected axes, and a SHA-256 of the normalized complete input. Pair indices are
scoped to that input. The same index in a different table need not denote the
same configuration. Reordering declarations without changing their meaning does
not change response bytes or row identities.

Rows are ordered lexicographically by their complete configurations, with
typed label order null, Boolean, integer, string. The values `false`, `0`, and
`"0"` remain distinct. Returned images contain the original JSON behavior
labels in the displayed component order.

## Exact behavior

For a selected axis set S, `enumerate` returns every ordered pair of contract
rows agreeing outside S. It includes every identity pair and both directions
of every lawful nonidentity variation. The implementation groups rows by their
off-S coordinates and traverses the resulting fibers in canonical row order.
It never changes the contract to include a missing configuration.

`image` returns both complete behavior endpoints, implementing
`T_S(x,y) = (F(x),F(y))`. It requires the supplied pair to be a lawful
S-variation. Components outside the engaged structure are returned too;
their preservation is not implied by the highest-minimal theorem.

Preserving an engaged hyperedge also does not preserve every joint behavior
pair within that edge. For `p = a xor c`, `q = a`, and the edge `{p,q}`, the
highest-minimal choice `{a}` preserves the edge but can only toggle `p,q`
together. The full axis set can toggle `p` alone by varying `c`.
[VariationControls.lean](../proof/VariationControls.lean) proves this
counterexample against the original `Hma.highest` predicate and the actual
ordered variation images. Engagement means every component is live; it does
not mean equality of the complete behavior relation.

`compose` accepts `(x,y)` followed by `(y,z)` and returns `(x,z)` and its
behavior image. It requires the *same configuration* at the shared endpoint.
Equal behavior at two different configurations is insufficient. The original
variation composition theorem guarantees that the result is lawful. Identity
and composition of images agree with the original `Hma.trans` definitions.

The empty contract has no variations. A singleton contract has its identity
variation. Empty selected axes allow only identity configurations, since table
configurations are unique. The full axis set allows every ordered pair, so
output can have the square of the contract's row count.

## Proof and checked implementation

[LawfulVariation.lean](../proof/LawfulVariation.lean) supplies finite index-based
operations and proves their correspondence with the existing definitions:

| Theorem | Meaning |
|---|---|
| `lawful_exact`, `enumerate_original` | Accepted and enumerated row pairs are exactly original `Hma.variation` witnesses |
| `transform_original`, `image_original` | Behavior endpoints are the original `Hma.trans` image |
| `identity_lawful`, `identity_image` | Every contract row has its lawful identity and corresponding behavior identity |
| `compose_exact`, `composition_lawful` | Composition accepts exactly lawful pairs with matching configuration endpoints and returns a lawful result |
| `composition_enumerated`, `composition_image` | The result occurs in the complete enumeration and its image composes |
| `compose_identity_left`, `compose_identity_right` | Both executable identity laws |

`variation_check.py` is mandatory in `proof/check.sh`. Its independent decoder
constructs the original Lean instance and compares every emitted pair and image
with the executable views above. Small cases additionally produce ordinary-
kernel certificates for the actual complete ordered pair and image lists.
Dense arena checks execute the Lean definitions through a compiled reference.
The original `Hma.lean` and `Controls.lean` sources remain unchanged.

The recorded validation covers all subsets of X, D, both E cases, tie,
typed-weighted, and empty-universe. Arena checks the empty and selected `count`
subsets. That is 47 subset cases, 4,035 ordered variations across those cases,
90 kernel receipts, and 21,557 composition acceptance/refusal checks. It also
requires exact bytes across two fresh processes and declaration permutations.
An omitted identity is explicitly rejected by the kernel as a false claim.
The full result is [results/variations.json](results/variations.json).

The Python API is an implementation checked against proved definitions. This
does not assert a universal correctness theorem for its parser, Python runtime,
or every possible execution. The Lean correspondences are general theorems
under their declared finite-instance assumptions.
