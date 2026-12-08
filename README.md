# software-has-a-highest-minimal-axis

A qualified parametric system — named axes, a contract of
allowed configurations, a behavior function on finite
components, and a hypergraph joining the components —
always has a highest minimal axis vector: an inclusion-minimal axis
set whose variation inside the contract already produces
the full emergent live interacting structure, and among
those minimal sets one whose refinement vector
(mu, lambda), emergence first and live count second, is
maximal. The induced transformation from variations of
that minimal vector to behavior variations loses no
engaged hyperedge.

## Contents

- [solver/SYMBOLIC-POLICY.md](solver/SYMBOLIC-POLICY.md) — exact predicate-qualified
  policy families over a checked native source DAG, all scalar-optimal original
  identities, lazy coordinate profiles, and retained program/system continuation.
- [solver/SESSION-GUARANTEES.md](solver/SESSION-GUARANTEES.md) — complete program
  request-history proofs, exact incremental policy repair, retained evidence and
  bounds, transport failure controls, and input-bound validation receipts.
- [solver/INCREMENTAL-POLICY.md](solver/INCREMENTAL-POLICY.md) — scored-policy
  repair across semantic revisions, historical reuse and exact Pareto tables.
- [solver/SYSTEMS-REPAIR.md](solver/SYSTEMS-REPAIR.md) — the shared repair engine
  for funded systems, sequence-preserving preparation reuse, correlated scalar
  minimax, and complete cache-state receipts.
- [solver/CERTIFICATE-CHECKING.md](solver/CERTIFICATE-CHECKING.md) — linked
  kernel certificate prefixes, preserved proof obligations, and measured memory
  use for the complete exponential campaign.
- [solver/VARIATIONS.md](solver/VARIATIONS.md) — SPEC section 5's ordered lawful
  variations, induced behavior images and composition, with a checked
  counterexample to stronger joint-behavior coverage.
- [solver/SYSTEMS-REASONING.md](solver/SYSTEMS-REASONING.md) — arbitrary-state
  machine/resource semantics, exact finite behavior and improvement checking,
  canonical hypergraph refutations, complete workload measurements and capability
  portfolios, state-preserving funded migrations, and finite-horizon minimax
  control over accumulated additive and peak resources.
- [solver/COMPOSITIONAL-REASONING.md](solver/COMPOSITIONAL-REASONING.md) — exact
  Pareto computation over finite coupled decision graphs, selected leaf
  reconstruction, cumulative certified evidence across revisions and branches,
  conflict-aware qualification, and streaming autonomous HMA arrivals/replay.
- [solver/PARAMETRIC-REASONING.md](solver/PARAMETRIC-REASONING.md) — persistent
  online execution, exact Pareto frontiers and all-parameter regions, incrementally
  recertified finite-horizon control, complete frontiers of budget-feasible
  adaptive policies, constructive selection of every Pareto identity, retained
  successor evidence, and native autonomous qualification with measured-cost admission.
- SPEC.md — the object, defined at agent proof
  resolution: the universe, variation and liveness, the
  emergence measure and the refinement vector,
  sufficiency, minimality and highest minimality, the
  induced transformation, the named Instances X, D, and
  E, the solver contract, and the theorem list.
- proof/ — the founding Lean core: 58 theorems (the finite list
  machinery, monotonicity L1, structure forcing L2,
  existence T1, minimality T2, maximality and rho
  uniqueness T3, functoriality T4, the degenerate
  characterization T5 with its empty and singleton
  contract corollary, the corrected dead axis facts, and
  sixteen standing controls on Instances X, D, and E).
  The family gate: proof/check.sh, cold, Lean 4.19.0,
  warnings as errors, escape scan, dependency audit
  inside {propext, Classical.choice, Quot.sound}. Gate
  verdict at founding: PASS. The original 58 theorem sources and their
  per-theorem axiom sets are retained by the current gate.
- solver/ — a deterministic executable implementation of SPEC.md section 7,
  an independent decoder and Lean-definition checker, X/D/E fixtures, and the
  recovered 1,152-row arena instance. The solver returns the chosen vector,
  every minimal vector, per-axis dispositions, and every subset's measurements.
  It is an **implementation checked against the proved definitions**, not a
  new theorem establishing correctness of the Python program for all inputs.
- proof/FiniteCheck.lean — five additional bridge lemmas equating executable
  finite-table views with the existing `Hma` definitions. These support the
  checker; they do not prove the external solver or decoder correct.
- [solver/README.md](solver/README.md) — input/output contract, commands,
  checking mechanism, results, and the not-landed / cannot-say list.
- proof/ExecutableWitness.lean, CertifiedTable.lean, CertifiedReplay.lean —
  the actual materialized Lean witness engine, complete result renderer, and
  carried certification/replay protocol, with correctness proofs. The Python
  implementation is checked against this executed reference as well as the
  original definitions. Concrete incremental kernel certificates validate
  supplied cache transitions and complete supplied outputs.
- proof/ReconcileTotality.lean, OnlineHmaTotality.lean — exact reconciliation
  admission conditions and native compatible-update acceptance, deriving the
  entire result's equality with fresh solving over the original definitions.
- proof/ParetoAspiration.lean, PolicyAtlas.lean — a parameter family whose
  selectable identities are exactly the complete frontier, and a finite
  state-by-horizon policy atlas that reuses complete successor problems.
- proof/HmaQualification.lean, OnlineQualification.lean — one native loop that
  selects a batch, executes the certified witness update, checks actual work
  against the model, and admits the outcome while preserving the component budget.
- proof/ParetoComposition.lean, ParetoCircuitSemantics.lean,
  ParetoCircuitRealization.lean — finite dominance coverage, exact full-graph
  frontier and ranking, every identity's constructive preference, and selected
  derivation reconstruction through compatible additive composition.
- proof/EvidenceArchive.lean, ParetoCircuitWork.lean, QualifiedEvidence.lean —
  exact semantic reuse, cumulative distinct-key work, validated reconstruction,
  branch merge and append-only positive/negative qualification evidence.
- proof/BinaryCircuit.lean, StreamingQualification.lean — an exponential-choice
  family with proved linear counted evaluation work, plus corpus extension and
  reconstructed empirical work for the autonomous qualification loop.
- proof/CircuitHypergraph.lean — exact identification of the entire circuit
  decision universe with the pinned all-premise hypergraph closure, including
  incremental support and cross-input compounding.
- [solver/arena/README.md](solver/arena/README.md) — exact source pin,
  reproducible arena extraction, and lossless table encoding.
- proof/Arena.lean, proof/Expect.lean — the coded arena module and the
  expectations program from pull request 3, landed by the round 16
  conflict resolution: the arena instance as coded Lean data at seeds
  11 and 23 (instance files under solver/provenance/, in the landed
  branch's array format, kept as provenance beside the arena instance
  of record above — outside solver/instances/, whose inventory the
  gate fixes explicitly), with the computation identities the expectations
  rest on printed in proof/Axioms.lean and audited by the same gate.
  The branch's own gate script and solver were not landed: the solver
  of record and the gate of record are the ones above, and the
  branch's Python companions (arena model, encoder, canonical
  renderer, checker) are kept in solver/ as provenance for how the
  coded arena was built.

## Headline results

- Monotonicity (L1): under a subset of axes, the live
  set, mu, and lambda all grow.
- Structure forcing (L2): a sufficient axis set engages
  exactly the hyperedges the full axis set engages; the
  positivity of the hyperedge weights is load bearing,
  through a strict sum step.
- Existence (T1): every instance has a highest minimal
  axis set, by descent on axis count to a minimal
  sufficient set and ascent on the refinement coordinate.
- Minimality (T2): every proper subset of a highest
  minimal set has mu strictly below the full mu.
- Maximality and uniqueness (T3): a highest minimal set
  stands over every minimal sufficient set in the
  lexicographic refinement order, and any two highest
  minimal sets share the same rho.
- Functoriality (T4): variations compose, the induced
  transformation respects identity and composition, and
  it preserves the engaged structure exactly.
- Degenerate characterization (T5): no proper subset of
  the full axis set is sufficient if and only if every
  highest minimal set is the full axis set. Instance D
  is the whole set case; under an empty or singleton
  contract the unique highest minimal vector is the
  empty set (Instance E).
- Highest is not vacuous (Instance X): {a} and {c} are
  both minimal sufficient, rho({a}) = (1, 3) against
  rho({c}) = (1, 2), so {a} is the unique highest
  minimal vector and {c} is minimal but not highest.
- The dead axis correction: axis c of Instance X is
  emergent-dead and {c} is minimal sufficient, so a dead
  axis can belong to a minimal sufficient set. The true
  claim, proved in the core, is that removing a dead
  axis is already sufficient, so a dead axis makes the
  full axis set non-minimal.

## Gate

Run from the repository root with Lean 4.19.0, Python 3.10 or newer,
and Node.js on the path:

    LEAN=lean sh proof/check.sh

The gate cold-compiles every Lean file in the repository with warnings as
errors, audits the unchanged original 58 theorems and every added proof, checks
the arena's source/table correspondence, compares every solver result with
Lean's definitions, checks incremental outputs at every campaign prefix, restores
checkpoints and replays their suffixes, and compares two independent processes
byte for byte for each original and restored campaign. Four upstream hypergraph
modules are verified against their recorded pin and digests. The complete
minimal list can be exponentially large; `proof/Exponential.lean` proves an
actual HMA family with `2k` axes, `2k+1` distinct rows, and exactly `2^k` highest
minimal vectors.
Wrong outputs, incomplete results, stale recorded outputs, malformed input,
missing tools, or checker failures reject the run. GitHub Actions runs the same
gate. The current receipt is [proof/CHECK.log](proof/CHECK.log); complete
per-instance outputs are in [solver/results](solver/results).

For example:

```sh
python3 solver/solve.py solver/instances/X.json
python3 solver/solve.py solver/instances/arena.json
```

The arena selects `{count}`, with `rho = (4,5)`. Its full minimal list is
`{count}`, `{material}`, `{motion}`, `{place}`, all with the same `rho`.
The name-order tie break chooses `{count}`. Inclusion minimality does not mean
minimum cardinality: the `tie` control deliberately chooses `{a,b}` over `{c}`.

## Incremental reconstruction and replay

`solver/incremental.py` maintains pair-witness multiplicities and updates only
the superset cones whose support becomes present or absent. It supports row
append, withdrawal, atomic behavior replacement, edge/weight edits, and explicit
schema rebases. It retains current input and derived support counts, with no
stored event history or individual pair records. Checkpoints keep current input,
sequence/epoch boundaries, and work counters; restoration reconstructs the caches.
Historical metadata is retained only when needed to reconstruct or replay a
promised observation. A compact checkpoint does not promise discarded-prefix replay.

The imported family hypergraph closure is connected directly to `Hma.live` and
`Hma.engaged` in `proof/HmaGraph.lean`. `proof/Incremental.lean` proves row-witness
cache preservation, mixed insertion/withdrawal prefixes, replay composition,
checkpoint suffix equivalence, and sequence fencing in the mathematical model.
`proof/IncrementalCounts.lean` proves exact subset, affected-cone and cumulative
pair counts. The Python implementation remains checked against those definitions;
it is not universally proved by these mathematical results.

The materialized Lean backend closes the separate implementation gap:
`ExecutableWitness.lean` proves its actual `Std.HashMap` transitions,
including behavior-compatible reuse, current-support bounds and reconstruction
equivalence. `CertifiedTable.lean` proves its complete returned structure and
lexicographic tie-break. `CertifiedReplay.lean` carries those proofs with each
state and checks that active rows reconstruct the requested input before
returning a result. It also covers schema changes between different finite
carrier types and the sequence/epoch boundary.

```sh
LEAN=lean python3 solver/certified.py solver/instances/X.json
```

This command cold-builds the backend and executes it twice, requiring exact
byte agreement. See [solver/CERTIFIED-EXECUTION.md](solver/CERTIFIED-EXECUTION.md)
for the proof chain, incremental certificate mechanism, and execution boundary.

## Online parametric decisions

The fixed native reasoning executable reads new inputs and observations while
retaining the proved materialized state. It includes exact catalogue Pareto
frontiers, symbolic linear parameter regions, a globally optimal finite-horizon
scalar controller with materialized dependency updates, and complete adaptive
policy Pareto frontiers. The policy lane carries remaining component budgets so
continuous replanning preserves its initial vector commitment.

```sh
LEAN=lean python3 solver/reasoning.py policy < requests.jsonl
```

`HmaPareto.lean` connects the resource view directly to the certified HMA renderer
and original minimality/liveness definitions. The autonomous gate executes
selected batch actions against the real HMA runtime, checks the empirical result
and pair-work receipt, then admits the outcome. It covers every batch-size policy
within its explicit finite horizon. See the [reasoning contract](solver/PARAMETRIC-REASONING.md)
for exact objectives, counting laws, protocol, proofs, and boundaries.

See [solver/INCREMENTAL-MODEL.md](solver/INCREMENTAL-MODEL.md) for exact theorem
boundaries, costs, compaction, and empirical validation, and
[solver/VALIDATION.md](solver/VALIDATION.md) for the delivered checks and limitations.
The previously merged `hma-table-v1` CLI remains available through
`python3 solver/solver.py solver/fixtures/x.json`; it adapts to the same solver.
