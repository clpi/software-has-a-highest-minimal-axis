# Validation and exact claim boundary

The deliverable is a deterministic finite-table solver and an incremental
materializer **checked against the proved HMA definitions**. The additional
Lean backend has proofs of its actual materialized witness transitions,
complete renderer, admission checks and replay protocol. Concrete incremental
kernel certificates validate supplied cache and output materializations.
These are not a universal correctness theorem for the Python implementation.

The original baseline is `63d9d3fdce1f81c81cd5cda2bd9850b0c1494646`.
The original `Hma.lean` and `Controls.lean` bytes and all 58 individual axiom
sets remain unchanged. The gate records the full current source/declaration
census, including 45 declarations imported unchanged from the existing
hypergraph model. The gate audits the entire loaded proof
environment, including generated theorem helpers, and rejects custom logical
axioms and proof escapes.

## Reproduce

```sh
LEAN=/path/to/lean-4.19.0/bin/lean sh proof/check.sh
```

Python 3.10+, Node.js, and the pinned Lean distribution's ordinary C compiler
support are required. The same cold gate runs in GitHub Actions.
[proof/CHECK.log](../proof/CHECK.log) is the complete recorded receipt.
It records the input digest, theorem dependencies, proof preservation,
source regeneration, each finite-instance outcome, and every gate result.
The machine-readable [proof/receipt.json](../proof/receipt.json) binds each
executable input and expected report, the theorem census/axioms, required check
outcomes and the exact shared native binary. CI preserves these with its
commit-labelled artifact; failed invocations replace stale pass status.

## Symbolic family qualification

The current source adds the shared symbolic family/projection/DAG proof modules,
the native `symbolic` lane, lazy Node family queries, and captured-output kernel
checks. Its required gate includes 30 commands: the 28 earlier commands, the
Node symbolic oracle campaign, and the native symbolic integration campaign.
The two JSONL source examples are included in the executable-input manifest.
The original 29 reports remain standing obligations; the symbolic report adds
the new source-adapter, rank, correlation, large-family, and refusal evidence.

The complete cold gate passed for source commit
`17fb21ee8fb9eedb7921c3047cd47c653cbc057f` in
[source-push run 48009512321](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/48009512321) and
[PR run 48009519079](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/48009519079). Both downloaded artifacts were
independently verified against the frozen source and reports. The PR synthetic
checkout `1131b000cf8a0c3fd6b2e5ac71ed7dbd263a055e` has the identical
source tree `09ff0992e3dd529f3b3e5ec51cfa85179e9abf74`.

The committed [receipt](../proof/receipt.json) and [complete log](../proof/CHECK.log)
are the exact bytes from the verified source-push
[artifact 16145014573](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/48009512321/artifacts/16145014573). The PR's separate
[artifact 16146273310](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/48009519079/artifacts/16146273310) independently qualifies the same
executable inputs, reports, and theorem ledger. Each run binds its own shared
native binary to the complete log and unchanged-binary checks.

| Complete symbolic qualification | Verified result |
| --- | --- |
| Executable inputs | 180; digest `de4943a2bafc2c63e83a6b2cfa7e8c0803fa7f91f188e87dc14335f1107b7c55` |
| Expected reports | All 30 exact; all 29 prior report bytes preserved |
| Mandatory commands | All 30 passed in the required order in both hosted runs |
| Cold compilation | All 89 Lean modules, once each in valid import order; warnings are errors |
| Named declarations | All 2,495 source/log/receipt bindings and axiom sets checked |
| Actual theorem environment | 6,115 constants including 3,620 generated helpers; zero custom logical axioms |
| Original baseline | All 58 source identities and individual axiom sets preserved |
| New symbolic receipts | 10 complete captured replies, 10 ordinary-kernel proofs, five intended logical-false controls |
| Standing incremental/circuit receipts | 555 generated incremental proofs and all 25 circuit cases, 30 circuit proofs, nine circuit false-claim controls retained |
| Source-push native executable | `181e2c2ff0f41e22b00a91bf421c430e007470adb5a3853ca398033975e97f69`, unchanged throughout that run |
| PR native executable | `181e2c2ff0f41e22b00a91bf421c430e007470adb5a3853ca398033975e97f69`, unchanged throughout that run |
| Complete gate elapsed time | Source push: 1621.803 seconds; PR: 1426.976 seconds |

Source-push ZIP SHA-256: `af32e36413a9c6b6bfef848527ecd02df05522659b4f0fea6c91e5541c754cd9`.
Committed receipt SHA-256: `342d9188f25d4ac1c0a2039a094e32e8b86109164633d88cd7cfcd2a09ff6dd3`.
Committed complete-log SHA-256: `d052daca1f5bb5b250e83eb2b3a5a66c1e135439cbfeaf1398462e5a243467bf`.
PR ZIP SHA-256: `611118ff1036939b9912c03195126298ad777d9a23c531664c8e6be34e5b5811`.

The artifact audit checks GitHub ZIP sizes and digests, exact member inventories,
source and execution commit/tree identities, run/job/attempt provenance, all
input/report hashes, complete source declarations and printed axioms, import
order, required commands, and the terminal full-gate result. The workflow
artifact binds the native executable's digest and unchanged assertion; it does
not contain the executable itself.

The separate local build has native SHA-256
`7c37b38c02cad78380689568d1823b70a4c64d3a8016a6569a2353873137c813`. Its bytes differ from the hosted build;
the local executable embeds its absolute Lean header installation path.
Cross-installation binary reproducibility is not claimed. Every hosted run
independently rebuilds the frozen source, uses one unchanged executable for all
native campaigns, and reproduces the exact standing report bytes.

The evidence update changes only documentation and the generated gate
receipt/log. It preserves every qualified executable-input and report hash.
Final-main workflows produce separately identified complete artifacts; the
[PR #16 closure record](https://github.com/clpi/software-has-a-highest-minimal-axis/pull/16) tracks the final landing check.
A receipt qualifies its exact manifest; later executable changes need a fresh
complete gate.

The new general proofs relate accepted projections and cached counts to the
existing ordered policy catalogue and terminal goals. A native scalar proposal
is accepted only after exact threshold counts establish a feasible bound and
the absence of a better natural-valued bound. Finite captured replies are
checked by ordinary kernel reduction of the actual native dispatcher and reply
function. Every field of the emitted JSON is included, and false count, rank,
goal, successor, and scalar-correlation claims require the intended logical
rejection. These checks do not make JavaScript, the native compiler, or physical
observations part of the trusted proof kernel.

See [SYMBOLIC-POLICY.md](SYMBOLIC-POLICY.md) for the API, proof connections, exact
identity conventions, resource budgets, and limitations.

## Prior circuit receipt qualification

The circuit receipt execution change passed the complete ordinary cold gate in
[source-push run 47804946943](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47804946943)
and [PR run 47804998738](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47804998738).
Both qualify source commit `69c79898d38b043d0c9bcb3ed5131680bc024fbf`.
The PR synthetic checkout `8bf210e0e6af9006e2b00a4557e56a43186b378d`
and the landed merge `bc096e43e7cd6291b6264c3b6a42713181ff23e1` have the
identical source tree `a6652851bf0faad40b291913dd42a58538a2736c`.

The published evidence commit `ddd53dfa9cc1890bc8f7951c9ed55da86b2773f0`
subsequently passed the complete gate in
[main run 47821125245](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47821125245).
Its executable inputs and expected reports are identical to the qualified
candidate. The separately retained
[artifact 16062162494](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47821125245/artifacts/16062162494)
was downloaded and independently verified against that published checkout.
The intermediate merge also passed
[run 47820595952](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47820595952).

The prior [receipt](https://github.com/clpi/software-has-a-highest-minimal-axis/blob/ddd53dfa9cc1890bc8f7951c9ed55da86b2773f0/proof/receipt.json)
and [complete log](https://github.com/clpi/software-has-a-highest-minimal-axis/blob/ddd53dfa9cc1890bc8f7951c9ed55da86b2773f0/proof/CHECK.log)
are the exact files downloaded from that successful push run's
[artifact 16054718332](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47804946943/artifacts/16054718332).
Its ZIP SHA-256 is
`89698c8b9b28a6d1b2a2793415f0c5fd3d3ae4d768c46e0662a9c40168b79962`;
the receipt SHA-256 is
`4ce9d1bfd626bc2decaf09836970e56175fe3e1a9e6241538cfe460c760793ad`
and the log SHA-256 is
`d9bd19b795841d6abea4e1f92185511e136d84c8d62468530b8fc4cfbcbf22d8`.

The final-main artifact has ZIP SHA-256
`325fb610c577cbb7bf0bfd3cb018eb9cb372dc47f1242963ade7e45b6a806079`,
receipt SHA-256
`889880c3933fc13055fc7a2455fdd0251a9a1a2413d749a5a561ecc9cf166f6a`,
and log SHA-256
`6d9af4ea5f41b5f69513250753295dbca7240c58d8b607590abd07364837c265`.
That evidence commit retains the exact source-push artifact bytes;
the later run has its own elapsed time and log hash.

| Complete circuit qualification | Verified result |
| --- | --- |
| Executable inputs | 169; digest `0c464cb35e441e4037f321d898f32c5b8b9667f723e540a9c908468e11499a99` |
| Expected reports | All 29 byte-identical to the frozen source checkout |
| Mandatory commands | All 28 passed in the required order in all three independently verified hosted runs |
| Cold compilation | All 84 Lean source modules, each exactly once in valid import order |
| Named declarations | All 2,364 source/log/receipt mappings and axiom sets checked |
| Actual theorem environment | 5,595 constants, including 3,231 generated helpers; zero custom logical axioms |
| Original baseline | All 58 source identities and individual axiom sets preserved |
| Incremental certificates | All 555 generated named proofs retained and audited |
| Circuit certificates | All 25 captured cases, 30 named proofs and nine intended logical rejections |
| Shared native executable | `b17feb99d48edf867ac019f8baa5a63a4c2fe707d1439361b12c06d4e0f1c6d7`, unchanged within each run |
| Complete gate elapsed time | Push: 1,424.926 seconds; PR: 1,745.223 seconds; published main: 1,904.358 seconds |

All three downloaded ZIPs were checked against GitHub's sizes and digests, extracted
with an exact member allowlist, and independently verified against all frozen
input/report hashes, source declarations, printed axioms, import order and
run/job/artifact identities. The reports, theorem ledgers and native binary
hashes match across all three runs. Their logs differ only in two explicitly
indicative synthetic timing measurements.

The published evidence update changed only documentation and recorded
logs/receipts. The subsequent documentation correction to adaptive-system
repair limits also preserves all 169 executable-input hashes and all 29
expected-report hashes. Later main-push runs have separately identified
complete artifacts; the stored receipt qualifies its exact manifest, not an
unexamined later source change. The [PR #14 closure record](https://github.com/clpi/software-has-a-highest-minimal-axis/pull/14)
identifies completed follow-up runs without replacing the committed evidence.

### Separate local execution status

The complete actual local circuit campaign passed in 204.247 seconds, including
both native runs, all 25 captured receipts, all 30 proof audits, nine intended
logical rejections, trailing-output refusal and typed-output corruption.
[The retained comparison](measurements/circuit-kernel-comparison.log) preserves
the actual commands and outputs and the earlier unattributed integration failure.

A separate full local cold gate on the same frozen candidate was interrupted
by loss of its execution host. Before interruption it completed all 84 cold
compilations, the 2,364 named-declaration audit, the full 5,595-theorem environment
audit, and the first six required commands. Its last checkpoint was at
1,366.161 seconds; command seven had begun. No final process exit or complete
local PASS was observed. The original RUNNING receipt, log, manifests and
interruption observation are retained in
[the local interruption record](measurements/circuit-local-interruption.log).
That partial invocation is not counted as any of the complete passes above.

### Prior qualification of shared systems policy repair

The combined program/system repair source passed the complete ordinary gate in
[push run 47788632642](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47788632642)
and
[pull-request run 47788636161](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47788636161).
Both jobs completed successfully for PR #12's head
`e354371bf5c6970bfd7298fef024940b113de2ca`; the pull-request job checked GitHub's
synthetic merge `6551a6630544e4790339d9a791526950b59c4ab4`. Both checkouts and
the merged main commit
`9f508ae0461af2a06e0c5fab3d437d764ae3580a` have the identical Git tree,
`322a5a0f65307a986eac3bd4392f041096d64ff2`.

The [prior receipt](https://github.com/clpi/software-has-a-highest-minimal-axis/blob/c6e264f78d9d1ee3e92d0c135cbfd444b7c98259/proof/receipt.json)
and [prior log](https://github.com/clpi/software-has-a-highest-minimal-axis/blob/c6e264f78d9d1ee3e92d0c135cbfd444b7c98259/proof/CHECK.log)
are the exact files downloaded from the push
run's [artifact 16047577292](https://github.com/clpi/software-has-a-highest-minimal-axis/actions/runs/47788632642/artifacts/16047577292).
The artifact ZIP SHA-256 is
`3c9c076c211e1c823829f918f367f32d27bb489177b44a024e66394a2a7ae99b`.
Its source and report manifests, all 28 ordered check results, theorem ledger,
axiom printouts and complete log hash were independently cross-checked against
the landed source. Every archived report is byte-identical to its expected
repository report.

| Complete hosted qualification | Result |
| --- | --- |
| Executable-input manifest | 169 files; SHA-256 `3d3048961004cc969f1ae9e41900fe1cb7f5d63cfc4699214c059cf48f096895` |
| Expected reports | 29, unchanged |
| Cold Lean compilation | 84 modules, each compiled once; warnings treated as errors |
| Named theorem/lemma declarations | 2,364, with complete source and axiom ledger |
| Actual theorem constants | 5,595, including 3,231 generated helpers |
| Original proof baseline | All 58 declarations, source bytes and individual axiom sets preserved |
| Custom logical axioms | 0; generated-axiom attack control rejected as required |
| Mandatory validation commands | All 28 passed |
| Shared native executable | `b17feb99d48edf867ac019f8baa5a63a4c2fe707d1439361b12c06d4e0f1c6d7`, unchanged during the run |
| Complete gate elapsed time | 1,926.372 seconds in this hosted run |

The workflow artifact records the executable's digest and the gate's
unchanged-binary assertion; it does not include the executable itself. The
corresponding evidence update changed documentation, measurement logs and the generated
gate receipt/log only. It preserved all 169 executable-input hashes and all 29
expected-report hashes. Subsequent main-push workflows perform their own cold
qualification and publish separately identified artifacts.

Each completed invocation records its outcome, executable-input manifest,
expected-report manifest, theorem ledger and native executable hash in
[proof/receipt.json](../proof/receipt.json). Its log hash binds the complete
[proof/CHECK.log](../proof/CHECK.log). Each CI run publishes its own
commit-labelled artifact. A passing receipt qualifies its recorded file
hashes; changing executable inputs requires a fresh complete gate.

That prior combined gate had 28 mandatory validation commands, including both the
certificate runner's adversarial controls and the systems policy-repair
campaign. Standing incremental certificates use fresh processes for state
and outcome modules, retain the full renderer equalities, and explicitly
audit every generated named theorem. Source and axiom-output parsing share
the strict repository-wide implementation.

Earlier qualification remains available for
[the original solver baseline](https://github.com/clpi/software-has-a-highest-minimal-axis/blob/0f216b3fdb6b5a730c4e43dcb817a6add060598b/proof/receipt.json)
and [the subsequently landed certificate hardening](https://github.com/clpi/software-has-a-highest-minimal-axis/blob/5371511e2ecfb86b470bf154896e38f57d8958b8/proof/receipt.json).
Those receipts qualify their named inputs. The shared systems repair has its
own prior receipt above; earlier pass status does not qualify new source.
Generated log/receipt files and documentation do not enter the executable-input
digest, avoiding a self-referential receipt hash.

## Whole program-session guarantees and transport controls

[SESSION-GUARANTEES.md](SESSION-GUARANTEES.md) states the general trace theorems
and their precise premises. The actual program dispatcher now proves full
accepted-recipe reconstruction over arbitrary finite mixed JSON request
traces, current marked-root/fresh-table linkage, and preservation of historical
policy evidence across arbitrary later requests. Retained continuation traces
preserve the original selected profile and universal completion guarantee.
Explicit replan/revision establishes a new commitment.

The mandatory transport gate rejects malformed Unicode and excessive nesting
without killing a valid session, exercises full request/response deadlines
under blocked and partial pipes, and checks shutdown/backpressure handling.
Fragmented multi-megabyte UTF-8 traffic preserves exact bytes and counters.
The pure trace theorems do not claim a verified native compiler or physical IO.

## Standing instances

The complete results are stored under [results/](results/). Each batch output
is checked against all imported Lean subset definitions, original X/D/E
instance identity where applicable, declaration-order permutations, and two
separate solver processes with different hash seeds and exact byte comparison.

| Instance | Contract rows | Subsets | Selected | Rho | Complete minimal list |
| --- | ---: | ---: | --- | --- | --- |
| X | 8 | 8 | `{a}` | `(1,3)` | `{a}:(1,3)`, `{c}:(1,2)` |
| D | 2 | 8 | `{a,b,c}` | `(1,2)` | `{a,b,c}` |
| E-empty | 0 | 8 | `{}` | `(0,0)` | `{}` |
| E-singleton | 1 | 8 | `{}` | `(0,0)` | `{}` |
| arena | 1,152 | 256 | `{count}` | `(4,5)` | `{count}`, `{material}`, `{motion}`, `{place}`, all `(4,5)` |

The arena's earlier missing-table blocker is resolved by the reproducible
published model extraction documented in [arena/README.md](arena/README.md).
The existing `hma-table-v1` entry point from merged PR #2 is preserved through
`compat.py`; it uses the shared solver, retains the X/D/E concrete Lean
certificates, and checks the single authoritative arena table. No separate
copy of the arena fixture is required for that interface.

## Scored policy repair across semantic revisions

The `program` lane now has an opt-in `incremental` protocol and a `revise`
operation. It preserves the actual state and incurred resource ledger while
repairing complete goal-feasible policy catalogues across semantic changes.
The protocol, exact counter meanings, proof endpoints and remaining costs are
documented in [INCREMENTAL-POLICY.md](INCREMENTAL-POLICY.md).

The general repair proof is an equality with the original fresh definitions:
ordered trees equal `AdaptiveFrontier.enumerate`; scored feasible catalogues
equal `GoalFrontier.catalogue`; repaired dominance tables equal
`ParametricPareto.build`. Consequently the existing complete frontier and
parametric selection semantics are preserved. The original identity-key
interface needs decidable equality on states, actions and outcomes. The shared
projected-key interface needs it only on keys, actions and outcomes; explored
runtime states need no equality decision or finite carrier. Local menus and
the planning horizon remain finite. The catalogue/selection bridge retains the
original default-action assumption, and this repair interface uses natural
resource coordinates.

The archive invariant is constructive. Every row has strictly older child
references and its payload equals local composition of those referenced
payloads. Current applicability follows from visiting the actual current
successors and checking local signatures. Historical hypergraph support is
proved using the pinned `HypergraphIncremental` definitions, with an explicit
bridge from each actual archive dependency. Historical support by itself does
not license a stale value under revised semantics.

| Checked obligation | Concrete result |
| --- | --- |
| Deep semantic change | A late successor charge changes the root's complete score even when the root action names remain unchanged |
| Bounded footprint | Unreachable instruction edits and equivalent evaluated expressions reuse the prior root |
| Cumulative reuse | Returning to the earlier program restores the prior root version with no new policy payload or dominance evaluation |
| Shared dependency | Two distinct parents reuse one newly repaired child version; all four contingent policies remain present |
| Equal-profile identities | All four identities in `[0,5]`, `[3,3]`, `[5,0]`, `[3,3]` remain parametrically selectable |
| Comparison work | Cold four-identity preparation computes 9 distinct profile comparisons and reuses 7; one new profile computes 7 and reuses 9; identity-only changes compute 0 |
| Horizon reuse | A shorter stationary problem reuses an existing subproblem; extending the horizon by one appends only one new subproblem |
| Goal change | One unfinished adversarial outcome makes the policy infeasible; restoring the earlier goal recovers its prior feasible version |
| Actual execution | Wrong observed state or charge refuses; revision retains incurred additive/peak costs and invalidates the old continuation |
| Reconstruction | Tagged schema-2 replay reconstructs inactive historical versions, current preparation, retained bounds, counters and recipe; the producer's suffix matches byte for byte |
| Compatibility | Unactivated sessions preserve the legacy program gate's report and response bytes; schema-1 reconstruction remains legacy |

Complete captured native prefixes have ordinary-kernel proofs of the entire
typed `Result`, including hidden historical entries and emitted JSON. Structural
decidable equality compares the complete nested policy trees. The accepted
receipts use `decide +kernel` to reduce that same full proposition with the
ordinary kernel. False claims must produce exactly one logical-false diagnostic;
resource failures, parser failures and unrelated compiler diagnostics fail the
gate. Admission negatives are connected to the identical actual captured reply
through its proved complete error receipt.

Every current policy is also compared with an independent fresh exhaustive
oracle, and every archive/work update with an independent archive interpreter.
Both complete native runs must have identical raw bytes. The report is
[results/policy-repair.json](results/policy-repair.json); it is regenerated for
comparison by the mandatory cold gate and is never silently overwritten there.

Revision establishes guarantees for the revised planning contract. It does not
prove that an arbitrary edit preserves the old task, the physical meaning of a
resource coordinate, or an external sensor's accuracy. Resource-schema checks
enforce coordinate count and additive/peak modes; the format has no unit
metadata. Repair uses the terminal-resource semantics of the named frontiers;
the guarded interpreter accumulates transition charges into that terminal state.
The systems lane now uses the same keyed repair engine for joint resource
preparation and explicit scalar preparation. Consecutive current preparations
use a proved sequence-only transport with no solver traversal. Historical
reuse still performs dependency visits and archive probes; complete policy
output and quadratic current-table storage remain. Ordinary unprepared scalar
queries retain Bellman minimax. See [SYSTEMS-REPAIR.md](SYSTEMS-REPAIR.md).

The dedicated [systems-repair report](results/systems-repair.json) contains
13 adversarial scenario groups, 157 responses per repeated native run, and
31 additional small-fixture responses. Nine complete carried-state kernel
receipts cover policy and dominance archives, bounded references, scalar
sources, actual output, refusals and reconstruction. All 18 associated false
claims are refused for the expected logical reason. The campaign includes
isolated horizon rollback with a query before re-preparation, correlated scalar
objectives, provider edits, off-path model revisions, lifetime migration funding,
mixed additive/peak ledgers and unchanged snapshots after rejected operations.

The linked incremental certificate campaign remains seven campaigns with
53 prefixes, 106 original state/output proof roots and six corrupt-certificate
controls. [CERTIFICATE-CHECKING.md](CERTIFICATE-CHECKING.md) records the preserved
obligations and the measured reduction in peak child memory. The adaptive
cache-state receipts also use direct ordinary-kernel reduction of their entire
typed equality, and derive admission negatives from the checked complete error
receipt. Neither change substitutes native execution for kernel checking.

## Ordered variations and induced transformations

[VARIATIONS.md](VARIATIONS.md) documents the public SPEC section 5 interface.
`variations.py` returns complete ordered lawful pairs, original full behavior
images, and composition with matching configuration endpoints. Its general Lean
bridges are proved against `Hma.variation` and `Hma.trans`; the Python API remains
an implementation checked against those definitions.

[results/variations.json](results/variations.json) records 47 subset cases,
4,035 ordered variations, 90 ordinary-kernel receipts, 21,557 composition
acceptance/refusal checks, and eight malformed-request controls. All subsets of
X, D, both E instances, tie, typed-weighted and empty-universe are covered. Arena
checks the empty and selected `count` subsets. Full typed responses, canonical
input hashes, standalone API bytes and declaration permutations are checked;
two fresh process runs must be byte-identical. The standalone expected images
come from the independently Lean-validated endpoint map, not the Python
dispatcher under test.

## Incremental repair, complete contingent policies, and guarded programs

The same fixed native executable now has eight lanes. Its two additional
mandatory campaigns run against actual `OnlineAdaptive.step` and
`OnlineProgram.step` source definitions, including complete carried-state
projections and exact observed replies. They do not replace the earlier gates.

| Campaign | Scenario groups | Native responses per run | Captured kernel prefixes | Logically false claims refused |
| --- | ---: | ---: | ---: | ---: |
| Adaptive machines | 19 | 150 | 13 | 27 |
| Guarded programs | 18 | 135 | 11 | 20 |
| Preserved systems interface | 19 | 173 | 12 | 16 |

Each campaign executes twice in fresh processes and requires byte-for-byte
identical output. The adaptive campaign also contains 22 protocol refusals;
the state, caches and recipe remain unchanged on each refusal. All 23 historical
adaptive false-claim controls remain, with four added cache-corruption controls.
The systems campaign still matches its previously recorded report exactly.

[results/adaptive.json](results/adaptive.json) records the full adaptive result.
Its transcript SHA-256 is
`f4345c31ec3bcdefb8498ddd0248e1751e34d4f47f4e3da4ab47c4203ed80dde`;
the framed captured-reply digest is
`724846d3400bfae97fe35ad40d5dd75d056c9fa16d1e3ac99fc6e1628d935ee0`.
[results/program.json](results/program.json) records the full program result.
Its transcript SHA-256 is
`8e43ab80909e51899add60bb9fb5a15fc610c8ef51d810568a7c49c385be3ce4`;
the framed captured-reply digest is
`f08db934519ab2001a8ea7e709957778c73a5a7df959825d0890e9e20f4da4d6`.

| Obligation | Concrete checked outcome |
| --- | --- |
| Actual incremental repair | Removing a required transition rejects dependent predecessor pairs; isolated edits retain unaffected decisions and require fewer pair compatibility checks than a fresh solve |
| Changed problem identity | Observation, owner, cost mode, carrier growth/contraction, and empty carriers are handled; exact revisits reuse the complete prior result |
| Generated rejection evidence | Ordered canonical hypergraph rows replay through the existing verifier; all-premise rules and rootless cycles are distinguished; repeated explanations reuse extraction |
| Future funded replacement | Start with a 10-unit baseline, a 7-unit implementation and a replacement with charge 1 plus overhead 3: the selected two-step policy first earns savings, then migrates, finishing at actual cost 11 against reference cost 20 |
| Lifetime allowance | One allowance is granted at `adapt`; all subsequent manual/autonomous migrations consume it, catalogue changes cannot replenish it, and a second grant refuses |
| Complete contingent Pareto space | All four identities with profiles `[0,5]`, `[3,3]`, `[5,0]`, `[3,3]` are retained and individually selectable; prepared parameter queries add no policy roots or dominance cells |
| Adversarial adaptation | Outcome-specific continuations achieve coordinatewise worst profile `[4,4]`; committed branches preserve the original bound |
| Retained replay | A snapshot rebuilds the complete preparation/continuation source and accepted recipe; subsequent replies match the original process byte for byte |
| Explicit completion | Three ordinary jobs cost `[21,1]`; with a four-step horizon, compilation plus three specialized jobs costs `[13,4]`; preferences select the appropriate feasible tradeoff |
| Unbounded state | A register advances from 1,000,000 to 1,000,002 with state-dependent multiplication charges, yielding `[2000002000001,1000002]`; no global finite-state enumeration is used |
| Universal outcome completion | A policy with even one unfinished adversarial terminal branch is infeasible; goal states and non-goal dead ends are distinct |
| Observed outcomes | Wrong supplied control, registers, accumulated resources or charged resources refuse atomically; accepted observations agree exactly with the interpreter |
| Cost accounting | Additive and peak resources retain already incurred costs; a weighted worst path and a weighted coordinatewise envelope are treated as different objectives |

The adaptive receipt projection includes every base `Core` data field, the
entire comparison and generated-witness archives, original grant and remaining
allowance, every policy-cache key/signature/sample and dominance entry, the
bounded current root and complete scalar preparation, all resource-prepared
trees and table cells, complete prepared/retained source
cores, original selected profile, counters and accepted recipe. The program
projection includes the full decoded program and goal, state, preparation,
feasible table, retained source/tree/profile, counters and recipe. Negative
controls alter these fields individually. A parser/import/compiler error does
not count as a rejected false claim: the gate requires the diagnostic that
ordinary `decide` has proved the asserted proposition false.

The universal source proofs have separate scopes:

- `IncrementalSystem` proves exact list equality between actual repaired
  relations and fresh solves, with affected-region reuse and measured pair work.
  `RefutationExtraction` proves actual extraction/replay completeness, one row
  per derived head, bounded rows and candidate tests.
- `AdaptiveSystem` proves admissibility and finite-horizon minimax over joint
  migration/execution actions, actual migration/execution chains, consumed total
  allowance and original-baseline cumulative resource guarantees.
- `AdaptiveFrontier` proves complete contingent-policy enumeration for arbitrary
  state types with finite menus. Its resource frontiers use coordinatewise worst
  terminal resources. `GoalFrontier` filters those policies by completion on
  every admitted outcome and proves complete feasible-frontier coverage.
- `GuardedProgram` supplies an executable interpreter over unbounded natural
  control/register state. `PolicyTransport` derives policy, goal, profile and
  optimum transfer from local one-step obligations; its finite-table compiler
  provides concrete two-way adapters. Program identity numbers remain local to
  each representation.
- `PolicySpace` proves the enumeration sum-of-products recurrence and a
  duplicate-free stationary two-action/two-outcome family with exactly
  `N(h)=2^(2^h-1)` policies. Equal terminal profiles leave every identity on the
  frontier and make every identity parameter-reachable. The materialized
  comparison table has `N(h)^2` cells. This is an exact explicit-output result,
  not a universal machine-time bound for compressed representations.
- `AdaptiveRuntimeProofs` and `ProgramRuntimeProofs` connect accepted runtime
  operations, source guards, actual continuation, counters and replay to their
  corresponding source invariants.

These guarantees do not prove universal model extraction, physical sensor
authenticity, optimal machine time/memory, or unrestricted infinite-horizon
optimality. Program observations are caller-supplied values checked against the
declared interpreter. Arbitrary external automata require a faithful adapter and
its local proof obligations; only the concrete frontends described here are
implemented. A new `prepare` or explicit replan selects a new commitment;
continuation preserves the retained original commitment while it is active.

Relation repair is incremental. The guarded program lane now offers opt-in
policy repair after program, horizon and state changes; local semantic
dependencies determine which scored subproblems can be reused. Its dominance
archive reuses exact profile comparisons. The systems joint planner now
repairs historical preparations through the same keyed engine and transports
current preparations across sequence increments without solver traversal.
Explicit scalar preparations preserve outcome correlation and serve current
scalar queries; the unprepared scalar path retains its previous algorithm.
Machine migration still requires strict refinement of the current implementation as
well as correspondence with the original baseline. The finite checker decides
its stated strong relation, not arbitrary nondeterministic trace equivalence.

The runtime proofs also have individual scopes: archive extension is proved
across all successful adaptive dispatcher operations; validity is proved for
the named execution routes; stronger budget/reference/original-profile bounds
are proved for the typed planner and actual continuation. Captured-prefix
certificates check whole JSON and complete carried state for their concrete
inputs. `IncrementalProgramSession` additionally proves the named whole-trace
properties for the actual guarded-program dispatcher. It does not turn every
serialized field or the other native lanes into a universal parser/IO theorem.

## General machines, portfolios, and cumulative control

[SYSTEMS-REASONING.md](SYSTEMS-REASONING.md) documents the general semantic
interface and executable `systems` lane. [results/systems.json](results/systems.json)
records **19 scenario groups, 173 complete native responses per run, and 35
refusals with atomic state preservation**. Two fresh complete runs have identical
bytes. The mandatory gate reruns these campaigns against the same cold-built
eight-lane executable used by all previous checks.

| Obligation | Concrete result |
| --- | --- |
| Finite behavior/improvement relation | Full greatest relations agree; observations, ownership, state permutations, extra labels and expensive nondeterministic branches are distinguished |
| No bounded-trace substitute | Seven-state terminating chain against a loop rejects after seven refinement rounds |
| Robust mixed workload | Terminal costs `[4,9]`, `[6,7]`; exact envelope `[6,9]`; 12 edge inspections and 4 produced transitions |
| Uniform execution | A blocked alternative rejects qualification despite another successful branch |
| Adaptive minimax | Complete contingent-policy worst final costs `[6,2,7,7]`; selected policy has value `2` and changes continuation after the observed environment branch |
| Accumulated peak | Replanning retains an already incurred peak instead of charging it again |
| Cross-provider synthesis | Both direct baselines `[10,10]`; actual hybrid `[3,1]`, including two dispatch fees and one switch fee |
| Complete portfolio space | Full compatible assignments, equal-profile identities, budgets, missing capability, boundary conflicts, high fees, extension, negative evidence and revisit all checked |
| Live replacement | Funded migration retains costs and state correspondence; unfunded fees, wrong resets and degradation from the current model refuse |
| Reconstruction | Seven accepted requests rebuild nonempty relation, workload and portfolio evidence; all seven suffix replies equal the producer's bytes |

The transcript SHA-256 is
`1e3f8921a7897ecb801367fd78f679c5afdc043770867091a69dc57fb53bbc2d`.
These resource numbers are executions of declared finite-model charges. They
are not hardware timings or a census of external systems' best performance.

Twelve captured actual native prefixes have ordinary kernel proofs of complete
JSON observations/errors and complete source-level carried state. The projection
includes all 25 `Core` data fields, all three full evidence archives, every work
counter, and the reconstruction recipe. Sixteen false claims reject specifically
because `decide` proves the proposition false; an import error, parser failure,
timeout, or crash does not satisfy a negative control. Their proof dependencies
are limited to `propext` and `Quot.sound`. The captured byte digest is
`f16e9f54118f0148e281a009ca8463bfbe4756547ef2834319f86feef5c485b8`.

Live and saved-result comparisons preserve JSON types, rejecting Boolean/integer
aliasing, omitted fields, added fields, and stale reports. The saved circuit
report receives the same type-sensitive comparison. Native hidden memory and
the compiler are not separately proved correct; emitted behavior and replay are
checked against the source-level definitions.

The universal theorems are separate from these concrete receipts:

- `SystemSemantics` covers arbitrary state and resource types, all finite path
  lengths, compositional improvement, safety and budget transfer; finite and
  infinite-state examples instantiate it.
- `FiniteSystem` proves the actual solver's greatest fixed point and executable
  work bounds. `SystemRefutation` identifies rejection exactly with the existing
  canonical hypergraph derivability and proves finite replay-witness existence,
  verification, and affected-region reuse.
- `SystemWorkloads` proves complete execution/enabledness and exact robust budget
  checking. `CapabilityPortfolio` and `PortfolioSynthesis` prove complete feasible
  plan/frontier membership, real selected witnesses, and every frontier identity's
  constructive parameter reachability.
- `SystemRuntimeProofs` connects actual execution, funded migration, evidence
  reuse and reconstruction to their cumulative invariants. Its actual JSON tick
  bridge proves the returned successor, baseline invariant and minimax step bound.
  Native portfolio synthesis has a full execution-frame theorem through both
  folds and selection recovery; the portfolio, advance and migration JSON
  branches also have direct invariant-preservation theorems.

Strong bisimulation is not complete for nondeterministic trace-language
equivalence. The current controller treats all nonzero owners as one adversarial
side. The adaptive extension additionally optimizes finite-horizon joint
migration and execution choices under a single explicit migration allowance.
It executes affected-region relation repair and constructs complete verified
refutation witnesses. The program extension uses explicit terminal completion
goals over unbounded natural state. None of these establishes infinite-horizon
or probabilistic guarantees or infers faithful external models. Full policy and
portfolio enumeration can be exponential. Named work counters measure specified
logical operations, not all CPU work.
The module-level proofs establish their stated mathematical contracts; the
concrete receipts establish the checked runtime cases at this source pin.

## Incremental execution

[results/incremental.json](results/incremental.json) records **14 campaigns,
108 transaction prefixes, and 91 distinct current inputs evaluated in Lean**.
Repeated identical inputs reuse only their freshly computed in-process Lean
result. Every prefix's full result, each checkpoint's actual current input,
all receipt fields, and work accounting are checked. Every checkpoint is
restored and its entire remaining suffix is checked. The original campaign
and **every checkpoint suffix** each run in two separate processes, with full
canonical transcript bytes compared.

| Campaign | Checked prefixes | Final selected/rho | Cumulative pair evaluations |
| --- | ---: | --- | ---: |
| X | 17 | `{a}` / `(1,3)` | 70 |
| D | 5 | `{a,b,c}` / `(1,2)` | 3 |
| E-empty | 1 | `{}` / `(0,0)` | 0 |
| E-singleton | 4 | `{}` / `(0,0)` | 0 |
| arena | 6 | `{count}` / `(4,5)` | 665,278 |
| tie | 11 | `{a,b}` / `(1,2)` | 42 |
| typed-weighted | 11 | `{a,b}` / `(5,3)` | 42 |
| empty-universe | 4 | `{}` / `(0,0)` | 0 |
| schema-rebase | 4 | `{a}` / `(1,3)` | 92 |
| mixed-36 | 37 | Recorded per prefix | 33 |
| exponential-1 through exponential-4 | 2 each | Rho `(k,2k)`, `2^k` minima | 3, 10, 21, 36 |

The arena advances through 0, 1, 32, 1,152, 1,151, and 1,152 active rows.
Growing to 1,152 rows evaluates exactly 662,976 distinct unordered pairs
cumulatively. Removing and restoring one row evaluates 1,151 pairs each,
giving 665,278 across the whole campaign. Those last two updates traverse
zero support cones because other row pairs preserve every occupied exact
support. This is checked operation accounting, not a wall-time benchmark.

At the final arena state the materializer stores 1,152 active rows, 1,230
occupied exact support cells, 256 subset slots, and 1,280 subset-support cells.
It retains zero event records and zero individual pair records. Checkpoints
omit all derived support caches and reconstruct them from active input.

Refusal/challenge controls cover 11 malformed or stale transactions with
atomic refusal, six malformed checkpoints, caller mutation isolation,
pre-checkpoint sequence rejection, 255 exact superset cones, an answer-only
checkpoint counterexample, immediate live-cache corruption, and a corrupt
redundant support that becomes observable only after withdrawal. The batch
gate separately challenges 20 corrupt outputs and 21 malformed inputs.

## What is proved

The executed Lean backend and certificate chain are described in
[CERTIFIED-EXECUTION.md](CERTIFIED-EXECUTION.md). The central new obligations are
`HmaExecutable.append_valid`, `remove_valid`, `compatible_valid`,
`liveList_exact`, `checkpoint_replay`, and `stored_cells_bound`;
`HmaCertified.render_correct` and the lexicographic choice theorem;
and `HmaReplay.finish_sound`, `solve_chosen`, `certified_hypergraph`,
accepted-clock equations and exact pair-work accounting. These concern the
same pure functions that the compiled backend executes. The finite delta
certificate checker proves its acceptance criterion sound before using it to
recertify supplied concrete materializations.

The materialized backend's separate receipt is
[results/certified.json](results/certified.json): 14 campaigns and 108 prefixes,
with full output, exact-mask multiplicity, occupied-subset support, live bits,
retained input, clock and work comparisons. Its two native process runs are
compared as raw bytes. [results/certificates.json](results/certificates.json)
records 7 smaller campaigns, 53 concrete prefixes, all 106 main validity/outcome
proofs, the complete 555-theorem generated census and axiom ledger, and 6
corrupt proof candidates rejected by the kernel for the intended logical
reason. It also binds the canonical source and every independently compiled
module. Arena agreement
is executable evidence, not a new closed theorem for its complete result.

- `HmaGraph.live_exact` and `interaction_exact` connect the pair/interaction
  rules to the original HMA definitions through the existing upstream
  all-premise `Qualification.Derives` relation.
- `HmaGraph.incremental_live_exact` and `incremental_interaction_exact` reuse
  `HypergraphIncremental.incremental_exact`, for arbitrary old/new graphs on
  common carriers. They do not reimplement a separate closure semantics.
- `HmaIncremental.mixed_every_prefix_exact` proves supporting-pair cache
  correctness through arbitrary modeled insertion/withdrawal prefixes at
  fixed instance semantics. `checkpoint_mixed_replay` and
  `checkpoint_numbered_replay` prove continuation equivalence from retained
  rows, cache validity and sequence/epoch boundaries.
- `HmaGraph.Reconstructs` and its preservation theorems require current
  semantic input, not historical derivation metadata. Preserving only the
  present answer is insufficient for future replay.
- `IncrementalCounts.lean` proves `2^n` subsets, `2^(n-d)` supersets of a
  size-`d` difference set, and cumulative unordered pair count
  `2P(m)=m(m-1)`, with exactly `m` new pairs on one-row append.
- `HmaExponential.exponential_minimal_family` constructs an actual HMA
  instance for every natural `k` with `2k` axes, `2k+1` distinct contract rows,
  and exactly `2^k` distinct sets whose membership is equivalent to both
  `Hma.minimal` and `Hma.highest`.

## Online parametric reasoning

The fixed native executable receives each request after compilation and carries
current certified state across requests. It exposes the HMA, Pareto, scalar
controller, budget-constrained policy, streaming qualification, circuit, systems
and guarded-program lanes described in
[PARAMETRIC-REASONING.md](PARAMETRIC-REASONING.md). The mandatory gate runs all
eight against one freshly built executable and compares their reports with new
execution; a stale report fails rather than being overwritten.

| Check | Recorded coverage | Required agreement |
| --- | --- | --- |
| Online HMA | 14 campaigns, 108 prefixes | Current input, full original-definition output, witnesses, clocks, work, checkpoint suffixes and raw bytes |
| HMA admission | 16 closed controls, 7 derived complete outputs, 16 false claims refused | Compatible updates and current clocks derive actual acceptance and the entire original-definition result; native refusal is atomic |
| Pareto | 90 prefixes: 42 generic and 48 HMA | Full catalogue/frontier, all-parameter linear regions, equal-cost identities, resurrection, exact comparison reuse and raw bytes |
| Constructive Pareto selection | 144 prefixes, 60 distinct captured kernel obligations, 7 corrupt receipts refused | Every frontier identity is selectable; unsupported and equal-profile points, exact thresholds/regions and full deterministic ranking |
| Scalar controller | 75 accepted prefixes, 10 refusals | Every cached Bellman layer, values/actions against complete adaptive-tree enumeration, dependency work, cumulative vector and raw bytes |
| Policy controller | 11 campaigns, 55 prefixes, 18 refusals | Every adaptive policy/profile, budget-feasible catalogue/frontier, shared objective, dependencies, complete retained-atlas work, cumulative bounds and raw bytes |
| Policy kernel receipts | 12 captured receipts, 8 model-decoder bridges, 5 startup bridges, 7 false receipts refused | Actual policy core transitions, retained cells and all work fields, complete current profiles/frontier/selection, commitment and raw bytes |
| Autonomous qualification | 5 parameter regimes, 15 decisions | Selected actions drive real online HMA updates; fresh original-definition agreement and measured work precede outcome admission |
| Native combined qualification | 11 regimes, 26 decisions, 9 kernel obligations, 8 false claims refused | One process selects, executes and checks measured witness work before policy admission; all five initial X frontier identities; D and both E cases; raw-byte replay |
| Concrete reasoning certificates | 6 accepted and 6 rejected claims | Lean kernel accepts exact claims and rejects nearby false claims for the expected logical reason |

The autonomous initial problem contains 729 syntactic policies and all 29
admissible schedules for qualifying eight X rows in at most three nonempty
batches. Its unrestricted frontier has five policy identities and three cost
vectors: `(28,1,64)`, `(28,2,32)`, and `(28,3,22)`. Coordinates mean incident pair
evaluations, nonempty submissions and the declared square-of-batch-size tariff.
That tariff is not a CPU measurement. Every run completes all eight rows with
28 pair evaluations. All 15 corrupted pair-count observations are refused
before policy admission. Four distinct current inputs are checked freshly
against the original Lean definitions. Entire paired process transcripts are
compared byte for byte across two fresh executions.

The policy lane first chooses globally over all admissible policies and commits
the resulting cost vector. Its subsequent emitted frontier is complete among
budget-feasible policies. The selected policy remains globally nondominated
among all structurally admissible policies and minimizes the current linear or aspiration
objective among every budget-feasible continuation. Parameter changes preserve
the cumulative component commitment. Unsupported or infeasible model revisions
reject atomically; a rebase explicitly starts a new commitment.

This extension adds universal proofs for the executed finite Pareto and
controller functions. It does not recast the Python solver as a new theorem.
The actual scalar outcome transition is connected to the abstract cumulative
minimax theorem by `ControllerRefinement.lean`. `OnlinePolicy.lean` proves
selected-record/action existence and acceptance of every supported outcome
for each carried positive-horizon state. The autonomous Python orchestration
and concrete transcript are checked integration, not a new closed theorem for
the entire external loop.

### What the stronger contract adds

`ReconcileTotality.lean` proves the exact pure reconciliation admission boundary:
equality of the ordered axis and component lists. Its clocked version adds the
current sequence and epoch. Row coverage, successful finish and equality of the
entire rendered result are conclusions, not success premises. The native bridge
adds stable dimensions/scope/domains and proves actual observation success and
the JSON result field's equality to fresh solving over the original definitions.

The shared aspiration selector has a constructive parameter witness for every
frontier identity: its own profile as target, unit scales and its own preferred
ID. The selectable family equals the full frontier. Integer profiles/targets and
natural scales, including zero, are explicit. Complete identity coverage holds
at unrestricted policy commitment and at every current budget-feasible frontier.

The policy atlas retains complete problems at all finite states and remaining
horizons. An outcome selects an existing lower layer and filters its stored
matrix to the residual budget. The actual transition and every successful finite
outcome prefix preserve the profile/dominance evaluation counters. Revision
refreshes retained lower layers as well as the current root. Exact upfront record
storage is `states * sum(P(k), k=0..h)`, with `P(0)=1` and
`P(k+1)=actions * P(k)^outcomes`. For binary outcomes the proved count is
`actions^(2^h-1)`. The native constructor shares the policy template array across
states and uses array indexing; it does not enumerate the templates per record.

In the retained-successor campaign, a cold start stores 62 records and 1,478
comparison cells. The next outcome retains 8 records and 20 cells with zero
new profile/dominance evaluations. Each of its three frontier identities,
including an unsupported point, is then selected without reevaluation. A changed
branch refreshes 31 of 62 records and 995 of 1,478 comparisons; repeating that
model revision needs zero new evaluations.

The policy kernel gate captures concrete native responses and proves 25 closed
obligations. Model decoding and startup requests have definitional-equality
bridges to their typed inputs/sessions. Subsequent receipt checks execute the
actual `revise`, `acceptOutcome`, `reconstruct` and `withPreference` functions on
carried typed states. Its seven negative receipts include omitted lower-layer
work and substituted equal-profile identity. This is concrete protocol/core
agreement, with the precise projection recorded, rather than a universal proof
of every JSON request or a dump of every off-root retained policy tree.

`HmaQualification.lean` proves the actual batch executor's prefix/suffix
conservation, actual receipt sums, cumulative pair count, reconstruction, and
full final original rendering. `QualificationTotality.execute_total` derives
native execution acceptance from a positive horizon and finite analytic branch
agreement (legal batches, supported outcome, exact cost formula and successor
encoding). It derives record lookup and policy admission. `Follows` and
`admitted_schedule_completes` prove completion of every admitted finite schedule.
The JSON construction/decoding of the native schedule template is checked,
rather than a universally proved encoding theorem.

The combined native process accepts only a clocked `tick`; it chooses the action
and obtains costs from the actual `insertRows` result. It retains that result for
admission and rendering, so the update is not executed again to issue a receipt.
External actions, costs and outcomes cannot be submitted through this lane.
Before any positive-horizon batch executes, the gate challenges injected actions,
injected measurements, external outcomes and stale clocks, then checks unchanged
state. Direct internal model controls challenge wrong costs, wrong successors,
oversize batches and premature completion.

The nine qualification kernel obligations combine two precisely stated checks:
typed projections of actual request transitions (costs, counts, budgets, complete
policy frontier and selection), and the entire captured HMA rendering against
the original D/E `Controls` instance at that prefix. Full encoded fixture identity
is required before choosing a `Controls` binding. Native string hashing is not
kernel-reduced; the general renderer refinement theorem and full checks against
the original definitions remain required. This does not claim a universal
proof of the JSON parser, serializer or compiled machine code.

Detailed receipts are [results/admission.json](results/admission.json),
[results/aspiration.json](results/aspiration.json),
[results/policy.json](results/policy.json),
[results/policy-certificates.json](results/policy-certificates.json), and
[results/qualification.json](results/qualification.json).

## Compositional and cumulative reasoning

[COMPOSITIONAL-REASONING.md](COMPOSITIONAL-REASONING.md) states the graph
semantics, public protocol, proof endpoints and counter meanings. The complete
typed graph evaluator has a universal frontier-membership equivalence to
exhaustive evaluation. Its actual selector has full-ranking optimality and a
constructive parameter witness for every Pareto identity. General selected
reconstruction derives the exact point, every compatibility/qualification test,
and each reported leaf's membership from the graph's structural bounds.

`CircuitHypergraph.lean` identifies the entire exhaustive decision universe
with the pinned all-premise qualification closure, then derives actual
frontier exactness and selection optimality over that universe. It instantiates
the existing incremental-closure theorem for old/new circuits and proves
cross-input compounding under fixed rules. In the native cross-branch campaign,
neither branch has a qualified solution alone; their complementary evidence
creates one joint solution after merge. A conflicting witness then revokes it.
The native engine remains the compositional evaluator, with the canonical
hypergraph serving as its proved semantic interpretation.

The generic evidence archive proves exact evaluator agreement, validated
restore, compaction, extensional branch merge laws and a cumulative equation:
for graph evaluations without intervening compaction or external archive imports,
new evaluations equal distinct requested keys absent from the initial archive.
`ParetoCircuitWork` proves that the actual graph evaluator satisfies this
equation, including zero recomputation for every previously evaluated version
while its evidence is retained. Positive/negative witness knowledge grows by
append/merge; conflicts revoke admission rather than choosing a branch's claim.

For the binary family, `BinaryCircuit.exact_cold_work` proves actual cold work
for every size. With `n` binary factors, the exhaustive universe has `2^n`
distinct identities, each of the `n` graph nodes retains one entry, the root
frontier contains identity zero, and work is exactly `n+1` semantic evaluations,
`n+3` dominance tests, `n-1` compatibility tests and `n+2` normalizer inputs
(`n >= 1`). This is a theorem about those named operations on that family,
not a global running-time bound. The 64-factor native capture is checked at
`2^64` capacity. An eight-factor equal-profile case retains all 256 identities.

The mandatory circuit gate records 123 native replies, 25 complete captured
observations, 30 audited kernel obligations and nine false claims refused. It
compares all node tables with an unpruned Cartesian oracle on small graphs and
verifies every native observation field, including work and realization. It checks X/D/E/arena candidates freshly against the
original definitions. Actual JSON transition prefixes are then independently
kernel-reduced; both the defined `Carried` projection and complete emitted
observation must equal the captured native values. Snapshots additionally expose
the archived evidence and branch definitions to that complete observation
comparison. The projection does not claim equality of every internal
`OnlineCircuit.Session` field on every request.

The expensive closed receipt equalities use ordinary-kernel `decide +kernel`
inside the existing independent receipt modules. Their propositions, all 25
captured prefixes, all 30 named obligations and all nine corruption controls are
preserved. The common module, receipt modules, import aggregator and negative
probes use the same strict source, axiom and process auditor as the incremental
certificates. The expected proof inventory is derived independently from each
input family. False outputs must exit normally with code 1 and produce exactly
one logical false-proposition diagnostic at the intended theorem; a signal,
timeout, stderr output or unrelated compilation failure rejects the gate.
The full native transcript runs twice byte-for-byte, and unexpected trailing
stdout is explicitly refused. See [results/circuit.json](results/circuit.json).

The streaming gate records six campaigns, eight arrivals, 46 complete
producer-to-restored checkpoint suffixes, 17 distinct original-definition input
checks, six ordinary-kernel obligations and seven false claims refused. It also
checks 13 inconsistent snapshots. X arrives and executes as `[1,2,1,2,0,1,1]`
in one campaign and `[2,6]` in another. Both reconstruct the same complete HMA
result and 28 cumulative pair evaluations. Their batch/tariff totals remain
different: `(6,12)` and `(2,40)`. The system preserves measured history where
it matters rather than claiming different schedules incurred identical costs.
See [results/streaming.json](results/streaming.json).

Circuit snapshots deliberately reset historical process counters and report
their real validation/reconstruction cost separately. Their determinism check
compares identical restored processes. Streaming qualification snapshots retain
the necessary batch witnesses and compare each restored reply with the original
producer's complete suffix. Neither protocol authenticates external provenance.

## Not landed / cannot say

All SPEC section 7 computation/output obligations are implemented for the
explicit finite table representation, including the standing and arena checks.
The boundaries below remain explicit:

- The Python solver, incremental transition code, input adapters, serialization
  and execution toolchain are checked implementations. No theorem quantifies
  over every execution of those programs.
- The earlier abstract mixed-row model fixes its behavior function. The new
  executable Lean layer proves transfer across behavior changes on retained
  rows, carries proofs through replacement and edge/weight edits, and admits
  heterogeneous schema rebase by reconstruction. Actual Python operations
  remain checked executions. The new `ReconcileTotality` module proves reconciliation acceptance iff
  the ordered axis/component lists agree; it derives coverage and full output
  equality rather than assuming successful finish. `OnlineHmaTotality` derives
  native acceptance under stable dimensions/scope/domains and a current clock.
  The original parser/encoding trust boundary remains checked.
- The ordered sequence adapter rejects duplicate deliveries. It does not
  implement the separate distributed admission protocol with idempotent
  delivery, permanent identity tombstones, arbitrary merge order, durable
  storage transactions, or crash recovery.
- Retaining unlimited provenance is not a requirement. A compact checkpoint
  preserves current-state reconstruction and future permitted replay. It
  does not reconstruct a discarded historical prefix without an earlier
  checkpoint/events or an equivalent generator. Checkpoint parsing does not
  authenticate fabricated input observations or historical work counters.
- Pair/support counters omit full-table validation, copying, sorting,
  serialization and other work. Restoration work is reported separately from
  semantic-event cumulative counters. No universal speedup or polynomial cost
  is promised; the explicit subset table and full minimal list can be
  exponentially large, as the new theorem demonstrates.
- Policy evidence counts cover accepted-transition materializations and
  dominance evaluations. They exclude discarded work from rejected revisions,
  ranking, dependency scans, child lookup, copying and serialization. The complete
  atlas can require substantially more upfront work and storage than a root-only
  solver. No global optimality of CPU time, memory or dependency detection is proved.
- Policy `comparisons_needed/reused` now refer to the unrestricted current atlas
  cell, marked by `comparison_scope`; the `comparisons` array remains the
  budget-filtered matrix. Preferred policy IDs are scoped by current carriers and
  remaining horizon. Preserving a numeric ID across an outcome does not preserve
  the identity of its old policy's continuation.
- Parametric optimality quantifies over the declared finite catalogue or finite
  model, cost coordinates, supported outcomes, horizon and remaining commitment.
  It does not cover undeclared alternatives, arbitrary real parameters, unknown
  physical outcomes, or an unbounded future. The combined qualification lane
  accepts extending corpus suffixes with a new finite commitment at each arrival;
  it does not exhaustively schedule the arena or optimize earlier choices with
  foreknowledge of later arrivals.
- The circuit engine has exact finite additive graph semantics. Factorization,
  separator retention and interaction tables are explicit input. Automatic
  extraction from arbitrary software, automatic optimal elimination order,
  non-additive pruning and universal model fidelity are not implemented.
  Positive/negative witness facts qualify declared assignments; they do not
  authenticate real-world evidence. Compatible branch merge and exact semantic
  archive import are local operations, not distributed durable transactions.
- Circuit work counts exclude key construction, witness filtering, archive
  lookup, selected derivation traversal, ranking and serialization. The full
  frontier can be exponential. Exact work/reuse theorems do not prove a globally
  fastest implementation or globally minimum memory use.
- Arena evidence covers the pinned model, seed 11, period 8, and its full
  1,152-row contract. It does not establish physical-world fidelity, all seeds
  or periods, or universal planner optimality. The coordinator artifact named
  in the original ticket was unavailable; identity with that unseen artifact
  is not claimed.
- There is no arbitrary-software-to-instance extractor. The section 5 ordered
  variation/transformation/composition API is implemented by `variations.py`
  and checked against `LawfulVariation` and the original `Hma` definitions.

A recorded gate and a hosted CI run are distinct receipts tied to their exact
tested inputs and commits. Each default-branch revision has its own workflow
result and preserved evidence artifact.
