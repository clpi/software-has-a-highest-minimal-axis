import ParetoComposition
import EvidenceArchive
import QualifiedEvidence
import ParetoAspiration

namespace ParetoCircuit

open ParetoComposition

/- Capacities name the complete syntactic choice space, including identities
   removed from a materialized frontier. They are not frontier lengths. -/
structure Table where
  capacity : Nat
  entries : List Entry
  deriving DecidableEq, Repr

def emptyTable : Table := ⟨0, []⟩

inductive Node where
  | leaf (capacity : Nat) (entries : List Entry)
  | union (left right : Nat)
  | join (left right : Nat)
  | project (source : Nat) (keep : List Nat)
  | witness (source : Nat) (scope : List Nat)
      (evidence : QualifiedEvidence.State Boundary)
  deriving DecidableEq, Repr

structure Program where
  dimensions : Nat
  nodes : List Node
  root : Nat
  deriving DecidableEq, Repr

/- Exact semantic keys intentionally omit graph addresses, revision names,
   delivery clocks and preference parameters. Witness filtering converges to
   the same normalization key as an explicitly supplied admitted catalogue. -/
inductive Key where
  | normalize (dimensions capacity : Nat) (entries : List Entry)
  | union (dimensions leftCapacity rightCapacity : Nat) (left right : List Entry)
  | join (dimensions leftCapacity rightCapacity : Nat) (left right : List Entry)
  | project (dimensions capacity : Nat) (keep : List Nat) (entries : List Entry)
  deriving DecidableEq, Repr

def Key.dimensions : Key → Nat
  | .normalize d _ _ | .union d _ _ _ _ | .join d _ _ _ _ | .project d _ _ _ => d

def Key.raw : Key → Table
  | .normalize _ capacity entries => ⟨capacity, entries⟩
  | .union _ lc rc left right => ⟨lc + rc, unionRaw lc left right⟩
  | .join d lc rc left right => ⟨lc * rc, joinRaw d rc left right⟩
  | .project _ capacity keep entries => ⟨capacity, projectRaw keep entries⟩

def Key.joinTests : Key → Nat
  | .join _ _ _ left right => left.length * right.length
  | _ => 0

structure Evaluation where
  table : Table
  normalizationTests : Nat
  joinTests : Nat
  inputs : Nat
  deriving DecidableEq, Repr

def evaluateKey (key : Key) : Evaluation :=
  let raw := key.raw
  let measured := normalizeMeasured key.dimensions raw.entries
  ⟨⟨raw.capacity, measured.1⟩, measured.2, key.joinTests, raw.entries.length⟩

abbrev Archive := EvidenceArchive.Certified evaluateKey

def emptyArchive : Archive := ⟨EvidenceArchive.empty, EvidenceArchive.empty_valid evaluateKey⟩

def tableAt (values : Array Table) (i : Nat) : Table := (values[i]?).getD emptyTable

def nodeKey (dimensions : Nat) (values : Array Table) : Node → Key
  | .leaf capacity entries => .normalize dimensions capacity entries
  | .union left right =>
      let a := tableAt values left
      let b := tableAt values right
      .union dimensions a.capacity b.capacity a.entries b.entries
  | .join left right =>
      let a := tableAt values left
      let b := tableAt values right
      .join dimensions a.capacity b.capacity a.entries b.entries
  | .project source keep =>
      let a := tableAt values source
      .project dimensions a.capacity keep a.entries
  | .witness source scope evidence =>
      let a := tableAt values source
      .normalize dimensions a.capacity
        (a.entries.filter (fun e => QualifiedEvidence.allowed evidence scope e.boundary))

def fullNode (dimensions : Nat) (values : Array Table) : Node → Table
  | .leaf capacity entries => ⟨capacity, entries⟩
  | .union left right =>
      let a := tableAt values left
      let b := tableAt values right
      ⟨a.capacity + b.capacity, unionRaw a.capacity a.entries b.entries⟩
  | .join left right =>
      let a := tableAt values left
      let b := tableAt values right
      ⟨a.capacity * b.capacity, joinRaw dimensions b.capacity a.entries b.entries⟩
  | .project source keep =>
      let a := tableAt values source
      ⟨a.capacity, projectRaw keep a.entries⟩
  | .witness source scope evidence =>
      let a := tableAt values source
      ⟨a.capacity, a.entries.filter (fun e => QualifiedEvidence.allowed evidence scope e.boundary)⟩

def fullFold (dimensions : Nat) : Array Table → List Node → Array Table
  | values, [] => values
  | values, node :: nodes => fullFold dimensions (values.push (fullNode dimensions values node)) nodes

def reducedFold (dimensions : Nat) : Array Table → List Node → Array Table
  | values, [] => values
  | values, node :: nodes =>
      reducedFold dimensions (values.push (evaluateKey (nodeKey dimensions values node)).table) nodes

structure Work where
  evaluations : Nat := 0
  normalizationTests : Nat := 0
  joinTests : Nat := 0
  inputs : Nat := 0
  deriving DecidableEq, Repr

def Work.add (a b : Work) : Work :=
  ⟨a.evaluations + b.evaluations, a.normalizationTests + b.normalizationTests,
    a.joinTests + b.joinTests, a.inputs + b.inputs⟩

def currentWork (value : Evaluation) (miss : Nat) : Work :=
  ⟨miss, miss * value.normalizationTests, miss * value.joinTests, miss * value.inputs⟩

structure Execution where
  archive : Archive
  values : Array Table
  requests : List Key
  work : Work

def executeFold (dimensions : Nat) : Archive → Array Table → List Node → Execution
  | archive, values, [] => ⟨archive, values, [], {}⟩
  | archive, values, node :: nodes =>
      let key := nodeKey dimensions values node
      let requested := EvidenceArchive.demand evaluateKey archive key
      let rest := executeFold dimensions requested.1 (values.push requested.2.1.table) nodes
      ⟨rest.archive, rest.values, key :: rest.requests,
        (currentWork requested.2.1 requested.2.2).add rest.work⟩

structure Result where
  archive : Archive
  values : Array Table
  frontier : Table
  requests : List Key
  work : Work

def run (program : Program) (archive : Archive) : Result :=
  let executed := executeFold program.dimensions archive #[] program.nodes
  let root := tableAt executed.values program.root
  let key := Key.project program.dimensions root.capacity [] root.entries
  let requested := EvidenceArchive.demand evaluateKey executed.archive key
  ⟨requested.1, executed.values, requested.2.1.table, executed.requests ++ [key],
    executed.work.add (currentWork requested.2.1 requested.2.2)⟩

def points (table : Table) : List ParametricPareto.Point := table.entries.map point

def select (program : Program) (result : Result) (preference : ParetoAspiration.Preference) :
    Option ParametricPareto.Point :=
  ParametricPareto.choose (preference.ranking (List.range program.dimensions)) (points result.frontier)

structure Realization where
  entry : Entry
  leaves : List (Nat × Nat)
  deriving DecidableEq, Repr

/- Decode one selected mixed-radix identity through the graph. This traverses
   the selected derivation only; it does not enumerate the full choice space. -/
def realize : Nat → Program → Array Table → Nat → Nat → Option Realization
  | 0, _, _, _, _ => none
  | fuel + 1, program, values, index, id => do
      let node ← program.nodes[index]?
      let result ← match node with
        | .leaf _ entries => do
            let entry ← entries.find? (fun e => e.id == id)
            pure ⟨entry,[(index,id)]⟩
        | .union left right =>
            let capacity := (tableAt values left).capacity
            if id < capacity then realize fuel program values left id
            else do
              let r ← realize fuel program values right (id - capacity)
              pure ⟨shift capacity r.entry,r.leaves⟩
        | .join left right => do
            let capacity := (tableAt values right).capacity
            if capacity = 0 then none else do
              let a ← realize fuel program values left (id / capacity)
              let b ← realize fuel program values right (id % capacity)
              if compatible a.entry.boundary b.entry.boundary then
                pure ⟨joinEntry program.dimensions capacity a.entry b.entry,a.leaves ++ b.leaves⟩
              else none
        | .project source keep => do
            let r ← realize fuel program values source id
            pure ⟨projectEntry keep r.entry,r.leaves⟩
        | .witness source scope evidence => do
            let r ← realize fuel program values source id
            if QualifiedEvidence.allowed evidence scope r.entry.boundary then pure r else none
      if result.entry.id = id then pure result else none

theorem execute_values (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node) :
    (executeFold dimensions archive values nodes).values = reducedFold dimensions values nodes := by
  induction nodes generalizing archive values with
  | nil => rfl
  | cons node nodes ih =>
      simp only [executeFold, reducedFold]
      rw [ih, EvidenceArchive.demand_value]

theorem run_values (program : Program) (archive : Archive) :
    (run program archive).values = reducedFold program.dimensions #[] program.nodes :=
  execute_values _ _ _ _

theorem run_frontier (program : Program) (archive : Archive) :
    (run program archive).frontier =
      (evaluateKey (.project program.dimensions
        (tableAt (reducedFold program.dimensions #[] program.nodes) program.root).capacity []
        (tableAt (reducedFold program.dimensions #[] program.nodes) program.root).entries)).table := by
  simp only [run, EvidenceArchive.demand_value]
  rw [execute_values]

theorem archive_independent_output (program : Program) (left right : Archive) :
    (run program left).values = (run program right).values ∧
      (run program left).frontier = (run program right).frontier := by
  constructor
  · rw [run_values, run_values]
  · rw [run_frontier, run_frontier]

end ParetoCircuit
