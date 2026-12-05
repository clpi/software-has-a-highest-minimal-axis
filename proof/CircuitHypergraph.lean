import ParetoCircuitRealization
import HypergraphIncremental

namespace CircuitHypergraph

open ParetoComposition ParetoCircuit ParetoCircuitSemantics ParetoCircuitRealization

abbrev Atom := Nat × Entry

def Root (program : Program) (atom : Atom) : Prop :=
  ∃ capacity entries, program.nodes[atom.1]? = some (.leaf capacity entries) ∧ atom.2 ∈ entries

/- These are finite-premise edges in the existing qualification relation.
   A join has both child atoms as premises; a dependency arc alone cannot fire. -/
inductive Rule (program : Program) (values : Array Table) : List Atom → Atom → Prop where
  | unionLeft {index left right entry}
      (lookup : program.nodes[index]? = some (.union left right)) :
      Rule program values [(left,entry)] (index,entry)
  | unionRight {index left right entry}
      (lookup : program.nodes[index]? = some (.union left right)) :
      Rule program values [(right,entry)] (index,shift (tableAt values left).capacity entry)
  | join {index left right a b}
      (lookup : program.nodes[index]? = some (.join left right))
      (compatiblePair : compatible a.boundary b.boundary = true) :
      Rule program values [(left,a),(right,b)]
        (index,joinEntry program.dimensions (tableAt values right).capacity a b)
  | project {index source keep entry}
      (lookup : program.nodes[index]? = some (.project source keep)) :
      Rule program values [(source,entry)] (index,projectEntry keep entry)
  | witness {index source scope evidence entry}
      (lookup : program.nodes[index]? = some (.witness source scope evidence))
      (allowed : QualifiedEvidence.allowed evidence scope entry.boundary = true) :
      Rule program values [(source,entry)] (index,entry)

def graph (program : Program) (values : Array Table) : HypergraphIncremental.Hypergraph Atom :=
  ⟨Root program, Rule program values⟩

theorem qualification_to_derivation (program : Program) (values : Array Table) (atom : Atom)
    (qualified : Qualification.Derives (Root program) (Rule program values) atom) :
    ∃ trace, ParetoCircuitRealization.Derives program values atom.1 atom.2 trace := by
  apply Qualification.least (X := fun a =>
    ∃ trace, ParetoCircuitRealization.Derives program values a.1 a.2 trace) _ _ atom qualified
  · intro a rooted
    obtain ⟨capacity, entries, lookup, member⟩ := rooted
    exact ⟨[(a.1,a.2.id)], .leaf lookup member⟩
  · intro premises head rule children
    cases rule with
    | unionLeft lookup =>
      obtain ⟨trace, child⟩ := children _ List.mem_cons_self
      exact ⟨trace, .unionLeft lookup child⟩
    | unionRight lookup =>
      obtain ⟨trace, child⟩ := children _ List.mem_cons_self
      exact ⟨trace, .unionRight lookup child⟩
    | join lookup compatiblePair =>
      obtain ⟨leftTrace, leftChild⟩ := children _ List.mem_cons_self
      obtain ⟨rightTrace, rightChild⟩ := children _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨leftTrace ++ rightTrace, .join lookup leftChild rightChild compatiblePair⟩
    | project lookup =>
      obtain ⟨trace, child⟩ := children _ List.mem_cons_self
      exact ⟨trace, .project lookup child⟩
    | witness lookup allowed =>
      obtain ⟨trace, child⟩ := children _ List.mem_cons_self
      exact ⟨trace, .witness lookup child allowed⟩

theorem derivation_to_qualification (program : Program) (values : Array Table)
    (index : Nat) (entry : Entry) (trace : List (Nat × Nat))
    (derivation : ParetoCircuitRealization.Derives program values index entry trace) :
    Qualification.Derives (Root program) (Rule program values) (index,entry) := by
  induction derivation with
  | leaf lookup member => exact .root ⟨_, _, lookup, member⟩
  | unionLeft lookup _ ih =>
    apply Qualification.Derives.step (.unionLeft lookup)
    intro premise present
    have same := List.mem_singleton.mp present
    subst premise
    exact ih
  | unionRight lookup _ ih =>
    apply Qualification.Derives.step (.unionRight lookup)
    intro premise present
    have same := List.mem_singleton.mp present
    subst premise
    exact ih
  | join lookup _ _ compatiblePair leftIH rightIH =>
    apply Qualification.Derives.step (.join lookup compatiblePair)
    intro premise present
    rcases List.mem_cons.mp present with same | tail
    · subst premise; exact leftIH
    · have same := List.mem_singleton.mp tail
      subst premise
      exact rightIH
  | project lookup _ ih =>
    apply Qualification.Derives.step (.project lookup)
    intro premise present
    have same := List.mem_singleton.mp present
    subst premise
    exact ih
  | witness lookup _ allowed ih =>
    apply Qualification.Derives.step (.witness lookup allowed)
    intro premise present
    have same := List.mem_singleton.mp present
    subst premise
    exact ih

theorem qualification_exact (program : Program) (values : Array Table) (atom : Atom) :
    Qualification.Derives (Root program) (Rule program values) atom ↔
      ∃ trace, ParetoCircuitRealization.Derives program values atom.1 atom.2 trace := by
  constructor
  · exact qualification_to_derivation program values atom
  · intro ⟨trace, derivation⟩
    exact derivation_to_qualification program values atom.1 atom.2 trace derivation

theorem graph_derives_exact (program : Program) (values : Array Table) (atom : Atom) :
    HypergraphIncremental.derives (graph program values) atom ↔
      ∃ trace, ParetoCircuitRealization.Derives program values atom.1 atom.2 trace :=
  qualification_exact program values atom

def exhaustiveValues (program : Program) : Array Table :=
  fullFold program.dimensions #[] program.nodes

theorem fullFold_old (dimensions : Nat) (values : Array Table) (nodes : List Node)
    (index : Nat) (bound : index < values.size) :
    tableAt (fullFold dimensions values nodes) index = tableAt values index := by
  induction nodes generalizing values with
  | nil => rfl
  | cons node nodes ih =>
    rw [fullFold, ih _ (by simp only [Array.size_push]; omega)]
    exact tableAt_push_old _ _ _ bound

theorem fullFold_equation (dimensions : Nat) (nodes : List Node) (values : Array Table)
    (topology : ∀ index node, nodes[index]? = some node →
      RefsBefore (values.size + index) node)
    (index : Nat) (node : Node) (lookup : nodes[index]? = some node) :
    tableAt (fullFold dimensions values nodes) (values.size + index) =
      fullNode dimensions (fullFold dimensions values nodes) node := by
  induction nodes generalizing values index with
  | nil => simp only [List.getElem?_nil] at lookup; contradiction
  | cons first rest ih =>
    cases index with
    | zero =>
      have same : first = node := Option.some.inj lookup
      subst first
      have refs : RefsBefore values.size node := by
        simpa only [Nat.add_zero] using topology 0 node lookup
      have keyEq := nodeKey_agrees_below dimensions values.size
        (fullFold dimensions values (node :: rest)) values node refs
        (fun i hi => fullFold_old dimensions values (node :: rest) i hi)
      have nodeEq := congrArg Key.raw keyEq
      simp only [node_key_raw] at nodeEq
      rw [nodeEq, Nat.add_zero, fullFold,
        fullFold_old _ _ _ _ (by simp only [Array.size_push]; omega)]
      exact tableAt_push_new _ _
    | succ index =>
      have tailTopology : ∀ i n, rest[i]? = some n →
          RefsBefore ((values.push (fullNode dimensions values first)).size + i) n := by
        intro i n h
        have := topology (i + 1) n h
        simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using this
      have result := ih (values.push (fullNode dimensions values first)) tailTopology index lookup
      simpa only [fullFold, Array.size_push, Nat.add_assoc, Nat.add_comm 1 index] using result

theorem exhaustive_table_equation (program : Program) (topology : Topological program)
    (index : Nat) (node : Node) (lookup : program.nodes[index]? = some node) :
    tableAt (exhaustiveValues program) index =
      fullNode program.dimensions (exhaustiveValues program) node := by
  simpa only [exhaustiveValues, Array.size_empty, Nat.zero_add] using
    fullFold_equation program.dimensions program.nodes #[]
      (by simpa only [Array.size_empty, Nat.zero_add] using topology) index node lookup

theorem run_capacity_agrees (program : Program) (archive : Archive) (index : Nat) :
    (tableAt (run program archive).values index).capacity =
      (tableAt (exhaustiveValues program) index).capacity := by
  rw [run_values]
  exact ((cold_refinement program).2 index).1.symm

theorem derivation_exhaustive_member (program : Program) (archive : Archive)
    (topology : Topological program) (index : Nat) (entry : Entry) (trace : List (Nat × Nat))
    (derivation : ParetoCircuitRealization.Derives program (run program archive).values
      index entry trace) :
    entry ∈ (tableAt (exhaustiveValues program) index).entries := by
  induction derivation with
  | leaf lookup member =>
    rw [exhaustive_table_equation program topology _ _ lookup]
    exact member
  | unionLeft lookup _ ih =>
    rw [exhaustive_table_equation program topology _ _ lookup]
    exact List.mem_append_left _ ih
  | @unionRight index left right child trace lookup derivation ih =>
    rw [exhaustive_table_equation program topology _ _ lookup, run_capacity_agrees]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨child, ih, rfl⟩)
  | @join index left right a b aTrace bTrace lookup aChild bChild compatiblePair leftIH rightIH =>
    rw [exhaustive_table_equation program topology _ _ lookup, run_capacity_agrees]
    exact (mem_product _ _ _ _ _).mpr ⟨a, leftIH, b, rightIH, compatiblePair, rfl⟩
  | @project index source keep child trace lookup derivation ih =>
    rw [exhaustive_table_equation program topology _ _ lookup]
    exact List.mem_map.mpr ⟨child, ih, rfl⟩
  | witness lookup _ allowed ih =>
    rw [exhaustive_table_equation program topology _ _ lookup]
    exact List.mem_filter.mpr ⟨ih, allowed⟩

theorem exhaustive_member_derivation (program : Program) (archive : Archive)
    (topology : Topological program) (fuel index : Nat) (entry : Entry)
    (bound : index < program.nodes.length) (depth : index < fuel)
    (member : entry ∈ (tableAt (exhaustiveValues program) index).entries) :
    ∃ trace, ParetoCircuitRealization.Derives program (run program archive).values
      index entry trace := by
  induction fuel generalizing index entry with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨node, lookup⟩ : ∃ node, program.nodes[index]? = some node :=
      ⟨program.nodes[index], List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩⟩
    have refs := topology index node lookup
    rw [exhaustive_table_equation program topology index node lookup] at member
    cases node with
    | leaf capacity entries => exact ⟨[(index,entry.id)], .leaf lookup member⟩
    | union left right =>
      rcases List.mem_append.mp member with leftMember | rightMember
      · obtain ⟨trace, child⟩ := ih left entry
          (by have := refs.1; omega) (by have := refs.1; omega) leftMember
        exact ⟨trace, .unionLeft lookup child⟩
      · obtain ⟨entry, childMember, rfl⟩ := List.mem_map.mp rightMember
        obtain ⟨trace, child⟩ := ih right entry
          (by have := refs.2; omega) (by have := refs.2; omega) childMember
        have combined := ParetoCircuitRealization.Derives.unionRight lookup child
        rw [run_capacity_agrees] at combined
        exact ⟨trace,combined⟩
    | join left right =>
      obtain ⟨a, ha, b, hb, compatiblePair, rfl⟩ := (mem_product _ _ _ _ _).mp member
      obtain ⟨leftTrace, leftChild⟩ := ih left a
        (by have := refs.1; omega) (by have := refs.1; omega) ha
      obtain ⟨rightTrace, rightChild⟩ := ih right b
        (by have := refs.2; omega) (by have := refs.2; omega) hb
      have combined := ParetoCircuitRealization.Derives.join lookup leftChild rightChild compatiblePair
      rw [run_capacity_agrees] at combined
      exact ⟨leftTrace ++ rightTrace,combined⟩
    | project source keep =>
      change source < index at refs
      obtain ⟨entry, childMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨trace, child⟩ := ih source entry (by omega) (by omega) childMember
      exact ⟨trace,.project lookup child⟩
    | witness source scope evidence =>
      change source < index at refs
      obtain ⟨childMember, allowed⟩ := List.mem_filter.mp member
      obtain ⟨trace, child⟩ := ih source entry (by omega) (by omega) childMember
      exact ⟨trace,.witness lookup child allowed⟩

theorem qualified_node_exact (program : Program) (archive : Archive)
    (topology : Topological program) (index : Nat) (bound : index < program.nodes.length)
    (entry : Entry) :
    HypergraphIncremental.derives (graph program (run program archive).values) (index,entry) ↔
      entry ∈ (tableAt (exhaustiveValues program) index).entries := by
  rw [graph_derives_exact]
  constructor
  · intro ⟨trace,derivation⟩
    exact derivation_exhaustive_member program archive topology index entry trace derivation
  · intro member
    exact exhaustive_member_derivation program archive topology (program.nodes.length + 1)
      index entry bound (by omega) member

theorem qualified_root_exact (program : Program) (archive : Archive)
    (topology : Topological program) (rootBound : program.root < program.nodes.length) (entry : Entry) :
    HypergraphIncremental.derives (graph program (run program archive).values) (program.root,entry) ↔
      entry ∈ (exhaustiveRoot program).entries :=
  qualified_node_exact program archive topology program.root rootBound entry

def QualifiedPoint (program : Program) (archive : Archive) (p : ParametricPareto.Point) : Prop :=
  ∃ entry, HypergraphIncremental.derives (graph program (run program archive).values)
    (program.root,entry) ∧ point entry = p

theorem qualified_points_exact (program : Program) (archive : Archive)
    (topology : Topological program) (rootBound : program.root < program.nodes.length)
    (p : ParametricPareto.Point) :
    QualifiedPoint program archive p ↔ p ∈ points (exhaustiveRoot program) := by
  constructor
  · intro ⟨entry,qualified,same⟩
    exact List.mem_map.mpr ⟨entry,(qualified_root_exact program archive topology rootBound entry).mp
      qualified,same⟩
  · intro member
    obtain ⟨entry,present,same⟩ := List.mem_map.mp member
    exact ⟨entry,(qualified_root_exact program archive topology rootBound entry).mpr present,same⟩

theorem returned_frontier_qualified_exact (program : Program) (archive : Archive)
    (topology : Topological program) (rootBound : program.root < program.nodes.length)
    (p : ParametricPareto.Point) :
    p ∈ points (run program archive).frontier ↔ QualifiedPoint program archive p ∧
      ∀ q, QualifiedPoint program archive q →
        ParametricPareto.dominates (List.range program.dimensions) q p = false := by
  rw [run_points_exact]
  constructor
  · intro ⟨member,optimal⟩
    exact ⟨(qualified_points_exact program archive topology rootBound p).mpr member,
      fun q qualified => optimal q ((qualified_points_exact program archive topology rootBound q).mp qualified)⟩
  · intro ⟨qualified,optimal⟩
    exact ⟨(qualified_points_exact program archive topology rootBound p).mp qualified,
      fun q member => optimal q ((qualified_points_exact program archive topology rootBound q).mpr member)⟩

theorem selected_ranking_over_qualified (program : Program) (archive : Archive)
    (topology : Topological program) (rootBound : program.root < program.nodes.length)
    (preference : ParetoAspiration.Preference) (p : ParametricPareto.Point)
    (selected : select program (run program archive) preference = some p) :
    QualifiedPoint program archive p ∧ ∀ q, QualifiedPoint program archive q →
      ParametricPareto.keyLE (preference.ranking (List.range program.dimensions) p)
        (preference.ranking (List.range program.dimensions) q) := by
  obtain ⟨member,optimal⟩ := run_selection_ranking_global program archive preference p selected
  exact ⟨(qualified_points_exact program archive topology rootBound p).mpr member,
    fun q qualified => optimal q ((qualified_points_exact program archive topology rootBound q).mp qualified)⟩

theorem selected_hypergraph_support (program : Program) (archive : Archive)
    (topology : Topological program) (leaves : LeavesValid program)
    (rootBound : program.root < program.nodes.length)
    (preference : ParetoAspiration.Preference) (selectedPoint : ParametricPareto.Point)
    (selected : select program (run program archive) preference = some selectedPoint) :
    ∃ result, realize (program.nodes.length + 1) program (run program archive).values
      program.root selectedPoint.id = some result ∧ point result.entry = selectedPoint ∧
      FullPareto program selectedPoint ∧
      HypergraphIncremental.derives (graph program (run program archive).values)
        (program.root,result.entry) := by
  obtain ⟨result, decoded, same, pareto, derivation⟩ :=
    selected_derivation program archive topology leaves rootBound preference selectedPoint selected
  exact ⟨result, decoded, same, pareto,
    derivation_to_qualification program _ _ _ _ derivation⟩

/- Arbitrary revisions may change both roots and edges. This instantiates the
   authoritative affected-region semantics; it is not a new execution engine. -/
theorem incremental_exact (oldProgram newProgram : Program) (oldValues newValues : Array Table)
    (atom : Atom) :
    HypergraphIncremental.incremental (graph oldProgram oldValues) (graph newProgram newValues) atom ↔
      ∃ trace, ParetoCircuitRealization.Derives newProgram newValues atom.1 atom.2 trace :=
  (HypergraphIncremental.incremental_exact _ _ atom).trans
    (graph_derives_exact newProgram newValues atom)

theorem unaffected_support (oldProgram newProgram : Program) (oldValues newValues : Array Table)
    (atom : Atom)
    (unaffected : ¬ HypergraphIncremental.Affected (graph oldProgram oldValues)
      (graph newProgram newValues) atom) :
    (∃ trace, ParetoCircuitRealization.Derives oldProgram oldValues atom.1 atom.2 trace) ↔
      ∃ trace, ParetoCircuitRealization.Derives newProgram newValues atom.1 atom.2 trace :=
  (graph_derives_exact oldProgram oldValues atom).symm.trans
    ((HypergraphIncremental.unaffected_exact unaffected).trans
      (graph_derives_exact newProgram newValues atom))

theorem selected_incremental_support (oldProgram program : Program) (oldValues : Array Table)
    (archive : Archive) (topology : Topological program) (leaves : LeavesValid program)
    (rootBound : program.root < program.nodes.length)
    (preference : ParetoAspiration.Preference) (selectedPoint : ParametricPareto.Point)
    (selected : select program (run program archive) preference = some selectedPoint) :
    ∃ result, realize (program.nodes.length + 1) program (run program archive).values
      program.root selectedPoint.id = some result ∧ point result.entry = selectedPoint ∧
      FullPareto program selectedPoint ∧
      HypergraphIncremental.incremental (graph oldProgram oldValues)
        (graph program (run program archive).values) (program.root,result.entry) := by
  obtain ⟨result, decoded, same, pareto, support⟩ :=
    selected_hypergraph_support program archive topology leaves rootBound preference selectedPoint selected
  exact ⟨result, decoded, same, pareto,
    (HypergraphIncremental.incremental_exact _ _ _).mpr support⟩

def supportedRoots (program : Program) (support : Atom → Prop) : Atom → Prop :=
  fun atom => Root program atom ∧ support atom

/- Fixed-edge compounding retains cross-input inference. If new qualification
   evidence changes an edge guard, the arbitrary-revision theorem above applies. -/
theorem compounding (program : Program) (values : Array Table) (left right : Atom → Prop)
    (atom : Atom) :
    Qualification.Derives (supportedRoots program (fun a => left a ∨ right a))
        (Rule program values) atom ↔
      Qualification.Derives (fun a =>
        Qualification.Derives (supportedRoots program left) (Rule program values) a ∨
        Qualification.Derives (supportedRoots program right) (Rule program values) a)
        (Rule program values) atom := by
  have roots : supportedRoots program (fun a => left a ∨ right a) =
      (fun a => supportedRoots program left a ∨ supportedRoots program right a) := by
    funext a
    apply propext
    exact and_or_left
  rw [roots]
  exact Qualification.compounding _ _ _ atom

theorem support_monotone (program : Program) (values : Array Table) (left right : Atom → Prop)
    (grows : ∀ atom, left atom → right atom) (atom : Atom) :
    Qualification.Derives (supportedRoots program left) (Rule program values) atom →
      Qualification.Derives (supportedRoots program right) (Rule program values) atom :=
  Qualification.monotone (fun a rooted => ⟨rooted.1, grows a rooted.2⟩)
    (fun _ _ rule => rule) atom

namespace Controls

def leftEntry : Entry := ⟨0,[],[1]⟩
def rightEntry : Entry := ⟨0,[],[2]⟩
def program : Program :=
  ⟨1,[.leaf 1 [leftEntry], .leaf 1 [rightEntry], .join 0 1],2⟩
def values : Array Table := #[⟨1,[leftEntry]⟩,⟨1,[rightEntry]⟩]
def leftSupport (atom : Atom) : Prop := atom = (0,leftEntry)
def rightSupport (atom : Atom) : Prop := atom = (1,rightEntry)
def target : Atom := (2,joinEntry 1 1 leftEntry rightEntry)

theorem rule_requires_both (premises : List Atom) (head : Atom)
    (rule : Rule program values premises head) :
    ∃ a b, premises = [(0,a),(1,b)] := by
  cases rule with
  | unionLeft lookup =>
    have member := List.mem_iff_getElem?.mpr ⟨_,lookup⟩
    simp [program] at member
  | unionRight lookup =>
    have member := List.mem_iff_getElem?.mpr ⟨_,lookup⟩
    simp [program] at member
  | @join index left right a b lookup compatiblePair =>
    have member := List.mem_iff_getElem?.mpr ⟨index,lookup⟩
    have pair : left = 0 ∧ right = 1 := by simpa [program] using member
    rcases pair with ⟨rfl,rfl⟩
    exact ⟨a,b,rfl⟩
  | project lookup =>
    have member := List.mem_iff_getElem?.mpr ⟨_,lookup⟩
    simp [program] at member
  | witness lookup allowed =>
    have member := List.mem_iff_getElem?.mpr ⟨_,lookup⟩
    simp [program] at member

theorem left_alone_cannot_join :
    ¬ Qualification.Derives (supportedRoots program leftSupport) (Rule program values) target := by
  intro derived
  have invariant : target.1 = 0 := Qualification.least (X := fun a => a.1 = 0)
    (fun _ rooted => congrArg Prod.fst rooted.2)
    (by
      intro premises head rule children
      obtain ⟨a,b,rfl⟩ := rule_requires_both premises head rule
      have bad := children (1,b) (by simp)
      contradiction) target derived
  contradiction

theorem right_alone_cannot_join :
    ¬ Qualification.Derives (supportedRoots program rightSupport) (Rule program values) target := by
  intro derived
  have invariant : target.1 = 1 := Qualification.least (X := fun a => a.1 = 1)
    (fun _ rooted => congrArg Prod.fst rooted.2)
    (by
      intro premises head rule children
      obtain ⟨a,b,rfl⟩ := rule_requires_both premises head rule
      have bad := children (0,a) (by simp)
      contradiction) target derived
  contradiction

theorem combined_support_joins :
    Qualification.Derives
      (supportedRoots program (fun a => leftSupport a ∨ rightSupport a))
      (Rule program values) target := by
  apply Qualification.Derives.step
    (Rule.join (index := 2) (left := 0) (right := 1)
      (a := leftEntry) (b := rightEntry) rfl rfl)
  intro premise present
  rcases List.mem_cons.mp present with same | tail
  · subst premise
    exact .root ⟨⟨1,[leftEntry],rfl,List.mem_cons_self⟩,Or.inl rfl⟩
  · have same := List.mem_singleton.mp tail
    subst premise
    exact .root ⟨⟨1,[rightEntry],rfl,List.mem_cons_self⟩,Or.inr rfl⟩

theorem compounding_is_more_than_union :
    Qualification.Derives
      (supportedRoots program (fun a => leftSupport a ∨ rightSupport a))
      (Rule program values) target ∧
    ¬ (Qualification.Derives (supportedRoots program leftSupport) (Rule program values) target ∨
      Qualification.Derives (supportedRoots program rightSupport) (Rule program values) target) :=
  ⟨combined_support_joins, fun isolated => isolated.elim left_alone_cannot_join right_alone_cannot_join⟩

end Controls

end CircuitHypergraph
