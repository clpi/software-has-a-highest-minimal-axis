import ParetoCircuitSemantics

namespace ParetoCircuitRealization

open ParetoComposition ParetoCircuit ParetoCircuitSemantics

/- The parser's backwards-reference rule is a syntactic condition. It is
   independent of feasibility, preference, archive contents, and pruning. -/
def RefsBefore (limit : Nat) : Node → Prop
  | .leaf _ _ => True
  | .union left right | .join left right => left < limit ∧ right < limit
  | .project source _ | .witness source _ _ => source < limit

def Topological (program : Program) : Prop :=
  ∀ index node, program.nodes[index]? = some node → RefsBefore index node

theorem tableAt_push_old (values : Array Table) (value : Table) (index : Nat)
    (bound : index < values.size) :
    tableAt (values.push value) index = tableAt values index := by
  simp only [tableAt, Array.getElem?_push, Nat.ne_of_lt bound, if_false]

theorem tableAt_push_new (values : Array Table) (value : Table) :
    tableAt (values.push value) values.size = value := by
  simp only [tableAt, Array.getElem?_push, if_true, Option.getD_some]

theorem reducedFold_size (dimensions : Nat) (values : Array Table) (nodes : List Node) :
    (reducedFold dimensions values nodes).size = values.size + nodes.length := by
  induction nodes generalizing values with
  | nil => simp only [reducedFold, List.length_nil, Nat.add_zero]
  | cons node nodes ih =>
    simp only [reducedFold, ih, Array.size_push, List.length_cons]
    omega

theorem reducedFold_old (dimensions : Nat) (values : Array Table) (nodes : List Node)
    (index : Nat) (bound : index < values.size) :
    tableAt (reducedFold dimensions values nodes) index = tableAt values index := by
  induction nodes generalizing values with
  | nil => rfl
  | cons node nodes ih =>
    rw [reducedFold, ih _ (by simp only [Array.size_push]; omega)]
    exact tableAt_push_old _ _ _ bound

theorem nodeKey_agrees_below (dimensions limit : Nat) (left right : Array Table)
    (node : Node) (refs : RefsBefore limit node)
    (agree : ∀ index, index < limit → tableAt left index = tableAt right index) :
    nodeKey dimensions left node = nodeKey dimensions right node := by
  cases node with
  | leaf _ _ => rfl
  | union l r => simp only [nodeKey, agree l refs.1, agree r refs.2]
  | join l r => simp only [nodeKey, agree l refs.1, agree r refs.2]
  | project source _ => simp only [nodeKey, agree source refs]
  | witness source _ _ => simp only [nodeKey, agree source refs]

theorem reducedFold_equation (dimensions : Nat) (nodes : List Node)
    (values : Array Table)
    (topology : ∀ index node, nodes[index]? = some node →
      RefsBefore (values.size + index) node)
    (index : Nat) (node : Node) (lookup : nodes[index]? = some node) :
    tableAt (reducedFold dimensions values nodes) (values.size + index) =
      (evaluateKey (nodeKey dimensions (reducedFold dimensions values nodes) node)).table := by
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
        (reducedFold dimensions values (node :: rest)) values node refs
        (fun i hi => reducedFold_old dimensions values (node :: rest) i hi)
      rw [keyEq, Nat.add_zero, reducedFold,
        reducedFold_old _ _ _ _ (by simp only [Array.size_push]; omega)]
      exact tableAt_push_new _ _
    | succ index =>
      have tailTopology : ∀ i n, rest[i]? = some n →
          RefsBefore ((values.push (evaluateKey (nodeKey dimensions values first)).table).size + i) n := by
        intro i n h
        have := topology (i + 1) n h
        simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using this
      have result := ih (values.push (evaluateKey (nodeKey dimensions values first)).table)
        tailTopology index lookup
      simpa only [reducedFold, Array.size_push, Nat.add_assoc, Nat.add_comm 1 index] using result

theorem run_table_equation (program : Program) (archive : Archive)
    (topology : Topological program) (index : Nat) (node : Node)
    (lookup : program.nodes[index]? = some node) :
    tableAt (run program archive).values index =
      (evaluateKey (nodeKey program.dimensions (run program archive).values node)).table := by
  rw [run_values]
  simpa only [Array.size_empty, Nat.zero_add] using
    reducedFold_equation program.dimensions program.nodes #[]
      (by simpa only [Array.size_empty, Nat.zero_add] using topology) index node lookup

theorem unique_find_id (entries : List Entry) (unique : IdsUnique entries)
    (entry : Entry) (member : entry ∈ entries) :
    entries.find? (fun e => e.id == entry.id) = some entry := by
  induction entries with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest ih =>
    have nodup := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with equal | tail
    · subst first
      simp only [List.find?, beq_self_eq_true, if_true]
    · have different : first.id ≠ entry.id := by
        intro equal
        apply nodup.1
        exact List.mem_map.mpr ⟨entry, tail, equal.symm⟩
      simpa only [List.find?, beq_false_of_ne different] using ih nodup.2 tail

/- Every materialized entry decodes, with its exact boundary and profile.
   The premises are structural input validity and the evaluator's own table
   equations; the equations are derived for run above. -/
theorem realize_retained (program : Program) (values : Array Table)
    (topology : Topological program) (leaves : LeavesValid program)
    (equations : ∀ index node, program.nodes[index]? = some node →
      tableAt values index = (evaluateKey (nodeKey program.dimensions values node)).table)
    (valid : IdentitiesValid values) (fuel index : Nat) (entry : Entry)
    (bound : index < program.nodes.length) (depth : index < fuel)
    (member : entry ∈ (tableAt values index).entries) :
    ∃ result, realize fuel program values index entry.id = some result ∧ result.entry = entry := by
  induction fuel generalizing index entry with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨node, lookup⟩ : ∃ node, program.nodes[index]? = some node :=
      ⟨program.nodes[index], List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩⟩
    have refs := topology index node lookup
    rw [equations index node lookup, evaluated_table] at member
    have rawMember := (normalize_basis (nodeKey program.dimensions values node).dimensions
      (nodeKey program.dimensions values node).raw.entries).1 entry member
    rw [node_key_raw] at rawMember
    cases node with
    | leaf capacity entries =>
      have unique : IdsUnique entries :=
        (leaves (.leaf capacity entries) (List.mem_iff_getElem?.mpr ⟨index, lookup⟩)).2
      have found := unique_find_id entries unique entry rawMember
      refine ⟨⟨entry, [(index, entry.id)]⟩, ?_, rfl⟩
      simp only [realize, lookup, bind, pure, Option.bind, found, if_true]
    | union left right =>
      rcases List.mem_append.mp rawMember with leftMember | rightMember
      · obtain ⟨result, decoded, exactEntry⟩ := ih left entry
          (by have := refs.1; omega) (by have := refs.1; omega) leftMember
        have low := (valid left).1 entry leftMember
        refine ⟨result, ?_, exactEntry⟩
        simp only [realize, lookup, bind, pure, Option.bind, if_pos low, decoded, exactEntry, if_true]
      · obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp rightMember
        obtain ⟨result, decoded, exactEntry⟩ := ih right child
          (by have := refs.2; omega) (by have := refs.2; omega) childMember
        have high : ¬ (tableAt values left).capacity + child.id < (tableAt values left).capacity := by omega
        refine ⟨⟨shift (tableAt values left).capacity child, result.leaves⟩, ?_, rfl⟩
        simp only [realize, lookup, bind, pure, Option.bind, shift, if_neg high,
          Nat.add_sub_cancel_left, decoded, exactEntry, if_true]
    | join left right =>
      obtain ⟨a, ha, b, hb, compatiblePair, rfl⟩ := (mem_product _ _ _ _ _).mp rawMember
      obtain ⟨aResult, aDecoded, aExact⟩ := ih left a
        (by have := refs.1; omega) (by have := refs.1; omega) ha
      obtain ⟨bResult, bDecoded, bExact⟩ := ih right b
        (by have := refs.2; omega) (by have := refs.2; omega) hb
      have rightBound := (valid right).1 b hb
      have positive : 0 < (tableAt values right).capacity := by omega
      have nonzero : (tableAt values right).capacity ≠ 0 := by omega
      have leftId : (a.id * (tableAt values right).capacity + b.id) /
          (tableAt values right).capacity = a.id := by
        rw [Nat.mul_comm a.id, Nat.mul_add_div positive, Nat.div_eq_of_lt rightBound, Nat.add_zero]
      have rightId : (a.id * (tableAt values right).capacity + b.id) %
          (tableAt values right).capacity = b.id := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rightBound]
      refine ⟨⟨joinEntry program.dimensions (tableAt values right).capacity a b,
        aResult.leaves ++ bResult.leaves⟩, ?_, rfl⟩
      simp only [realize, lookup, bind, pure, Option.bind, joinEntry, if_neg nonzero,
        leftId, rightId, aDecoded, bDecoded, aExact, bExact, compatiblePair, if_true]
    | project source keep =>
      change source < index at refs
      obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp rawMember
      obtain ⟨result, decoded, exactEntry⟩ := ih source child (by omega) (by omega) childMember
      refine ⟨⟨projectEntry keep child, result.leaves⟩, ?_, rfl⟩
      simp only [realize, lookup, bind, pure, Option.bind, projectEntry, decoded, exactEntry, if_true]
    | witness source scope evidence =>
      change source < index at refs
      obtain ⟨childMember, allowed⟩ := List.mem_filter.mp rawMember
      obtain ⟨result, decoded, exactEntry⟩ := ih source entry (by omega) (by omega) childMember
      refine ⟨result, ?_, exactEntry⟩
      simp only [realize, lookup, bind, pure, Option.bind, decoded, exactEntry, allowed, if_true]

theorem run_retained_realizes (program : Program) (archive : Archive)
    (topology : Topological program) (leaves : LeavesValid program)
    (index : Nat) (bound : index < program.nodes.length) (entry : Entry)
    (member : entry ∈ (tableAt (run program archive).values index).entries) :
    ∃ result, realize (program.nodes.length + 1) program (run program archive).values
      index entry.id = some result ∧ result.entry = entry := by
  apply realize_retained program (run program archive).values topology leaves
    (run_table_equation program archive topology)
  · rw [run_values]
    exact reduced_fold_identity_valid _ _ _ empty_identities_valid leaves
  · exact bound
  · omega
  · exact member

theorem run_frontier_realizes (program : Program) (archive : Archive)
    (topology : Topological program) (leaves : LeavesValid program)
    (rootBound : program.root < program.nodes.length) (entry : Entry)
    (member : entry ∈ (run program archive).frontier.entries) :
    ∃ result, realize (program.nodes.length + 1) program (run program archive).values
      program.root entry.id = some result ∧ point result.entry = point entry := by
  rw [run_frontier_entries] at member
  have raw := (normalize_basis program.dimensions
    (projectRaw [] (tableAt (reducedFold program.dimensions #[] program.nodes) program.root).entries)).1
    entry member
  obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp raw
  have retained : child ∈ (tableAt (run program archive).values program.root).entries := by
    simpa only [run_values] using childMember
  obtain ⟨result, decoded, exactEntry⟩ :=
    run_retained_realizes program archive topology leaves program.root rootBound child retained
  exact ⟨result, decoded, by rw [exactEntry, point_project]⟩

/- This is the native observe precondition, derived for every selected point.
   No existential reconstruction certificate is supplied by the caller. -/
theorem selected_realizes (program : Program) (archive : Archive)
    (topology : Topological program) (leaves : LeavesValid program)
    (rootBound : program.root < program.nodes.length)
    (preference : ParetoAspiration.Preference) (selectedPoint : ParametricPareto.Point)
    (selected : select program (run program archive) preference = some selectedPoint) :
    ∃ result, realize (program.nodes.length + 1) program (run program archive).values
      program.root selectedPoint.id = some result ∧ point result.entry = selectedPoint ∧
        FullPareto program selectedPoint := by
  have member := (ParametricPareto.choose_correct _ _ selectedPoint selected).1
  obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨result, decoded, exactPoint⟩ :=
    run_frontier_realizes program archive topology leaves rootBound entry entryMember
  exact ⟨result, decoded, exactPoint,
    run_selection_nondominated program archive preference (point entry) selected⟩

/- A derivation records the actual selected composition tree, including each
   compatibility and witness test. Shared DAG leaves appear once per use. -/
inductive Derives (program : Program) (values : Array Table) :
    Nat → Entry → List (Nat × Nat) → Prop where
  | leaf {index capacity entries entry}
      (lookup : program.nodes[index]? = some (.leaf capacity entries))
      (member : entry ∈ entries) :
      Derives program values index entry [(index, entry.id)]
  | unionLeft {index left right entry trace}
      (lookup : program.nodes[index]? = some (.union left right))
      (child : Derives program values left entry trace) :
      Derives program values index entry trace
  | unionRight {index left right entry trace}
      (lookup : program.nodes[index]? = some (.union left right))
      (child : Derives program values right entry trace) :
      Derives program values index (shift (tableAt values left).capacity entry) trace
  | join {index left right a b aTrace bTrace}
      (lookup : program.nodes[index]? = some (.join left right))
      (aChild : Derives program values left a aTrace)
      (bChild : Derives program values right b bTrace)
      (compatiblePair : compatible a.boundary b.boundary = true) :
      Derives program values index
        (joinEntry program.dimensions (tableAt values right).capacity a b) (aTrace ++ bTrace)
  | project {index source keep entry trace}
      (lookup : program.nodes[index]? = some (.project source keep))
      (child : Derives program values source entry trace) :
      Derives program values index (projectEntry keep entry) trace
  | witness {index source scope evidence entry trace}
      (lookup : program.nodes[index]? = some (.witness source scope evidence))
      (child : Derives program values source entry trace)
      (allowed : QualifiedEvidence.allowed evidence scope entry.boundary = true) :
      Derives program values index entry trace

theorem realize_derives (fuel : Nat) (program : Program) (values : Array Table)
    (index id : Nat) (result : Realization)
    (decoded : realize fuel program values index id = some result) :
    Derives program values index result.entry result.leaves := by
  induction fuel generalizing index id result with
  | zero => contradiction
  | succ fuel ih =>
    simp only [realize, bind, pure] at decoded
    obtain ⟨node, lookup, branch⟩ := Option.bind_eq_some.mp decoded
    cases node with
    | leaf capacity entries =>
      obtain ⟨entry, found, finished⟩ := Option.bind_eq_some.mp branch
      simp only [Option.bind] at finished
      split at finished
      next sameId =>
        cases Option.some.inj finished
        subst id
        exact .leaf lookup (List.mem_of_find?_eq_some found)
      next impossible => contradiction
    | union left right =>
      dsimp only at branch
      split at branch
      next low =>
        obtain ⟨child, childDecoded, finished⟩ := Option.bind_eq_some.mp branch
        have childDerivation := ih left id child childDecoded
        split at finished
        next sameId =>
          cases Option.some.inj finished
          exact .unionLeft lookup childDerivation
        next impossible => contradiction
      next high =>
        obtain ⟨child, childDecoded, finished⟩ := Option.bind_eq_some.mp branch
        simp only [Option.bind] at finished
        split at finished
        next sameId =>
          cases Option.some.inj finished
          exact .unionRight lookup (ih right _ child childDecoded)
        next impossible => contradiction
    | join left right =>
      dsimp only at branch
      split at branch
      next zeroCapacity => contradiction
      next nonzeroCapacity =>
        obtain ⟨a, aDecoded, tail⟩ := Option.bind_eq_some.mp branch
        obtain ⟨b, bDecoded, finished⟩ := Option.bind_eq_some.mp tail
        split at finished
        next compatiblePair =>
          simp only [Option.bind] at finished
          split at finished
          next sameId =>
            cases Option.some.inj finished
            exact .join lookup (ih left _ a aDecoded) (ih right _ b bDecoded) compatiblePair
          next impossible => contradiction
        next incompatible => contradiction
    | project source keep =>
      obtain ⟨child, childDecoded, finished⟩ := Option.bind_eq_some.mp branch
      simp only [Option.bind] at finished
      split at finished
      next sameId =>
        cases Option.some.inj finished
        exact .project lookup (ih source id child childDecoded)
      next impossible => contradiction
    | witness source scope evidence =>
      obtain ⟨child, childDecoded, finished⟩ := Option.bind_eq_some.mp branch
      have childDerivation := ih source id child childDecoded
      split at finished
      next allowed =>
        simp only [Option.bind] at finished
        split at finished
        next sameId =>
          cases Option.some.inj finished
          exact .witness lookup childDerivation allowed
        next impossible => contradiction
      next disallowed => contradiction

theorem derivation_leaf_membership (program : Program) (values : Array Table)
    (index : Nat) (entry : Entry) (trace : List (Nat × Nat))
    (derivation : Derives program values index entry trace) :
    ∀ occurrence, occurrence ∈ trace → ∃ capacity entries leaf,
      program.nodes[occurrence.1]? = some (.leaf capacity entries) ∧
      leaf ∈ entries ∧ leaf.id = occurrence.2 := by
  induction derivation with
  | leaf lookup member =>
    intro occurrence present
    have same := List.mem_singleton.mp present
    subst occurrence
    exact ⟨_, _, _, lookup, member, rfl⟩
  | unionLeft _ _ ih => exact ih
  | unionRight _ _ ih => exact ih
  | join _ _ _ _ leftIH rightIH =>
    intro occurrence present
    rcases List.mem_append.mp present with left | right
    · exact leftIH occurrence left
    · exact rightIH occurrence right
  | project _ _ ih => exact ih
  | witness _ _ _ ih => exact ih

theorem selected_derivation (program : Program) (archive : Archive)
    (topology : Topological program) (leaves : LeavesValid program)
    (rootBound : program.root < program.nodes.length)
    (preference : ParetoAspiration.Preference) (selectedPoint : ParametricPareto.Point)
    (selected : select program (run program archive) preference = some selectedPoint) :
    ∃ result, realize (program.nodes.length + 1) program (run program archive).values
      program.root selectedPoint.id = some result ∧ point result.entry = selectedPoint ∧
      FullPareto program selectedPoint ∧
      Derives program (run program archive).values program.root result.entry result.leaves := by
  obtain ⟨result, decoded, exactPoint, pareto⟩ :=
    selected_realizes program archive topology leaves rootBound preference selectedPoint selected
  exact ⟨result, decoded, exactPoint, pareto, realize_derives _ _ _ _ _ _ decoded⟩

end ParetoCircuitRealization
