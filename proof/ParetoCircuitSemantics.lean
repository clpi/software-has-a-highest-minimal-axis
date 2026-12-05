import ParetoCircuit

namespace ParetoCircuitSemantics

open ParetoComposition ParetoCircuit

def TablesRelated (dimensions : Nat) (full reduced : Table) : Prop :=
  full.capacity = reduced.capacity ∧ Basis (dominates dimensions) full.entries reduced.entries

def ArraysRelated (dimensions : Nat) (full reduced : Array Table) : Prop :=
  full.size = reduced.size ∧ ∀ i, TablesRelated dimensions (tableAt full i) (tableAt reduced i)

theorem tables_refl (dimensions : Nat) (table : Table) : TablesRelated dimensions table table :=
  ⟨rfl, basis_refl _ _⟩

theorem arrays_refl (dimensions : Nat) (values : Array Table) : ArraysRelated dimensions values values :=
  ⟨rfl, fun _ => tables_refl _ _⟩

theorem arrays_push (dimensions : Nat) (full reduced : Array Table) (a b : Table)
    (related : ArraysRelated dimensions full reduced) (new : TablesRelated dimensions a b) :
    ArraysRelated dimensions (full.push a) (reduced.push b) := by
  constructor
  · simp only [Array.size_push, related.1]
  · intro i
    by_cases h : i = full.size
    · have h' : i = reduced.size := h.trans related.1
      simpa only [tableAt, Array.getElem?_push, h, h', related.1, if_true, Option.getD_some] using new
    · have h' : ¬ i = reduced.size := fun hi => h (hi.trans related.1.symm)
      simpa only [tableAt, Array.getElem?_push, h, h', if_false] using related.2 i

theorem evaluated_table (key : Key) :
    (evaluateKey key).table =
      ⟨key.raw.capacity, normalize key.dimensions key.raw.entries⟩ := by
  simp only [evaluateKey, normalizeMeasured_value]

theorem node_refinement (dimensions : Nat) (full reduced : Array Table)
    (related : ArraysRelated dimensions full reduced) (node : Node) :
    TablesRelated dimensions (fullNode dimensions full node)
      (evaluateKey (nodeKey dimensions reduced node)).table := by
  rw [evaluated_table]
  cases node with
  | leaf capacity entries =>
    exact ⟨rfl, normalize_basis dimensions entries⟩
  | union left right =>
    obtain ⟨lc, lb⟩ := related.2 left
    obtain ⟨rc, rb⟩ := related.2 right
    constructor
    · change (tableAt full left).capacity + (tableAt full right).capacity =
        (tableAt reduced left).capacity + (tableAt reduced right).capacity
      rw [lc, rc]
    · simpa only [fullNode, nodeKey, Key.raw, Key.dimensions, ← lc, ← rc] using
        union_basis dimensions (tableAt full left).capacity lb rb
  | join left right =>
    obtain ⟨lc, lb⟩ := related.2 left
    obtain ⟨rc, rb⟩ := related.2 right
    constructor
    · change (tableAt full left).capacity * (tableAt full right).capacity =
        (tableAt reduced left).capacity * (tableAt reduced right).capacity
      rw [lc, rc]
    · simpa only [fullNode, nodeKey, Key.raw, Key.dimensions, ← lc, ← rc] using
        join_basis dimensions (tableAt full right).capacity lb rb
  | project source keep =>
    obtain ⟨capacity, basis⟩ := related.2 source
    exact ⟨capacity, project_basis dimensions keep basis⟩
  | witness source scope evidence =>
    obtain ⟨capacity, basis⟩ := related.2 source
    exact ⟨capacity, restrict_basis dimensions
      (QualifiedEvidence.allowed evidence scope) basis⟩

theorem folds_refinement (dimensions : Nat) (nodes : List Node)
    (full reduced : Array Table) (related : ArraysRelated dimensions full reduced) :
    ArraysRelated dimensions (fullFold dimensions full nodes) (reducedFold dimensions reduced nodes) := by
  induction nodes generalizing full reduced with
  | nil => exact related
  | cons node nodes ih =>
    apply ih
    exact arrays_push dimensions full reduced _ _ related
      (node_refinement dimensions full reduced related node)

theorem cold_refinement (program : Program) :
    ArraysRelated program.dimensions (fullFold program.dimensions #[] program.nodes)
      (reducedFold program.dimensions #[] program.nodes) :=
  folds_refinement _ _ _ _ (arrays_refl _ _)

theorem execute_refinement (program : Program) (archive : Archive) :
    ArraysRelated program.dimensions (fullFold program.dimensions #[] program.nodes)
      (executeFold program.dimensions archive #[] program.nodes).values := by
  rw [execute_values]
  exact cold_refinement program

def exhaustiveRoot (program : Program) : Table :=
  tableAt (fullFold program.dimensions #[] program.nodes) program.root

def exhaustiveFrontier (program : Program) : List Entry :=
  normalize program.dimensions (projectRaw [] (exhaustiveRoot program).entries)

theorem run_frontier_entries (program : Program) (archive : Archive) :
    (run program archive).frontier.entries =
      project program.dimensions []
        (tableAt (reducedFold program.dimensions #[] program.nodes) program.root).entries := by
  rw [run_frontier, evaluated_table]
  rfl

theorem run_frontier_basis (program : Program) (archive : Archive) :
    Basis (dominates program.dimensions) (projectRaw [] (exhaustiveRoot program).entries)
      (run program archive).frontier.entries := by
  rw [run_frontier_entries]
  exact project_basis program.dimensions [] ((cold_refinement program).2 program.root).2

theorem run_frontier_exact (program : Program) (archive : Archive) (entry : Entry) :
    entry ∈ (run program archive).frontier.entries ↔ entry ∈ exhaustiveFrontier program := by
  rw [run_frontier_entries]
  exact normalize_basis_exact program.dimensions
    (project_raw_basis program.dimensions [] ((cold_refinement program).2 program.root).2) entry

theorem run_capacity_exact (program : Program) (archive : Archive) :
    (run program archive).frontier.capacity = (exhaustiveRoot program).capacity := by
  rw [run_frontier, evaluated_table]
  exact ((cold_refinement program).2 program.root).1.symm

theorem run_omitted_has_strict_witness (program : Program) (archive : Archive) (entry : Entry)
    (member : entry ∈ projectRaw [] (exhaustiveRoot program).entries)
    (omitted : entry ∉ (run program archive).frontier.entries) :
    ∃ witness, witness ∈ (run program archive).frontier.entries ∧
      dominates program.dimensions witness entry = true := by
  obtain ⟨witness, kept, replacement⟩ := (run_frontier_basis program archive).2 entry member
  rcases replacement with rfl | strict
  · exact False.elim (omitted kept)
  · exact ⟨witness, kept, strict⟩

theorem run_full_nondominance (program : Program) (archive : Archive) (entry : Entry)
    (member : entry ∈ (run program archive).frontier.entries) :
    entry ∈ projectRaw [] (exhaustiveRoot program).entries ∧
      ∀ competitor, competitor ∈ projectRaw [] (exhaustiveRoot program).entries →
        dominates program.dimensions competitor entry = false := by
  exact (normalize_exact program.dimensions _ entry).mp
    ((run_frontier_exact program archive entry).mp member)

def IdentityValid (table : Table) : Prop :=
  Bounded table.capacity table.entries ∧ IdsUnique table.entries

def IdentitiesValid (values : Array Table) : Prop := ∀ i, IdentityValid (tableAt values i)

def LeafValid : Node → Prop
  | .leaf capacity entries => Bounded capacity entries ∧ IdsUnique entries
  | _ => True

def LeavesValid (program : Program) : Prop := ∀ node, node ∈ program.nodes → LeafValid node

theorem empty_identity_valid : IdentityValid emptyTable := by
  constructor
  · intro x hx
    exact False.elim (List.not_mem_nil hx)
  · exact List.nodup_nil

theorem empty_identities_valid : IdentitiesValid #[] := by
  intro i
  simpa only [tableAt, Array.getElem?_empty, Option.getD_none] using empty_identity_valid

theorem push_identities_valid (values : Array Table) (table : Table)
    (valid : IdentitiesValid values) (new : IdentityValid table) :
    IdentitiesValid (values.push table) := by
  intro i
  by_cases h : i = values.size
  · simpa only [tableAt, Array.getElem?_push, h, if_true, Option.getD_some] using new
  · simpa only [tableAt, Array.getElem?_push, h, if_false] using valid i

theorem full_node_identity_valid (dimensions : Nat) (values : Array Table)
    (valid : IdentitiesValid values) (node : Node) (leaf : LeafValid node) :
    IdentityValid (fullNode dimensions values node) := by
  cases node with
  | leaf capacity entries => exact leaf
  | union left right =>
    have hl := valid left
    have hr := valid right
    exact ⟨union_raw_bounded _ _ _ _ hl.1 hr.1,
      union_raw_unique _ _ _ hl.2 hr.2 hl.1⟩
  | join left right =>
    have hl := valid left
    have hr := valid right
    exact ⟨join_raw_bounded dimensions _ _ _ _ hl.1 hr.1,
      join_raw_unique dimensions _ _ _ hl.2 hr.2 hr.1⟩
  | project source keep =>
    have hs := valid source
    exact ⟨project_raw_bounded _ _ _ hs.1, project_raw_unique _ _ hs.2⟩
  | witness source scope evidence =>
    have hs := valid source
    exact ⟨fun x hx => hs.1 x (List.mem_filter.mp hx).1,
      restrict_raw_unique _ _ hs.2⟩

theorem node_key_raw (dimensions : Nat) (values : Array Table) (node : Node) :
    (nodeKey dimensions values node).raw = fullNode dimensions values node := by
  cases node <;> rfl

theorem evaluated_identity_valid (key : Key) (valid : IdentityValid key.raw) :
    IdentityValid (evaluateKey key).table := by
  rw [evaluated_table]
  exact ⟨normalize_bounded _ _ _ valid.1, normalize_unique _ _ valid.2⟩

theorem reduced_node_identity_valid (dimensions : Nat) (values : Array Table)
    (valid : IdentitiesValid values) (node : Node) (leaf : LeafValid node) :
    IdentityValid (evaluateKey (nodeKey dimensions values node)).table := by
  apply evaluated_identity_valid
  rw [node_key_raw]
  exact full_node_identity_valid dimensions values valid node leaf

theorem full_fold_identity_valid (dimensions : Nat) (nodes : List Node) (values : Array Table)
    (valid : IdentitiesValid values) (leaves : ∀ node, node ∈ nodes → LeafValid node) :
    IdentitiesValid (fullFold dimensions values nodes) := by
  induction nodes generalizing values with
  | nil => exact valid
  | cons node nodes ih =>
    apply ih
    · exact push_identities_valid values _ valid
        (full_node_identity_valid dimensions values valid node (leaves node List.mem_cons_self))
    · exact fun n hn => leaves n (List.mem_cons_of_mem node hn)

theorem reduced_fold_identity_valid (dimensions : Nat) (nodes : List Node) (values : Array Table)
    (valid : IdentitiesValid values) (leaves : ∀ node, node ∈ nodes → LeafValid node) :
    IdentitiesValid (reducedFold dimensions values nodes) := by
  induction nodes generalizing values with
  | nil => exact valid
  | cons node nodes ih =>
    apply ih
    · exact push_identities_valid values _ valid
        (reduced_node_identity_valid dimensions values valid node (leaves node List.mem_cons_self))
    · exact fun n hn => leaves n (List.mem_cons_of_mem node hn)

theorem run_identity_valid (program : Program) (archive : Archive) (leaves : LeavesValid program) :
    IdentityValid (run program archive).frontier := by
  rw [run_frontier]
  apply evaluated_identity_valid
  have valid := reduced_fold_identity_valid program.dimensions program.nodes #[]
    empty_identities_valid leaves program.root
  exact ⟨project_raw_bounded [] _ _ valid.1, project_raw_unique [] _ valid.2⟩

theorem run_ids_unique (program : Program) (archive : Archive) (leaves : LeavesValid program) :
    IdsUnique (run program archive).frontier.entries := (run_identity_valid program archive leaves).2

theorem run_ids_bounded (program : Program) (archive : Archive) (leaves : LeavesValid program) :
    Bounded (exhaustiveRoot program).capacity (run program archive).frontier.entries := by
  rw [← run_capacity_exact program archive]
  exact (run_identity_valid program archive leaves).1

theorem point_project (keep : List Nat) (entry : Entry) : point (projectEntry keep entry) = point entry := rfl

theorem points_project (keep : List Nat) (entries : List Entry) :
    (projectRaw keep entries).map point = entries.map point := by
  simp only [projectRaw, List.map_map]
  rfl

theorem project_empty_boundary (entry : Entry) : (projectEntry [] entry).boundary = [] := by
  simp [projectEntry]

theorem projected_boundary_empty (entries : List Entry) (entry : Entry)
    (member : entry ∈ projectRaw [] entries) : entry.boundary = [] := by
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  exact project_empty_boundary original

theorem run_boundary_empty (program : Program) (archive : Archive) (entry : Entry)
    (member : entry ∈ (run program archive).frontier.entries) : entry.boundary = [] :=
  projected_boundary_empty _ entry (run_full_nondominance program archive entry member).1

theorem entry_dominance (dimensions : Nat) (y x : Entry) (same : y.boundary = x.boundary) :
    dominates dimensions y x =
      ParametricPareto.dominates (List.range dimensions) (point y) (point x) := by
  unfold dominates
  rw [show decide (y.boundary = x.boundary) = true from by simp only [same, decide_true]]
  rfl

def FullPareto (program : Program) (p : ParametricPareto.Point) : Prop :=
  p ∈ points (exhaustiveRoot program) ∧
    ∀ q, q ∈ points (exhaustiveRoot program) →
      ParametricPareto.dominates (List.range program.dimensions) q p = false

theorem run_points_exact (program : Program) (archive : Archive) (p : ParametricPareto.Point) :
    p ∈ points (run program archive).frontier ↔ FullPareto program p := by
  constructor
  · intro hp
    obtain ⟨entry, kept, rfl⟩ := List.mem_map.mp hp
    obtain ⟨member, free⟩ := run_full_nondominance program archive entry kept
    constructor
    · have mapped : point entry ∈ (projectRaw [] (exhaustiveRoot program).entries).map point :=
        List.mem_map.mpr ⟨entry, member, rfl⟩
      rw [points_project] at mapped
      exact mapped
    · intro q hq
      obtain ⟨competitor, mem, rfl⟩ := List.mem_map.mp hq
      have admitted : projectEntry [] competitor ∈ projectRaw [] (exhaustiveRoot program).entries :=
        List.mem_map.mpr ⟨competitor, mem, rfl⟩
      have relation := free (projectEntry [] competitor) admitted
      rw [entry_dominance program.dimensions _ _
        ((project_empty_boundary competitor).trans (run_boundary_empty program archive entry kept).symm)] at relation
      exact relation
  · intro hp
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp hp.1
    have hprojected : projectEntry [] entry ∈ exhaustiveFrontier program := by
      apply (normalize_exact _ _ _).mpr
      refine ⟨List.mem_map.mpr ⟨entry, member, rfl⟩, ?_⟩
      intro y hy
      rw [entry_dominance program.dimensions y (projectEntry [] entry)
        ((projected_boundary_empty _ y hy).trans (project_empty_boundary entry).symm)]
      apply hp.2 (point y)
      have mapped : point y ∈ (projectRaw [] (exhaustiveRoot program).entries).map point :=
        List.mem_map.mpr ⟨y, hy, rfl⟩
      rw [points_project] at mapped
      exact mapped
    exact List.mem_map.mpr ⟨projectEntry [] entry,
      (run_frontier_exact program archive _).mpr hprojected, rfl⟩

theorem preference_dominance_rank (axes : List Nat) (preference : ParetoAspiration.Preference)
    (y x : ParametricPareto.Point) (strict : ParametricPareto.dominates axes y x = true) :
    ParametricPareto.keyLE (preference.ranking axes y) (preference.ranking axes x) := by
  have total := ParametricPareto.dominates_total axes y x strict
  cases preference with
  | linear weights =>
    have primary := ParametricPareto.dominates_weighted axes
      (ParetoAspiration.Preference.weightsOf weights) y x strict
    simp only [ParetoAspiration.Preference.ranking, ParametricPareto.key, ParametricPareto.keyLE]
    omega
  | aspiration parameters =>
    have primary := ParetoAspiration.score_monotone axes parameters.targetOf parameters.scalesOf y x
      (ParametricPareto.dominates_weaklyLE axes y x strict)
    simp only [ParetoAspiration.Preference.ranking, ParetoAspiration.ranking, ParametricPareto.keyLE]
    omega

theorem run_selection_ranking_global (program : Program) (archive : Archive)
    (preference : ParetoAspiration.Preference) (p : ParametricPareto.Point)
    (selected : select program (run program archive) preference = some p) :
    p ∈ points (exhaustiveRoot program) ∧
      ∀ q, q ∈ points (exhaustiveRoot program) →
        ParametricPareto.keyLE (preference.ranking (List.range program.dimensions) p)
          (preference.ranking (List.range program.dimensions) q) := by
  have chosen := ParametricPareto.choose_correct (preference.ranking (List.range program.dimensions))
    (points (run program archive).frontier) p selected
  refine ⟨((run_points_exact program archive p).mp chosen.1).1, ?_⟩
  intro q hq
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp hq
  have admitted : projectEntry [] entry ∈ projectRaw [] (exhaustiveRoot program).entries :=
    List.mem_map.mpr ⟨entry, member, rfl⟩
  obtain ⟨representative, kept, replacement⟩ := (run_frontier_basis program archive).2 _ admitted
  have order := chosen.2 (point representative) (List.mem_map.mpr ⟨representative, kept, rfl⟩)
  rcases replacement with same | strict
  · rw [same] at order
    exact order
  · have dom := strict
    rw [entry_dominance program.dimensions representative (projectEntry [] entry)
      ((dominates_exact program.dimensions representative (projectEntry [] entry)).mp strict).1] at dom
    exact ParametricPareto.keyLE_trans _ _ _ order
      (preference_dominance_rank _ preference _ _ dom)

theorem run_selection_nondominated (program : Program) (archive : Archive)
    (preference : ParetoAspiration.Preference) (p : ParametricPareto.Point)
    (selected : select program (run program archive) preference = some p) : FullPareto program p :=
  (run_points_exact program archive p).mp
    (ParametricPareto.choose_correct _ _ p selected).1

theorem run_frontier_empty_iff (program : Program) (archive : Archive) :
    (run program archive).frontier.entries = [] ↔ (exhaustiveRoot program).entries = [] := by
  have h := basis_empty_iff _ (run_frontier_basis program archive)
  simpa only [projectRaw, List.map_eq_nil_iff] using h

theorem run_select_none_iff (program : Program) (archive : Archive)
    (preference : ParetoAspiration.Preference) :
    select program (run program archive) preference = none ↔ (exhaustiveRoot program).entries = [] := by
  rw [select, ParametricPareto.choose_none]
  change (run program archive).frontier.entries.map point = [] ↔ _
  rw [List.map_eq_nil_iff, run_frontier_empty_iff]

theorem run_selects_nonempty (program : Program) (archive : Archive)
    (preference : ParetoAspiration.Preference) (nonempty : (exhaustiveRoot program).entries ≠ []) :
    ∃ p, select program (run program archive) preference = some p := by
  cases h : select program (run program archive) preference with
  | none => exact False.elim (nonempty ((run_select_none_iff program archive preference).mp h))
  | some p => exact ⟨p, rfl⟩

def resultState (program : Program) (archive : Archive) : ParametricPareto.State :=
  ParametricPareto.build (List.range program.dimensions) (points (run program archive).frontier)

theorem resultState_valid (program : Program) (archive : Archive) :
    ParametricPareto.Valid (resultState program archive) := ParametricPareto.build_valid _ _

theorem resultState_frontier (program : Program) (archive : Archive) :
    ParametricPareto.frontier (resultState program archive) = points (run program archive).frontier := by
  apply List.filter_eq_self.mpr
  intro p hp
  have no : (resultState program archive).catalogue.any
      (fun q => ParametricPareto.read (resultState program archive).comparisons q p) = false := by
    apply false_of_not_true
    intro yes
    obtain ⟨q, hq, dom⟩ := List.any_eq_true.mp yes
    rw [resultState_valid program archive q hq p hp] at dom
    have same := ((run_points_exact program archive p).mp hp).2 q
      ((run_points_exact program archive q).mp hq).1
    change ParametricPareto.dominates (List.range program.dimensions) q p = true at dom
    rw [same] at dom
    contradiction
  simp only [no, Bool.not_false]

theorem select_is_preference (program : Program) (archive : Archive)
    (preference : ParetoAspiration.Preference) :
    select program (run program archive) preference = preference.select (resultState program archive) := by
  rw [ParetoAspiration.Preference.select_eq_choose, resultState_frontier]
  rfl

theorem resultState_unique (program : Program) (archive : Archive) (leaves : LeavesValid program) :
    ParetoAspiration.UniqueIds (resultState program archive) := by
  have unique := run_ids_unique program archive leaves
  simpa only [ParetoAspiration.UniqueIds, resultState, ParametricPareto.build,
    points, List.map_map, point, IdsUnique] using unique

theorem every_exhaustive_frontier_identity_reachable (program : Program) (archive : Archive)
    (leaves : LeavesValid program) (p : ParametricPareto.Point) (frontier : FullPareto program p) :
    select program (run program archive)
      (.aspiration (ParetoAspiration.coverageParameters program.dimensions p)) = some p := by
  rw [select_is_preference]
  apply ParetoAspiration.Preference.every_frontier_identity_reachable (resultState program archive)
    (resultState_valid program archive) (resultState_unique program archive leaves)
    program.dimensions rfl p
  rw [resultState_frontier]
  exact (run_points_exact program archive p).mpr frontier

theorem selectable_iff_exhaustive_frontier (program : Program) (archive : Archive)
    (leaves : LeavesValid program) (p : ParametricPareto.Point) :
    (∃ preference : ParetoAspiration.Preference,
      select program (run program archive) preference = some p) ↔ FullPareto program p := by
  constructor
  · rintro ⟨preference, selected⟩
    exact run_selection_nondominated program archive preference p selected
  · intro frontier
    exact ⟨.aspiration (ParetoAspiration.coverageParameters program.dimensions p),
      every_exhaustive_frontier_identity_reachable program archive leaves p frontier⟩

end ParetoCircuitSemantics
