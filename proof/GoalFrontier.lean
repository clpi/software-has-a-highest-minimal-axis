import AdaptiveFrontier

namespace GoalFrontier
open OptimalController AdaptiveFrontier
set_option linter.unusedSectionVars false
variable {S A O : Type} [DecidableEq O] [Inhabited A]

def feasible (M : Model Nat S A O) (goal : S → Bool) (n : Nat) (state : S) (tree : Tree A O) : Bool :=
  (leaves M n state tree).all goal

def PolicyGoal (M : Model Nat S A O) (goal : S → Bool) {n : Nat} (state : S)
    (policy : Policy A O n) : Prop :=
  ∀ final, Execution M state policy final → goal final = true

def allowed (M : Model Nat S A O) (goal : S → Bool) (n : Nat) (state : S)
    (trees : List (Tree A O)) (entry : ParametricPareto.Point) : Bool :=
  match trees[entry.id]? with
  | none => false
  | some tree => feasible M goal n state tree

def catalogueFrom (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S)
    (trees : List (Tree A O)) : List ParametricPareto.Point :=
  (encode M dimensions n state 0 trees).filter (allowed M goal n state trees)

def catalogue (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S) :
    List ParametricPareto.Point :=
  catalogueFrom M goal dimensions n state (enumerate M n state)

def paretoState (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S) :
    ParametricPareto.State :=
  ParametricPareto.build (List.range dimensions) (catalogue M goal dimensions n state)

def frontier (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S) :
    List ParametricPareto.Point :=
  ParametricPareto.frontier (paretoState M goal dimensions n state)

def select (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S)
    (preference : ParetoAspiration.Preference) : Option ParametricPareto.Point :=
  preference.select (paretoState M goal dimensions n state)

theorem feasible_exact (M : Model Nat S A O) (goal : S → Bool) (n : Nat) (state : S)
    (tree : Tree A O) (member : tree ∈ enumerate M n state) :
    feasible M goal n state tree = true ↔ PolicyGoal M goal state (interpret n tree) := by
  simp only [feasible,List.all_eq_true,PolicyGoal]
  exact forall_congr' (fun final => imp_congr
    (policyLeaves_exact M n state _ (enumerate_sound M n state tree member) final) Iff.rfl)

theorem reify_feasible (M : Model Nat S A O) (goal : S → Bool) (n : Nat) (state : S)
    (policy : Policy A O n) (valid : Admissible M state policy) :
    feasible M goal n state (reify M state policy) = true ↔ PolicyGoal M goal state policy := by
  rw [feasible,reify_leaves]
  simp only [List.all_eq_true,PolicyGoal]
  exact forall_congr' (fun final => imp_congr (policyLeaves_exact M n state policy valid final) Iff.rfl)

theorem catalogue_exact (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S)
    (entry : ParametricPareto.Point) :
    entry ∈ catalogue M goal dimensions n state ↔ ∃ tree,
      recover M n state entry.id = some tree ∧
      entry = point M dimensions n entry.id state tree ∧
      tree ∈ enumerate M n state ∧ feasible M goal n state tree = true := by
  constructor
  · intro member
    obtain ⟨base,admitted⟩ := List.mem_filter.mp member
    obtain ⟨tree,found,equal,listed⟩ :=
      (AdaptiveFrontier.catalogue_exact M dimensions n state entry).mp base
    refine ⟨tree,found,equal,listed,?_⟩
    simpa only [allowed,show (enumerate M n state)[entry.id]? = some tree from found] using admitted
  · rintro ⟨tree,found,equal,listed,admitted⟩
    apply List.mem_filter.mpr
    refine ⟨(AdaptiveFrontier.catalogue_exact M dimensions n state entry).mpr ⟨tree,found,equal,listed⟩,?_⟩
    simpa only [allowed,show (enumerate M n state)[entry.id]? = some tree from found] using admitted

theorem catalogue_complete (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat)
    (state : S) (policy : Policy A O n) (valid : Admissible M state policy)
    (reaches : PolicyGoal M goal state policy) :
    ∃ entry, entry ∈ catalogue M goal dimensions n state ∧
      ∀ axis, axis < dimensions → ParametricPareto.cost entry axis =
        (OptimalController.maximum (policyLeaves M state policy) (M.terminal axis) : Int) := by
  have member := enumerate_complete M n state policy valid
  obtain ⟨id,found⟩ := List.mem_iff_getElem?.mp member
  let entry := point M dimensions n id state (reify M state policy)
  refine ⟨entry,(catalogue_exact M goal dimensions n state entry).mpr
    ⟨reify M state policy,found,rfl,member,(reify_feasible M goal n state policy valid).mpr reaches⟩,?_⟩
  intro axis bounded
  rw [profile_cost M dimensions n id state _ axis bounded]
  simp only [cost,reify_leaves]

theorem valid (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S) :
    ParametricPareto.Valid (paretoState M goal dimensions n state) :=
  ParametricPareto.build_valid _ _

theorem map_filter_nodup {X Y : Type} (xs : List X) (f : X → Y) (test : X → Bool)
    (unique : (xs.map f).Nodup) : ((xs.filter test).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    cases hx : test x
    · simpa [hx] using ih tail
    · simp only [List.filter_cons,hx,List.map_cons,if_true]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨y,present,same⟩ := List.mem_map.mp member
        exact absent (List.mem_map.mpr ⟨y,(List.mem_filter.mp present).1,same⟩)
      · exact ih tail

theorem unique_ids (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S) :
    ParetoAspiration.UniqueIds (paretoState M goal dimensions n state) :=
  map_filter_nodup _ _ _ (encode_unique M dimensions n state 0 _)

theorem frontier_exact (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat)
    (state : S) (entry : ParametricPareto.Point) :
    entry ∈ frontier M goal dimensions n state ↔
      entry ∈ catalogue M goal dimensions n state ∧
      ∀ other ∈ catalogue M goal dimensions n state,
        ParametricPareto.dominates (List.range dimensions) other entry = false :=
  ParametricPareto.frontier_exact _ (valid M goal dimensions n state) entry

theorem selected_witness (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat)
    (state : S) (preference : ParetoAspiration.Preference) (entry : ParametricPareto.Point)
    (selected : select M goal dimensions n state preference = some entry) :
    ∃ tree, recover M n state entry.id = some tree ∧
      entry = point M dimensions n entry.id state tree ∧ tree ∈ enumerate M n state ∧
      feasible M goal n state tree = true ∧ entry ∈ frontier M goal dimensions n state ∧
      ∀ other ∈ catalogue M goal dimensions n state,
        preference.objective (List.range dimensions) entry ≤ preference.objective (List.range dimensions) other := by
  have global := preference.selected_global _ (valid M goal dimensions n state) entry selected
  obtain ⟨tree,found,equal,member,reaches⟩ :=
    (catalogue_exact M goal dimensions n state entry).mp
      ((frontier_exact M goal dimensions n state entry).mp global.1).1
  exact ⟨tree,found,equal,member,reaches,global⟩

theorem all_identities (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat)
    (state : S) (entry : ParametricPareto.Point) (member : entry ∈ frontier M goal dimensions n state) :
    select M goal dimensions n state
      (.aspiration (ParetoAspiration.coverageParameters dimensions entry)) = some entry :=
  ParetoAspiration.Preference.every_frontier_identity_reachable _ (valid M goal dimensions n state)
    (unique_ids M goal dimensions n state) dimensions rfl entry member

theorem selectable_iff_frontier (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat)
    (state : S) (entry : ParametricPareto.Point) :
    (∃ preference, select M goal dimensions n state preference = some entry) ↔
      entry ∈ frontier M goal dimensions n state :=
  ParetoAspiration.Preference.selectable_iff_frontier _ (valid M goal dimensions n state)
    (unique_ids M goal dimensions n state) dimensions rfl entry

theorem select_none_exact (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat)
    (state : S) (preference : ParetoAspiration.Preference) :
    select M goal dimensions n state preference = none ↔ catalogue M goal dimensions n state = [] := by
  constructor
  · intro absent
    apply Classical.byContradiction
    intro nonempty
    obtain ⟨entry,selected⟩ := preference.selects_nonempty _ (valid M goal dimensions n state) nonempty
    change select M goal dimensions n state preference = some entry at selected
    rw [absent] at selected
    contradiction
  · intro empty
    rw [select,ParetoAspiration.Preference.select_eq_choose]
    have front : ParametricPareto.frontier (paretoState M goal dimensions n state) = [] := by
      simp [ParametricPareto.frontier,paretoState,ParametricPareto.build,FiniteFrontier.frontier,empty]
    simp [front,ParametricPareto.choose]

theorem continuation_feasible (M : Model Nat S A O) (goal : S → Bool) (n : Nat) (state : S)
    (action : A) (branches : List (O × Tree A O))
    (reaches : feasible M goal (n+1) state (.step action branches) = true)
    (outcome : O) (possible : outcome ∈ M.outcomes state action) (child : Tree A O)
    (found : continuation (.step action branches) outcome = some child) :
    feasible M goal n (M.next state action outcome) child = true := by
  apply List.all_eq_true.mpr
  intro final leaf
  exact List.all_eq_true.mp reaches final
    (continuation_leaf M n state action branches outcome possible child found final leaf)


theorem infeasible_exact (M : Model Nat S A O) (goal : S → Bool) (dimensions n : Nat) (state : S) :
    catalogue M goal dimensions n state = [] ↔
      ∀ policy : Policy A O n, Admissible M state policy → ¬ PolicyGoal M goal state policy := by
  constructor
  · intro empty policy admitted completes
    obtain ⟨entry,listed,_⟩ := catalogue_complete M goal dimensions n state policy admitted completes
    rw [empty] at listed
    cases listed
  · intro noPolicy
    apply Classical.byContradiction
    intro nonempty
    obtain ⟨entry,listed⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨tree,_,_,member,reaches⟩ := (catalogue_exact M goal dimensions n state entry).mp listed
    exact noPolicy (interpret n tree) (enumerate_sound M n state tree member)
      ((feasible_exact M goal n state tree member).mp reaches)

end GoalFrontier
