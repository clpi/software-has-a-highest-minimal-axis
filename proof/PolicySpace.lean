import AdaptiveFrontier

namespace PolicySpace
open OptimalController AdaptiveFrontier

def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

theorem sum_constant {X : Type} (items : List X) (value : Nat) :
    (items.map (fun _ => value)).sum = items.length * value := by
  induction items with
  | nil => simp
  | cons item rest ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem sections_count {A O : Type} (choices : O → List (Tree A O)) (outcomes : List O) :
    (sections choices outcomes).length = product (outcomes.map (fun outcome => (choices outcome).length)) := by
  induction outcomes with
  | nil => rfl
  | cons outcome rest ih =>
    simp only [sections,List.length_flatMap,List.length_map,ih,List.map_cons,product]
    exact sum_constant (choices outcome) _

theorem enumeration_count {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (horizon : Nat) (state : S) :
    (enumerate M (horizon+1) state).length =
      ((M.actions state).map (fun action =>
        product ((EvidenceArchive.distinct (M.outcomes state action)).map (fun outcome =>
          (enumerate M horizon (M.next state action outcome)).length)))).sum := by
  simp only [enumerate,List.length_flatMap,List.length_map,sections_count]

theorem injective_map_nodup {X Y : Type} (items : List X) (f : X → Y)
    (unique : items.Nodup) (injective : ∀ x y, f x = f y → x = y) :
    (items.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply unique.imp
  intro x y distinct equal
  exact distinct (injective x y equal)

theorem sections_nodup {A O : Type} (choices : O → List (Tree A O))
    (unique : ∀ outcome, (choices outcome).Nodup) (outcomes : List O) :
    (sections choices outcomes).Nodup := by
  induction outcomes with
  | nil => simp [sections]
  | cons outcome rest ih =>
    simp only [sections]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro tree _
      apply injective_map_nodup _ _ ih
      intro left right equal
      exact (List.cons.inj equal).2
    · apply (unique outcome).imp
      intro left right distinct first firstMember second secondMember equal
      obtain ⟨leftRest,_,rfl⟩ := List.mem_map.mp firstMember
      obtain ⟨rightRest,_,rfl⟩ := List.mem_map.mp secondMember
      exact distinct (Prod.mk.inj (List.cons.inj equal).1).2

theorem enumeration_nodup {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (unique : ∀ state, (M.actions state).Nodup)
    (horizon : Nat) (state : S) : (enumerate M horizon state).Nodup := by
  induction horizon generalizing state with
  | zero => simp [enumerate]
  | succ horizon ih =>
    simp only [enumerate]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro action _
      apply injective_map_nodup
      · exact sections_nodup _ (fun _ => ih _) _
      · intro left right equal
        exact (Tree.step.inj equal).2
    · apply (unique state).imp
      intro left right distinct first firstMember second secondMember equal
      obtain ⟨leftBranches,_,rfl⟩ := List.mem_map.mp firstMember
      obtain ⟨rightBranches,_,rfl⟩ := List.mem_map.mp secondMember
      exact distinct (Tree.step.inj equal).1

def binary : Model Nat Unit Bool Bool where
  actions := fun _ => [false,true]
  actionsNonempty := by intro state; simp
  outcomes := fun _ _ => [false,true]
  outcomesNonempty := by intro state action available; simp
  next := fun _ _ _ => ()
  cost := fun _ _ _ _ => 0
  terminal := fun _ _ => 0

def count (horizon : Nat) : Nat := (enumerate binary horizon ()).length

theorem binary_trees_distinct (horizon : Nat) : (enumerate binary horizon ()).Nodup :=
  enumeration_nodup binary (fun _ => by simp [binary]) horizon ()

theorem count_zero : count 0 = 1 := rfl

theorem count_successor (horizon : Nat) :
    count (horizon+1) = 2 * count horizon * count horizon := by
  unfold count
  rw [enumeration_count]
  simp [binary,EvidenceArchive.distinct,product,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  omega

theorem count_positive (horizon : Nat) : 0 < count horizon := by
  induction horizon with
  | zero => decide
  | succ horizon ih =>
    rw [count_successor]
    exact Nat.mul_pos (Nat.mul_pos (by decide) ih) ih

theorem count_exponential (horizon : Nat) : 2 ^ horizon ≤ count horizon := by
  induction horizon with
  | zero => decide
  | succ horizon ih =>
    rw [Nat.pow_succ',count_successor]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 ih)
    exact Nat.le_mul_of_pos_right _ (count_positive horizon)

theorem count_closed (horizon : Nat) : count horizon = 2 ^ (2 ^ horizon - 1) := by
  induction horizon with
  | zero => rfl
  | succ horizon ih =>
    rw [count_successor,ih]
    have positive := Nat.two_pow_pos horizon
    have exponents : 2 ^ (horizon+1) - 1 =
        1 + (2 ^ horizon - 1) + (2 ^ horizon - 1) := by
      rw [Nat.pow_succ]
      omega
    rw [exponents,Nat.pow_add,Nat.pow_add]

theorem maximum_zero {X : Type} (items : List X) :
    OptimalController.maximum items (fun _ => 0) = 0 := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp [OptimalController.maximum,ih]

theorem binary_profile (dimensions horizon : Nat) (tree : Tree Bool Bool) :
    profile binary dimensions horizon () tree = List.replicate dimensions 0 := by
  simp [profile,cost,binary,maximum_zero,List.map_const']

theorem catalogue_profile (dimensions horizon : Nat) (entry : ParametricPareto.Point)
    (member : entry ∈ catalogue binary dimensions horizon ()) :
    entry.profile = List.replicate dimensions 0 := by
  obtain ⟨tree,_,equal,_⟩ := (catalogue_exact binary dimensions horizon () entry).mp member
  rw [equal]
  exact binary_profile dimensions horizon tree

theorem equal_profiles_no_dominance (axes : List Nat) (left right : ParametricPareto.Point)
    (equal : left.profile = right.profile) :
    ParametricPareto.dominates axes left right = false := by
  simp [ParametricPareto.dominates,FiniteFrontier.strictPareto,ParametricPareto.cost,equal]

theorem every_identity_is_frontier (dimensions horizon : Nat) (entry : ParametricPareto.Point) :
    entry ∈ frontier binary dimensions horizon () ↔ entry ∈ catalogue binary dimensions horizon () := by
  rw [frontier,ParametricPareto.frontier_exact _ (valid binary dimensions horizon ())]
  constructor
  · exact And.left
  · intro member
    refine ⟨member,?_⟩
    intro other present
    apply equal_profiles_no_dominance
    exact (catalogue_profile dimensions horizon other present).trans
      (catalogue_profile dimensions horizon entry member).symm

theorem frontier_equals_catalogue (dimensions horizon : Nat) :
    frontier binary dimensions horizon () = catalogue binary dimensions horizon () := by
  change (catalogue binary dimensions horizon ()).filter
    (fun entry => !((catalogue binary dimensions horizon ()).any (fun other =>
      ParametricPareto.read (paretoState binary dimensions horizon ()).comparisons other entry))) =
    catalogue binary dimensions horizon ()
  apply List.filter_eq_self.mpr
  intro entry member
  simp only [Bool.not_eq_true',List.any_eq_false]
  intro other present
  rw [valid binary dimensions horizon () other present entry member,Bool.not_eq_true]
  apply equal_profiles_no_dominance
  exact (catalogue_profile dimensions horizon other present).trans
    (catalogue_profile dimensions horizon entry member).symm

theorem frontier_count (dimensions horizon : Nat) :
    (frontier binary dimensions horizon ()).length = count horizon := by
  rw [frontier_equals_catalogue]
  exact encode_length binary dimensions horizon () 0 _

theorem frontier_exponential (dimensions horizon : Nat) :
    2 ^ horizon ≤ (frontier binary dimensions horizon ()).length := by
  rw [frontier_count]
  exact count_exponential horizon

theorem frontier_closed (dimensions horizon : Nat) :
    (frontier binary dimensions horizon ()).length = 2 ^ (2 ^ horizon - 1) := by
  rw [frontier_count,count_closed]

theorem every_identity_reachable (dimensions horizon : Nat) (entry : ParametricPareto.Point)
    (member : entry ∈ catalogue binary dimensions horizon ()) :
    select binary dimensions horizon ()
      (.aspiration (ParetoAspiration.coverageParameters dimensions entry)) = some entry :=
  all_identities binary dimensions horizon () entry
    ((every_identity_is_frontier dimensions horizon entry).mpr member)

theorem materialized_comparisons (dimensions horizon : Nat) :
    (paretoState binary dimensions horizon ()).comparisons.length = count horizon * count horizon := by
  unfold paretoState
  rw [ParametricPareto.build_storage]
  have length := encode_length binary dimensions horizon () 0 (enumerate binary horizon ())
  change (catalogue binary dimensions horizon ()).length = count horizon at length
  rw [length]

namespace Controls

theorem first_counts : [count 0,count 1,count 2,count 3] = [1,2,8,128] := by
  simp only [count_closed]

theorem fourth_horizon : count 4 = 32768 := by
  rw [count_closed]

theorem equal_profiles_keep_eight_identities : (frontier binary 2 2 ()).length = 8 := by
  rw [frontier_count,count_closed]

end Controls
end PolicySpace
