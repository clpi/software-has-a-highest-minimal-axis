import IncrementalPolicy
import PolicySpace

namespace SymbolicFamily

/- An ordered family records qualification flags at the original policy
   ordinals.  It is a compressed representation of the existing enumeration,
   not an additional policy or execution semantics. -/
inductive Expr where
  | empty
  | leaf (qualified : Bool)
  | choice (left right : Expr)
  | product (left right : Expr)
  deriving Inhabited, Repr

def cartesian {X Y Z : Type} (f : X → Y → Z) (xs : List X) (ys : List Y) : List Z :=
  xs.flatMap (fun x => ys.map (f x))

def denote : Expr → List Bool
  | .empty => []
  | .leaf accepted => [accepted]
  | .choice left right => denote left ++ denote right
  | .product left right => cartesian (fun x y => x && y) (denote left) (denote right)

def total : Expr → Nat
  | .empty => 0
  | .leaf _ => 1
  | .choice left right => total left + total right
  | .product left right => total left * total right

def qualified : Expr → Nat
  | .empty => 0
  | .leaf accepted => if accepted then 1 else 0
  | .choice left right => qualified left + qualified right
  | .product left right => qualified left * qualified right

def choices : List Expr → Expr
  | [] => .empty
  | first :: rest => .choice first (choices rest)

def products : List Expr → Expr
  | [] => .leaf true
  | first :: rest => .product first (products rest)

def positions : List Bool → List Nat
  | [] => []
  | accepted :: rest =>
      if accepted then 0 :: (positions rest).map Nat.succ
      else (positions rest).map Nat.succ

def select : Expr → Nat → Option Nat
  | .empty,_ => none
  | .leaf accepted,k => if accepted && decide (k = 0) then some 0 else none
  | .choice left right,k =>
      if k < qualified left then select left k
      else (select right (k - qualified left)).map (total left + ·)
  | .product left right,k => do
      let first ← select left (k / qualified right)
      let second ← select right (k % qualified right)
      return first * total right + second

theorem cartesian_length {X Y Z : Type} (f : X → Y → Z) (xs : List X) (ys : List Y) :
    (cartesian f xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cartesian]
  | cons x xs ih =>
      simp only [cartesian,List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      change ys.length + (cartesian f xs ys).length = (xs.length+1) * ys.length
      rw [ih]
      simp [Nat.add_mul,Nat.add_comm]

theorem total_exact (family : Expr) : total family = (denote family).length := by
  induction family with
  | empty => rfl
  | leaf accepted => rfl
  | choice left right first second => simp [total,denote,first,second]
  | product left right first second => simp [total,denote,cartesian_length,first,second]

theorem positions_append (xs ys : List Bool) :
    positions (xs ++ ys) = positions xs ++ (positions ys).map (xs.length + ·) := by
  induction xs with
  | nil => simp [positions]
  | cons x xs ih =>
      cases x <;> simp [positions,ih,List.map_append,List.map_map,Function.comp_def,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem positions_false (xs : List Bool) : positions (xs.map (fun _ => false)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [positions,ih]

theorem positions_product (xs ys : List Bool) :
    positions (cartesian (fun x y => x && y) xs ys) =
      cartesian (fun i j => i * ys.length + j) (positions xs) (positions ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      unfold cartesian at ih
      cases x <;>
        simp [cartesian,positions_append,positions_false,positions,ih,
          List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,
          Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem qualified_exact (family : Expr) : qualified family = (positions (denote family)).length := by
  induction family with
  | empty => rfl
  | leaf accepted => cases accepted <;> rfl
  | choice left right first second =>
      simp [qualified,denote,positions_append,first,second]
  | product left right first second =>
      simp [qualified,denote,positions_product,cartesian_length,first,second]

theorem cartesian_get {X Y Z : Type} (f : X → Y → Z) (xs : List X) (ys : List Y) (k : Nat) :
    (cartesian f xs ys)[k]? = do
      let x ← xs[k / ys.length]?
      let y ← ys[k % ys.length]?
      return f x y := by
  by_cases empty : ys = []
  · subst ys
    have nilProduct : cartesian f xs [] = [] := by
      induction xs <;> simp_all [cartesian]
    rw [nilProduct]
    simp only [List.length_nil,Nat.div_zero,Nat.mod_zero,List.getElem?_nil]
    cases found : xs[0]? <;> simp [found]
  have positive : 0 < ys.length := List.length_pos_iff.mpr empty
  induction xs generalizing k with
  | nil => simp [cartesian]
  | cons x xs ih =>
      by_cases short : k < ys.length
      · simp [cartesian,List.getElem?_append,List.length_map,short,
          Nat.div_eq_of_lt short,Nat.mod_eq_of_lt short,List.getElem?_map]
      · have split : k = (k - ys.length) + ys.length := by omega
        have div : k / ys.length = (k - ys.length) / ys.length + 1 := by
          calc
            k / ys.length = ((k - ys.length) + ys.length) / ys.length := congrArg (· / ys.length) split
            _ = _ := Nat.add_div_right _ positive
        have mod : k % ys.length = (k - ys.length) % ys.length := by
          calc
            k % ys.length = ((k - ys.length) + ys.length) % ys.length := congrArg (· % ys.length) split
            _ = _ := Nat.add_mod_right _ _
        simp only [cartesian,List.flatMap_cons,List.getElem?_append,List.length_map,
          short,if_false]
        rw [show xs.flatMap (fun x => ys.map (f x)) = cartesian f xs ys from rfl,ih,div,mod]
        rfl

theorem select_exact (family : Expr) (k : Nat) :
    select family k = (positions (denote family))[k]? := by
  induction family generalizing k with
  | empty => rfl
  | leaf accepted =>
      cases accepted <;> cases k <;> simp [select,denote,positions]
  | choice left right first second =>
      simp only [select,denote,positions_append,List.getElem?_append,List.length_map]
      rw [← qualified_exact left]
      split
      · exact first _
      · rw [List.getElem?_map,← second,total_exact]
  | product left right first second =>
      simp only [select,denote,positions_product,cartesian_get]
      rw [← qualified_exact right]
      rw [← first,← second,← total_exact right]

theorem positions_member (flags : List Bool) (rank : Nat) :
    rank ∈ positions flags ↔ flags[rank]? = some true := by
  induction flags generalizing rank with
  | nil => simp [positions]
  | cons flag flags ih =>
      cases flag <;> cases rank <;> simp [positions,List.mem_map,ih]

theorem select_sound (family : Expr) (ordinal rank : Nat)
    (selected : select family ordinal = some rank) :
    (denote family)[rank]? = some true := by
  rw [select_exact] at selected
  exact (positions_member _ _).mp (List.mem_iff_getElem?.mpr ⟨ordinal,selected⟩)

theorem select_bounded (family : Expr) (ordinal rank : Nat)
    (selected : select family ordinal = some rank) : rank < total family := by
  rw [total_exact]
  exact (List.getElem?_eq_some_iff.mp (select_sound family ordinal rank selected)).choose

theorem select_exists_iff (family : Expr) (ordinal : Nat) :
    (∃ rank, select family ordinal = some rank) ↔ ordinal < qualified family := by
  rw [qualified_exact]
  constructor
  · rintro ⟨rank,selected⟩
    rw [select_exact] at selected
    exact (List.getElem?_eq_some_iff.mp selected).choose
  · intro bounded
    exact ⟨_,by rw [select_exact,List.getElem?_eq_getElem bounded]⟩

theorem select_complete (family : Expr) (rank : Nat)
    (accepted : (denote family)[rank]? = some true) :
    ∃ ordinal, select family ordinal = some rank := by
  obtain ⟨ordinal,found⟩ := List.mem_iff_getElem?.mp ((positions_member _ _).mpr accepted)
  exact ⟨ordinal,(select_exact _ _).trans found⟩

/-- Reference prefix cardinality. Runtime implementations may compute this from
    cached sum/product counts without constructing the denotation. -/
def qualifiedBefore (family : Expr) (rank : Nat) : Nat :=
  ((denote family).take rank).countP id

theorem positions_length (flags : List Bool) :
    (positions flags).length = flags.countP id := by
  induction flags with
  | nil => rfl
  | cons flag flags ih => cases flag <;> simp [positions,ih]

theorem positions_prefix (flags : List Bool) (ordinal rank : Nat)
    (found : (positions flags)[ordinal]? = some rank) :
    (flags.take rank).countP id = ordinal := by
  induction flags generalizing ordinal rank with
  | nil => simp [positions] at found
  | cons flag flags ih =>
      cases flag with
      | false =>
          simp only [positions,Bool.false_eq_true,if_false,List.getElem?_map] at found
          cases child : (positions flags)[ordinal]? with
          | none => simp [child] at found
          | some value =>
              rw [child] at found
              have equal : value + 1 = rank := Option.some.inj found
              subst rank
              simpa using ih ordinal value child
      | true =>
          cases ordinal with
          | zero =>
              simp only [positions,if_true,List.getElem?_cons_zero,Option.some.injEq] at found
              subst rank
              rfl
          | succ ordinal =>
              simp only [positions,if_true,List.getElem?_cons_succ,List.getElem?_map] at found
              cases child : (positions flags)[ordinal]? with
              | none => simp [child] at found
              | some value =>
                  rw [child] at found
                  have equal : value + 1 = rank := Option.some.inj found
                  subst rank
                  simpa using congrArg Nat.succ (ih ordinal value child)

theorem select_prefix (family : Expr) (ordinal rank : Nat)
    (selected : select family ordinal = some rank) : qualifiedBefore family rank = ordinal := by
  exact positions_prefix _ _ _ ((select_exact _ _).symm.trans selected)

theorem select_inverse (family : Expr) (rank : Nat)
    (accepted : (denote family)[rank]? = some true) :
    select family (qualifiedBefore family rank) = some rank := by
  obtain ⟨ordinal,selected⟩ := select_complete family rank accepted
  rw [select_prefix family ordinal rank selected]
  exact selected

theorem select_unique (family : Expr) (first second rank : Nat)
    (left : select family first = some rank) (right : select family second = some rank) :
    first = second :=
  (select_prefix family first rank left).symm.trans (select_prefix family second rank right)

/-- Inverse selection inspects the original radices and reconstructs the
    qualified ordinal. Rejected original identities return none. -/
def rankOf : Expr → Nat → Option Nat
  | .empty,_ => none
  | .leaf accepted,original => if accepted && decide (original = 0) then some 0 else none
  | .choice left right,original =>
      if original < total left then rankOf left original
      else (rankOf right (original-total left)).map (qualified left + ·)
  | .product left right,original => do
      let first ← rankOf left (original / total right)
      let second ← rankOf right (original % total right)
      return first * qualified right + second

theorem rankOf_sound (family : Expr) (original ordinal : Nat)
    (found : rankOf family original = some ordinal) : (denote family)[original]? = some true := by
  induction family generalizing original ordinal with
  | empty => simp [rankOf] at found
  | leaf accepted =>
      cases accepted <;> cases original <;> simp_all [rankOf,denote]
  | choice left right first second =>
      simp only [rankOf] at found
      rw [denote,List.getElem?_append,← total_exact]
      split at found
      · rename_i inside
        rw [if_pos inside]
        exact first original ordinal found
      · rename_i outside
        rw [if_neg outside]
        cases child : rankOf right (original-total left) with
        | none => simp [child] at found
        | some value => exact second _ value child
  | product left right first second =>
      simp only [rankOf] at found
      cases firstFound : rankOf left (original / total right) with
      | none => simp [firstFound] at found
      | some firstOrdinal =>
          cases secondFound : rankOf right (original % total right) with
          | none => simp [firstFound,secondFound] at found
          | some secondOrdinal =>
              rw [denote,cartesian_get,← total_exact]
              rw [first _ _ firstFound,second _ _ secondFound]
              rfl

theorem rankOf_select (family : Expr) (ordinal original : Nat)
    (selected : select family ordinal = some original) : rankOf family original = some ordinal := by
  induction family generalizing ordinal original with
  | empty => simp [select] at selected
  | leaf accepted =>
      cases accepted <;> cases ordinal <;> simp_all [select,rankOf]
  | choice left right first second =>
      simp only [select] at selected
      split at selected
      · rename_i inside
        rw [rankOf,if_pos (select_bounded left ordinal original selected)]
        exact first ordinal original selected
      · rename_i outside
        cases child : select right (ordinal-qualified left) with
        | none => simp [child] at selected
        | some value =>
            rw [child] at selected
            have equal : total left + value = original := Option.some.inj selected
            subst original
            rw [rankOf,if_neg (by omega),Nat.add_sub_cancel_left,second _ value child]
            simp [show qualified left + (ordinal-qualified left) = ordinal from by omega]
  | product left right first second =>
      simp only [select] at selected
      cases firstFound : select left (ordinal / qualified right) with
      | none => simp [firstFound] at selected
      | some firstRank =>
          cases secondFound : select right (ordinal % qualified right) with
          | none => simp [firstFound,secondFound] at selected
          | some secondRank =>
              simp only [firstFound,secondFound,Option.bind_some] at selected
              have equal : firstRank * total right + secondRank = original := Option.some.inj selected
              subst original
              have below := select_bounded right _ _ secondFound
              have positive : 0 < total right := by omega
              have quotient : (firstRank * total right + secondRank) / total right = firstRank := by
                rw [Nat.mul_comm firstRank,Nat.mul_add_div positive,Nat.div_eq_of_lt below,Nat.add_zero]
              have remainder : (firstRank * total right + secondRank) % total right = secondRank := by
                rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt below]
              rw [rankOf,quotient,remainder,first _ _ firstFound,second _ _ secondFound]
              apply congrArg some
              simpa only [Nat.mul_comm] using Nat.div_add_mod ordinal (qualified right)

theorem select_rankOf (family : Expr) (original ordinal : Nat)
    (found : rankOf family original = some ordinal) : select family ordinal = some original := by
  obtain ⟨qualifiedOrdinal,selected⟩ := select_complete family original (rankOf_sound family original ordinal found)
  have equal : qualifiedOrdinal = ordinal :=
    Option.some.inj ((rankOf_select family qualifiedOrdinal original selected).symm.trans found)
  simpa only [equal] using selected

theorem rankOf_prefix (family : Expr) (original ordinal : Nat)
    (found : rankOf family original = some ordinal) : qualifiedBefore family original = ordinal :=
  select_prefix family ordinal original (select_rankOf family original ordinal found)

theorem rankOf_exact (family : Expr) (original ordinal : Nat) :
    rankOf family original = some ordinal ↔ select family ordinal = some original :=
  ⟨select_rankOf family original ordinal,rankOf_select family ordinal original⟩

theorem positions_all (flags : List Bool) (all : ∀ flag, flag ∈ flags → flag = true) :
    positions flags = List.range flags.length := by
  induction flags with
  | nil => rfl
  | cons flag flags ih =>
      have first := all flag (by simp)
      subst flag
      simp [positions,ih (fun flag member => all flag (by simp [member])),List.range_succ_eq_map]

theorem select_all_qualified (family : Expr) (all : qualified family = total family)
    (ordinal : Nat) (bounded : ordinal < qualified family) : select family ordinal = some ordinal := by
  have flagsAll : ∀ flag, flag ∈ denote family → flag = true := by
    rw [qualified_exact,positions_length,total_exact] at all
    exact List.countP_eq_length.mp all
  rw [select_exact,positions_all _ flagsAll]
  have rangeBound : ordinal < (List.range (denote family).length).length := by
    simpa [← total_exact,← all] using bounded
  rw [List.getElem?_eq_getElem rangeBound,List.getElem_range]

theorem rankOf_all_qualified (family : Expr) (all : qualified family = total family)
    (original : Nat) (bounded : original < total family) : rankOf family original = some original := by
  exact rankOf_select family original original (select_all_qualified family all original (by omega))

theorem select_outside (family : Expr) (ordinal : Nat) (outside : qualified family ≤ ordinal) :
    select family ordinal = none := by
  cases found : select family ordinal with
  | none => rfl
  | some original =>
      have below := (select_exists_iff family ordinal).mp ⟨original,found⟩
      omega

theorem rankOf_outside (family : Expr) (original : Nat) (outside : total family ≤ original) :
    rankOf family original = none := by
  cases found : rankOf family original with
  | none => rfl
  | some ordinal =>
      have below := select_bounded family ordinal original (select_rankOf family original ordinal found)
      omega

def flagsProduct : List (List Bool) → List Bool
  | [] => [true]
  | flags :: rest => cartesian (fun x y => x && y) flags (flagsProduct rest)

theorem denote_choices (families : List Expr) :
    denote (choices families) = families.flatMap denote := by
  induction families <;> simp_all [choices,denote]

theorem denote_products (families : List Expr) :
    denote (products families) = flagsProduct (families.map denote) := by
  induction families <;> simp_all [products,denote,flagsProduct]

theorem combinations_flags {A O : Type}
    (branches : List (O × List (IncrementalPolicy.Sample A O))) :
    (IncrementalPolicy.combinations branches).map
      (fun values => values.all (fun item => item.2.feasible)) =
    flagsProduct (branches.map (fun branch => branch.2.map IncrementalPolicy.Sample.feasible)) := by
  induction branches with
  | nil => rfl
  | cons branch branches ih =>
      rcases branch with ⟨outcome,values⟩
      simp only [IncrementalPolicy.combinations,List.map_flatMap,List.map_map,
        List.map_cons,flagsProduct]
      rw [← ih]
      simp [cartesian,List.flatMap_map,List.map_map,Function.comp_def]

/-- Same action order, outcome order, and leaf goal as the authoritative policy
    evaluator. Only the qualification bit is retained in this expression. -/
def source {S A O : Type} [DecidableEq O]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) : Nat → S → Expr
  | 0,state => .leaf (goal state)
  | horizon+1,state =>
      choices ((M.actions state).map (fun action =>
        products ((EvidenceArchive.distinct (M.outcomes state action)).map
          (fun outcome => source M goal horizon (M.next state action outcome)))))

theorem source_flags {S A O : Type} [DecidableEq O]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (dimensions horizon : Nat) (state : S) :
    denote (source M goal horizon state) =
      (IncrementalPolicy.fresh M goal dimensions horizon state).map
        IncrementalPolicy.Sample.feasible := by
  induction horizon generalizing state with
  | zero => rfl
  | succ horizon ih =>
      simp only [source,denote_choices,List.flatMap_map,Function.comp_def,
        IncrementalPolicy.fresh,List.map_flatMap,List.map_map]
      apply congrArg (List.flatMap · (M.actions state))
      funext action
      simp only [denote_products,List.map_map,Function.comp_def,ih]
      simp only [IncrementalPolicy.compose]
      rw [combinations_flags]
      simp [List.map_map,Function.comp_def]

theorem source_semantics {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (horizon : Nat) (state : S) :
    denote (source M goal horizon state) =
      (AdaptiveFrontier.enumerate M horizon state).map
        (GoalFrontier.feasible M goal horizon state) := by
  rw [source_flags M goal 0 horizon state,IncrementalPolicy.fresh_exact,List.map_map]
  rfl

theorem source_total {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (horizon : Nat) (state : S) :
    total (source M goal horizon state) = (AdaptiveFrontier.enumerate M horizon state).length := by
  rw [total_exact,source_semantics,List.length_map]

theorem source_qualified {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (horizon : Nat) (state : S) :
    qualified (source M goal horizon state) =
      ((AdaptiveFrontier.enumerate M horizon state).filter
        (GoalFrontier.feasible M goal horizon state)).length := by
  rw [qualified_exact,positions_length,source_semantics,List.countP_map]
  exact List.countP_eq_length_filter

theorem source_nonempty {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (horizon : Nat) (state : S) :
    0 < qualified (source M goal horizon state) ↔
      ∃ tree, tree ∈ AdaptiveFrontier.enumerate M horizon state ∧
        GoalFrontier.feasible M goal horizon state tree = true := by
  rw [source_qualified,List.length_pos_iff_exists_mem]
  simp only [List.mem_filter]

theorem source_at {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (horizon : Nat) (state : S) (rank : Nat) :
    (denote (source M goal horizon state))[rank]? = some true ↔
      ∃ tree, AdaptiveFrontier.recover M horizon state rank = some tree ∧
        GoalFrontier.feasible M goal horizon state tree = true := by
  rw [source_semantics,List.getElem?_map]
  cases found : (AdaptiveFrontier.enumerate M horizon state)[rank]? <;>
    simp [AdaptiveFrontier.recover,found]

theorem source_select_iff {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (horizon : Nat) (state : S) (rank : Nat) :
    (∃ ordinal, select (source M goal horizon state) ordinal = some rank) ↔
      ∃ tree, AdaptiveFrontier.recover M horizon state rank = some tree ∧
        GoalFrontier.feasible M goal horizon state tree = true := by
  rw [← source_at]
  exact ⟨fun ⟨ordinal,selected⟩ => select_sound _ ordinal rank selected,
    select_complete _ rank⟩

theorem source_selected_policy {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (horizon : Nat) (state : S) (ordinal rank : Nat)
    (selected : select (source M goal horizon state) ordinal = some rank) :
    ∃ tree, AdaptiveFrontier.recover M horizon state rank = some tree ∧
      OptimalController.Admissible M state (AdaptiveFrontier.interpret horizon tree) ∧
      GoalFrontier.PolicyGoal M goal state (AdaptiveFrontier.interpret horizon tree) := by
  obtain ⟨tree,recovered,feasible⟩ := (source_select_iff M goal horizon state rank).mp ⟨ordinal,selected⟩
  have member : tree ∈ AdaptiveFrontier.enumerate M horizon state :=
    List.mem_iff_getElem?.mpr ⟨rank,recovered⟩
  exact ⟨tree,recovered,AdaptiveFrontier.enumerate_sound M horizon state tree member,
    (GoalFrontier.feasible_exact M goal horizon state tree member).mp feasible⟩

/-- Taking a realized outcome retains the exact selected continuation in the
    corresponding child family. Its goal predicate is unchanged. -/
theorem source_retained {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool)
    (horizon : Nat) (state : S) (ordinal rank : Nat)
    (selected : select (source M goal (horizon+1) state) ordinal = some rank)
    (action : A) (branches : List (O × AdaptiveFrontier.Tree A O))
    (recovered : AdaptiveFrontier.recover M (horizon+1) state rank = some (.step action branches))
    (outcome : O) (possible : outcome ∈ M.outcomes state action)
    (child : AdaptiveFrontier.Tree A O)
    (continued : AdaptiveFrontier.continuation (.step action branches) outcome = some child) :
    ∃ childRank childOrdinal,
      AdaptiveFrontier.recover M horizon (M.next state action outcome) childRank = some child ∧
      select (source M goal horizon (M.next state action outcome)) childOrdinal = some childRank := by
  obtain ⟨tree,found,feasible⟩ :=
    (source_select_iff M goal (horizon+1) state rank).mp ⟨ordinal,selected⟩
  have same : tree = .step action branches := Option.some.inj (found.symm.trans recovered)
  subst tree
  have member : AdaptiveFrontier.Tree.step action branches ∈
      AdaptiveFrontier.enumerate M (horizon+1) state :=
    List.mem_iff_getElem?.mpr ⟨rank,recovered⟩
  have childMember := AdaptiveFrontier.continuation_enumerated M horizon state action branches
    member outcome possible child continued
  have childFeasible := GoalFrontier.continuation_feasible M goal horizon state action branches
    feasible outcome possible child continued
  obtain ⟨childRank,childFound⟩ := List.mem_iff_getElem?.mp childMember
  obtain ⟨childOrdinal,childSelected⟩ :=
    (source_select_iff M goal horizon (M.next state action outcome) childRank).mpr
      ⟨child,childFound,childFeasible⟩
  exact ⟨childRank,childOrdinal,childFound,childSelected⟩

/-- A terminal objective may use the complete correlated terminal state. -/
def thresholdGoal {S : Type} (goal : S → Bool) (score : S → Nat) (bound : Nat) : S → Bool :=
  fun state => goal state && decide (score state ≤ bound)

def worstTerminal {S A O : Type} [Inhabited A] [DecidableEq O]
    (M : OptimalController.Model Nat S A O) (score : S → Nat)
    (horizon : Nat) (state : S) (tree : AdaptiveFrontier.Tree A O) : Nat :=
  OptimalController.maximum (AdaptiveFrontier.leaves M horizon state tree) score

theorem threshold_feasible {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (score : S → Nat)
    (bound horizon : Nat) (state : S) (tree : AdaptiveFrontier.Tree A O) :
    GoalFrontier.feasible M (thresholdGoal goal score bound) horizon state tree = true ↔
      GoalFrontier.feasible M goal horizon state tree = true ∧
      worstTerminal M score horizon state tree ≤ bound := by
  simp only [GoalFrontier.feasible,List.all_eq_true,thresholdGoal,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro all
    exact ⟨fun final member => (all final member).1,
      AdaptiveFrontier.maximum_le _ _ _ (fun final member => (all final member).2)⟩
  · rintro ⟨goalHolds,bounded⟩ final member
    exact ⟨goalHolds final member,
      Nat.le_trans (OptimalController.maximum_upper _ score final member) bounded⟩

/-- Executable reference optimum, using the pre-existing complete enumeration
    and argmin. This definition states the contract of an efficient minimax DP. -/
def optimum {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (score : S → Nat)
    (horizon : Nat) (state : S) : Option Nat :=
  (OptimalController.argmin
    ((AdaptiveFrontier.enumerate M horizon state).filter (GoalFrontier.feasible M goal horizon state))
    (worstTerminal M score horizon state)).map (worstTerminal M score horizon state)

theorem optimum_spec {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (score : S → Nat)
    (horizon : Nat) (state : S) (bound : Nat) (computed : optimum M goal score horizon state = some bound) :
    (∃ tree, tree ∈ AdaptiveFrontier.enumerate M horizon state ∧
      GoalFrontier.feasible M goal horizon state tree = true ∧
      worstTerminal M score horizon state tree = bound) ∧
    ∀ tree, tree ∈ AdaptiveFrontier.enumerate M horizon state →
      GoalFrontier.feasible M goal horizon state tree = true →
      bound ≤ worstTerminal M score horizon state tree := by
  unfold optimum at computed
  cases result : OptimalController.argmin
    ((AdaptiveFrontier.enumerate M horizon state).filter (GoalFrontier.feasible M goal horizon state))
    (worstTerminal M score horizon state) with
  | none => simp [result] at computed
  | some chosen =>
      rw [result] at computed
      have value : worstTerminal M score horizon state chosen = bound := Option.some.inj computed
      obtain ⟨member,minimal⟩ := OptimalController.argmin_spec _ _ chosen result
      obtain ⟨listed,feasible⟩ := List.mem_filter.mp member
      refine ⟨⟨chosen,listed,feasible,value⟩,?_⟩
      intro tree listed feasible
      rw [← value]
      exact minimal tree (List.mem_filter.mpr ⟨listed,feasible⟩)

/-- Every root-optimal original identity is retained, including continuations
    whose local score is worse than their local optimum but below the root bound. -/
theorem all_optimal_identities {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (score : S → Nat)
    (horizon : Nat) (state : S) (bound rank : Nat)
    (computed : optimum M goal score horizon state = some bound) :
    (∃ ordinal, select (source M (thresholdGoal goal score bound) horizon state) ordinal = some rank) ↔
      ∃ tree, AdaptiveFrontier.recover M horizon state rank = some tree ∧
        GoalFrontier.feasible M goal horizon state tree = true ∧
        worstTerminal M score horizon state tree = bound := by
  rw [source_select_iff]
  constructor
  · rintro ⟨tree,recovered,feasible⟩
    obtain ⟨goalHolds,upper⟩ := (threshold_feasible M goal score bound horizon state tree).mp feasible
    have listed : tree ∈ AdaptiveFrontier.enumerate M horizon state :=
      List.mem_iff_getElem?.mpr ⟨rank,recovered⟩
    have lower := (optimum_spec M goal score horizon state bound computed).2 tree listed goalHolds
    exact ⟨tree,recovered,goalHolds,Nat.le_antisymm upper lower⟩
  · rintro ⟨tree,recovered,goalHolds,equal⟩
    exact ⟨tree,recovered,(threshold_feasible M goal score bound horizon state tree).mpr
      ⟨goalHolds,Nat.le_of_eq equal⟩⟩

theorem optimum_has_identity {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (score : S → Nat)
    (horizon : Nat) (state : S) (bound : Nat)
    (computed : optimum M goal score horizon state = some bound) :
    0 < qualified (source M (thresholdGoal goal score bound) horizon state) := by
  obtain ⟨tree,listed,feasible,value⟩ := (optimum_spec M goal score horizon state bound computed).1
  obtain ⟨rank,recovered⟩ := List.mem_iff_getElem?.mp listed
  obtain ⟨ordinal,selected⟩ := (all_optimal_identities M goal score horizon state bound rank computed).mpr
    ⟨tree,recovered,feasible,value⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le ordinal) ((select_exists_iff _ _).mp ⟨rank,selected⟩)

/-- A proposed natural-valued optimum has a two-count certificate. The score
    proposal is untrusted; acceptance depends only on exact qualified counts. -/
def acceptedBound (atBound belowBound bound : Nat) : Bool :=
  decide (0 < atBound) && (decide (bound = 0) || decide (belowBound = 0))

theorem acceptedBound_exact {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (score : S → Nat)
    (horizon : Nat) (state : S) (bound : Nat)
    (checked : acceptedBound
      (qualified (source M (thresholdGoal goal score bound) horizon state))
      (qualified (source M (thresholdGoal goal score (bound-1)) horizon state)) bound = true) :
    optimum M goal score horizon state = some bound := by
  simp only [acceptedBound,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at checked
  obtain ⟨witness,listed,reaches⟩ := (source_nonempty M _ horizon state).mp checked.1
  obtain ⟨feasible,upper⟩ := (threshold_feasible M goal score bound horizon state witness).mp reaches
  have present : witness ∈ (AdaptiveFrontier.enumerate M horizon state).filter
      (GoalFrontier.feasible M goal horizon state) := List.mem_filter.mpr ⟨listed,feasible⟩
  have nonempty : (AdaptiveFrontier.enumerate M horizon state).filter
      (GoalFrontier.feasible M goal horizon state) ≠ [] := by
    intro empty
    rw [empty] at present
    cases present
  obtain ⟨best,selected⟩ := OptimalController.argmin_exists _ (worstTerminal M score horizon state) nonempty
  have computed : optimum M goal score horizon state = some (worstTerminal M score horizon state best) := by
    simp [optimum,selected]
  obtain ⟨attained,minimal⟩ := optimum_spec M goal score horizon state _ computed
  have le : worstTerminal M score horizon state best ≤ bound := Nat.le_trans (minimal witness listed feasible) upper
  have equal : worstTerminal M score horizon state best = bound := by
    by_cases zero : bound = 0
    · omega
    have belowZero : qualified (source M (thresholdGoal goal score (bound-1)) horizon state) = 0 :=
      checked.2.resolve_left zero
    apply Classical.byContradiction
    intro different
    have lower : worstTerminal M score horizon state best ≤ bound-1 := by omega
    obtain ⟨tree,member,goalHolds,value⟩ := attained
    have accepted : GoalFrontier.feasible M (thresholdGoal goal score (bound-1)) horizon state tree = true :=
      (threshold_feasible M goal score (bound-1) horizon state tree).mpr ⟨goalHolds,by omega⟩
    have positive := (source_nonempty M _ horizon state).mpr ⟨tree,member,accepted⟩
    rw [belowZero] at positive
    exact Nat.not_lt_zero _ positive
  simpa only [equal] using computed

/-- Relaxing a terminal predicate preserves every original policy identity;
    only its ordinal inside the qualified family may change. -/
theorem source_relaxation {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (first second : S → Bool)
    (relaxed : ∀ state, first state = true → second state = true)
    (horizon : Nat) (state : S) (ordinal rank : Nat)
    (selected : select (source M first horizon state) ordinal = some rank) :
    ∃ nextOrdinal, select (source M second horizon state) nextOrdinal = some rank := by
  obtain ⟨tree,recovered,feasible⟩ := (source_select_iff M first horizon state rank).mp ⟨ordinal,selected⟩
  apply (source_select_iff M second horizon state rank).mpr
  refine ⟨tree,recovered,List.all_eq_true.mpr ?_⟩
  intro final member
  exact relaxed final (List.all_eq_true.mp feasible final member)

theorem positions_true {X : Type} (items : List X) :
    positions (items.map (fun _ => true)) = List.range items.length := by
  induction items with
  | nil => rfl
  | cons item items ih => simp [positions,ih,List.range_succ_eq_map]

theorem source_true_qualified {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (horizon : Nat) (state : S) :
    qualified (source M (fun _ => true) horizon state) =
      (AdaptiveFrontier.enumerate M horizon state).length := by
  rw [source_qualified]
  simp [GoalFrontier.feasible]

theorem source_true_select {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (horizon : Nat) (state : S) (rank : Nat)
    (bounded : rank < (AdaptiveFrontier.enumerate M horizon state).length) :
    select (source M (fun _ => true) horizon state) rank = some rank := by
  rw [select_exact,source_semantics]
  have all : GoalFrontier.feasible M (fun _ => true) horizon state = fun _ => true := by
    funext tree
    simp [GoalFrontier.feasible]
  rw [all,positions_true]
  have rangeBound : rank < (List.range (AdaptiveFrontier.enumerate M horizon state).length).length := by
    simpa using bounded
  rw [List.getElem?_eq_getElem rangeBound,List.getElem_range]

namespace Controls

/-- The closed form is proved for every horizon; this specialization performs
    no traversal or construction of the 2^65535 policies. -/
theorem binary_horizon_sixteen :
    total (source PolicySpace.binary (fun _ => true) 16 ()) = 2 ^ 65535 ∧
    qualified (source PolicySpace.binary (fun _ => true) 16 ()) = 2 ^ 65535 := by
  rw [source_total,source_true_qualified]
  change PolicySpace.count 16 = 2 ^ 65535 ∧ PolicySpace.count 16 = 2 ^ 65535
  rw [PolicySpace.count_closed,show 2 ^ 16 - 1 = 65535 from by decide]
  exact ⟨rfl,rfl⟩

theorem binary_every_identity (horizon rank : Nat) (bounded : rank < 2 ^ (2 ^ horizon - 1)) :
    select (source PolicySpace.binary (fun _ => true) horizon ()) rank = some rank := by
  apply source_true_select
  simpa only [← PolicySpace.count_closed,PolicySpace.count] using bounded

def holes : Expr := .product
  (.choice (.leaf false) (.leaf true))
  (.choice (.leaf true) (.leaf false))

theorem original_radices_preserve_holes :
    total holes = 4 ∧ qualified holes = 1 ∧ select holes 0 = some 2 ∧ select holes 1 = none := by
  decide

/-- Root outcomes have scores [0,5] or [5,5]. Both complete identities are
    globally optimal, although the second left continuation is locally worse. -/
def masked : OptimalController.Model Nat Nat Bool Bool where
  actions := fun state => if state = 1 then [false,true] else [false]
  actionsNonempty := by intro state; split <;> simp
  outcomes := fun state _ => if state = 0 then [false,true] else [false]
  outcomesNonempty := by intro state action available; split <;> simp
  next := fun state action outcome =>
    if state = 0 then (if outcome then 2 else 1)
    else if state = 1 then (if action then 5 else 0) else 5
  cost := fun _ _ _ _ => 0
  terminal := fun _ state => state

theorem root_bound_keeps_nonlocal_optimum :
    optimum masked (fun _ => true) id 2 0 = some 5 ∧
    optimum masked (fun _ => true) id 1 1 = some 0 ∧
    qualified (source masked (thresholdGoal (fun _ => true) id 5) 2 0) = 2 ∧
    select (source masked (thresholdGoal (fun _ => true) id 5) 2 0) 0 = some 0 ∧
    select (source masked (thresholdGoal (fun _ => true) id 5) 2 0) 1 = some 1 ∧
    worstTerminal masked id 1 1 (.step true [(false,.stop)]) = 5 := by
  decide

def correlated : OptimalController.Model Nat (Nat × Nat) Bool Bool where
  actions := fun _ => [false,true]
  actionsNonempty := by intro state; simp
  outcomes := fun _ _ => [false,true]
  outcomesNonempty := by intro state action available; simp
  next := fun _ action outcome =>
    if action then (60,60) else if outcome then (100,0) else (0,100)
  cost := fun _ _ _ _ => 0
  terminal := fun axis state => if axis = 0 then state.1 else state.2

def terminalSum (state : Nat × Nat) : Nat := state.1 + state.2

theorem correlation_changes_the_optimizer :
    optimum correlated (fun _ => true) terminalSum 1 (0,0) = some 100 ∧
    qualified (source correlated (thresholdGoal (fun _ => true) terminalSum 100) 1 (0,0)) = 1 ∧
    select (source correlated (thresholdGoal (fun _ => true) terminalSum 100) 1 (0,0)) 0 = some 0 ∧
    AdaptiveFrontier.cost correlated 1 (0,0) (.step false [(false,.stop),(true,.stop)]) 0 +
      AdaptiveFrontier.cost correlated 1 (0,0) (.step false [(false,.stop),(true,.stop)]) 1 = 200 ∧
    AdaptiveFrontier.cost correlated 1 (0,0) (.step true [(false,.stop),(true,.stop)]) 0 +
      AdaptiveFrontier.cost correlated 1 (0,0) (.step true [(false,.stop),(true,.stop)]) 1 = 120 := by
  decide

end Controls

end SymbolicFamily
