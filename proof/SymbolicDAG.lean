import SymbolicFamily

namespace SymbolicDAG
open SymbolicFamily

structure Summary where
  total : Nat
  qualified : Nat
  deriving Inhabited, Repr, DecidableEq

def metrics (family : Expr) : Summary := ⟨total family,qualified family⟩

def sum : List Summary → Summary
  | [] => ⟨0,0⟩
  | first :: rest => ⟨first.total + (sum rest).total,first.qualified + (sum rest).qualified⟩

def product : List Summary → Summary
  | [] => ⟨1,1⟩
  | first :: rest => ⟨first.total * (product rest).total,first.qualified * (product rest).qualified⟩

def summarize {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (values : Nat → Summary) : Summary :=
  match signature with
  | .leaf profile feasible => ⟨1,if feasible && predicate profile then 1 else 0⟩
  | .step _ branches =>
      sum (branches.map (fun branch => product (branch.2.map (fun child => values child.2))))

/-- Reference expansion only; the executable summary fold below never builds
    this expression and never visits a complete policy identity. -/
def expression {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (families : Nat → Expr) : Expr :=
  match signature with
  | .leaf profile feasible => .leaf (feasible && predicate profile)
  | .step _ branches =>
      choices (branches.map (fun branch => products (branch.2.map (fun child => families child.2))))

theorem sum_exact (families : List Expr) :
    sum (families.map metrics) = metrics (choices families) := by
  induction families with
  | nil => rfl
  | cons family rest ih => simp only [List.map_cons,sum,ih,metrics,choices,total,qualified]

theorem product_exact (families : List Expr) :
    product (families.map metrics) = metrics (products families) := by
  induction families with
  | nil => rfl
  | cons family rest ih => simp only [List.map_cons,product,ih,metrics,products,total,qualified]

theorem summarize_exact {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (families : Nat → Expr) :
    summarize predicate signature (fun index => metrics (families index)) =
      metrics (expression predicate signature families) := by
  cases signature with
  | leaf profile feasible => rfl
  | step dimensions branches =>
      simp only [summarize,expression,← sum_exact,← product_exact,List.map_map,Function.comp_def]

/-- One cached cell per signature, read only from the previously computed
    prefix. A source certificate separately excludes invalid forward edges. -/
def fold {A O V : Type} (evaluate : IncrementalPolicy.Signature A O → (Nat → V) → V)
    (fallback : V) : List (IncrementalPolicy.Signature A O) → Array V → Array V
  | [],values => values
  | signature :: rest,values =>
      fold evaluate fallback rest (values.push
        (evaluate signature (fun index => values[index]?.getD fallback)))

theorem fold_size {A O V : Type}
    (evaluate : IncrementalPolicy.Signature A O → (Nat → V) → V) (fallback : V)
    (signatures : List (IncrementalPolicy.Signature A O)) (values : Array V) :
    (fold evaluate fallback signatures values).size = signatures.length + values.size := by
  induction signatures generalizing values with
  | nil => simp [fold]
  | cons signature rest ih => simp [fold,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem fold_append {A O V : Type}
    (evaluate : IncrementalPolicy.Signature A O → (Nat → V) → V) (fallback : V)
    (first second : List (IncrementalPolicy.Signature A O)) (values : Array V) :
    fold evaluate fallback (first ++ second) values =
      fold evaluate fallback second (fold evaluate fallback first values) := by
  induction first generalizing values with
  | nil => rfl
  | cons signature rest ih => simp only [List.cons_append,fold,ih]

theorem fold_preserves {A O V : Type}
    (evaluate : IncrementalPolicy.Signature A O → (Nat → V) → V) (fallback : V)
    (signatures : List (IncrementalPolicy.Signature A O)) (values : Array V)
    (index : Nat) (bounded : index < values.size) :
    (fold evaluate fallback signatures values)[index]? = values[index]? := by
  induction signatures generalizing values with
  | nil => rfl
  | cons signature rest ih =>
      simp only [fold]
      rw [ih _ (by simp; omega),Array.getElem?_push]
      simp [show index ≠ values.size from by omega]

theorem fold_prefix {A O V : Type}
    (evaluate : IncrementalPolicy.Signature A O → (Nat → V) → V) (fallback : V)
    (signatures : List (IncrementalPolicy.Signature A O)) (length index : Nat)
    (within : index < length) (bounded : length ≤ signatures.length) :
    (fold evaluate fallback signatures #[])[index]? =
      (fold evaluate fallback (signatures.take length) #[])[index]? := by
  have split : fold evaluate fallback signatures #[] =
      fold evaluate fallback (signatures.drop length)
        (fold evaluate fallback (signatures.take length) #[]) := by
    rw [← fold_append,List.take_append_drop]
  rw [split]
  apply fold_preserves
  simpa [fold_size,List.length_take,Nat.min_eq_left bounded] using within

theorem fold_get_prefix {A O V : Type}
    (evaluate : IncrementalPolicy.Signature A O → (Nat → V) → V) (fallback : V)
    (signatures : List (IncrementalPolicy.Signature A O)) (index : Nat)
    (signature : IncrementalPolicy.Signature A O) (found : signatures[index]? = some signature) :
    (fold evaluate fallback signatures #[])[index]? =
      some (evaluate signature (fun child =>
        (fold evaluate fallback (signatures.take index) #[])[child]?.getD fallback)) := by
  have bounded := (List.getElem?_eq_some_iff.mp found).choose
  rw [fold_prefix evaluate fallback signatures (index+1) index (by omega) (by omega)]
  rw [List.take_succ,found]
  simp only [Option.toList_some,fold_append,fold]
  have size : (fold evaluate fallback (signatures.take index) #[]).size = index := by
    simp [fold_size,List.length_take,Nat.min_eq_left (by omega : index ≤ signatures.length)]
  simp only [Array.getElem?_push,size,if_true]

/-- An evaluator's actual cache cell obeys its local recurrence against the
    complete cache, provided its dependencies are all earlier nodes. -/
theorem fold_get {A O V : Type}
    (evaluate : IncrementalPolicy.Signature A O → (Nat → V) → V) (fallback : V)
    (respects : ∀ signature first second,
      (∀ child, child ∈ IncrementalPolicy.dependencies signature → first child = second child) →
      evaluate signature first = evaluate signature second)
    (signatures : List (IncrementalPolicy.Signature A O)) (index : Nat)
    (signature : IncrementalPolicy.Signature A O) (found : signatures[index]? = some signature)
    (earlier : ∀ child, child ∈ IncrementalPolicy.dependencies signature → child < index) :
    (fold evaluate fallback signatures #[])[index]? =
      some (evaluate signature (fun child =>
        (fold evaluate fallback signatures #[])[child]?.getD fallback)) := by
  rw [fold_get_prefix evaluate fallback signatures index signature found]
  apply congrArg some
  apply respects
  intro child member
  rw [fold_prefix evaluate fallback signatures index child (earlier child member)
    (by have bound := (List.getElem?_eq_some_iff.mp found).choose; omega)]

theorem mapped_lookup {V W : Type} (convert : V → W) (fallback : V) (values : Array V) (index : Nat) :
    (values.map convert)[index]?.getD (convert fallback) =
      convert (values[index]?.getD fallback) := by
  simp only [Array.getElem?_map]
  cases found : values[index]? <;> rfl

theorem fold_map {A O V W : Type}
    (first : IncrementalPolicy.Signature A O → (Nat → V) → V)
    (second : IncrementalPolicy.Signature A O → (Nat → W) → W)
    (convert : V → W) (fallback : V)
    (commutes : ∀ signature values,
      second signature (fun index => convert (values index)) = convert (first signature values))
    (signatures : List (IncrementalPolicy.Signature A O)) (values : Array V) :
    fold second (convert fallback) signatures (values.map convert) =
      (fold first fallback signatures values).map convert := by
  induction signatures generalizing values with
  | nil => rfl
  | cons signature rest ih =>
      simp only [fold]
      have cell : second signature (fun index => (values.map convert)[index]?.getD (convert fallback)) =
          convert (first signature (fun index => values[index]?.getD fallback)) := by
        simp only [mapped_lookup]
        exact commutes signature _
      rw [cell,← Array.map_push,ih]

def counts {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) : Array Summary :=
  fold (summarize predicate) ⟨0,0⟩ signatures #[]

def expansions {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) : Array Expr :=
  fold (expression predicate) .empty signatures #[]

theorem expression_congr {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (first second : Nat → Expr)
    (equal : ∀ child, child ∈ IncrementalPolicy.dependencies signature → first child = second child) :
    expression predicate signature first = expression predicate signature second := by
  cases signature with
  | leaf profile feasible => rfl
  | step dimensions branches =>
      apply congrArg choices
      apply IncrementalPolicy.map_congr
      intro branch member
      apply congrArg products
      apply IncrementalPolicy.map_congr
      intro edge listed
      exact equal edge.2 (List.mem_flatMap.mpr ⟨branch,member,List.mem_map.mpr ⟨edge,listed,rfl⟩⟩)

theorem expansions_at {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (index : Nat)
    (signature : IncrementalPolicy.Signature A O) (found : signatures[index]? = some signature)
    (earlier : ∀ child, child ∈ IncrementalPolicy.dependencies signature → child < index) :
    (expansions predicate signatures)[index]? =
      some (expression predicate signature (fun child =>
        (expansions predicate signatures)[child]?.getD .empty)) :=
  fold_get (expression predicate) .empty (expression_congr predicate) signatures index signature found earlier

theorem counts_exact {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) :
    counts predicate signatures = (expansions predicate signatures).map metrics :=
  fold_map (expression predicate) (summarize predicate) metrics .empty
    (summarize_exact predicate) signatures #[]

theorem count_at {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (index : Nat) :
    (counts predicate signatures)[index]?.getD ⟨0,0⟩ =
      metrics ((expansions predicate signatures)[index]?.getD .empty) := by
  rw [counts_exact]
  exact mapped_lookup metrics .empty _ index

def selectProduct (values : Nat → Summary) (choose : Nat → Nat → Option Nat) :
    List Nat → Nat → Option Nat
  | [],ordinal => if ordinal = 0 then some 0 else none
  | child :: rest,ordinal => do
      let tail := product (rest.map values)
      let first ← choose child (ordinal / tail.qualified)
      let second ← selectProduct values choose rest (ordinal % tail.qualified)
      return first * tail.total + second

def selectBranches (values : Nat → Summary) (choose : Nat → Nat → Option Nat) :
    List (List Nat) → Nat → Option Nat
  | [],_ => none
  | children :: rest,ordinal =>
      let head := product (children.map values)
      if ordinal < head.qualified then selectProduct values choose children ordinal
      else (selectBranches values choose rest (ordinal - head.qualified)).map (head.total + ·)

/-- The native ordinal algorithm uses qualified radices for selection and total
    radices for reconstruction. These are intentionally different values. -/
def selectSignature {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (values : Nat → Summary)
    (choose : Nat → Nat → Option Nat) (ordinal : Nat) : Option Nat :=
  match signature with
  | .leaf profile feasible =>
      if feasible && predicate profile && decide (ordinal = 0) then some 0 else none
  | .step _ branches => selectBranches values choose (branches.map (fun branch => branch.2.map Prod.snd)) ordinal

theorem selectProduct_exact (families : Nat → Expr) (children : List Nat) (ordinal : Nat) :
    selectProduct (fun child => metrics (families child)) (fun child => select (families child)) children ordinal =
      select (products (children.map families)) ordinal := by
  induction children generalizing ordinal with
  | nil => cases ordinal <;> rfl
  | cons child rest ih =>
      simp only [selectProduct,List.map_cons,products,select,ih]
      have tail : product (rest.map (fun child => metrics (families child))) =
          metrics (products (rest.map families)) := by
        simpa only [List.map_map,Function.comp_def] using product_exact (rest.map families)
      rw [tail]
      rfl

theorem selectBranches_exact (families : Nat → Expr) (branches : List (List Nat)) (ordinal : Nat) :
    selectBranches (fun child => metrics (families child)) (fun child => select (families child)) branches ordinal =
      select (choices (branches.map (fun children => products (children.map families)))) ordinal := by
  induction branches generalizing ordinal with
  | nil => rfl
  | cons children rest ih =>
      have head : product (children.map (fun child => metrics (families child))) =
          metrics (products (children.map families)) := by
        simpa only [List.map_map,Function.comp_def] using product_exact (children.map families)
      simp only [selectBranches]
      rw [head]
      simp only [List.map_cons,choices,select,selectProduct_exact,ih]
      rfl

theorem selectSignature_exact {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (families : Nat → Expr) (ordinal : Nat) :
    selectSignature predicate signature (fun child => metrics (families child))
      (fun child => select (families child)) ordinal =
    select (expression predicate signature families) ordinal := by
  cases signature with
  | leaf profile feasible => rfl
  | step dimensions branches =>
      simp only [selectSignature,selectBranches_exact,expression,List.map_map,Function.comp_def]

def rankProduct (values : Nat → Summary) (rankChild : Nat → Nat → Option Nat) :
    List Nat → Nat → Option Nat
  | [],original => if original = 0 then some 0 else none
  | child :: rest,original => do
      let tail := product (rest.map values)
      let first ← rankChild child (original / tail.total)
      let second ← rankProduct values rankChild rest (original % tail.total)
      return first * tail.qualified + second

def rankBranches (values : Nat → Summary) (rankChild : Nat → Nat → Option Nat) :
    List (List Nat) → Nat → Option Nat
  | [],_ => none
  | children :: rest,original =>
      let head := product (children.map values)
      if original < head.total then rankProduct values rankChild children original
      else (rankBranches values rankChild rest (original-head.total)).map (head.qualified + ·)

def rankSignature {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (values : Nat → Summary)
    (rankChild : Nat → Nat → Option Nat) (original : Nat) : Option Nat :=
  match signature with
  | .leaf profile feasible =>
      if feasible && predicate profile && decide (original = 0) then some 0 else none
  | .step _ branches => rankBranches values rankChild (branches.map (fun branch => branch.2.map Prod.snd)) original

theorem rankProduct_exact (families : Nat → Expr) (children : List Nat) (original : Nat) :
    rankProduct (fun child => metrics (families child)) (fun child => rankOf (families child)) children original =
      rankOf (products (children.map families)) original := by
  induction children generalizing original with
  | nil => cases original <;> rfl
  | cons child rest ih =>
      simp only [rankProduct,List.map_cons,products,rankOf,ih]
      have tail : product (rest.map (fun child => metrics (families child))) =
          metrics (products (rest.map families)) := by
        simpa only [List.map_map,Function.comp_def] using product_exact (rest.map families)
      rw [tail]
      rfl

theorem rankBranches_exact (families : Nat → Expr) (branches : List (List Nat)) (original : Nat) :
    rankBranches (fun child => metrics (families child)) (fun child => rankOf (families child)) branches original =
      rankOf (choices (branches.map (fun children => products (children.map families)))) original := by
  induction branches generalizing original with
  | nil => rfl
  | cons children rest ih =>
      have head : product (children.map (fun child => metrics (families child))) =
          metrics (products (children.map families)) := by
        simpa only [List.map_map,Function.comp_def] using product_exact (children.map families)
      simp only [rankBranches]
      rw [head]
      simp only [List.map_cons,choices,rankOf,rankProduct_exact,ih]
      rfl

theorem rankSignature_exact {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (families : Nat → Expr) (original : Nat) :
    rankSignature predicate signature (fun child => metrics (families child))
      (fun child => rankOf (families child)) original =
    rankOf (expression predicate signature families) original := by
  cases signature with
  | leaf profile feasible => rfl
  | step dimensions branches =>
      simp only [rankSignature,rankBranches_exact,expression,List.map_map,Function.comp_def]

theorem selectProduct_partial (values : Nat → Summary) (first second : Nat → Nat → Option Nat)
    (children : List Nat)
    (agrees : ∀ child, child ∈ children → ∀ input output,
      first child input = some output → second child input = some output)
    (input output : Nat) (found : selectProduct values first children input = some output) :
    selectProduct values second children input = some output := by
  induction children generalizing input output with
  | nil => exact found
  | cons child rest ih =>
      simp only [selectProduct] at found ⊢
      cases head : first child (input / (product (rest.map values)).qualified) with
      | none => simp [head] at found
      | some headRank =>
          cases tail : selectProduct values first rest (input % (product (rest.map values)).qualified) with
          | none => simp [head,tail] at found
          | some tailRank =>
              rw [agrees child (by simp) _ _ head,
                ih (fun child member => agrees child (by simp [member])) _ _ tail]
              simpa only [head,tail] using found

theorem selectBranches_partial (values : Nat → Summary) (first second : Nat → Nat → Option Nat)
    (branches : List (List Nat))
    (agrees : ∀ children, children ∈ branches → ∀ child, child ∈ children → ∀ input output,
      first child input = some output → second child input = some output)
    (input output : Nat) (found : selectBranches values first branches input = some output) :
    selectBranches values second branches input = some output := by
  induction branches generalizing input output with
  | nil => exact found
  | cons children rest ih =>
      simp only [selectBranches] at found ⊢
      split at found
      · rename_i inside
        rw [if_pos inside]
        exact selectProduct_partial values first second children (agrees children (by simp)) _ _ found
      · rename_i outside
        rw [if_neg outside]
        cases tail : selectBranches values first rest (input - (product (children.map values)).qualified) with
        | none => simp [tail] at found
        | some tailRank =>
            rw [ih (fun child member => agrees child (by simp [member])) _ _ tail]
            simpa only [tail] using found

theorem rankProduct_partial (values : Nat → Summary) (first second : Nat → Nat → Option Nat)
    (children : List Nat)
    (agrees : ∀ child, child ∈ children → ∀ input output,
      first child input = some output → second child input = some output)
    (input output : Nat) (found : rankProduct values first children input = some output) :
    rankProduct values second children input = some output := by
  induction children generalizing input output with
  | nil => exact found
  | cons child rest ih =>
      simp only [rankProduct] at found ⊢
      cases head : first child (input / (product (rest.map values)).total) with
      | none => simp [head] at found
      | some headRank =>
          cases tail : rankProduct values first rest (input % (product (rest.map values)).total) with
          | none => simp [head,tail] at found
          | some tailRank =>
              rw [agrees child (by simp) _ _ head,
                ih (fun child member => agrees child (by simp [member])) _ _ tail]
              simpa only [head,tail] using found

theorem rankBranches_partial (values : Nat → Summary) (first second : Nat → Nat → Option Nat)
    (branches : List (List Nat))
    (agrees : ∀ children, children ∈ branches → ∀ child, child ∈ children → ∀ input output,
      first child input = some output → second child input = some output)
    (input output : Nat) (found : rankBranches values first branches input = some output) :
    rankBranches values second branches input = some output := by
  induction branches generalizing input output with
  | nil => exact found
  | cons children rest ih =>
      simp only [rankBranches] at found ⊢
      split at found
      · rename_i inside
        rw [if_pos inside]
        exact rankProduct_partial values first second children (agrees children (by simp)) _ _ found
      · rename_i outside
        rw [if_neg outside]
        cases tail : rankBranches values first rest (input - (product (children.map values)).total) with
        | none => simp [tail] at found
        | some tailRank =>
            rw [ih (fun child member => agrees child (by simp [member])) _ _ tail]
            simpa only [tail] using found

theorem selectSignature_sound {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (families : Nat → Expr)
    (choose : Nat → Nat → Option Nat)
    (sound : ∀ child, child ∈ IncrementalPolicy.dependencies signature → ∀ input output,
      choose child input = some output → select (families child) input = some output)
    (input output : Nat)
    (found : selectSignature predicate signature (fun child => metrics (families child)) choose input = some output) :
    select (expression predicate signature families) input = some output := by
  rw [← selectSignature_exact]
  cases signature with
  | leaf profile feasible => exact found
  | step dimensions branches =>
      apply selectBranches_partial _ choose _ _ ?_ input output found
      intro children member child listed
      obtain ⟨branch,inBranches,equal⟩ := List.mem_map.mp member
      subst children
      exact sound child (List.mem_flatMap.mpr ⟨branch,inBranches,listed⟩)

theorem rankSignature_sound {A O : Type} (predicate : List Nat → Bool)
    (signature : IncrementalPolicy.Signature A O) (families : Nat → Expr)
    (rankChild : Nat → Nat → Option Nat)
    (sound : ∀ child, child ∈ IncrementalPolicy.dependencies signature → ∀ input output,
      rankChild child input = some output → rankOf (families child) input = some output)
    (input output : Nat)
    (found : rankSignature predicate signature (fun child => metrics (families child)) rankChild input = some output) :
    rankOf (expression predicate signature families) input = some output := by
  rw [← rankSignature_exact]
  cases signature with
  | leaf profile feasible => exact found
  | step dimensions branches =>
      apply rankBranches_partial _ rankChild _ _ ?_ input output found
      intro children member child listed
      obtain ⟨branch,inBranches,equal⟩ := List.mem_map.mp member
      subst children
      exact sound child (List.mem_flatMap.mpr ⟨branch,inBranches,listed⟩)

def familyAt {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (index : Nat) : Expr :=
  (expansions predicate signatures)[index]?.getD .empty

def Earlier {A O : Type} (signatures : List (IncrementalPolicy.Signature A O)) : Prop :=
  ∀ index signature, signatures[index]? = some signature →
    ∀ child, child ∈ IncrementalPolicy.dependencies signature → child < index

theorem familyAt_step {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (earlier : Earlier signatures)
    (index : Nat) (signature : IncrementalPolicy.Signature A O) (found : signatures[index]? = some signature) :
    familyAt predicate signatures index = expression predicate signature (familyAt predicate signatures) := by
  simp only [familyAt,expansions_at predicate signatures index signature found (earlier index signature found),
    Option.getD_some]
  rfl

structure RankedCell {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) where
  index : Nat
  original : Nat
  ordinal : Nat
  exact : rankOf (familyAt predicate signatures index) original = some ordinal

def verifiedLookup {A O : Type} {predicate : List Nat → Bool}
    {signatures : List (IncrementalPolicy.Signature A O)} :
    List (RankedCell predicate signatures) → Nat → Nat → Option Nat
  | [],_,_ => none
  | entry :: rest,index,original =>
      if entry.index = index ∧ entry.original = original then some entry.ordinal
      else verifiedLookup rest index original

theorem verifiedLookup_sound {A O : Type} {predicate : List Nat → Bool}
    {signatures : List (IncrementalPolicy.Signature A O)}
    (entries : List (RankedCell predicate signatures)) (index original ordinal : Nat)
    (found : verifiedLookup entries index original = some ordinal) :
    rankOf (familyAt predicate signatures index) original = some ordinal := by
  induction entries with
  | nil => simp [verifiedLookup] at found
  | cons entry rest ih =>
      simp only [verifiedLookup] at found
      split at found
      · rename_i same
        have value : entry.ordinal = ordinal := Option.some.inj found
        simpa only [same.1,same.2,value] using entry.exact
      · exact ih found

theorem cached_full_rank {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (cached : Array Summary)
    (countsExact : cached = counts predicate signatures) (index original : Nat)
    (full : (cached[index]?.getD ⟨0,0⟩).qualified = (cached[index]?.getD ⟨0,0⟩).total)
    (bounded : original < (cached[index]?.getD ⟨0,0⟩).total) :
    rankOf (familyAt predicate signatures index) original = some original := by
  rw [countsExact,count_at] at full bounded
  exact rankOf_all_qualified _ full original bounded

theorem cached_rank_sound {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (cached : Array Summary)
    (countsExact : cached = counts predicate signatures) (earlier : Earlier signatures)
    (entries : List (RankedCell predicate signatures)) (index original ordinal : Nat)
    (signature : IncrementalPolicy.Signature A O) (found : signatures[index]? = some signature)
    (checked : rankSignature predicate signature (fun child => cached[child]?.getD ⟨0,0⟩)
      (verifiedLookup entries) original = some ordinal) :
    rankOf (familyAt predicate signatures index) original = some ordinal := by
  have cache : (fun child => cached[child]?.getD ⟨0,0⟩) =
      (fun child => metrics (familyAt predicate signatures child)) := by
    funext child
    rw [countsExact,count_at]
    rfl
  rw [cache] at checked
  rw [familyAt_step predicate signatures earlier index signature found]
  exact rankSignature_sound predicate signature (familyAt predicate signatures) (verifiedLookup entries)
    (fun child _ input output accepted => verifiedLookup_sound entries child input output accepted)
    original ordinal checked

/-- A supplied memo cell is checked against exact cached counts and previously
    certified child cells. Missing cells cannot establish an accepted rank. -/
def certifyCell {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (cached : Array Summary)
    (countsExact : cached = counts predicate signatures) (earlier : Earlier signatures)
    (entries : List (RankedCell predicate signatures)) (index original ordinal : Nat) :
    Except String (RankedCell predicate signatures) :=
  if full : (cached[index]?.getD ⟨0,0⟩).qualified = (cached[index]?.getD ⟨0,0⟩).total then
    if bounded : original < (cached[index]?.getD ⟨0,0⟩).total then
      if same : original = ordinal then
        .ok ⟨index,original,ordinal,by
          simpa only [same] using cached_full_rank predicate signatures cached countsExact index original full bounded⟩
      else .error "full-family rank certificate changed the original ordinal"
    else .error "rank certificate is outside the original policy domain"
  else
    match found : signatures[index]? with
    | none => .error "rank certificate references a missing source node"
    | some signature =>
        if checked : rankSignature predicate signature (fun child => cached[child]?.getD ⟨0,0⟩)
            (verifiedLookup entries) original = some ordinal then
          .ok ⟨index,original,ordinal,
            cached_rank_sound predicate signatures cached countsExact earlier entries index original ordinal signature found checked⟩
        else .error "rank certificate disagrees with the checked local recurrence"

def certifyCells {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (cached : Array Summary)
    (countsExact : cached = counts predicate signatures) (earlier : Earlier signatures) :
    List ((Nat × Nat) × Option Nat) → List (RankedCell predicate signatures) →
      Except String (List (RankedCell predicate signatures))
  | [],entries => .ok entries
  | ((_,_),none) :: rest,entries => certifyCells predicate signatures cached countsExact earlier rest entries
  | ((index,original),some ordinal) :: rest,entries => do
      let entry ← certifyCell predicate signatures cached countsExact earlier entries index original ordinal
      certifyCells predicate signatures cached countsExact earlier rest (entry :: entries)

structure RankCertificate {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (index original ordinal : Nat) : Type where
  selected : select (familyAt predicate signatures index) ordinal = some original

/-- Runtime proof construction validates the actual memo transcript. The
    certificate contains the exact original identity, not merely equal cost. -/
def certifyRank {A O : Type} (predicate : List Nat → Bool)
    (signatures : List (IncrementalPolicy.Signature A O)) (cached : Array Summary)
    (countsExact : cached = counts predicate signatures) (earlier : Earlier signatures)
    (index original ordinal : Nat) (memo : List ((Nat × Nat) × Option Nat)) :
    Except String (RankCertificate predicate signatures index original ordinal) := do
  let entries ← certifyCells predicate signatures cached countsExact earlier memo.reverse []
  if checked : verifiedLookup entries index original = some ordinal then
    return ⟨select_rankOf _ original ordinal (verifiedLookup_sound entries index original ordinal checked)⟩
  else throw "rank certificate does not establish the requested original identity"

def minimum : Option Nat → Option Nat → Option Nat
  | none,right => right
  | left,none => left
  | some left,some right => some (min left right)

def maximum : Option Nat → Option Nat → Option Nat
  | some left,some right => some (max left right)
  | _,_ => none

def minimumAll : List (Option Nat) → Option Nat
  | [] => none
  | first :: rest => minimum first (minimumAll rest)

def maximumAll : List (Option Nat) → Option Nat
  | [] => some 0
  | first :: rest => maximum first (maximumAll rest)

/-- Correlated terminal scalarization precedes the adversarial maximum. -/
def score {A O : Type} (predicate : List Nat → Bool) (terminalScore : List Nat → Nat)
    (signature : IncrementalPolicy.Signature A O) (values : Nat → Option Nat) : Option Nat :=
  match signature with
  | .leaf profile feasible => if feasible && predicate profile then some (terminalScore profile) else none
  | .step _ branches =>
      minimumAll (branches.map (fun branch => maximumAll (branch.2.map (fun child => values child.2))))

def scores {A O : Type} (predicate : List Nat → Bool) (terminalScore : List Nat → Nat)
    (signatures : List (IncrementalPolicy.Signature A O)) : Array (Option Nat) :=
  fold (score predicate terminalScore) none signatures #[]


def bitLengthTail : Nat → Nat → Nat → Nat
  | 0,_,acc => acc
  | fuel+1,value,acc =>
      if value = 0 then acc else bitLengthTail fuel (value / 2) (acc+1)

theorem bitLengthTail_exact (fuel value acc : Nat) (enough : value ≤ fuel) :
    bitLengthTail fuel value acc = acc + (if value = 0 then 0 else value.log2+1) := by
  induction fuel generalizing value acc with
  | zero =>
      have equal : value = 0 := by omega
      simp [equal,bitLengthTail]
  | succ fuel ih =>
      by_cases zero : value = 0
      · simp [zero,bitLengthTail]
      · have smaller : value / 2 ≤ fuel := by
          have := Nat.div_lt_self (by omega : 0 < value) (by decide : 1 < 2)
          omega
        simp only [bitLengthTail,zero,if_false]
        rw [ih _ _ smaller]
        by_cases small : value < 2
        · have equal : value = 1 := by omega
          simp [equal,Nat.log2]
        · have pos : value / 2 ≠ 0 := by omega
          have recurrence : value.log2 = (value / 2).log2+1 := by
            rw [Nat.log2]
            simp only [show value ≥ 2 by omega,if_true]
          simp only [pos,if_false]
          rw [recurrence]
          omega

def bitLengthSmall (value : Nat) : Nat := bitLengthTail value value 0

theorem bitLengthSmall_exact (value : Nat) :
    bitLengthSmall value = if value = 0 then 0 else value.log2+1 := by
  simpa only [bitLengthSmall,Nat.zero_add] using bitLengthTail_exact value value 0 (Nat.le_refl _)

theorem log2_div_power (value width : Nat) (large : 2^width ≤ value) :
    value.log2 = (value / 2^width).log2 + width := by
  have positive : 0 < 2^width := Nat.two_pow_pos width
  have nonzero : value ≠ 0 := by omega
  have quotient : value / 2^width ≠ 0 := by
    have : 1 ≤ value / 2^width := (Nat.le_div_iff_mul_le positive).2 (by simpa using large)
    omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.log2_lt nonzero).2
    simp only [Nat.succ_eq_add_one]
    rw [show (value / 2^width).log2 + width + 1 = ((value / 2^width).log2+1) + width by omega,
      Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul positive).1 (Nat.lt_log2_self (n := value / 2^width))
  · apply (Nat.le_log2 nonzero).2
    rw [Nat.pow_add]
    exact (Nat.le_div_iff_mul_le positive).1 (Nat.log2_self_le quotient)

def bitChunkBase : Nat := 18446744073709551616

theorem bitChunkBase_exact : bitChunkBase = 2^64 := by decide +kernel

def bitLengthChunks : Nat → Nat → Nat → Nat
  | 0,value,acc => acc + bitLengthSmall value
  | fuel+1,value,acc =>
      if value ≥ bitChunkBase then
        bitLengthChunks fuel (value / bitChunkBase) (acc+64)
      else acc + bitLengthSmall value

theorem bitLengthChunks_exact (fuel value acc : Nat) :
    bitLengthChunks fuel value acc = acc + (if value = 0 then 0 else value.log2+1) := by
  induction fuel generalizing value acc with
  | zero => simp only [bitLengthChunks,bitLengthSmall_exact]
  | succ fuel ih =>
      simp only [bitLengthChunks]
      split
      · next large =>
          rw [ih]
          have base : 0 < bitChunkBase := by decide +kernel
          have nonzero : value ≠ 0 := by omega
          have quotient : value / bitChunkBase ≠ 0 := by
            have : 1 ≤ value / bitChunkBase := (Nat.le_div_iff_mul_le base).2 (by simpa using large)
            omega
          have shifted := log2_div_power value 64 (by simpa only [← bitChunkBase_exact] using large)
          simp only [quotient,nonzero,if_false]
          rw [← bitChunkBase_exact] at shifted
          omega
      · simp only [bitLengthSmall_exact]

/-- Exact binary width with 64-bit division chunks and a short terminal loop.
    Every recursive call has structural fuel; all exhaustion paths remain exact. -/
def bitLength (value : Nat) : Nat := bitLengthChunks value value 0

theorem bitLength_exact (value : Nat) :
    bitLength value = if value = 0 then 0 else value.log2+1 := by
  simpa only [bitLength,Nat.zero_add] using bitLengthChunks_exact value value 0

theorem bitLength_le_iff (value limit : Nat) : bitLength value ≤ limit ↔ value < 2^limit := by
  rw [bitLength_exact]
  by_cases zero : value = 0
  · subst value
    simp [Nat.two_pow_pos]
  · simp only [zero,if_false]
    rw [← Nat.log2_lt zero]
    omega

theorem bitLength_zero_control : bitLength 0 = 0 := by decide +kernel
theorem bitLength_one_control : bitLength 1 = 1 := by decide +kernel
theorem bitLength_small_control : bitLength 65536 = 17 := by decide +kernel
theorem bitLength_chunk_control : bitLength 18446744073709551616 = 65 := by decide +kernel
theorem bitLength_double_chunk_control : bitLength 340282366920938463463374607431768211455 = 128 := by decide +kernel

end SymbolicDAG
