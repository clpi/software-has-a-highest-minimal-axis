import SystemRefutation
import RefutationExtraction

namespace IncrementalSystem
open FiniteSystem

structure Problem where
  costMode : Bool
  before : Model
  after : Model
  deriving DecidableEq, Repr

def Problem.solution (problem : Problem) : List Pair :=
  solve problem.costMode problem.before problem.after

def Problem.carrier (problem : Problem) : List Pair :=
  FiniteSystem.universe problem.before problem.after

def Problem.roots (problem : Problem) : List Pair :=
  SystemRefutation.roots problem.before problem.after

def Problem.rules (problem : Problem) : List (List Pair × Pair) :=
  SystemRefutation.rules problem.costMode problem.before problem.after

def Problem.seed (problem : Problem) : List Pair :=
  FiniteSystem.seed problem.before problem.after

def Problem.graph (problem : Problem) : HypergraphIncremental.Hypergraph Pair :=
  SystemRefutation.graph problem.costMode problem.before problem.after

def WellFormed (problem : Problem) : Prop :=
  ValidInput problem.before ∧ ValidInput problem.after

def valid (problem : Problem) : Bool :=
  validInput problem.before && validInput problem.after

theorem valid_exact (problem : Problem) : valid problem = true ↔ WellFormed problem := by
  simp [valid, WellFormed, validInput_exact]

structure State where
  problem : Problem
  relation : List Pair
  wellFormed : WellFormed problem
  correct : relation = problem.solution

structure Work where
  problemComparisons : Nat := 0
  deltaMembershipTests : Nat := 0
  dependencyRowTests : Nat := 0
  pairChecks : Nat := 0
  rounds : Nat := 0
  deriving DecidableEq, Repr

structure Update where
  state : State
  affected : List Pair
  retained : List Pair
  work : Work

def difference [DecidableEq A] (left right : List A) : List A :=
  left.filter fun item => !right.contains item

def symmetric [DecidableEq A] (left right : List A) : List A :=
  difference left right ++ difference right left

theorem difference_exact [DecidableEq A] (left right : List A) (item : A) :
    item ∈ difference left right ↔ item ∈ left ∧ item ∉ right := by
  simp [difference]

theorem symmetric_exact [DecidableEq A] (left right : List A) (item : A) :
    item ∈ symmetric left right ↔
      (item ∈ left ∧ item ∉ right) ∨ (item ∈ right ∧ item ∉ left) := by
  simp [symmetric, difference_exact]

theorem symmetric_changed [DecidableEq A] (left right : List A) (item : A)
    (changed : ¬ (item ∈ left ↔ item ∈ right)) : item ∈ symmetric left right := by
  apply (symmetric_exact left right item).mpr
  by_cases inLeft : item ∈ left
  · exact Or.inl ⟨inLeft, fun inRight => changed ⟨fun _ => inRight, fun _ => inLeft⟩⟩
  · right
    refine ⟨?_, inLeft⟩
    by_cases inRight : item ∈ right
    · exact inRight
    · exact False.elim (changed ⟨fun h => False.elim (inLeft h), fun h => False.elim (inRight h)⟩)

theorem symmetric_unchanged [DecidableEq A] (left right : List A) (item : A)
    (outside : item ∉ symmetric left right) : item ∈ left ↔ item ∈ right := by
  constructor
  · intro member
    by_cases present : item ∈ right
    · exact present
    · exact False.elim (outside ((symmetric_exact left right item).mpr (Or.inl ⟨member,present⟩)))
  · intro member
    by_cases present : item ∈ left
    · exact present
    · exact False.elim (outside ((symmetric_exact left right item).mpr (Or.inr ⟨member,present⟩)))

theorem symmetric_self [DecidableEq A] (items : List A) : symmetric items items = [] := by
  simp [symmetric, difference]

def pool (previous next : Problem) : List Pair :=
  previous.carrier ++ next.carrier

def delta (previous next : Problem) : List Pair :=
  symmetric previous.carrier next.carrier ++ symmetric previous.roots next.roots ++
    (symmetric previous.rules next.rules).map Prod.snd

def dependencies (previous next : Problem) : List (List Pair × Pair) :=
  (previous.rules ++ next.rules).flatMap fun row =>
    row.1.map fun premise => ([premise], row.2)

def deltaTests (previous next : Problem) : Nat :=
  previous.carrier.length + next.carrier.length +
  previous.roots.length + next.roots.length +
  previous.rules.length + next.rules.length

theorem pool_exact (previous next : Problem) (pair : Pair) :
    pair ∈ pool previous next ↔ pair ∈ previous.carrier ∨ pair ∈ next.carrier := by
  simp [pool]

theorem roots_bounded (problem : Problem) (pair : Pair) (member : pair ∈ problem.roots) :
    pair ∈ problem.carrier :=
  SystemRefutation.roots_bounded problem.before problem.after pair member

theorem heads_bounded (problem : Problem) (premises : List Pair) (pair : Pair)
    (member : (premises,pair) ∈ problem.rules) : pair ∈ problem.carrier :=
  SystemRefutation.heads_bounded problem.costMode problem.before problem.after premises pair member

theorem delta_bounded (previous next : Problem) (pair : Pair)
    (member : pair ∈ delta previous next) : pair ∈ pool previous next := by
  apply (pool_exact previous next pair).mpr
  simp only [delta, List.mem_append, List.mem_map] at member
  rcases member with (carrier | root) | ⟨row, present, same⟩
  · rcases (symmetric_exact _ _ pair).mp carrier with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rcases (symmetric_exact _ _ pair).mp root with h | h
    · exact Or.inl (roots_bounded previous pair h.1)
    · exact Or.inr (roots_bounded next pair h.1)
  · subst pair
    rcases (symmetric_exact _ _ row).mp present with h | h
    · exact Or.inl (heads_bounded previous row.1 row.2 h.1)
    · exact Or.inr (heads_bounded next row.1 row.2 h.1)

theorem dependencies_exact (previous next : Problem) (premises : List Pair) (head : Pair) :
    (premises,head) ∈ dependencies previous next ↔
      ∃ source, premises = [source] ∧
        (HypergraphIncremental.dependency previous.graph source head ∨
         HypergraphIncremental.dependency next.graph source head) := by
  simp only [dependencies, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨ps,a⟩,rule,p,present,equal⟩
    have same : [p] = premises ∧ a = head := Prod.mk.inj equal
    rcases same with ⟨rfl,rfl⟩
    refine ⟨p,rfl,?_⟩
    rcases List.mem_append.mp rule with old | fresh
    · exact Or.inl ⟨ps,old,present⟩
    · exact Or.inr ⟨ps,fresh,present⟩
  · rintro ⟨p,rfl,dependency⟩
    rcases dependency with ⟨ps,rule,present⟩ | ⟨ps,rule,present⟩
    · exact ⟨(ps,head),List.mem_append_left _ rule,p,present,rfl⟩
    · exact ⟨(ps,head),List.mem_append_right _ rule,p,present,rfl⟩

theorem dependencies_bounded (previous next : Problem) (premises : List Pair) (pair : Pair)
    (member : (premises,pair) ∈ dependencies previous next) : pair ∈ pool previous next := by
  obtain ⟨p,_,relation⟩ := (dependencies_exact previous next premises pair).mp member
  apply (pool_exact previous next pair).mpr
  rcases relation with ⟨ps,rule,_⟩ | ⟨ps,rule,_⟩
  · exact Or.inl (heads_bounded previous ps pair rule)
  · exact Or.inr (heads_bounded next ps pair rule)

theorem delta_self (problem : Problem) : delta problem problem = [] := by
  simp [delta, symmetric_self]

def keep (problem : Problem) (affected relation : List Pair) (pair : Pair) : Bool :=
  if affected.contains pair then
    compatible problem.costMode problem.before problem.after relation pair
  else true

def prune (problem : Problem) (affected relation : List Pair) : List Pair :=
  relation.filter (keep problem affected relation)

def measured (problem : Problem) (affected relation : List Pair) :
    List Pair → List Pair × Nat
  | [] => ([],0)
  | pair :: rest =>
    let tail := measured problem affected relation rest
    if affected.contains pair then
      if compatible problem.costMode problem.before problem.after relation pair then
        (pair :: tail.1, tail.2 + 1)
      else (tail.1, tail.2 + 1)
    else (pair :: tail.1, tail.2)

theorem measured_relation (problem : Problem) (affected relation items : List Pair) :
    (measured problem affected relation items).1 =
      items.filter (keep problem affected relation) := by
  induction items with
  | nil => rfl
  | cons pair rest ih =>
    cases ha : affected.contains pair <;>
      cases hc : compatible problem.costMode problem.before problem.after relation pair <;>
      simp only [measured, keep, List.filter_cons, ha, hc, Bool.false_eq_true, if_false, if_true, ih]

theorem measured_checks (problem : Problem) (affected relation items : List Pair) :
    (measured problem affected relation items).2 =
      (items.filter affected.contains).length := by
  induction items with
  | nil => rfl
  | cons pair rest ih =>
    simp only [measured, List.filter_cons]
    split
    · split <;> simp_all
    · simp_all

theorem measured_bound (problem : Problem) (affected relation items : List Pair) :
    (measured problem affected relation items).2 ≤ items.length := by
  rw [measured_checks]
  exact List.length_filter_le _ _

theorem prune_exact (problem : Problem) (affected relation : List Pair) (pair : Pair) :
    pair ∈ prune problem affected relation ↔
      pair ∈ relation ∧
        (pair ∈ affected → compatible problem.costMode problem.before problem.after relation pair = true) := by
  simp [prune, keep]
  by_cases member : pair ∈ affected <;> simp [member]

theorem prune_subset (problem : Problem) (affected relation : List Pair)
    (pair : Pair) (member : pair ∈ prune problem affected relation) : pair ∈ relation :=
  (List.mem_filter.mp member).1

theorem prune_shorter (problem : Problem) (affected relation : List Pair)
    (changed : prune problem affected relation ≠ relation) :
    (prune problem affected relation).length < relation.length := by
  have bound := List.length_filter_le (keep problem affected relation) relation
  by_cases strict : (prune problem affected relation).length < relation.length
  · exact strict
  · have equal : (prune problem affected relation).length = relation.length := by
      dsimp [prune] at *
      omega
    exact False.elim (changed (List.filter_eq_self.mpr
      (List.length_filter_eq_length_iff.mp equal)))

def trim (problem : Problem) (affected : List Pair) : Nat → List Pair → List Pair
  | 0, relation => relation
  | fuel + 1, relation =>
    let next := prune problem affected relation
    if next = relation then relation else trim problem affected fuel next

theorem trim_subset (problem : Problem) (affected : List Pair) (fuel : Nat)
    (relation : List Pair) (pair : Pair)
    (member : pair ∈ trim problem affected fuel relation) : pair ∈ relation := by
  induction fuel generalizing relation with
  | zero => exact member
  | succ fuel ih =>
    simp only [trim] at member
    split at member
    · exact member
    · exact prune_subset problem affected relation pair (ih _ member)

theorem trim_fixed (problem : Problem) (affected : List Pair) (fuel : Nat)
    (relation : List Pair) (enough : relation.length ≤ fuel) :
    prune problem affected (trim problem affected fuel relation) =
      trim problem affected fuel relation := by
  induction fuel generalizing relation with
  | zero =>
    have empty : relation = [] := List.length_eq_zero_iff.mp (by omega)
    subst relation
    rfl
  | succ fuel ih =>
    simp only [trim]
    split
    · assumption
    · rename_i changed
      exact ih _ (by have shorter := prune_shorter problem affected relation changed; omega)

theorem prune_preserves (problem : Problem) (affected relation : List Pair)
    (included : ∀ pair, pair ∈ problem.solution → pair ∈ relation) :
    ∀ pair, pair ∈ problem.solution → pair ∈ prune problem affected relation := by
  intro pair member
  apply (prune_exact problem affected relation pair).mpr
  refine ⟨included pair member,fun _ => ?_⟩
  apply (compatible_exact problem.costMode problem.before problem.after relation pair.1 pair.2).mpr
  exact local_mono problem.costMode problem.before problem.after _ _
    (fun a b h => included (a,b) h) pair.1 pair.2
    ((solve_simulation problem.costMode problem.before problem.after).transition pair.1 pair.2 member)

theorem trim_preserves (problem : Problem) (affected : List Pair) (fuel : Nat)
    (relation : List Pair) (included : ∀ pair, pair ∈ problem.solution → pair ∈ relation) :
    ∀ pair, pair ∈ problem.solution → pair ∈ trim problem affected fuel relation := by
  induction fuel generalizing relation with
  | zero => exact included
  | succ fuel ih =>
    simp only [trim]
    split
    · exact included
    · exact ih _ (prune_preserves problem affected relation included)

structure Run where
  relation : List Pair
  pairChecks : Nat
  rounds : Nat
  deriving DecidableEq, Repr

def run (problem : Problem) (affected : List Pair) : Nat → List Pair → Run
  | 0, relation => ⟨relation,0,0⟩
  | fuel + 1, relation =>
    let pass := measured problem affected relation relation
    if pass.1 = relation then ⟨relation,pass.2,1⟩
    else
      let later := run problem affected fuel pass.1
      ⟨later.relation,pass.2 + later.pairChecks,1 + later.rounds⟩

theorem run_relation (problem : Problem) (affected : List Pair) (fuel : Nat)
    (relation : List Pair) :
    (run problem affected fuel relation).relation = trim problem affected fuel relation := by
  induction fuel generalizing relation with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, trim, measured_relation, prune]
    split <;> simp_all [prune]

theorem run_rounds (problem : Problem) (affected : List Pair) (fuel : Nat)
    (relation : List Pair) : (run problem affected fuel relation).rounds ≤ fuel := by
  induction fuel generalizing relation with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run]
    split
    · simp
    · have bound := ih (measured problem affected relation relation).1
      simp only
      omega

theorem run_pairChecks (problem : Problem) (affected : List Pair) (fuel : Nat)
    (relation : List Pair) :
    (run problem affected fuel relation).pairChecks ≤ fuel * relation.length := by
  induction fuel generalizing relation with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run]
    split
    · have bound := measured_bound problem affected relation relation
      simp only
      have product : relation.length ≤ (fuel + 1) * relation.length := by
        rw [Nat.add_mul]
        omega
      exact Nat.le_trans bound product
    · have bound := measured_bound problem affected relation relation
      have rec := ih (measured problem affected relation relation).1
      have length : (measured problem affected relation relation).1.length ≤ relation.length := by
        rw [measured_relation]
        exact List.length_filter_le _ _
      have product := Nat.mul_le_mul_left fuel length
      simp only
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem contains_self (items : List Pair) :
    items.filter items.contains = items := by
  apply List.filter_eq_self.mpr
  intro pair member
  exact List.contains_iff_mem.mpr member

theorem settle_canonical (problem : Problem) (fuel : Nat) (relation : List Pair) :
    relation.filter (settle problem.costMode problem.before problem.after fuel relation).contains =
      settle problem.costMode problem.before problem.after fuel relation := by
  induction fuel generalizing relation with
  | zero => exact contains_self relation
  | succ fuel ih =>
    simp only [settle]
    split
    · exact contains_self relation
    · let next := refine problem.costMode problem.before problem.after relation
      have canonical := ih next
      have same :
          relation.filter (settle problem.costMode problem.before problem.after fuel next).contains =
            next.filter (settle problem.costMode problem.before problem.after fuel next).contains := by
        dsimp [next, refine]
        rw [List.filter_filter]
        apply List.filter_congr
        intro pair _
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, Bool.and_eq_true]
        constructor
        · intro member
          exact ⟨member,(List.mem_filter.mp
            (settle_subset problem.costMode problem.before problem.after fuel next pair member)).2⟩
        · exact And.left
      exact same.trans canonical

theorem solution_canonical (problem : Problem) :
    problem.seed.filter problem.solution.contains = problem.solution :=
  settle_canonical problem problem.seed.length problem.seed

def dependencyRun (previous next : Problem) : RefutationExtraction.Result :=
  RefutationExtraction.saturate (pool previous next) (delta previous next)
    (dependencies previous next)

def affected (previous next : Problem) : List Pair := (dependencyRun previous next).known

theorem affected_exact (previous next : Problem) (pair : Pair) :
    pair ∈ affected previous next ↔
      Qualification.Derives (fun p => p ∈ delta previous next)
        (fun ps p => (ps,p) ∈ dependencies previous next) pair :=
  RefutationExtraction.saturate_exact _ _ _ (delta_bounded previous next)
    (dependencies_bounded previous next) pair

theorem delta_affected (previous next : Problem) (pair : Pair)
    (member : pair ∈ delta previous next) : pair ∈ affected previous next :=
  (affected_exact previous next pair).mpr (.root member)

theorem affected_downstream (previous next : Problem) (source target : Pair)
    (member : source ∈ affected previous next)
    (relation : HypergraphIncremental.dependency previous.graph source target ∨
      HypergraphIncremental.dependency next.graph source target) :
    target ∈ affected previous next := by
  apply (affected_exact previous next target).mpr
  apply Qualification.Derives.step (B := fun p => p ∈ delta previous next)
    (R := fun ps p => (ps,p) ∈ dependencies previous next)
    ((dependencies_exact previous next [source] target).mpr ⟨source,rfl,relation⟩)
  intro pair present
  have same : pair = source := List.mem_singleton.mp present
  subst pair
  exact (affected_exact previous next source).mp member

theorem canonical_affected (previous next : Problem) (pair : Pair)
    (changed : HypergraphIncremental.Affected previous.graph next.graph pair) :
    pair ∈ affected previous next := by
  induction changed with
  | @root pair changed =>
    apply delta_affected
    exact List.mem_append_left _ (List.mem_append_right _
      (symmetric_changed previous.roots next.roots pair changed))
  | @edge premises pair changed =>
    apply delta_affected
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(premises,pair),
      symmetric_changed previous.rules next.rules (premises,pair) changed,rfl⟩
  | @downstream source target _ relation ih =>
    exact affected_downstream previous next source target ih relation

theorem unaffected_carrier (previous next : Problem) (pair : Pair)
    (outside : pair ∉ affected previous next) :
    pair ∈ previous.carrier ↔ pair ∈ next.carrier := by
  apply symmetric_unchanged
  intro member
  exact outside (delta_affected previous next pair
    (List.mem_append_left _ (List.mem_append_left _ member)))

theorem outside_solution (previous next : Problem)
    (priorValid : WellFormed previous) (nextValid : WellFormed next) (pair : Pair)
    (outside : pair ∉ affected previous next) :
    pair ∈ previous.solution ↔ pair ∈ next.solution :=
  SystemRefutation.unaffected_acceptance_reused previous.costMode next.costMode
    previous.before previous.after next.before next.after
    priorValid.1 priorValid.2 nextValid.1 nextValid.2 pair
    (unaffected_carrier previous next pair outside)
    (fun changed => outside (canonical_affected previous next pair changed))

def reset (previous : State) (next : Problem) (region : List Pair) : List Pair :=
  next.seed.filter fun pair => region.contains pair || previous.relation.contains pair

theorem reset_exact (previous : State) (next : Problem) (region : List Pair) (pair : Pair) :
    pair ∈ reset previous next region ↔
      pair ∈ next.seed ∧ (pair ∈ region ∨ pair ∈ previous.relation) := by
  simp [reset]

theorem reset_contains_solution (previous : State) (next : Problem)
    (nextValid : WellFormed next) (pair : Pair) (member : pair ∈ next.solution) :
    pair ∈ reset previous next (affected previous.problem next) := by
  apply (reset_exact previous next _ pair).mpr
  refine ⟨(solve_simulation next.costMode next.before next.after).observable pair.1 pair.2 member,?_⟩
  by_cases inside : pair ∈ affected previous.problem next
  · exact Or.inl inside
  · right
    rw [previous.correct]
    exact (outside_solution previous.problem next previous.wellFormed nextValid pair inside).mpr member

theorem reset_outside (previous : State) (next : Problem)
    (nextValid : WellFormed next) (pair : Pair)
    (outside : pair ∉ affected previous.problem next)
    (member : pair ∈ reset previous next (affected previous.problem next)) :
    pair ∈ next.solution := by
  have kept := ((reset_exact previous next _ pair).mp member).2
  rcases kept with inside | prior
  · exact False.elim (outside inside)
  · apply (outside_solution previous.problem next previous.wellFormed nextValid pair outside).mp
    simpa only [previous.correct] using prior

theorem trim_exact (previous : State) (next : Problem) (nextValid : WellFormed next)
    (pair : Pair) :
    pair ∈ trim next (affected previous.problem next)
      (reset previous next (affected previous.problem next)).length
      (reset previous next (affected previous.problem next)) ↔ pair ∈ next.solution := by
  let region := affected previous.problem next
  let initial := reset previous next region
  let final := trim next region initial.length initial
  have included : ∀ p, p ∈ next.solution → p ∈ final :=
    trim_preserves next region initial.length initial (reset_contains_solution previous next nextValid)
  have fixed : prune next region final = final := trim_fixed next region _ _ (Nat.le_refl _)
  have simulation : Simulation next.costMode next.before next.after
      (fun a b => (a,b) ∈ final) := by
    constructor
    · intro a b member
      exact ((reset_exact previous next region (a,b)).mp
        (trim_subset next region initial.length initial (a,b) member)).1
    · intro a b member
      by_cases inside : (a,b) ∈ region
      · apply (compatible_exact next.costMode next.before next.after final a b).mp
        have retained : (a,b) ∈ prune next region final := by
          rw [fixed]
          exact member
        exact ((prune_exact next region final (a,b)).mp retained).2 inside
      · have solved := reset_outside previous next nextValid (a,b) inside
          (trim_subset next region initial.length initial (a,b) member)
        exact local_mono next.costMode next.before next.after _ _
          (fun x y h => included (x,y) h) a b
          ((solve_simulation next.costMode next.before next.after).transition a b solved)
  exact ⟨fun member => solve_greatest next.costMode next.before next.after _ simulation pair.1 pair.2 member,
    included pair⟩

def repairedRun (previous : State) (next : Problem) : Run :=
  let region := affected previous.problem next
  let initial := reset previous next region
  run next region initial.length initial

def repairedRelation (previous : State) (next : Problem) : List Pair :=
  next.seed.filter (repairedRun previous next).relation.contains

theorem repairedRelation_correct (previous : State) (next : Problem)
    (nextValid : WellFormed next) : repairedRelation previous next = next.solution := by
  calc
    repairedRelation previous next = next.seed.filter next.solution.contains := by
      apply List.filter_congr
      intro pair _
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, repairedRun, run_relation]
      exact trim_exact previous next nextValid pair
    _ = next.solution := solution_canonical next

def cold (problem : Problem) (wellFormed : WellFormed problem) : Update :=
  let evaluation := FiniteSystem.evaluate problem.costMode problem.before problem.after
  { state := ⟨problem, evaluation.relation, wellFormed,
      evaluate_relation problem.costMode problem.before problem.after⟩
    affected := problem.carrier
    retained := []
    work := { pairChecks := evaluation.pairChecks, rounds := evaluation.rounds } }

def coldChecked (problem : Problem) : Option Update :=
  if h : valid problem = true then some (cold problem ((valid_exact problem).mp h)) else none

def repairChanged (previous : State) (next : Problem) (wellFormed : WellFormed next) : Update :=
  let dependency := dependencyRun previous.problem next
  let region := dependency.known
  let initial := reset previous next region
  let evaluation := run next region initial.length initial
  { state := ⟨next, next.seed.filter evaluation.relation.contains,
      wellFormed, repairedRelation_correct previous next wellFormed⟩
    affected := region
    retained := next.carrier.filter fun pair => !region.contains pair
    work := ⟨1, deltaTests previous.problem next, dependency.rowTests,
      evaluation.pairChecks, evaluation.rounds⟩ }

def repair (previous : State) (next : Problem) (wellFormed : WellFormed next) : Update :=
  if same : previous.problem = next then
    { state := ⟨next, previous.relation, wellFormed,
        previous.correct.trans (congrArg Problem.solution same)⟩
      affected := []
      retained := next.carrier
      work := { problemComparisons := 1 } }
  else repairChanged previous next wellFormed

def repairChecked (previous : State) (next : Problem) : Option Update :=
  if h : valid next = true then some (repair previous next ((valid_exact next).mp h)) else none

theorem cold_correct (problem : Problem) (wellFormed : WellFormed problem) :
    (cold problem wellFormed).state.relation = problem.solution :=
  (cold problem wellFormed).state.correct

theorem repair_problem (previous : State) (next : Problem) (wellFormed : WellFormed next) :
    (repair previous next wellFormed).state.problem = next := by
  simp only [repair]
  split <;> rfl

theorem repair_correct (previous : State) (next : Problem) (wellFormed : WellFormed next) :
    (repair previous next wellFormed).state.relation = next.solution := by
  have correct := (repair previous next wellFormed).state.correct
  simpa only [repair_problem] using correct

theorem repair_noop_relation (previous : State) :
    (repair previous previous.problem previous.wellFormed).state.relation = previous.relation := by
  simp [repair]

theorem repair_noop_work (previous : State) :
    (repair previous previous.problem previous.wellFormed).work =
      { problemComparisons := 1 } := by
  simp [repair]

theorem repair_noop_affected (previous : State) :
    (repair previous previous.problem previous.wellFormed).affected = [] := by
  simp [repair]

theorem repair_noop_retained (previous : State) :
    (repair previous previous.problem previous.wellFormed).retained = previous.problem.carrier := by
  simp [repair]

theorem retained_exact (previous : State) (next : Problem) (wellFormed : WellFormed next)
    (pair : Pair) :
    pair ∈ (repair previous next wellFormed).retained ↔
      pair ∈ next.carrier ∧ pair ∉ (repair previous next wellFormed).affected := by
  simp only [repair]
  split <;> simp [repairChanged]

theorem retained_solution (previous : State) (next : Problem) (wellFormed : WellFormed next)
    (pair : Pair) (member : pair ∈ (repair previous next wellFormed).retained) :
    pair ∈ previous.relation ↔ pair ∈ (repair previous next wellFormed).state.relation := by
  rw [previous.correct, repair_correct]
  by_cases same : previous.problem = next
  · simp [same]
  · have outside : pair ∉ affected previous.problem next := by
      simpa [repair, same, repairChanged, affected] using
        ((retained_exact previous next wellFormed pair).mp member).2
    exact outside_solution previous.problem next previous.wellFormed wellFormed pair outside

theorem affected_confined (previous next : Problem) (region : Pair → Prop)
    (roots : ∀ pair, pair ∈ delta previous next → region pair)
    (closed : ∀ source target, region source →
      (HypergraphIncremental.dependency previous.graph source target ∨
       HypergraphIncremental.dependency next.graph source target) → region target) :
    ∀ pair, pair ∈ affected previous next → region pair := by
  intro pair member
  apply Qualification.least roots ?_ pair ((affected_exact previous next pair).mp member)
  intro premises head rule all
  obtain ⟨source,rfl,dependency⟩ := (dependencies_exact previous next premises head).mp rule
  exact closed source head (all source (by simp)) dependency

theorem isolated_reuse (previous : State) (next : Problem) (wellFormed : WellFormed next)
    (region : Pair → Prop)
    (roots : ∀ pair, pair ∈ delta previous.problem next → region pair)
    (closed : ∀ source target, region source →
      (HypergraphIncremental.dependency previous.problem.graph source target ∨
       HypergraphIncremental.dependency next.graph source target) → region target)
    (pair : Pair) (outside : ¬ region pair) :
    pair ∈ previous.relation ↔ pair ∈ (repair previous next wellFormed).state.relation := by
  rw [previous.correct, repair_correct]
  exact outside_solution previous.problem next previous.wellFormed wellFormed pair
    (fun member => outside (affected_confined previous.problem next region roots closed pair member))

theorem measured_untouched (problem : Problem) (affected relation items : List Pair)
    (outside : ∀ pair, pair ∈ items → pair ∉ affected) :
    measured problem affected relation items = (items,0) := by
  induction items with
  | nil => rfl
  | cons pair rest ih =>
    have head := outside pair (by simp)
    have tail := ih (fun p member => outside p (by simp [member]))
    simp [measured, head, tail]

theorem repair_comparisons (previous : State) (next : Problem) (wellFormed : WellFormed next) :
    (repair previous next wellFormed).work.problemComparisons = 1 := by
  simp only [repair]
  split <;> rfl

theorem repair_checks_bound (previous : State) (next : Problem) (wellFormed : WellFormed next) :
    (repair previous next wellFormed).work.pairChecks ≤ next.seed.length * next.seed.length := by
  simp only [repair]
  split
  · simp
  · change (run next (affected previous.problem next)
      (reset previous next (affected previous.problem next)).length
      (reset previous next (affected previous.problem next))).pairChecks ≤ _
    have checks := run_pairChecks next (affected previous.problem next)
      (reset previous next (affected previous.problem next)).length
      (reset previous next (affected previous.problem next))
    have length : (reset previous next (affected previous.problem next)).length ≤ next.seed.length :=
      List.length_filter_le _ _
    exact Nat.le_trans checks (Nat.mul_le_mul length length)

theorem coldChecked_correct (problem : Problem) (result : Update)
    (accepted : coldChecked problem = some result) :
    result.state.problem = problem ∧ result.state.relation = problem.solution := by
  unfold coldChecked at accepted
  split at accepted
  · cases Option.some.inj accepted
    exact ⟨rfl,cold_correct _ _⟩
  · contradiction

theorem repairChecked_correct (previous : State) (next : Problem) (result : Update)
    (accepted : repairChecked previous next = some result) :
    result.state.problem = next ∧ result.state.relation = next.solution := by
  unfold repairChecked at accepted
  split at accepted
  · cases Option.some.inj accepted
    exact ⟨repair_problem _ _ _,repair_correct _ _ _⟩
  · contradiction

theorem repair_canonical_hypergraph (previous : State) (next : Problem)
    (wellFormed : WellFormed next) (pair : Pair) :
    pair ∈ (repair previous next wellFormed).state.relation ↔
      pair ∈ next.carrier ∧ ¬ HypergraphIncremental.incremental previous.problem.graph next.graph pair := by
  rw [repair_correct, HypergraphIncremental.incremental_exact]
  exact SystemRefutation.solve_iff_not_derivable next.costMode next.before next.after
    wellFormed.1 wellFormed.2 pair

namespace Controls

def loop : Model := ⟨[0],[0],[⟨0,0,[1],0⟩]⟩
def dead : Model := ⟨[0],[0],[]⟩
def dear : Model := ⟨[0],[0],[⟨0,0,[2],0⟩]⟩
def absent : Problem := ⟨true,loop,dead⟩
def matching : Problem := ⟨true,loop,loop⟩
def independent : Model := ⟨[0,1,2],[0,0,0],[]⟩
def independentEdit : Model := ⟨[0,9,2],[0,0,0],[]⟩
def isolatedBefore : Problem := ⟨true,independent,independent⟩
def isolatedAfter : Problem := ⟨true,independent,independentEdit⟩

theorem absent_valid : WellFormed absent := (valid_exact absent).mp (by decide)
theorem matching_valid : WellFormed matching := (valid_exact matching).mp (by decide)
theorem isolated_before_valid : WellFormed isolatedBefore := (valid_exact isolatedBefore).mp (by decide)
theorem isolated_after_valid : WellFormed isolatedAfter := (valid_exact isolatedAfter).mp (by decide)

def absentState : State := (cold absent absent_valid).state
def matchingState : State := (cold matching matching_valid).state
def isolatedState : State := (cold isolatedBefore isolated_before_valid).state

theorem added_match_revokes_old_refutation :
    (repair absentState matching matching_valid).state.relation = [(0,0)] := by decide

theorem deleted_match_revokes_old_acceptance :
    (repair matchingState absent absent_valid).state.relation = [] := by decide

theorem isolated_root_edit_keeps_other_answers :
    (repair isolatedState isolatedAfter isolated_after_valid).state.relation = [(0,0),(2,2)] := by decide

theorem isolated_root_edit_region :
    (repair isolatedState isolatedAfter isolated_after_valid).affected = [(1,1)] := by decide

theorem isolated_root_edit_reuses_eight_dispositions :
    (repair isolatedState isolatedAfter isolated_after_valid).retained.length = 8 := by decide

theorem isolated_root_edit_needs_no_pair_checks :
    (repair isolatedState isolatedAfter isolated_after_valid).work.pairChecks = 0 := by decide

theorem unchanged_problem_has_no_repair_work :
    (repair matchingState matching matching_valid).work = ⟨1,0,0,0,0⟩ := by decide

def behavioral : Problem := ⟨false,loop,dear⟩
def resourceSensitive : Problem := ⟨true,loop,dear⟩
theorem behavioral_valid : WellFormed behavioral := (valid_exact behavioral).mp (by decide)
theorem resource_sensitive_valid : WellFormed resourceSensitive := (valid_exact resourceSensitive).mp (by decide)

theorem cost_mode_change_invalidates_match :
    (repair (cold behavioral behavioral_valid).state resourceSensitive resource_sensitive_valid).state.relation = [] := by decide

def larger : Problem := ⟨true,⟨[0,1],[0,0],[]⟩,⟨[0,1],[0,0],[]⟩⟩
def smaller : Problem := ⟨true,dead,dead⟩
theorem larger_valid : WellFormed larger := (valid_exact larger).mp (by decide)
theorem smaller_valid : WellFormed smaller := (valid_exact smaller).mp (by decide)

theorem state_growth_preserves_old_match_and_adds_new_match :
    (repair (cold smaller smaller_valid).state larger larger_valid).state.relation = [(0,0),(1,1)] := by decide

theorem state_shrink_removes_outside_pairs :
    (repair (cold larger larger_valid).state smaller smaller_valid).state.relation = [(0,0)] := by decide

end Controls

end IncrementalSystem
