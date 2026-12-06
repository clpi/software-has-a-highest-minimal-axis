import OptimalController
import GoalFrontier
import GuardedProgram
import FiniteSystem
import SystemSemantics

namespace PolicyTransport
open OptimalController

structure Adapter (M : Model P S A O) (N : Model Q T B U) where
  related : S → T → Prop
  action : S → T → A → B
  outcome : S → T → A → U → O
  action_legal : ∀ s t, related s t → ∀ a, a ∈ M.actions s →
    action s t a ∈ N.actions t
  outcome_legal : ∀ s t, related s t → ∀ a, a ∈ M.actions s →
    ∀ u, u ∈ N.outcomes t (action s t a) → outcome s t a u ∈ M.outcomes s a
  next_related : ∀ s t, related s t → ∀ a, a ∈ M.actions s →
    ∀ u, u ∈ N.outcomes t (action s t a) →
      related (M.next s a (outcome s t a u)) (N.next t (action s t a) u)

def Adapter.transport {M : Model P S A O} {N : Model Q T B U}
    (adapter : Adapter M N) : {n : Nat} → S → T → Policy A O n → Policy B U n
  | 0, _, _, .stop => .stop
  | _ + 1, s, t, .step a after =>
    .step (adapter.action s t a) (fun u =>
      adapter.transport (M.next s a (adapter.outcome s t a u))
        (N.next t (adapter.action s t a) u) (after (adapter.outcome s t a u)))

structure CostsLE {M : Model P S A O} {N : Model Q T B U}
    (adapter : Adapter M N) (p : P) (q : Q) : Prop where
  terminal : ∀ s t, adapter.related s t → N.terminal q t ≤ M.terminal p s
  step : ∀ s t, adapter.related s t → ∀ a, a ∈ M.actions s →
    ∀ u, u ∈ N.outcomes t (adapter.action s t a) →
      N.cost q t (adapter.action s t a) u ≤ M.cost p s a (adapter.outcome s t a u)

structure CostsEq {M : Model P S A O} {N : Model Q T B U}
    (adapter : Adapter M N) (p : P) (q : Q) : Prop where
  terminal : ∀ s t, adapter.related s t → N.terminal q t = M.terminal p s
  step : ∀ s t, adapter.related s t → ∀ a, a ∈ M.actions s →
    ∀ u, u ∈ N.outcomes t (adapter.action s t a) →
      N.cost q t (adapter.action s t a) u = M.cost p s a (adapter.outcome s t a u)

def OutcomeCoverage {M : Model P S A O} {N : Model Q T B U}
    (adapter : Adapter M N) : Prop :=
  ∀ s t, adapter.related s t → ∀ a, a ∈ M.actions s →
    ∀ o, o ∈ M.outcomes s a → ∃ u, u ∈ N.outcomes t (adapter.action s t a) ∧
      adapter.outcome s t a u = o

theorem costsEq_le {M : Model P S A O} {N : Model Q T B U}
    {adapter : Adapter M N} {p : P} {q : Q} (costs : CostsEq adapter p q) :
    CostsLE adapter p q :=
  ⟨fun s t h => Nat.le_of_eq (costs.terminal s t h),
   fun s t h a ha u hu => Nat.le_of_eq (costs.step s t h a ha u hu)⟩

theorem transport_admissible {M : Model P S A O} {N : Model Q T B U}
    (adapter : Adapter M N) (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy) :
    Admissible N t (adapter.transport s t policy) := by
  induction n generalizing s t with
  | zero => cases policy; trivial
  | succ n ih =>
    cases policy with
    | step a after =>
      refine ⟨adapter.action_legal s t related a valid.1,?_⟩
      intro u present
      exact ih _ _ (adapter.next_related s t related a valid.1 u present) _
        (valid.2 _ (adapter.outcome_legal s t related a valid.1 u present))

theorem maximum_le {X : Type} (items : List X) (f : X → Nat) (bound : Nat)
    (bounded : ∀ x, x ∈ items → f x ≤ bound) : maximum items f ≤ bound := by
  induction items with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    exact Nat.max_le.mpr ⟨bounded x (by simp), ih (fun y hy => bounded y (by simp [hy]))⟩

theorem transport_worst_le {M : Model P S A O} {N : Model Q T B U}
    (adapter : Adapter M N) (p : P) (q : Q) (costs : CostsLE adapter p q)
    (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy) :
    worst N q t (adapter.transport s t policy) ≤ worst M p s policy := by
  induction n generalizing s t with
  | zero => cases policy; exact costs.terminal s t related
  | succ n ih =>
    cases policy with
    | step a after =>
      apply maximum_le
      intro u present
      have source := adapter.outcome_legal s t related a valid.1 u present
      have next := adapter.next_related s t related a valid.1 u present
      have bound := ih _ _ next _ (valid.2 _ source)
      exact Nat.le_trans (Nat.add_le_add (costs.step s t related a valid.1 u present) bound)
        (maximum_upper (M.outcomes s a)
          (fun o => M.cost p s a o + worst M p (M.next s a o) (after o))
          (adapter.outcome s t a u) source)

theorem transport_worst_eq {M : Model P S A O} {N : Model Q T B U}
    (adapter : Adapter M N) (coverage : OutcomeCoverage adapter)
    (p : P) (q : Q) (costs : CostsEq adapter p q)
    (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy) :
    worst N q t (adapter.transport s t policy) = worst M p s policy := by
  apply Nat.le_antisymm (transport_worst_le adapter p q (costsEq_le costs) n s t related policy valid)
  induction n generalizing s t with
  | zero => cases policy; exact Nat.le_of_eq (costs.terminal s t related).symm
  | succ n ih =>
    cases policy with
    | step a after =>
      apply maximum_le
      intro o present
      obtain ⟨u,target,same⟩ := coverage s t related a valid.1 o present
      have source := adapter.outcome_legal s t related a valid.1 u target
      have next := adapter.next_related s t related a valid.1 u target
      have tail := ih _ _ next _ (valid.2 _ source)
      have stage := costs.step s t related a valid.1 u target
      have bound := Nat.add_le_add (Nat.le_of_eq stage.symm) tail
      rw [same] at bound
      have upper := maximum_upper (N.outcomes t (adapter.action s t a))
        (fun v => N.cost q t (adapter.action s t a) v +
          worst N q (N.next t (adapter.action s t a) v)
            (adapter.transport (M.next s a (adapter.outcome s t a v))
              (N.next t (adapter.action s t a) v) (after (adapter.outcome s t a v)))) u target
      dsimp only at upper
      rw [same] at upper
      exact Nat.le_trans bound upper

def identity (M : Model P S A O) : Adapter M M where
  related := Eq
  action := fun _ _ a => a
  outcome := fun _ _ _ o => o
  action_legal := by intro s t h a ha; subst t; exact ha
  outcome_legal := by intro s t h a _ o ho; subst t; exact ho
  next_related := by intro s t h a _ o _; subst t; rfl

theorem identity_transport (M : Model P S A O) (n : Nat) (s : S) (policy : Policy A O n) :
    (identity M).transport s s policy = policy := by
  induction n generalizing s with
  | zero => cases policy; rfl
  | succ n ih =>
    cases policy with
    | step a after =>
      simp only [Adapter.transport, identity]
      congr
      funext o
      exact ih _ _

theorem identity_coverage (M : Model P S A O) : OutcomeCoverage (identity M) := by
  intro s t same a _ o present
  subst t
  exact ⟨o,present,rfl⟩

theorem identity_costs (M : Model P S A O) (p : P) : CostsEq (identity M) p p := by
  constructor
  · intro s t same
    subst t
    rfl
  · intro s t same a _ o _
    subst t
    rfl

theorem transport_chain_admissible {M : Model P S A O} {N : Model Q T B U}
    {K : Model R V C W} (first : Adapter M N) (second : Adapter N K)
    (n : Nat) (s : S) (t : T) (v : V) (related : first.related s t)
    (relatedNext : second.related t v) (policy : Policy A O n) (valid : Admissible M s policy) :
    Admissible K v (second.transport t v (first.transport s t policy)) :=
  transport_admissible second n t v relatedNext _ (transport_admissible first n s t related policy valid)

theorem transport_chain_bound {M : Model P S A O} {N : Model Q T B U}
    {K : Model R V C W} (first : Adapter M N) (second : Adapter N K)
    (p : P) (q : Q) (r : R) (costs : CostsLE first p q) (costsNext : CostsLE second q r)
    (n : Nat) (s : S) (t : T) (v : V) (related : first.related s t)
    (relatedNext : second.related t v) (policy : Policy A O n) (valid : Admissible M s policy) :
    worst K r v (second.transport t v (first.transport s t policy)) ≤ worst M p s policy :=
  Nat.le_trans (transport_worst_le second q r costsNext n t v relatedNext _
    (transport_admissible first n s t related policy valid))
    (transport_worst_le first p q costs n s t related policy valid)

theorem value_le {M : Model P S A O} {N : Model Q T B U} [Inhabited A] [Inhabited B]
    (adapter : Adapter M N) (p : P) (q : Q) (costs : CostsLE adapter p q)
    (n : Nat) (s : S) (t : T) (related : adapter.related s t) :
    value N q n t ≤ value M p n s := by
  let policy := optimize M p n s
  have valid := optimize_admissible M p n s
  have targetValid := transport_admissible adapter n s t related policy valid
  have bound := transport_worst_le adapter p q costs n s t related policy valid
  rw [optimize_attains] at bound
  exact Nat.le_trans (value_optimal N q n t _ targetValid) bound

theorem parametric_value_le {M : Model P S A O} {N : Model Q T B U}
    [Inhabited A] [Inhabited B] (adapter : Adapter M N) (parameter : P → Q)
    (costs : ∀ p, CostsLE adapter p (parameter p))
    (n : Nat) (s : S) (t : T) (related : adapter.related s t) :
    ∀ p, value N (parameter p) n t ≤ value M p n s :=
  fun p => value_le adapter p (parameter p) (costs p) n s t related

structure TwoWay (M : Model P S A O) (N : Model Q T B U) where
  forward : Adapter M N
  backward : Adapter N M
  converse : ∀ s t, backward.related t s ↔ forward.related s t

theorem value_eq {M : Model P S A O} {N : Model Q T B U} [Inhabited A] [Inhabited B]
    (adapters : TwoWay M N) (p : P) (q : Q)
    (forward : CostsLE adapters.forward p q) (backward : CostsLE adapters.backward q p)
    (n : Nat) (s : S) (t : T) (related : adapters.forward.related s t) :
    value N q n t = value M p n s :=
  Nat.le_antisymm (value_le adapters.forward p q forward n s t related)
    (value_le adapters.backward q p backward n t s ((adapters.converse s t).mpr related))

theorem transported_optimum {M : Model P S A O} {N : Model Q T B U}
    [Inhabited A] [Inhabited B] (adapters : TwoWay M N) (p : P) (q : Q)
    (forward : CostsLE adapters.forward p q) (backward : CostsLE adapters.backward q p)
    (n : Nat) (s : S) (t : T) (related : adapters.forward.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy)
    (optimal : worst M p s policy = value M p n s) :
    worst N q t (adapters.forward.transport s t policy) = value N q n t := by
  apply Nat.le_antisymm
  · have bound := transport_worst_le adapters.forward p q forward n s t related policy valid
    rw [optimal, ← value_eq adapters p q forward backward n s t related] at bound
    exact bound
  · exact value_optimal N q n t _
      (transport_admissible adapters.forward n s t related policy valid)

def TerminalLE {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) : Prop :=
  ∀ axis s t, adapter.related s t → N.terminal axis t ≤ M.terminal axis s

def TerminalEq {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) : Prop :=
  ∀ axis s t, adapter.related s t → N.terminal axis t = M.terminal axis s

def GoalImplication {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (sourceGoal : S → Bool) (targetGoal : T → Bool) : Prop :=
  ∀ s t, adapter.related s t → sourceGoal s = true → targetGoal t = true

theorem transported_leaf {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy) (target : T)
    (member : target ∈ AdaptiveFrontier.policyLeaves N t (adapter.transport s t policy)) :
    ∃ source, source ∈ AdaptiveFrontier.policyLeaves M s policy ∧ adapter.related source target := by
  induction n generalizing s t target with
  | zero =>
    cases policy
    have same : target = t := List.mem_singleton.mp member
    subst target
    exact ⟨s,by simp [AdaptiveFrontier.policyLeaves],related⟩
  | succ n ih =>
    cases policy with
    | step a after =>
      obtain ⟨u,present,leaf⟩ := List.mem_flatMap.mp member
      have source := adapter.outcome_legal s t related a valid.1 u present
      obtain ⟨final,sourceLeaf,linked⟩ :=
        ih _ _ (adapter.next_related s t related a valid.1 u present) _
          (valid.2 _ source) target leaf
      exact ⟨final,List.mem_flatMap.mpr ⟨adapter.outcome s t a u,source,sourceLeaf⟩,linked⟩

theorem covered_leaf {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (coverage : OutcomeCoverage adapter)
    (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy) (source : S)
    (member : source ∈ AdaptiveFrontier.policyLeaves M s policy) :
    ∃ target, target ∈ AdaptiveFrontier.policyLeaves N t (adapter.transport s t policy) ∧
      adapter.related source target := by
  induction n generalizing s t source with
  | zero =>
    cases policy
    have same : source = s := List.mem_singleton.mp member
    subst source
    exact ⟨t,by simp [AdaptiveFrontier.policyLeaves,Adapter.transport],related⟩
  | succ n ih =>
    cases policy with
    | step a after =>
      obtain ⟨o,present,leaf⟩ := List.mem_flatMap.mp member
      obtain ⟨u,target,same⟩ := coverage s t related a valid.1 o present
      have linked := adapter.next_related s t related a valid.1 u target
      rw [same] at linked
      obtain ⟨final,targetLeaf,relation⟩ := ih _ _ linked _ (valid.2 o present) source leaf
      refine ⟨final,List.mem_flatMap.mpr ⟨u,target,?_⟩,relation⟩
      simpa only [same] using targetLeaf

def terminalValue (M : Model Nat S A O) (axis : Nat) {n : Nat} (state : S)
    (policy : Policy A O n) : Nat :=
  maximum (AdaptiveFrontier.policyLeaves M state policy) (M.terminal axis)

def policyProfile (M : Model Nat S A O) (dimensions : Nat) {n : Nat}
    (state : S) (policy : Policy A O n) : List Int :=
  (List.range dimensions).map (fun axis => (terminalValue M axis state policy : Int))

theorem terminal_transport_le {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (resources : TerminalLE adapter)
    (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy) (axis : Nat) :
    terminalValue N axis t (adapter.transport s t policy) ≤ terminalValue M axis s policy := by
  apply maximum_le
  intro target member
  obtain ⟨source,sourceMember,relation⟩ := transported_leaf adapter n s t related policy valid target member
  exact Nat.le_trans (resources axis source target relation)
    (maximum_upper _ (M.terminal axis) source sourceMember)

theorem terminal_transport_eq {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (coverage : OutcomeCoverage adapter)
    (resources : TerminalEq adapter) (n : Nat) (s : S) (t : T)
    (related : adapter.related s t) (policy : Policy A O n) (valid : Admissible M s policy)
    (axis : Nat) :
    terminalValue N axis t (adapter.transport s t policy) = terminalValue M axis s policy := by
  apply Nat.le_antisymm
  · exact terminal_transport_le adapter (fun i x y h => Nat.le_of_eq (resources i x y h))
      n s t related policy valid axis
  · apply maximum_le
    intro source member
    obtain ⟨target,targetMember,relation⟩ := covered_leaf adapter coverage n s t related policy valid source member
    exact Nat.le_trans (Nat.le_of_eq (resources axis source target relation).symm)
      (maximum_upper _ (N.terminal axis) target targetMember)

theorem profile_transport_eq {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (coverage : OutcomeCoverage adapter)
    (resources : TerminalEq adapter) (dimensions n : Nat) (s : S) (t : T)
    (related : adapter.related s t) (policy : Policy A O n) (valid : Admissible M s policy) :
    policyProfile N dimensions t (adapter.transport s t policy) = policyProfile M dimensions s policy := by
  apply List.map_congr_left
  intro axis _
  exact congrArg Int.ofNat (terminal_transport_eq adapter coverage resources n s t related policy valid axis)

theorem reify_profile {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (dimensions n : Nat) (state : S) (policy : Policy A O n) :
    AdaptiveFrontier.profile M dimensions n state (AdaptiveFrontier.reify M state policy) =
      policyProfile M dimensions state policy := by
  simp only [AdaptiveFrontier.profile,AdaptiveFrontier.cost,AdaptiveFrontier.reify_leaves,
    policyProfile,terminalValue]

theorem goal_transport {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : GoalImplication adapter sourceGoal targetGoal)
    (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy)
    (reaches : ∀ final, final ∈ AdaptiveFrontier.policyLeaves M s policy → sourceGoal final = true) :
    ∀ final, final ∈ AdaptiveFrontier.policyLeaves N t (adapter.transport s t policy) →
      targetGoal final = true := by
  intro target member
  obtain ⟨source,present,relation⟩ := transported_leaf adapter n s t related policy valid target member
  exact goals source target relation (reaches source present)

theorem goal_transport_iff {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (coverage : OutcomeCoverage adapter)
    (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : ∀ s t, adapter.related s t → targetGoal t = sourceGoal s)
    (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy) :
    (∀ final, final ∈ AdaptiveFrontier.policyLeaves N t (adapter.transport s t policy) → targetGoal final = true) ↔
      (∀ final, final ∈ AdaptiveFrontier.policyLeaves M s policy → sourceGoal final = true) := by
  constructor
  · intro reached source member
    obtain ⟨target,present,relation⟩ := covered_leaf adapter coverage n s t related policy valid source member
    rw [← goals source target relation]
    exact reached target present
  · exact goal_transport adapter sourceGoal targetGoal
      (fun x y h hx => (goals x y h).trans hx) n s t related policy valid

theorem policy_goal_transport {M : Model Nat S A O} {N : Model Nat T B U}
    [DecidableEq O] [DecidableEq U] [Inhabited A] [Inhabited B]
    (adapter : Adapter M N) (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : GoalImplication adapter sourceGoal targetGoal)
    (n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (policy : Policy A O n) (valid : Admissible M s policy)
    (reaches : GoalFrontier.PolicyGoal M sourceGoal s policy) :
    GoalFrontier.PolicyGoal N targetGoal t (adapter.transport s t policy) := by
  intro final execution
  have targetValid := transport_admissible adapter n s t related policy valid
  apply goal_transport adapter sourceGoal targetGoal goals n s t related policy valid ?_ final
    ((AdaptiveFrontier.policyLeaves_exact N n t _ targetValid final).mpr execution)
  intro source member
  exact reaches source ((AdaptiveFrontier.policyLeaves_exact M n s policy valid source).mp member)

theorem terminal_reverse {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (resources : TerminalEq adapters.forward) :
    TerminalEq adapters.backward :=
  fun axis t s relation => (resources axis s t ((adapters.converse s t).mp relation)).symm

section Frontiers
variable {S A O T B U : Type} [DecidableEq O] [DecidableEq U] [Inhabited A] [Inhabited B]

theorem catalogue_coverage {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (coverage : OutcomeCoverage adapter) (resources : TerminalEq adapter)
    (dimensions n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (entry : ParametricPareto.Point) (member : entry ∈ AdaptiveFrontier.catalogue M dimensions n s) :
    ∃ target, target ∈ AdaptiveFrontier.catalogue N dimensions n t ∧ target.profile = entry.profile := by
  obtain ⟨tree,_,equal,listed⟩ := (AdaptiveFrontier.catalogue_exact M dimensions n s entry).mp member
  let policy := AdaptiveFrontier.interpret n tree
  have valid := AdaptiveFrontier.enumerate_sound M n s tree listed
  let transported := adapter.transport s t policy
  have targetValid := transport_admissible adapter n s t related policy valid
  have targetMember := AdaptiveFrontier.enumerate_complete N n t transported targetValid
  obtain ⟨id,found⟩ := List.mem_iff_getElem?.mp targetMember
  let target := AdaptiveFrontier.point N dimensions n id t (AdaptiveFrontier.reify N t transported)
  refine ⟨target,?_,?_⟩
  · apply (AdaptiveFrontier.catalogue_exact N dimensions n t target).mpr
    exact ⟨_,found,rfl,targetMember⟩
  · have profileEq := profile_transport_eq adapter coverage resources dimensions n s t related policy valid
    have sourceEq := congrArg ParametricPareto.Point.profile equal
    change entry.profile = AdaptiveFrontier.profile M dimensions n s tree at sourceEq
    change AdaptiveFrontier.profile N dimensions n t (AdaptiveFrontier.reify N t transported) = entry.profile
    rw [reify_profile]
    exact profileEq.trans sourceEq.symm

theorem goal_catalogue_coverage {M : Model Nat S A O} {N : Model Nat T B U}
    (adapter : Adapter M N) (coverage : OutcomeCoverage adapter) (resources : TerminalEq adapter)
    (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : GoalImplication adapter sourceGoal targetGoal)
    (dimensions n : Nat) (s : S) (t : T) (related : adapter.related s t)
    (entry : ParametricPareto.Point) (member : entry ∈ GoalFrontier.catalogue M sourceGoal dimensions n s) :
    ∃ target, target ∈ GoalFrontier.catalogue N targetGoal dimensions n t ∧ target.profile = entry.profile := by
  obtain ⟨tree,_,equal,listed,feasible⟩ := (GoalFrontier.catalogue_exact M sourceGoal dimensions n s entry).mp member
  let policy := AdaptiveFrontier.interpret n tree
  have valid := AdaptiveFrontier.enumerate_sound M n s tree listed
  have reaches := (GoalFrontier.feasible_exact M sourceGoal n s tree listed).mp feasible
  let transported := adapter.transport s t policy
  have targetValid := transport_admissible adapter n s t related policy valid
  have targetGoalProof := policy_goal_transport adapter sourceGoal targetGoal goals n s t related policy valid reaches
  have targetMember := AdaptiveFrontier.enumerate_complete N n t transported targetValid
  obtain ⟨id,found⟩ := List.mem_iff_getElem?.mp targetMember
  let target := AdaptiveFrontier.point N dimensions n id t (AdaptiveFrontier.reify N t transported)
  refine ⟨target,?_,?_⟩
  · apply (GoalFrontier.catalogue_exact N targetGoal dimensions n t target).mpr
    exact ⟨_,found,rfl,targetMember,
      (GoalFrontier.reify_feasible N targetGoal n t transported targetValid).mpr targetGoalProof⟩
  · have profileEq := profile_transport_eq adapter coverage resources dimensions n s t related policy valid
    have sourceEq := congrArg ParametricPareto.Point.profile equal
    change entry.profile = AdaptiveFrontier.profile M dimensions n s tree at sourceEq
    change AdaptiveFrontier.profile N dimensions n t (AdaptiveFrontier.reify N t transported) = entry.profile
    rw [reify_profile]
    exact profileEq.trans sourceEq.symm

theorem mutual_catalogue_profiles {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t) :
    (∀ entry ∈ AdaptiveFrontier.catalogue M dimensions n s, ∃ target,
      target ∈ AdaptiveFrontier.catalogue N dimensions n t ∧ target.profile = entry.profile) ∧
    (∀ target ∈ AdaptiveFrontier.catalogue N dimensions n t, ∃ entry,
      entry ∈ AdaptiveFrontier.catalogue M dimensions n s ∧ entry.profile = target.profile) :=
  ⟨catalogue_coverage adapters.forward forward resources dimensions n s t related,
   catalogue_coverage adapters.backward backward (terminal_reverse adapters resources)
     dimensions n t s ((adapters.converse s t).mpr related)⟩

theorem mutual_goal_catalogue_profiles {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : ∀ s t, adapters.forward.related s t → targetGoal t = sourceGoal s)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t) :
    (∀ entry ∈ GoalFrontier.catalogue M sourceGoal dimensions n s, ∃ target,
      target ∈ GoalFrontier.catalogue N targetGoal dimensions n t ∧ target.profile = entry.profile) ∧
    (∀ target ∈ GoalFrontier.catalogue N targetGoal dimensions n t, ∃ entry,
      entry ∈ GoalFrontier.catalogue M sourceGoal dimensions n s ∧ entry.profile = target.profile) :=
  ⟨goal_catalogue_coverage adapters.forward forward resources sourceGoal targetGoal
      (fun x y h hx => (goals x y h).trans hx) dimensions n s t related,
   goal_catalogue_coverage adapters.backward backward (terminal_reverse adapters resources)
      targetGoal sourceGoal
      (fun y x h hy => (goals x y ((adapters.converse x y).mp h)).symm.trans hy)
      dimensions n t s ((adapters.converse s t).mpr related)⟩

end Frontiers

theorem dominates_profiles (axes : List Nat) (a b c d : ParametricPareto.Point)
    (left : a.profile = c.profile) (right : b.profile = d.profile) :
    ParametricPareto.dominates axes a b = ParametricPareto.dominates axes c d := by
  simp only [ParametricPareto.dominates,FiniteFrontier.strictPareto,ParametricPareto.cost,left,right]

theorem objective_profiles (axes : List Nat) (preference : ParetoAspiration.Preference)
    (left right : ParametricPareto.Point) (same : left.profile = right.profile) :
    preference.objective axes left = preference.objective axes right := by
  cases left with
  | mk leftId leftProfile =>
    cases right with
    | mk rightId rightProfile =>
      dsimp only at same
      subst rightProfile
      cases preference <;> rfl

theorem frontier_from_profiles (left right : ParametricPareto.State)
    (leftValid : ParametricPareto.Valid left) (rightValid : ParametricPareto.Valid right)
    (axes : left.axes = right.axes)
    (forward : ∀ entry ∈ left.catalogue, ∃ target, target ∈ right.catalogue ∧ target.profile = entry.profile)
    (backward : ∀ target ∈ right.catalogue, ∃ entry, entry ∈ left.catalogue ∧ entry.profile = target.profile)
    (entry : ParametricPareto.Point) (member : entry ∈ ParametricPareto.frontier left) :
    ∃ target, target ∈ ParametricPareto.frontier right ∧ target.profile = entry.profile := by
  obtain ⟨listed,undominated⟩ := (ParametricPareto.frontier_exact left leftValid entry).mp member
  obtain ⟨target,present,same⟩ := forward entry listed
  refine ⟨target,(ParametricPareto.frontier_exact right rightValid target).mpr ⟨present,?_⟩,same⟩
  intro competitor competitorPresent
  obtain ⟨source,sourcePresent,sourceSame⟩ := backward competitor competitorPresent
  rw [← axes, ← dominates_profiles left.axes source entry competitor target sourceSame same.symm]
  exact undominated source sourcePresent

theorem selected_objective_from_profiles (left right : ParametricPareto.State)
    (leftValid : ParametricPareto.Valid left) (rightValid : ParametricPareto.Valid right)
    (axes : left.axes = right.axes)
    (forward : ∀ entry ∈ left.catalogue, ∃ target, target ∈ right.catalogue ∧ target.profile = entry.profile)
    (backward : ∀ target ∈ right.catalogue, ∃ entry, entry ∈ left.catalogue ∧ entry.profile = target.profile)
    (preference : ParetoAspiration.Preference) (source target : ParametricPareto.Point)
    (sourceChosen : preference.select left = some source)
    (targetChosen : preference.select right = some target) :
    preference.objective left.axes source = preference.objective right.axes target := by
  have sourceBest := preference.selected_global left leftValid source sourceChosen
  have targetBest := preference.selected_global right rightValid target targetChosen
  have sourcePresent := ((ParametricPareto.frontier_exact left leftValid source).mp sourceBest.1).1
  have targetPresent := ((ParametricPareto.frontier_exact right rightValid target).mp targetBest.1).1
  obtain ⟨sourceCopy,sourceCopyPresent,sourceSame⟩ := backward target targetPresent
  obtain ⟨targetCopy,targetCopyPresent,targetSame⟩ := forward source sourcePresent
  apply Int.le_antisymm
  · have bound := sourceBest.2 sourceCopy sourceCopyPresent
    rw [objective_profiles left.axes preference sourceCopy target sourceSame,axes] at bound
    simpa only [axes] using bound
  · have bound := targetBest.2 targetCopy targetCopyPresent
    rw [objective_profiles right.axes preference targetCopy source targetSame,← axes] at bound
    simpa only [axes] using bound

section Frontiers
variable {S A O T B U : Type} [DecidableEq O] [DecidableEq U] [Inhabited A] [Inhabited B]

theorem frontier_transfer {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t)
    (entry : ParametricPareto.Point) (member : entry ∈ AdaptiveFrontier.frontier M dimensions n s) :
    ∃ target, target ∈ AdaptiveFrontier.frontier N dimensions n t ∧ target.profile = entry.profile := by
  have coverage := mutual_catalogue_profiles adapters forward backward resources dimensions n s t related
  exact frontier_from_profiles _ _ (AdaptiveFrontier.valid M dimensions n s)
    (AdaptiveFrontier.valid N dimensions n t) rfl coverage.1 coverage.2 entry member

theorem goal_frontier_transfer {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : ∀ s t, adapters.forward.related s t → targetGoal t = sourceGoal s)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t)
    (entry : ParametricPareto.Point) (member : entry ∈ GoalFrontier.frontier M sourceGoal dimensions n s) :
    ∃ target, target ∈ GoalFrontier.frontier N targetGoal dimensions n t ∧ target.profile = entry.profile := by
  have coverage := mutual_goal_catalogue_profiles adapters forward backward resources
    sourceGoal targetGoal goals dimensions n s t related
  exact frontier_from_profiles _ _ (GoalFrontier.valid M sourceGoal dimensions n s)
    (GoalFrontier.valid N targetGoal dimensions n t) rfl coverage.1 coverage.2 entry member

theorem mutual_selected_objective {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t)
    (preference : ParetoAspiration.Preference) (source target : ParametricPareto.Point)
    (sourceChosen : AdaptiveFrontier.select M dimensions n s preference = some source)
    (targetChosen : AdaptiveFrontier.select N dimensions n t preference = some target) :
    preference.objective (List.range dimensions) source =
      preference.objective (List.range dimensions) target := by
  have coverage := mutual_catalogue_profiles adapters forward backward resources dimensions n s t related
  exact selected_objective_from_profiles _ _ (AdaptiveFrontier.valid M dimensions n s)
    (AdaptiveFrontier.valid N dimensions n t) rfl coverage.1 coverage.2 preference source target sourceChosen targetChosen

theorem goal_selected_objective {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : ∀ s t, adapters.forward.related s t → targetGoal t = sourceGoal s)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t)
    (preference : ParetoAspiration.Preference) (source target : ParametricPareto.Point)
    (sourceChosen : GoalFrontier.select M sourceGoal dimensions n s preference = some source)
    (targetChosen : GoalFrontier.select N targetGoal dimensions n t preference = some target) :
    preference.objective (List.range dimensions) source =
      preference.objective (List.range dimensions) target := by
  have coverage := mutual_goal_catalogue_profiles adapters forward backward resources
    sourceGoal targetGoal goals dimensions n s t related
  exact selected_objective_from_profiles _ _ (GoalFrontier.valid M sourceGoal dimensions n s)
    (GoalFrontier.valid N targetGoal dimensions n t) rfl coverage.1 coverage.2 preference source target sourceChosen targetChosen

theorem goal_infeasible_iff {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : ∀ s t, adapters.forward.related s t → targetGoal t = sourceGoal s)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t) :
    GoalFrontier.catalogue M sourceGoal dimensions n s = [] ↔
      GoalFrontier.catalogue N targetGoal dimensions n t = [] := by
  have coverage := mutual_goal_catalogue_profiles adapters forward backward resources
    sourceGoal targetGoal goals dimensions n s t related
  simp only [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro empty target member
    obtain ⟨source,present,_⟩ := coverage.2 target member
    exact empty source present
  · intro empty source member
    obtain ⟨target,present,_⟩ := coverage.1 source member
    exact empty target present

theorem goal_frontier_identity_reachable {M : Model Nat S A O} {N : Model Nat T B U}
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : ∀ s t, adapters.forward.related s t → targetGoal t = sourceGoal s)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t)
    (entry : ParametricPareto.Point) (member : entry ∈ GoalFrontier.frontier M sourceGoal dimensions n s) :
    ∃ target preference, target.profile = entry.profile ∧
      GoalFrontier.select N targetGoal dimensions n t preference = some target := by
  obtain ⟨target,present,same⟩ := goal_frontier_transfer adapters forward backward resources
    sourceGoal targetGoal goals dimensions n s t related entry member
  exact ⟨target,_,same,GoalFrontier.all_identities N targetGoal dimensions n t target present⟩

end Frontiers

def TwoWay.reverse {M : Model P S A O} {N : Model Q T B U}
    (adapters : TwoWay M N) : TwoWay N M :=
  ⟨adapters.backward,adapters.forward,fun t s => (adapters.converse s t).symm⟩

theorem mutual_frontier_profiles {M : Model Nat S A O} {N : Model Nat T B U}
    [DecidableEq O] [DecidableEq U] [Inhabited A] [Inhabited B]
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t) :
    (∀ entry ∈ AdaptiveFrontier.frontier M dimensions n s, ∃ target,
      target ∈ AdaptiveFrontier.frontier N dimensions n t ∧ target.profile = entry.profile) ∧
    (∀ target ∈ AdaptiveFrontier.frontier N dimensions n t, ∃ entry,
      entry ∈ AdaptiveFrontier.frontier M dimensions n s ∧ entry.profile = target.profile) :=
  ⟨frontier_transfer adapters forward backward resources dimensions n s t related,
   frontier_transfer adapters.reverse backward forward (terminal_reverse adapters resources)
     dimensions n t s ((adapters.converse s t).mpr related)⟩

theorem mutual_goal_frontier_profiles {M : Model Nat S A O} {N : Model Nat T B U}
    [DecidableEq O] [DecidableEq U] [Inhabited A] [Inhabited B]
    (adapters : TwoWay M N) (forward : OutcomeCoverage adapters.forward)
    (backward : OutcomeCoverage adapters.backward) (resources : TerminalEq adapters.forward)
    (sourceGoal : S → Bool) (targetGoal : T → Bool)
    (goals : ∀ s t, adapters.forward.related s t → targetGoal t = sourceGoal s)
    (dimensions n : Nat) (s : S) (t : T) (related : adapters.forward.related s t) :
    (∀ entry ∈ GoalFrontier.frontier M sourceGoal dimensions n s, ∃ target,
      target ∈ GoalFrontier.frontier N targetGoal dimensions n t ∧ target.profile = entry.profile) ∧
    (∀ target ∈ GoalFrontier.frontier N targetGoal dimensions n t, ∃ entry,
      entry ∈ GoalFrontier.frontier M sourceGoal dimensions n s ∧ entry.profile = target.profile) :=
  ⟨goal_frontier_transfer adapters forward backward resources sourceGoal targetGoal goals dimensions n s t related,
   goal_frontier_transfer adapters.reverse backward forward (terminal_reverse adapters resources)
     targetGoal sourceGoal (fun y x h => (goals x y ((adapters.converse x y).mp h)).symm)
     dimensions n t s ((adapters.converse s t).mpr related)⟩

namespace Tables
open SystemSemantics

structure State where
  node : Nat
  accumulated : List Nat
  deriving DecidableEq, Repr

def owner (table : FiniteSystem.Model) (node : Nat) : Nat := ListCost.read table.owners node

def goalHolds (goal : Option Nat) (state : State) : Bool :=
  match goal with
  | none => false
  | some target => decide (state.node = target)

def enabled (table : FiniteSystem.Model) (goal : Option Nat) (state : State) :
    List (FiniteSystem.Edge × Nat) :=
  if goalHolds goal state then [] else
    table.edges.zipIdx.filter (fun row => decide (row.1.source = state.node))

def actions (table : FiniteSystem.Model) (goal : Option Nat) (state : State) : List (Option Nat) :=
  if enabled table goal state = [] then [none]
  else if owner table state.node = 0 then
    (EvidenceArchive.distinct ((enabled table goal state).map Prod.snd)).map some
  else [none]

def outcomes (table : FiniteSystem.Model) (goal : Option Nat) (state : State)
    (action : Option Nat) : List (Option Nat) :=
  if enabled table goal state = [] then [none]
  else ((enabled table goal state).filter (fun row =>
    decide (owner table state.node ≠ 0) || decide (action = some row.2))).map (fun row => some row.2)

def find (table : FiniteSystem.Model) (goal : Option Nat) (state : State) (id : Nat) :
    Option (FiniteSystem.Edge × Nat) :=
  (enabled table goal state).find? (fun row => row.2 == id)

def advance (modes : List Accumulation) (state : State) (row : FiniteSystem.Edge × Nat) : State :=
  ⟨row.1.target, (listMixed modes).compose state.accumulated row.1.cost⟩

def next (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat) (state : State)
    (_action outcome : Option Nat) : State :=
  match outcome with
  | none => state
  | some id =>
    match find table goal state id with
    | none => state
    | some row => advance modes state row

def instruction (table : FiniteSystem.Model) (row : FiniteSystem.Edge × Nat) : GuardedProgram.Instruction :=
  ⟨row.2,row.2,.eq .control (.const row.1.source),.const row.1.target,
    [(0,.const (owner table row.1.target))],row.1.cost.map GuardedProgram.Expr.const⟩

def goalGuard : Option Nat → GuardedProgram.Guard
  | none => .lt (.const 0) (.const 0)
  | some target => .eq .control (.const target)

def program (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat) :
    GuardedProgram.Program :=
  ⟨.reg 0,goalGuard goal,modes,modes.length,
    table.edges.zipIdx.map (instruction table)⟩

def Related (table : FiniteSystem.Model) (source : State) (target : GuardedProgram.State) : Prop :=
  target.control = source.node ∧ target.accumulated = source.accumulated ∧
    ListCost.read target.registers 0 = owner table source.node

def lift (table : FiniteSystem.Model) (state : State) : GuardedProgram.State :=
  ⟨state.node,[owner table state.node],state.accumulated⟩

theorem lift_related (table : FiniteSystem.Model) (state : State) : Related table state (lift table state) := by
  simp [Related,lift,ListCost.read]

theorem owner_equal (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State) (related : Related table source target) :
    GuardedProgram.owner (program table modes goal) target = owner table source.node :=
  related.2.2

theorem goal_equal (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State) (related : Related table source target) :
    GuardedProgram.goalHolds (program table modes goal) target = goalHolds goal source := by
  cases goal <;> simp [GuardedProgram.goalHolds,program,goalGuard,goalHolds,GuardedProgram.evalGuard,
    GuardedProgram.evalExpr,related.1]

theorem enabled_equal (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State) (related : Related table source target) :
    GuardedProgram.enabled (program table modes goal) target =
      (enabled table goal source).map (instruction table) := by
  simp only [GuardedProgram.enabled,goal_equal table modes goal source target related,enabled]
  split
  · rfl
  · simp only [GuardedProgram.guardEnabled,program,List.filter_map]
    congr 1
    apply List.filter_congr
    intro row _
    simp [instruction,GuardedProgram.evalGuard,GuardedProgram.evalExpr,related.1,eq_comm]

theorem actions_equal (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State) (related : Related table source target) :
    GuardedProgram.actions (program table modes goal) target = actions table goal source := by
  simp [GuardedProgram.actions,actions,enabled_equal table modes goal source target related,
    owner_equal table modes goal source target related,List.map_map,instruction,Function.comp_def]

theorem outcomes_equal (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State) (related : Related table source target) (action : Option Nat) :
    GuardedProgram.outcomes (program table modes goal) target action = outcomes table goal source action := by
  simp [GuardedProgram.outcomes,outcomes,enabled_equal table modes goal source target related,
    owner_equal table modes goal source target related,List.filter_map,List.map_map,instruction,Function.comp_def]

theorem find_equal (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State) (related : Related table source target) (id : Nat) :
    GuardedProgram.findInstruction (program table modes goal) target id =
      (find table goal source id).map (instruction table) := by
  rw [GuardedProgram.findInstruction,enabled_equal table modes goal source target related,List.find?_map]
  rfl

theorem advance_related (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State) (related : Related table source target)
    (row : FiniteSystem.Edge × Nat) :
    Related table (advance modes source row)
      (GuardedProgram.advance (program table modes goal) target (instruction table row)) := by
  refine ⟨rfl,?_,?_⟩
  · simp [GuardedProgram.advance,GuardedProgram.instructionCharge,instruction,program,
      advance,GuardedProgram.evalExpr,List.map_map,Function.comp_def,related.2.1]
  · simpa [GuardedProgram.advance,GuardedProgram.updateRegisters,instruction,GuardedProgram.evalExpr,
      advance] using GuardedProgram.writeRegister_read target.registers 0 (owner table row.1.target) 0

theorem actions_nonempty (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (state : State) : actions table goal state ≠ [] := by
  rw [← actions_equal table modes goal state (lift table state) (lift_related table state)]
  exact GuardedProgram.actions_nonempty _ _

theorem outcomes_nonempty (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (state : State) (action : Option Nat) (legal : action ∈ actions table goal state) :
    outcomes table goal state action ≠ [] := by
  rw [← outcomes_equal table modes goal state (lift table state) (lift_related table state)]
  apply GuardedProgram.outcomes_nonempty
  rw [actions_equal table modes goal state (lift table state) (lift_related table state)]
  exact legal

def model (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat) :
    OptimalController.Model Nat State (Option Nat) (Option Nat) where
  actions := actions table goal
  actionsNonempty := actions_nonempty table modes goal
  outcomes := outcomes table goal
  outcomesNonempty := outcomes_nonempty table modes goal
  next := next table modes goal
  cost := fun _ _ _ _ => 0
  terminal := fun axis state => ListCost.read state.accumulated axis

theorem next_related (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State) (related : Related table source target)
    (action outcome : Option Nat) (legal : action ∈ actions table goal source)
    (possible : outcome ∈ outcomes table goal source action) :
    Related table (next table modes goal source action outcome)
      (GuardedProgram.next (program table modes goal) target action outcome) := by
  have targetLegal : action ∈ GuardedProgram.actions (program table modes goal) target := by
    rw [actions_equal table modes goal source target related]
    exact legal
  have targetPossible : outcome ∈ GuardedProgram.outcomes (program table modes goal) target action := by
    rw [outcomes_equal table modes goal source target related]
    exact possible
  have accepted := GuardedProgram.next_executes (program table modes goal) target action outcome targetLegal targetPossible
  have details := (GuardedProgram.execute_sound (program table modes goal) target _ action outcome accepted).2.2
  cases outcome with
  | none =>
    rcases details with ⟨_,same⟩ | ⟨_,_,impossible,_,_⟩
    · simpa only [next,same] using related
    · cases impossible
  | some id =>
    rcases details with ⟨impossible,_⟩ | ⟨foundId,actual,equal,found,same⟩
    · cases impossible
    · have sameId := Option.some.inj equal
      subst foundId
      rw [find_equal table modes goal source target related id] at found
      cases located : find table goal source id with
      | none => simp [located] at found
      | some row =>
        have equalInstruction : instruction table row = actual := by simpa [located] using found
        subst actual
        simpa only [next,located,same] using advance_related table modes goal source target related row

def adapters (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat) :
    TwoWay (model table modes goal) (GuardedProgram.model (program table modes goal)) where
  forward := {
    related := Related table
    action := fun _ _ a => a
    outcome := fun _ _ _ o => o
    action_legal := by
      intro s t related a legal
      change a ∈ GuardedProgram.actions _ _
      rw [actions_equal table modes goal s t related]
      exact legal
    outcome_legal := by
      intro s t related a _ o possible
      change o ∈ GuardedProgram.outcomes _ _ _ at possible
      rw [outcomes_equal table modes goal s t related] at possible
      exact possible
    next_related := by
      intro s t related a legal o possible
      change o ∈ GuardedProgram.outcomes _ _ _ at possible
      rw [outcomes_equal table modes goal s t related] at possible
      exact next_related table modes goal s t related a o legal possible }
  backward := {
    related := fun t s => Related table s t
    action := fun _ _ a => a
    outcome := fun _ _ _ o => o
    action_legal := by
      intro t s related a legal
      change a ∈ GuardedProgram.actions _ _ at legal
      rw [actions_equal table modes goal s t related] at legal
      exact legal
    outcome_legal := by
      intro t s related a _ o possible
      change o ∈ GuardedProgram.outcomes _ _ _
      rw [outcomes_equal table modes goal s t related]
      exact possible
    next_related := by
      intro t s related a legal o possible
      apply next_related table modes goal s t related a o
      · change a ∈ GuardedProgram.actions _ _ at legal
        rw [actions_equal table modes goal s t related] at legal
        exact legal
      · exact possible }
  converse := fun _ _ => Iff.rfl

theorem forward_coverage (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat) :
    OutcomeCoverage (adapters table modes goal).forward := by
  intro s t related a _ o possible
  refine ⟨o,?_,rfl⟩
  change o ∈ GuardedProgram.outcomes _ _ _
  rw [outcomes_equal table modes goal s t related]
  exact possible

theorem backward_coverage (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat) :
    OutcomeCoverage (adapters table modes goal).backward := by
  intro t s related a _ o possible
  refine ⟨o,?_,rfl⟩
  change o ∈ GuardedProgram.outcomes _ _ _ at possible
  rw [outcomes_equal table modes goal s t related] at possible
  exact possible

theorem terminal_equal (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat) :
    TerminalEq (adapters table modes goal).forward := by
  intro axis s t related
  change ListCost.read t.accumulated axis = ListCost.read s.accumulated axis
  rw [related.2.1]

theorem goal_equivalent (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target : GuardedProgram.State)
    (related : (adapters table modes goal).forward.related source target) :
    GuardedProgram.goalHolds (program table modes goal) target = goalHolds goal source :=
  goal_equal table modes goal source target related

theorem program_valid (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (widths : ∀ edge, edge ∈ table.edges → edge.cost.length = modes.length) :
    GuardedProgram.ValidProgram (program table modes goal) := by
  refine ⟨rfl,?_,?_⟩
  · change (((table.edges.zipIdx).map (instruction table)).map GuardedProgram.Instruction.outcome).Nodup
    simpa only [List.map_map,instruction,Function.comp_def,List.zipIdx_map_snd] using
      List.nodup_range' (s := 0) (n := table.edges.length)
  · intro compiled member
    obtain ⟨row,listed,rfl⟩ := List.mem_map.mp member
    refine ⟨?_,by simp [instruction]⟩
    simpa only [instruction,List.length_map,program] using
      widths row.1 (List.fst_mem_of_mem_zipIdx listed)

theorem execute_correspondence (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (source : State) (target successor : GuardedProgram.State) (related : Related table source target)
    (action outcome : Option Nat)
    (accepted : GuardedProgram.execute (program table modes goal) target action outcome = .ok successor) :
    Related table (next table modes goal source action outcome) successor := by
  have details := GuardedProgram.execute_sound (program table modes goal) target successor action outcome accepted
  have sourceLegal := details.1
  rw [actions_equal table modes goal source target related] at sourceLegal
  have sourcePossible := details.2.1
  rw [outcomes_equal table modes goal source target related] at sourcePossible
  have successorEqual : GuardedProgram.next (program table modes goal) target action outcome = successor := by
    simp only [GuardedProgram.next,accepted,Except.toOption,Option.getD_some]
  rw [← successorEqual]
  exact next_related table modes goal source target related action outcome sourceLegal sourcePossible

theorem costs_equal (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (axis : Nat) : CostsEq (adapters table modes goal).forward axis axis := by
  constructor
  · exact terminal_equal table modes goal axis
  · intro _ _ _ _ _ _ _
    rfl

theorem translated_policy (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (dimensions n : Nat) (source : State) (target : GuardedProgram.State) (related : Related table source target)
    (policy : OptimalController.Policy (Option Nat) (Option Nat) n)
    (valid : OptimalController.Admissible (model table modes goal) source policy)
    (reaches : GoalFrontier.PolicyGoal (model table modes goal) (goalHolds goal) source policy) :
    OptimalController.Admissible (GuardedProgram.model (program table modes goal)) target
        ((adapters table modes goal).forward.transport source target policy) ∧
    policyProfile (GuardedProgram.model (program table modes goal)) dimensions target
        ((adapters table modes goal).forward.transport source target policy) =
      policyProfile (model table modes goal) dimensions source policy ∧
    GoalFrontier.PolicyGoal (GuardedProgram.model (program table modes goal))
      (GuardedProgram.goalHolds (program table modes goal)) target
        ((adapters table modes goal).forward.transport source target policy) := by
  refine ⟨transport_admissible _ n source target related policy valid,?_,?_⟩
  · exact profile_transport_eq _ (forward_coverage table modes goal)
      (terminal_equal table modes goal) dimensions n source target related policy valid
  · apply policy_goal_transport _ (goalHolds goal)
      (GuardedProgram.goalHolds (program table modes goal)) ?_ n source target related policy valid reaches
    intro s t h success
    exact (goal_equal table modes goal s t h).trans success

theorem frontier_complete (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (dimensions n : Nat) (source : State) (target : GuardedProgram.State) (related : Related table source target)
    (entry : ParametricPareto.Point)
    (member : entry ∈ GoalFrontier.frontier (model table modes goal) (goalHolds goal) dimensions n source) :
    ∃ generated, generated ∈ GoalFrontier.frontier (GuardedProgram.model (program table modes goal))
      (GuardedProgram.goalHolds (program table modes goal)) dimensions n target ∧
      generated.profile = entry.profile :=
  goal_frontier_transfer (adapters table modes goal) (forward_coverage table modes goal)
    (backward_coverage table modes goal) (terminal_equal table modes goal)
    (goalHolds goal) (GuardedProgram.goalHolds (program table modes goal))
    (goal_equivalent table modes goal) dimensions n source target related entry member

theorem parameter_optimum (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (dimensions n : Nat) (source : State) (target : GuardedProgram.State) (related : Related table source target)
    (preference : ParetoAspiration.Preference) (original generated : ParametricPareto.Point)
    (sourceChosen : GoalFrontier.select (model table modes goal) (goalHolds goal)
      dimensions n source preference = some original)
    (targetChosen : GoalFrontier.select (GuardedProgram.model (program table modes goal))
      (GuardedProgram.goalHolds (program table modes goal)) dimensions n target preference = some generated) :
    preference.objective (List.range dimensions) original =
      preference.objective (List.range dimensions) generated :=
  goal_selected_objective (adapters table modes goal) (forward_coverage table modes goal)
    (backward_coverage table modes goal) (terminal_equal table modes goal)
    (goalHolds goal) (GuardedProgram.goalHolds (program table modes goal))
    (goal_equivalent table modes goal) dimensions n source target related preference original generated sourceChosen targetChosen

theorem infeasible_equivalent (table : FiniteSystem.Model) (modes : List Accumulation) (goal : Option Nat)
    (dimensions n : Nat) (source : State) (target : GuardedProgram.State) (related : Related table source target) :
    GoalFrontier.catalogue (model table modes goal) (goalHolds goal) dimensions n source = [] ↔
      GoalFrontier.catalogue (GuardedProgram.model (program table modes goal))
        (GuardedProgram.goalHolds (program table modes goal)) dimensions n target = [] :=
  goal_infeasible_iff (adapters table modes goal) (forward_coverage table modes goal)
    (backward_coverage table modes goal) (terminal_equal table modes goal)
    (goalHolds goal) (GuardedProgram.goalHolds (program table modes goal))
    (goal_equivalent table modes goal) dimensions n source target related

end Tables

namespace Controls

def sample (choices : List Bool) (nonempty : choices ≠ []) (stage extra : Nat) :
    OptimalController.Model Nat Nat Unit Bool where
  actions := fun _ => [()]
  actionsNonempty := by intro _; simp
  outcomes := fun _ _ => choices
  outcomesNonempty := fun _ _ _ => nonempty
  next := fun state _ outcome => state + (if outcome then 1 else 0)
  cost := fun _ _ _ _ => stage
  terminal := fun axis state => state + extra + axis

def allBranches := sample [false,true] (by simp) 0 0
def missingBranch := sample [false] (by simp) 0 0
def extraStage := sample [false,true] (by simp) 1 0
def extraTerminal := sample [false,true] (by simp) 0 1

def branchAdapter : Adapter allBranches missingBranch where
  related := Eq
  action := fun _ _ a => a
  outcome := fun _ _ _ o => o
  action_legal := by intro _ _ _ _ h; exact h
  outcome_legal := by
    intro s t _ a _ o present
    simp only [missingBranch,sample,List.mem_singleton] at present
    subst o
    simp [allBranches,sample]
  next_related := by intro s t h a _ o _; subst t; rfl

theorem missing_branch_prevents_coverage : ¬ OutcomeCoverage branchAdapter := by
  intro coverage
  obtain ⟨outcome,present,same⟩ := coverage 0 0 rfl () (by simp [allBranches,sample])
    true (by simp [allBranches,sample])
  have only : outcome = false := List.mem_singleton.mp present
  change outcome = true at same
  rw [only] at same
  cases same

def oneStep : OptimalController.Policy Unit Bool 1 := .step () (fun _ => .stop)

theorem branch_loss_changes_resource :
    terminalValue allBranches 0 0 oneStep = 1 ∧
      terminalValue missingBranch 0 0 (branchAdapter.transport 0 0 oneStep) = 0 := by decide

def stageAdapter : Adapter allBranches extraStage where
  related := Eq
  action := fun _ _ a => a
  outcome := fun _ _ _ o => o
  action_legal := by intro _ _ _ _ h; exact h
  outcome_legal := by intro _ _ _ _ _ _ h; exact h
  next_related := by intro s t h a _ o _; subst t; rfl

theorem changed_stage_prevents_cost_bound : ¬ CostsLE stageAdapter 0 0 := by
  intro costs
  have bad := costs.step 0 0 rfl () (by simp [allBranches,sample])
    false (by simp [extraStage,sample])
  change 1 ≤ 0 at bad
  omega

def terminalAdapter : Adapter allBranches extraTerminal where
  related := Eq
  action := fun _ _ a => a
  outcome := fun _ _ _ o => o
  action_legal := by intro _ _ _ _ h; exact h
  outcome_legal := by intro _ _ _ _ _ _ h; exact h
  next_related := by intro s t h a _ o _; subst t; rfl

theorem changed_terminal_prevents_resource_bound : ¬ TerminalLE terminalAdapter := by
  intro resources
  have bad := resources 0 0 0 rfl
  change 1 ≤ 0 at bad
  omega

def duplicated : OptimalController.Model Nat Nat Unit Bool :=
  { allBranches with
    actions := fun _ => [(),()]
    actionsNonempty := by intro _; simp
    outcomesNonempty := by intro _ _ _; simp [allBranches,sample] }

def duplicateAdapters : TwoWay duplicated allBranches where
  forward := {
    related := Eq
    action := fun _ _ a => a
    outcome := fun _ _ _ o => o
    action_legal := by intro s t h a _; cases a; simp [allBranches,sample]
    outcome_legal := by intro _ _ _ _ _ _ h; exact h
    next_related := by intro s t h a _ o _; subst t; rfl }
  backward := {
    related := Eq
    action := fun _ _ a => a
    outcome := fun _ _ _ o => o
    action_legal := by intro s t h a _; cases a; simp [duplicated]
    outcome_legal := by intro _ _ _ _ _ _ h; exact h
    next_related := by intro s t h a _ o _; subst t; rfl }
  converse := fun _ _ => eq_comm

theorem duplicate_forward_costs (axis : Nat) : CostsLE duplicateAdapters.forward axis axis := by
  constructor
  · intro s t h; subst t; exact Nat.le_refl _
  · intro _ _ _ _ _ _ _; exact Nat.le_refl _

theorem duplicate_backward_costs (axis : Nat) : CostsLE duplicateAdapters.backward axis axis := by
  constructor
  · intro s t h; subst t; exact Nat.le_refl _
  · intro _ _ _ _ _ _ _; exact Nat.le_refl _

theorem duplicate_menus_preserve_every_horizon_value (axis horizon state : Nat) :
    OptimalController.value allBranches axis horizon state =
      OptimalController.value duplicated axis horizon state :=
  value_eq duplicateAdapters axis axis (duplicate_forward_costs axis)
    (duplicate_backward_costs axis) horizon state state rfl

theorem representation_identity_counts_can_differ :
    (AdaptiveFrontier.catalogue duplicated 1 1 0).length = 2 ∧
      (AdaptiveFrontier.catalogue allBranches 1 1 0).length = 1 := by decide

def table : FiniteSystem.Model :=
  ⟨[0,1,2],[0,7,0],[⟨0,4,[2,5],1⟩,⟨1,8,[3,4],2⟩,⟨1,9,[7,9],2⟩]⟩

def modes : List SystemSemantics.Accumulation := [.additive,.peak]
def start : Tables.State := ⟨0,[0,0]⟩
def generated := Tables.program table modes (some 2)

theorem generated_program_is_valid : GuardedProgram.ValidProgram generated :=
  (GuardedProgram.validProgram_exact generated).mp (by decide)

theorem compiler_transfers_environment_owner :
    GuardedProgram.execute generated (Tables.lift table start) (some 0) (some 0) =
      .ok ⟨1,[7],[2,5]⟩ := by rfl

theorem source_goal_frontier_is_mixed_adversarial :
    (GoalFrontier.frontier (Tables.model table modes (some 2)) (Tables.goalHolds (some 2)) 2 2 start).map
      ParametricPareto.Point.profile = [[9,9]] := by decide

theorem generated_goal_frontier_is_exact :
    (GoalFrontier.frontier (GuardedProgram.model generated) (GuardedProgram.goalHolds generated)
      2 2 (Tables.lift table start)).map ParametricPareto.Point.profile = [[9,9]] := by decide

end Controls

end PolicyTransport
