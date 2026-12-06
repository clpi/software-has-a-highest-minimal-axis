import SystemSemantics

namespace FiniteSystem

structure Edge where
  source : Nat
  label : Nat
  cost : List Nat
  target : Nat
  deriving DecidableEq, Repr

structure Model where
  observations : List Nat
  owners : List Nat
  edges : List Edge
  deriving DecidableEq, Repr

abbrev Pair := Nat × Nat

def ValidInput (model : Model) : Prop :=
  model.owners.length = model.observations.length ∧
    ∀ edge, edge ∈ model.edges →
      edge.source < model.observations.length ∧ edge.target < model.observations.length

def validInput (model : Model) : Bool :=
  decide (model.owners.length = model.observations.length) &&
    model.edges.all (fun edge => decide (edge.source < model.observations.length) &&
      decide (edge.target < model.observations.length))

def «universe» (old new : Model) : List Pair :=
  (List.range old.observations.length).flatMap (fun a =>
    (List.range new.observations.length).map (fun b => (a,b)))

def seed (old new : Model) : List Pair :=
  («universe» old new).filter (fun pair =>
    decide (old.observations[pair.1]? = new.observations[pair.2]?) &&
    decide (old.owners[pair.1]? = new.owners[pair.2]?))

def costLE (newCost oldCost : List Nat) : Bool :=
  (List.range newCost.length).all (fun i =>
    decide (SystemSemantics.ListCost.read newCost i ≤
      SystemSemantics.ListCost.read oldCost i))

def outgoing (model : Model) (state : Nat) : List Edge :=
  model.edges.filter (fun edge => decide (edge.source = state))

def edgeMatch (costMode : Bool) (relation : List Pair) (oldEdge newEdge : Edge) : Bool :=
  decide (oldEdge.label = newEdge.label) &&
    (!costMode || costLE newEdge.cost oldEdge.cost) &&
    relation.contains (oldEdge.target,newEdge.target)

def compatible (costMode : Bool) (old new : Model) (relation : List Pair) (pair : Pair) : Bool :=
  (outgoing old pair.1).all (fun oldEdge =>
    (outgoing new pair.2).any (fun newEdge => edgeMatch costMode relation oldEdge newEdge)) &&
  (outgoing new pair.2).all (fun newEdge =>
    (outgoing old pair.1).any (fun oldEdge => edgeMatch costMode relation oldEdge newEdge))

def refine (costMode : Bool) (old new : Model) (relation : List Pair) : List Pair :=
  relation.filter (compatible costMode old new relation)

def settle (costMode : Bool) (old new : Model) : Nat → List Pair → List Pair
  | 0, relation => relation
  | fuel + 1, relation =>
    let next := refine costMode old new relation
    if next = relation then relation else settle costMode old new fuel next

def solve (costMode : Bool) (old new : Model) : List Pair :=
  let initial := seed old new
  settle costMode old new initial.length initial

def accepts (costMode : Bool) (old new : Model) (oldState newState : Nat) : Bool :=
  (solve costMode old new).contains (oldState,newState)

theorem validInput_exact (model : Model) : validInput model = true ↔ ValidInput model := by
  simp [validInput, ValidInput, List.all_eq_true]

theorem universe_exact (old new : Model) (a b : Nat) :
    (a,b) ∈ «universe» old new ↔
      a < old.observations.length ∧ b < new.observations.length := by
  simp [«universe», List.mem_flatMap]

theorem seed_exact (old new : Model) (a b : Nat) :
    (a,b) ∈ seed old new ↔
      a < old.observations.length ∧ b < new.observations.length ∧
      old.observations[a]? = new.observations[b]? ∧ old.owners[a]? = new.owners[b]? := by
  simp [seed, universe_exact, and_assoc]

theorem costLE_exact (newCost oldCost : List Nat) :
    costLE newCost oldCost = true ↔ SystemSemantics.ListCost.LE newCost oldCost := by
  simp only [costLE, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro bounded index
    by_cases inside : index < newCost.length
    · exact bounded index inside
    · have outside : newCost.length ≤ index := by omega
      simp [SystemSemantics.ListCost.read, List.getElem?_eq_none outside]
  · intro bound index _
    exact bound index

def CostBound (costMode : Bool) (newCost oldCost : List Nat) : Prop :=
  costMode = true → SystemSemantics.ListCost.LE newCost oldCost

theorem costMode_exact (costMode : Bool) (newCost oldCost : List Nat) :
    (!costMode || costLE newCost oldCost) = true ↔ CostBound costMode newCost oldCost := by
  cases costMode <;> simp [CostBound, costLE_exact]

theorem outgoing_exact (model : Model) (state : Nat) (edge : Edge) :
    edge ∈ outgoing model state ↔ edge ∈ model.edges ∧ edge.source = state := by
  simp [outgoing]

def Local (costMode : Bool) (old new : Model) (relation : Nat → Nat → Prop)
    (a b : Nat) : Prop :=
  (∀ oldEdge, oldEdge ∈ outgoing old a → ∃ newEdge, newEdge ∈ outgoing new b ∧
    oldEdge.label = newEdge.label ∧ CostBound costMode newEdge.cost oldEdge.cost ∧
    relation oldEdge.target newEdge.target) ∧
  (∀ newEdge, newEdge ∈ outgoing new b → ∃ oldEdge, oldEdge ∈ outgoing old a ∧
    oldEdge.label = newEdge.label ∧ CostBound costMode newEdge.cost oldEdge.cost ∧
    relation oldEdge.target newEdge.target)

theorem compatible_exact (costMode : Bool) (old new : Model) (relation : List Pair)
    (a b : Nat) : compatible costMode old new relation (a,b) = true ↔
      Local costMode old new (fun x y => (x,y) ∈ relation) a b := by
  cases costMode <;>
    simp [compatible, Local, List.all_eq_true, List.any_eq_true, edgeMatch,
      CostBound, costLE_exact, and_assoc]

theorem local_mono (costMode : Bool) (old new : Model) (left right : Nat → Nat → Prop)
    (subset : ∀ a b, left a b → right a b) (a b : Nat)
    (steps : Local costMode old new left a b) : Local costMode old new right a b := by
  constructor
  · intro oldEdge member
    obtain ⟨newEdge, present, label, cost, target⟩ := steps.1 oldEdge member
    exact ⟨newEdge, present, label, cost, subset _ _ target⟩
  · intro newEdge member
    obtain ⟨oldEdge, present, label, cost, target⟩ := steps.2 newEdge member
    exact ⟨oldEdge, present, label, cost, subset _ _ target⟩

theorem refine_subset (costMode : Bool) (old new : Model) (relation : List Pair) :
    ∀ pair, pair ∈ refine costMode old new relation → pair ∈ relation := by
  intro pair member
  exact (List.mem_filter.mp member).1

theorem refine_exact (costMode : Bool) (old new : Model) (relation : List Pair)
    (a b : Nat) : (a,b) ∈ refine costMode old new relation ↔
      (a,b) ∈ relation ∧ Local costMode old new (fun x y => (x,y) ∈ relation) a b := by
  simp only [refine, List.mem_filter, compatible_exact]

theorem refine_length_lt (costMode : Bool) (old new : Model) (relation : List Pair)
    (changed : refine costMode old new relation ≠ relation) :
    (refine costMode old new relation).length < relation.length := by
  have shorter := List.length_filter_le (compatible costMode old new relation) relation
  by_cases decreased : (refine costMode old new relation).length < relation.length
  · exact decreased
  · have equalLength : (refine costMode old new relation).length = relation.length := by
      dsimp [refine] at *
      omega
    have allKept := List.length_filter_eq_length_iff.mp equalLength
    exact False.elim (changed (List.filter_eq_self.mpr allKept))

theorem settle_subset (costMode : Bool) (old new : Model) (fuel : Nat) (relation : List Pair) :
    ∀ pair, pair ∈ settle costMode old new fuel relation → pair ∈ relation := by
  induction fuel generalizing relation with
  | zero => exact fun _ member => member
  | succ fuel ih =>
    simp only [settle]
    split
    · exact fun _ member => member
    · intro pair member
      exact refine_subset costMode old new relation pair (ih _ pair member)

theorem settle_fixed (costMode : Bool) (old new : Model) (fuel : Nat) (relation : List Pair)
    (enough : relation.length ≤ fuel) :
    refine costMode old new (settle costMode old new fuel relation) =
      settle costMode old new fuel relation := by
  induction fuel generalizing relation with
  | zero =>
    have empty : relation = [] := List.length_eq_zero_iff.mp (by omega)
    subst relation
    rfl
  | succ fuel ih =>
    simp only [settle]
    split
    · assumption
    · rename_i changed
      apply ih
      have decrease := refine_length_lt costMode old new relation changed
      omega

theorem solve_fixed (costMode : Bool) (old new : Model) :
    refine costMode old new (solve costMode old new) = solve costMode old new := by
  exact settle_fixed costMode old new _ _ (Nat.le_refl _)

structure Simulation (costMode : Bool) (old new : Model) (relation : Nat → Nat → Prop) : Prop where
  observable : ∀ a b, relation a b → (a,b) ∈ seed old new
  transition : ∀ a b, relation a b → Local costMode old new relation a b

theorem simulation_survives (costMode : Bool) (old new : Model) (related : Nat → Nat → Prop)
    (simulation : Simulation costMode old new related) (relation : List Pair)
    (contains : ∀ a b, related a b → (a,b) ∈ relation) :
    ∀ a b, related a b → (a,b) ∈ refine costMode old new relation := by
  intro a b member
  apply (refine_exact costMode old new relation a b).mpr
  exact ⟨contains a b member,
    local_mono costMode old new related _ contains a b (simulation.transition a b member)⟩

theorem simulation_settle (costMode : Bool) (old new : Model) (related : Nat → Nat → Prop)
    (simulation : Simulation costMode old new related) (fuel : Nat) (relation : List Pair)
    (contains : ∀ a b, related a b → (a,b) ∈ relation) :
    ∀ a b, related a b → (a,b) ∈ settle costMode old new fuel relation := by
  induction fuel generalizing relation with
  | zero => exact contains
  | succ fuel ih =>
    simp only [settle]
    split
    · exact contains
    · exact ih _ (simulation_survives costMode old new related simulation relation contains)

theorem solve_greatest (costMode : Bool) (old new : Model) (related : Nat → Nat → Prop)
    (simulation : Simulation costMode old new related) :
    ∀ a b, related a b → (a,b) ∈ solve costMode old new := by
  exact simulation_settle costMode old new related simulation _ _ simulation.observable

theorem solve_simulation (costMode : Bool) (old new : Model) :
    Simulation costMode old new (fun a b => (a,b) ∈ solve costMode old new) := by
  constructor
  · intro a b member
    exact settle_subset costMode old new _ _ (a,b) member
  · intro a b member
    have refined : (a,b) ∈ refine costMode old new (solve costMode old new) := by
      rw [solve_fixed]
      exact member
    exact ((refine_exact costMode old new _ a b).mp refined).2

theorem accepts_exact (costMode : Bool) (old new : Model) (a b : Nat) :
    accepts costMode old new a b = true ↔
      ∃ related, Simulation costMode old new related ∧ related a b := by
  simp only [accepts, List.contains_iff_mem]
  constructor
  · intro member
    exact ⟨_, solve_simulation costMode old new, member⟩
  · intro ⟨related, simulation, member⟩
    exact solve_greatest costMode old new related simulation a b member

def machine (model : Model) : SystemSemantics.Machine Nat Nat (List Nat) where
  step := fun source label cost target => ∃ edge, edge ∈ model.edges ∧
    edge.source = source ∧ edge.label = label ∧ edge.cost = cost ∧ edge.target = target

theorem simulation_improves (costMode : Bool) (old new : Model)
    (resource : SystemSemantics.Resource (List Nat))
    (comparison : ∀ newCost oldCost, CostBound costMode newCost oldCost → resource.le newCost oldCost)
    (related : Nat → Nat → Prop) (simulation : Simulation costMode old new related) :
    SystemSemantics.Improves resource (machine old) (machine new) related := by
  constructor
  · intro a b member label oldCost target edge
    obtain ⟨oldEdge, oldPresent, oldSource, oldLabel, oldCostEqual, oldTarget⟩ := edge
    have oldOut : oldEdge ∈ outgoing old a :=
      (outgoing_exact old a oldEdge).mpr ⟨oldPresent,oldSource⟩
    obtain ⟨newEdge,newOut,matchedLabel,bound,targets⟩ :=
      (simulation.transition a b member).1 oldEdge oldOut
    have newPresent := (outgoing_exact new b newEdge).mp newOut
    refine ⟨newEdge.cost,newEdge.target,?_,?_,?_⟩
    · exact ⟨newEdge,newPresent.1,newPresent.2,matchedLabel.symm.trans oldLabel,rfl,rfl⟩
    · simpa only [oldTarget] using targets
    · simpa only [oldCostEqual] using comparison _ _ bound
  · intro a b member label newCost target edge
    obtain ⟨newEdge, newPresent, newSource, newLabel, newCostEqual, newTarget⟩ := edge
    have newOut : newEdge ∈ outgoing new b :=
      (outgoing_exact new b newEdge).mpr ⟨newPresent,newSource⟩
    obtain ⟨oldEdge,oldOut,matchedLabel,bound,targets⟩ :=
      (simulation.transition a b member).2 newEdge newOut
    have oldPresent := (outgoing_exact old a oldEdge).mp oldOut
    refine ⟨oldEdge.cost,oldEdge.target,?_,?_,?_⟩
    · exact ⟨oldEdge,oldPresent.1,oldPresent.2,matchedLabel.trans newLabel,rfl,rfl⟩
    · simpa only [newTarget] using targets
    · simpa only [newCostEqual] using comparison _ _ bound

theorem solve_improves (old new : Model) (resource : SystemSemantics.Resource (List Nat))
    (comparison : ∀ newCost oldCost,
      SystemSemantics.ListCost.LE newCost oldCost → resource.le newCost oldCost) :
    SystemSemantics.Improves resource (machine old) (machine new)
      (fun a b => (a,b) ∈ solve true old new) := by
  apply simulation_improves true old new resource
  · intro newCost oldCost bound
    exact comparison newCost oldCost (bound rfl)
  · exact solve_simulation true old new

theorem solve_behavior (old new : Model) (resource : SystemSemantics.Resource (List Nat)) :
    SystemSemantics.Improves resource.ignoreCosts (machine old) (machine new)
      (fun a b => (a,b) ∈ solve false old new) := by
  apply simulation_improves false old new resource.ignoreCosts
  · intro _ _ _
    trivial
  · exact solve_simulation false old new

theorem accepted_observations (costMode : Bool) (old new : Model) (a b : Nat)
    (accepted : accepts costMode old new a b = true) :
    a < old.observations.length ∧ b < new.observations.length ∧
      old.observations[a]? = new.observations[b]? ∧ old.owners[a]? = new.owners[b]? := by
  apply (seed_exact old new a b).mp
  exact (solve_simulation costMode old new).observable a b
    (List.contains_iff_mem.mp accepted)

theorem accepted_path_forth (old new : Model) (resource : SystemSemantics.Resource (List Nat))
    (comparison : ∀ newCost oldCost,
      SystemSemantics.ListCost.LE newCost oldCost → resource.le newCost oldCost)
    (a b : Nat) (accepted : accepts true old new a b = true)
    {target : Nat} {labels : List Nat} {cost : List Nat}
    (path : SystemSemantics.Path resource (machine old) a labels cost target) :
    ∃ newCost newTarget, SystemSemantics.Path resource (machine new) b labels newCost newTarget ∧
      (target,newTarget) ∈ solve true old new ∧ resource.le newCost cost := by
  exact SystemSemantics.path_forth resource (machine old) (machine new) _
    (solve_improves old new resource comparison) path b (List.contains_iff_mem.mp accepted)

theorem accepted_path_back (old new : Model) (resource : SystemSemantics.Resource (List Nat))
    (comparison : ∀ newCost oldCost,
      SystemSemantics.ListCost.LE newCost oldCost → resource.le newCost oldCost)
    (a b : Nat) (accepted : accepts true old new a b = true)
    {target : Nat} {labels : List Nat} {cost : List Nat}
    (path : SystemSemantics.Path resource (machine new) b labels cost target) :
    ∃ oldCost oldTarget, SystemSemantics.Path resource (machine old) a labels oldCost oldTarget ∧
      (oldTarget,target) ∈ solve true old new ∧ resource.le cost oldCost := by
  exact SystemSemantics.path_back resource (machine old) (machine new) _
    (solve_improves old new resource comparison) path a (List.contains_iff_mem.mp accepted)

theorem accepted_traces (old new : Model) (resource : SystemSemantics.Resource (List Nat))
    (a b : Nat) (accepted : accepts false old new a b = true) (labels : List Nat) :
    SystemSemantics.Traces resource.ignoreCosts (machine old) a labels ↔
      SystemSemantics.Traces resource.ignoreCosts (machine new) b labels := by
  exact SystemSemantics.traces_exact resource.ignoreCosts (machine old) (machine new) _
    (solve_behavior old new resource) a b (List.contains_iff_mem.mp accepted) labels

theorem improvement_implies_behavior (old new : Model) :
    ∀ a b, (a,b) ∈ solve true old new → (a,b) ∈ solve false old new := by
  apply solve_greatest false old new (fun a b => (a,b) ∈ solve true old new)
  constructor
  · exact (solve_simulation true old new).observable
  · intro a b member
    have steps := (solve_simulation true old new).transition a b member
    constructor
    · intro oldEdge present
      obtain ⟨newEdge,outgoing,label,_,targets⟩ := steps.1 oldEdge present
      exact ⟨newEdge,outgoing,label,by simp [CostBound],targets⟩
    · intro newEdge present
      obtain ⟨oldEdge,outgoing,label,_,targets⟩ := steps.2 newEdge present
      exact ⟨oldEdge,outgoing,label,by simp [CostBound],targets⟩

theorem product_length (left : List Nat) (right : List Nat) :
    (left.flatMap (fun a => right.map (fun b => (a,b)))).length = left.length * right.length := by
  induction left with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem universe_length (old new : Model) :
    («universe» old new).length = old.observations.length * new.observations.length := by
  simpa only [«universe», List.length_range] using
    product_length (List.range old.observations.length) (List.range new.observations.length)

theorem seed_length_bound (old new : Model) :
    (seed old new).length ≤ old.observations.length * new.observations.length := by
  rw [← universe_length]
  exact List.length_filter_le _ _

structure Run where
  relation : List Pair
  rounds : Nat
  pairChecks : Nat
  deriving DecidableEq, Repr

def run (costMode : Bool) (old new : Model) : Nat → List Pair → Run
  | 0, relation => ⟨relation,0,0⟩
  | fuel + 1, relation =>
    let next := refine costMode old new relation
    if next = relation then ⟨relation,1,relation.length⟩ else
      let tail := run costMode old new fuel next
      ⟨tail.relation,tail.rounds+1,tail.pairChecks+relation.length⟩

def evaluate (costMode : Bool) (old new : Model) : Run :=
  let initial := seed old new
  run costMode old new initial.length initial

theorem run_relation (costMode : Bool) (old new : Model) (fuel : Nat) (relation : List Pair) :
    (run costMode old new fuel relation).relation = settle costMode old new fuel relation := by
  induction fuel generalizing relation with
  | zero => rfl
  | succ fuel ih =>
    simp only [run,settle]
    split
    · rfl
    · exact ih _

theorem run_rounds (costMode : Bool) (old new : Model) (fuel : Nat) (relation : List Pair) :
    (run costMode old new fuel relation).rounds ≤ fuel := by
  induction fuel generalizing relation with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [run]
    split
    · simp
    · have bound := ih (refine costMode old new relation)
      exact Nat.add_le_add_right bound 1

theorem run_pairChecks (costMode : Bool) (old new : Model) (fuel : Nat) (relation : List Pair) :
    (run costMode old new fuel relation).pairChecks ≤ fuel * relation.length := by
  induction fuel generalizing relation with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run]
    split
    · simp only [Nat.succ_mul]
      omega
    · have bound := ih (refine costMode old new relation)
      have shorter : (refine costMode old new relation).length ≤ relation.length :=
        List.length_filter_le _ _
      have mult := Nat.mul_le_mul_left fuel shorter
      have total := Nat.le_trans bound mult
      simpa only [Nat.succ_mul] using Nat.add_le_add_right total relation.length

theorem evaluate_relation (costMode : Bool) (old new : Model) :
    (evaluate costMode old new).relation = solve costMode old new := by
  exact run_relation costMode old new _ _

theorem evaluate_fixed (costMode : Bool) (old new : Model) :
    refine costMode old new (evaluate costMode old new).relation =
      (evaluate costMode old new).relation := by
  rw [evaluate_relation]
  exact solve_fixed costMode old new

theorem evaluate_round_bound (costMode : Bool) (old new : Model) :
    (evaluate costMode old new).rounds ≤ old.observations.length * new.observations.length := by
  exact Nat.le_trans (run_rounds costMode old new _ _) (seed_length_bound old new)

theorem evaluate_pairCheck_bound (costMode : Bool) (old new : Model) :
    (evaluate costMode old new).pairChecks ≤ (seed old new).length * (seed old new).length := by
  exact run_pairChecks costMode old new _ _

theorem costBound_refl (costMode : Bool) (cost : List Nat) : CostBound costMode cost cost := by
  intro _
  exact SystemSemantics.ListCost.le_refl cost

theorem costBound_trans (costMode : Bool) (first middle last : List Nat)
    (one : CostBound costMode middle first) (two : CostBound costMode last middle) :
    CostBound costMode last first := by
  intro enabled
  exact SystemSemantics.ListCost.le_trans _ _ _ (two enabled) (one enabled)

theorem simulation_refl (costMode : Bool) (model : Model) (valid : ValidInput model) :
    Simulation costMode model model (fun a b => a = b ∧ a < model.observations.length) := by
  constructor
  · intro a b member
    obtain ⟨same,bounded⟩ := member
    subst b
    exact (seed_exact model model a a).mpr ⟨bounded,bounded,rfl,rfl⟩
  · intro a b member
    obtain ⟨same,_⟩ := member
    subst b
    constructor
    · intro edge present
      have bounded := (valid.2 edge ((outgoing_exact model a edge).mp present).1).2
      exact ⟨edge,present,rfl,costBound_refl costMode edge.cost,rfl,bounded⟩
    · intro edge present
      have bounded := (valid.2 edge ((outgoing_exact model a edge).mp present).1).2
      exact ⟨edge,present,rfl,costBound_refl costMode edge.cost,rfl,bounded⟩

theorem accepts_refl (costMode : Bool) (model : Model) (valid : ValidInput model)
    (state : Nat) (bounded : state < model.observations.length) :
    accepts costMode model model state state = true := by
  apply (accepts_exact costMode model model state state).mpr
  exact ⟨_,simulation_refl costMode model valid,rfl,bounded⟩

theorem simulation_trans (costMode : Bool) (first middle last : Model)
    (left right : Nat → Nat → Prop)
    (one : Simulation costMode first middle left) (two : Simulation costMode middle last right) :
    Simulation costMode first last (SystemSemantics.RelComp left right) := by
  constructor
  · intro a c member
    obtain ⟨b,ab,bc⟩ := member
    have firstObs := (seed_exact first middle a b).mp (one.observable a b ab)
    have lastObs := (seed_exact middle last b c).mp (two.observable b c bc)
    exact (seed_exact first last a c).mpr
      ⟨firstObs.1,lastObs.2.1,firstObs.2.2.1.trans lastObs.2.2.1,
        firstObs.2.2.2.trans lastObs.2.2.2⟩
  · intro a c member
    obtain ⟨b,ab,bc⟩ := member
    constructor
    · intro firstEdge firstOut
      obtain ⟨middleEdge,middleOut,oneLabel,oneCost,oneTarget⟩ :=
        (one.transition a b ab).1 firstEdge firstOut
      obtain ⟨lastEdge,lastOut,twoLabel,twoCost,twoTarget⟩ :=
        (two.transition b c bc).1 middleEdge middleOut
      exact ⟨lastEdge,lastOut,oneLabel.trans twoLabel,
        costBound_trans costMode _ _ _ oneCost twoCost,middleEdge.target,oneTarget,twoTarget⟩
    · intro lastEdge lastOut
      obtain ⟨middleEdge,middleOut,twoLabel,twoCost,twoTarget⟩ :=
        (two.transition b c bc).2 lastEdge lastOut
      obtain ⟨firstEdge,firstOut,oneLabel,oneCost,oneTarget⟩ :=
        (one.transition a b ab).2 middleEdge middleOut
      exact ⟨firstEdge,firstOut,oneLabel.trans twoLabel,
        costBound_trans costMode _ _ _ oneCost twoCost,middleEdge.target,oneTarget,twoTarget⟩

theorem accepts_trans (costMode : Bool) (first middle last : Model) (a b c : Nat)
    (one : accepts costMode first middle a b = true)
    (two : accepts costMode middle last b c = true) :
    accepts costMode first last a c = true := by
  apply (accepts_exact costMode first last a c).mpr
  refine ⟨_,simulation_trans costMode first middle last _ _
    (solve_simulation costMode first middle) (solve_simulation costMode middle last),b,?_,?_⟩
  · exact List.contains_iff_mem.mp one
  · exact List.contains_iff_mem.mp two

theorem behavior_reverse (old new : Model) :
    Simulation false new old (fun b a => (a,b) ∈ solve false old new) := by
  constructor
  · intro b a member
    have observed := (seed_exact old new a b).mp
      ((solve_simulation false old new).observable a b member)
    exact (seed_exact new old b a).mpr
      ⟨observed.2.1,observed.1,observed.2.2.1.symm,observed.2.2.2.symm⟩
  · intro b a member
    have steps := (solve_simulation false old new).transition a b member
    constructor
    · intro newEdge present
      obtain ⟨oldEdge,oldOut,label,_,targets⟩ := steps.2 newEdge present
      exact ⟨oldEdge,oldOut,label.symm,by simp [CostBound],targets⟩
    · intro oldEdge present
      obtain ⟨newEdge,newOut,label,_,targets⟩ := steps.1 oldEdge present
      exact ⟨newEdge,newOut,label.symm,by simp [CostBound],targets⟩

theorem behavior_symmetric (old new : Model) (a b : Nat) :
    accepts false old new a b = true ↔ accepts false new old b a = true := by
  constructor
  · intro accepted
    apply (accepts_exact false new old b a).mpr
    exact ⟨_,behavior_reverse old new,List.contains_iff_mem.mp accepted⟩
  · intro accepted
    apply (accepts_exact false old new a b).mpr
    exact ⟨_,behavior_reverse new old,List.contains_iff_mem.mp accepted⟩

end FiniteSystem
