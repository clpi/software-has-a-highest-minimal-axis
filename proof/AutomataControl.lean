import FiniteSystem
import OptimalController

namespace AutomataControl

open SystemSemantics

structure State where
  node : Nat
  accumulated : List Nat
  deriving DecidableEq, Repr

abbrev Move := Option FiniteSystem.Edge

def owner (machine : FiniteSystem.Model) (state : State) : Nat :=
  machine.owners[state.node]?.getD 0

/- A missing move is an explicit halted self-step. It is never a fabricated
   automaton transition. All actual edges keep their labels and resources. -/
def moves (machine : FiniteSystem.Model) (state : State) : List Move :=
  match FiniteSystem.outgoing machine state.node with
  | [] => [none]
  | edge :: edges => (edge :: edges).map some

theorem moves_nonempty (machine : FiniteSystem.Model) (state : State) : moves machine state ≠ [] := by
  unfold moves
  cases FiniteSystem.outgoing machine state.node <;> simp

def actions (machine : FiniteSystem.Model) (state : State) : List Move :=
  if owner machine state = 0 then moves machine state else [none]

def outcomes (machine : FiniteSystem.Model) (state : State) (action : Move) : List Move :=
  if owner machine state = 0 then [action] else moves machine state

theorem actions_nonempty (machine : FiniteSystem.Model) (state : State) : actions machine state ≠ [] := by
  unfold actions
  split
  · exact moves_nonempty _ _
  · simp

theorem outcomes_nonempty (machine : FiniteSystem.Model) (state : State) (action : Move) :
    outcomes machine state action ≠ [] := by
  unfold outcomes
  split
  · simp
  · exact moves_nonempty _ _

def successor (modes : List Accumulation) (state : State) : Move → State
  | none => state
  | some edge => ⟨edge.target,(listMixed modes).compose state.accumulated edge.cost⟩

def potential (weights costs : List Nat) : Nat :=
  OptimalController.weighted (List.range weights.length) (ListCost.read weights) (ListCost.read costs)

def charge (modes : List Accumulation) (weights : List Nat) (state : State) (move : Move) : Nat :=
  potential weights (successor modes state move).accumulated - potential weights state.accumulated

theorem potential_monotone (weights left right : List Nat) (bound : ListCost.LE left right) :
    potential weights left ≤ potential weights right :=
  OptimalController.weighted_mono _ _ _ _ (fun index _ => bound index)

theorem successor_potential_grows (modes : List Accumulation) (weights : List Nat)
    (state : State) (move : Move) :
    potential weights state.accumulated ≤ potential weights (successor modes state move).accumulated := by
  cases move with
  | none => exact Nat.le_refl _
  | some edge => exact potential_monotone _ _ _ (mixed_grows modes state.accumulated edge.cost)

theorem charge_exact (modes : List Accumulation) (weights : List Nat) (state : State) (move : Move) :
    potential weights state.accumulated + charge modes weights state move =
      potential weights (successor modes state move).accumulated := by
  have bound := successor_potential_grows modes weights state move
  unfold charge
  omega

def model (machine : FiniteSystem.Model) (modes : List Accumulation) :
    OptimalController.Model (List Nat) State Move Move where
  actions := actions machine
  actionsNonempty := actions_nonempty machine
  outcomes := outcomes machine
  outcomesNonempty := fun state action _ => outcomes_nonempty machine state action
  next := fun state _ move => successor modes state move
  cost := fun weights state _ move => charge modes weights state move
  terminal := fun _ _ => 0

/- The argument future counts transitions after the current choice. Thus the
   selected action solves a commitment with total horizon future + 1. -/
def choose (machine : FiniteSystem.Model) (modes : List Accumulation) (weights : List Nat)
    (future : Nat) (state : State) : Move :=
  OptimalController.selectAction (model machine modes) weights
    (OptimalController.value (model machine modes) weights future) state

theorem choose_optimal (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (future : Nat) (state : State) :
    choose machine modes weights future state ∈ actions machine state ∧
    ∀ action, action ∈ actions machine state →
      OptimalController.value (model machine modes) weights (future + 1) state ≤
      OptimalController.score (model machine modes) weights
        (OptimalController.value (model machine modes) weights future) state action :=
  OptimalController.selectAction_spec (model machine modes) weights
    (OptimalController.value (model machine modes) weights future) state

theorem policy_optimal (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (horizon : Nat) (state : State)
    (policy : OptimalController.Policy Move Move horizon)
    (valid : OptimalController.Admissible (model machine modes) state policy) :
    OptimalController.worst (model machine modes) weights state
        (OptimalController.optimize (model machine modes) weights horizon state) ≤
      OptimalController.worst (model machine modes) weights state policy :=
  OptimalController.policy_optimal (model machine modes) weights horizon state policy valid

theorem selected_outcome_bound (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (future : Nat) (state : State) (move : Move)
    (legal : move ∈ outcomes machine state (choose machine modes weights future state)) :
    charge modes weights state move +
      OptimalController.value (model machine modes) weights future (successor modes state move) ≤
      OptimalController.value (model machine modes) weights (future + 1) state :=
  OptimalController.selected_outcome_bound (model machine modes) weights future state move legal

theorem moves_exact (machine : FiniteSystem.Model) (state : State) (move : Move) :
    move ∈ moves machine state ↔
      (move = none ∧ FiniteSystem.outgoing machine state.node = []) ∨
      ∃ edge, move = some edge ∧ edge ∈ FiniteSystem.outgoing machine state.node := by
  unfold moves
  cases edges : FiniteSystem.outgoing machine state.node with
  | nil => simp
  | cons edge rest =>
    constructor
    · intro member
      obtain ⟨e,present,same⟩ := List.mem_map.mp member
      exact Or.inr ⟨e,same.symm,present⟩
    · intro classified
      rcases classified with ⟨_,impossible⟩ | ⟨e,same,present⟩
      · contradiction
      · exact List.mem_map.mpr ⟨e,present,same.symm⟩

theorem legal_outcome (machine : FiniteSystem.Model) (state : State) (action move : Move)
    (actionLegal : action ∈ actions machine state) (outcomeLegal : move ∈ outcomes machine state action) :
    move ∈ moves machine state := by
  unfold actions at actionLegal
  unfold outcomes at outcomeLegal
  by_cases system : owner machine state = 0
  · rw [if_pos system] at actionLegal outcomeLegal
    have same := List.mem_singleton.mp outcomeLegal
    exact same ▸ actionLegal
  · rw [if_neg system] at outcomeLegal
    exact outcomeLegal

theorem real_move (machine : FiniteSystem.Model) (state : State) (edge : FiniteSystem.Edge)
    (member : some edge ∈ moves machine state) :
    (FiniteSystem.machine machine).step state.node edge.label edge.cost edge.target := by
  have included : edge ∈ FiniteSystem.outgoing machine state.node := by
    rcases (moves_exact machine state (some edge)).mp member with impossible | ⟨e,same,present⟩
    · cases impossible.1
    · cases Option.some.inj same
      exact present
  obtain ⟨present,source⟩ := List.mem_filter.mp included
  exact ⟨edge,present,of_decide_eq_true source,rfl,rfl,rfl⟩

structure Measurement where
  move : Move
  next : State
  cost : Nat
  deriving DecidableEq, Repr

def execute (modes : List Accumulation) (weights : List Nat) (state : State) (move : Move) : Measurement :=
  ⟨move,successor modes state move,charge modes weights state move⟩

def checked (machine : FiniteSystem.Model) (modes : List Accumulation) (weights : List Nat)
    (state : State) (action : Move) (measurement : Measurement) : Bool :=
  decide (action ∈ actions machine state ∧ measurement.move ∈ outcomes machine state action ∧
    measurement.next = successor modes state measurement.move ∧
    measurement.cost = charge modes weights state measurement.move)

def accept (machine : FiniteSystem.Model) (modes : List Accumulation) (weights : List Nat)
    (state : State) (action : Move) (measurement : Measurement) : Option State :=
  if checked machine modes weights state action measurement then some measurement.next else none

theorem execute_checked (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (state : State) (action move : Move)
    (actionLegal : action ∈ actions machine state) (outcomeLegal : move ∈ outcomes machine state action) :
    checked machine modes weights state action (execute modes weights state move) = true :=
  decide_eq_true ⟨actionLegal,outcomeLegal,rfl,rfl⟩

theorem checked_exact (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (state : State) (action : Move) (measurement : Measurement) :
    checked machine modes weights state action measurement = true ↔
      action ∈ actions machine state ∧ measurement.move ∈ outcomes machine state action ∧
      measurement.next = successor modes state measurement.move ∧
      measurement.cost = charge modes weights state measurement.move := by
  simp only [checked,decide_eq_true_eq]

theorem accepted_transition (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (state : State) (action : Move) (measurement : Measurement)
    (next : State) (accepted : accept machine modes weights state action measurement = some next) :
    measurement.next = next ∧
      (measurement.move = none ∧ FiniteSystem.outgoing machine state.node = [] ∧
          next = state ∧ measurement.cost = 0 ∨
        ∃ edge, measurement.move = some edge ∧
          (FiniteSystem.machine machine).step state.node edge.label edge.cost edge.target ∧
          next = ⟨edge.target,(listMixed modes).compose state.accumulated edge.cost⟩ ∧
          potential weights state.accumulated + measurement.cost = potential weights next.accumulated) := by
  unfold accept at accepted
  split at accepted
  next success =>
    have actual := (checked_exact machine modes weights state action measurement).mp success
    have same := Option.some.inj accepted
    refine ⟨same,?_⟩
    have member := legal_outcome machine state action measurement.move actual.1 actual.2.1
    rcases (moves_exact machine state measurement.move).mp member with ⟨halt,empty⟩ | ⟨edge,move,edgeMember⟩
    · left
      have nextEq : next = state := by
        rw [← same,actual.2.2.1,halt]
        rfl
      exact ⟨halt,empty,nextEq,by rw [actual.2.2.2,halt]; simp [charge,successor]⟩
    · right
      refine ⟨edge,move,real_move machine state edge (move ▸ member),?_,?_⟩
      · rw [← same,actual.2.2.1,move]
        rfl
      · rw [← same,actual.2.2.1,actual.2.2.2]
        exact charge_exact modes weights state measurement.move
  next failure => contradiction

theorem maximum_add_constant {A : Type} (values : List A) (score : A → Nat) (constant : Nat)
    (nonempty : values ≠ []) :
    OptimalController.maximum values (fun value => score value + constant) =
      OptimalController.maximum values score + constant := by
  induction values with
  | nil => contradiction
  | cons first rest ih =>
    cases rest with
    | nil => simp [OptimalController.maximum]
    | cons second tail =>
      change max (score first + constant)
        (OptimalController.maximum (second :: tail) (fun value => score value + constant)) = _
      rw [ih (by simp)]
      exact Nat.add_max_add_right _ _ _

def finalWorst (machine : FiniteSystem.Model) (modes : List Accumulation) (weights : List Nat) :
    {horizon : Nat} → State → OptimalController.Policy Move Move horizon → Nat
  | 0, state, .stop => potential weights state.accumulated
  | _ + 1, state, .step action after =>
    OptimalController.maximum (outcomes machine state action)
      (fun move => finalWorst machine modes weights (successor modes state move) (after move))

theorem worst_telescopes (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (horizon : Nat) (state : State)
    (policy : OptimalController.Policy Move Move horizon) :
    OptimalController.worst (model machine modes) weights state policy +
        potential weights state.accumulated = finalWorst machine modes weights state policy := by
  induction horizon generalizing state with
  | zero => cases policy; simp [OptimalController.worst,model,finalWorst]
  | succ horizon ih =>
    cases policy with
    | step action after =>
      change OptimalController.maximum (outcomes machine state action)
          (fun move => charge modes weights state move +
            OptimalController.worst (model machine modes) weights (successor modes state move) (after move)) +
          potential weights state.accumulated = _
      rw [← maximum_add_constant _ _ _ (outcomes_nonempty machine state action)]
      apply OptimalController.maximum_congr
      intro move _
      have telescope := ih (successor modes state move) (after move)
      have increment := charge_exact modes weights state move
      omega

theorem final_policy_optimal (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (horizon : Nat) (state : State)
    (policy : OptimalController.Policy Move Move horizon)
    (valid : OptimalController.Admissible (model machine modes) state policy) :
    finalWorst machine modes weights state
        (OptimalController.optimize (model machine modes) weights horizon state) ≤
      finalWorst machine modes weights state policy := by
  have bounded := Nat.add_le_add_right (policy_optimal machine modes weights horizon state policy valid)
    (potential weights state.accumulated)
  rwa [worst_telescopes,worst_telescopes] at bounded

theorem selected_accumulated_bound (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (future : Nat) (state : State) (move : Move)
    (legal : move ∈ outcomes machine state (choose machine modes weights future state)) :
    potential weights (successor modes state move).accumulated +
        OptimalController.value (model machine modes) weights future (successor modes state move) ≤
      potential weights state.accumulated +
        OptimalController.value (model machine modes) weights (future + 1) state := by
  have bounded := selected_outcome_bound machine modes weights future state move legal
  have increment := charge_exact modes weights state move
  omega

def tick (machine : FiniteSystem.Model) (modes : List Accumulation) (weights : List Nat)
    (future : Nat) (state : State) (move : Move) : Option Measurement :=
  let action := choose machine modes weights future state
  let measured := execute modes weights state move
  if checked machine modes weights state action measured then some measured else none

theorem tick_accepts_legal (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (future : Nat) (state : State) (move : Move)
    (legal : move ∈ outcomes machine state (choose machine modes weights future state)) :
    tick machine modes weights future state move = some (execute modes weights state move) := by
  have check := execute_checked machine modes weights state _ move
    (choose_optimal machine modes weights future state).1 legal
  simp only [tick,check,if_true]

theorem tick_measured_bound (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (future : Nat) (state : State) (move : Move) (measurement : Measurement)
    (executed : tick machine modes weights future state move = some measurement) :
    measurement = execute modes weights state move ∧
      accept machine modes weights state (choose machine modes weights future state) measurement =
        some measurement.next ∧
      measurement.cost + OptimalController.value (model machine modes) weights future measurement.next ≤
        OptimalController.value (model machine modes) weights (future + 1) state := by
  unfold tick at executed
  dsimp only at executed
  split at executed
  next check =>
    have same := (Option.some.inj executed).symm
    subst measurement
    have verified := (checked_exact machine modes weights state _ _).mp check
    refine ⟨rfl,?_,?_⟩
    · simp only [accept,check,if_true]
    · exact selected_outcome_bound machine modes weights future state move verified.2.1
  next rejected => contradiction

theorem wrong_measurement_refused (machine : FiniteSystem.Model) (modes : List Accumulation)
    (weights : List Nat) (state : State) (action : Move) (measurement : Measurement)
    (wrong : measurement.next ≠ successor modes state measurement.move ∨
      measurement.cost ≠ charge modes weights state measurement.move) :
    accept machine modes weights state action measurement = none := by
  unfold accept
  split
  next check =>
    have verified := (checked_exact machine modes weights state action measurement).mp check
    exact False.elim (wrong.elim (fun bad => bad verified.2.2.1) (fun bad => bad verified.2.2.2))
  next rejected => rfl

namespace Controls

def modes : List Accumulation := [.additive,.peak]
def machine : FiniteSystem.Model :=
  ⟨[0,0,0,0],[0,1,0,0],
    [⟨0,0,[1,5],1⟩,⟨0,1,[4,2],2⟩,⟨1,2,[10,1],3⟩,⟨1,3,[3,9],3⟩]⟩
def initial : State := ⟨0,[]⟩

theorem one_step_choice : choose machine modes [1,1] 0 initial = some ⟨0,0,[1,5],1⟩ := by decide

theorem two_step_choice : choose machine modes [1,1] 1 initial = some ⟨0,1,[4,2],2⟩ := by decide

theorem environment_keeps_all_outcomes :
    outcomes machine ⟨1,[1,5]⟩ none = [some ⟨1,2,[10,1],3⟩,some ⟨1,3,[3,9],3⟩] := by decide

theorem peak_is_carried : charge modes [0,1] ⟨0,[0,10]⟩ (some ⟨0,0,[0,5],1⟩) = 0 := by decide

theorem halted_self_step :
    tick machine modes [1,1] 3 ⟨3,[5,10]⟩ none = some ⟨none,⟨3,[5,10]⟩,0⟩ := by decide

end Controls

end AutomataControl
