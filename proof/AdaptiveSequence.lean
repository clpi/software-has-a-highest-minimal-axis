import AdaptiveFrontier
import IncrementalSystemPolicy

namespace AdaptiveSequence

set_option Elab.async false

open Lean OnlineSystems AdaptiveSystem

def core (amount : Nat) (value : Core) : Core :=
  {value with nextSeq := value.nextSeq + amount}

def state (amount : Nat) (value : State) : State :=
  ⟨core amount value.core,value.remaining,value.valid⟩

theorem state_ext (left right : State) (sameCore : left.core = right.core)
    (sameBudget : left.remaining = right.remaining) : left = right := by
  cases left
  cases right
  cases sameCore
  cases sameBudget
  rfl

theorem resolve_core (amount : Nat) (value : Core) (mode : Bool)
    (before after : FiniteSystem.Model) :
    (resolve (core amount value) mode before after).1 =
      core amount (resolve value mode before after).1 := rfl

theorem resolve_value (amount : Nat) (value : Core) (mode : Bool)
    (before after : FiniteSystem.Model) :
    (resolve (core amount value) mode before after).2 =
      (resolve value mode before after).2 := rfl

theorem perform_core (amount : Nat) (value : Core) (edge : FiniteSystem.Edge) :
    (perform (core amount value) edge).map Prod.fst =
      (perform value edge).map (fun result => core amount result.1) := by
  simp only [perform,resolve,core,bind,Except.bind,pure,Except.pure]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem migrate_core (amount : Nat) (value : Core) (model : FiniteSystem.Model)
    (node : Nat) (overhead : List Nat) :
    (migrate (core amount value) model node overhead).map Prod.fst =
      (migrate value model node overhead).map (fun result => core amount result.1) := by
  simp only [migrate,resolve,core,bind,Except.bind,pure,Except.pure]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · simp only [Except.map,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem migrateOne_state (amount : Nat) (value : State) (candidate : Candidate) :
    migrateOne (state amount value) candidate =
      (migrateOne value candidate).map (state amount) := by
  have same := migrate_core amount value.core candidate.model candidate.node candidate.overhead
  cases budget : value.remaining with
  | zero => simp only [migrateOne,state,budget,Except.map]
  | succ remaining =>
    simp only [migrateOne,state,budget]
    split
    next message left =>
      split
      next other right =>
        simp only [left,right,Except.map,Except.error.injEq] at same
        simpa only [Except.map] using congrArg (Except.error (α := State)) same
      next original receipt right =>
        simp only [left,right,Except.map] at same
        cases same
    next shifted receipt left =>
      split
      next message right =>
        simp only [left,right,Except.map] at same
        cases same
      next original other right =>
        simp only [left,right,Except.map,Except.ok.injEq] at same
        simp only [Except.map]
        apply congrArg Except.ok
        exact state_ext _ _ same rfl

theorem follow_state (amount : Nat) (providers : List Candidate) (value : State)
    (route : List Nat) :
    follow providers (state amount value) route =
      (follow providers value route).map (state amount) := by
  induction route generalizing value with
  | nil => rfl
  | cons ident route ih =>
    simp only [follow,bind,Except.bind,pure,Except.pure]
    cases found : providers[ident]? with
    | none => rfl
    | some candidate =>
      simp only [migrateOne_state]
      cases moved : migrateOne value candidate with
      | error message => rfl
      | ok destination => exact ih destination

theorem actions_state (amount : Nat) (providers : List Candidate) (value : State) :
    actions providers (state amount value) = actions providers value := by
  simp only [actions,schedules,state]
  apply AdaptiveFrontier.flatMap_congr_members
  intro route _
  change (match follow providers (state amount value) route with
    | .error _ => []
    | .ok destination => (AutomataControl.actions destination.core.active
        (controlState destination)).map (fun move => (⟨route,move⟩ : Action))) = _
  rw [follow_state]
  cases followed : follow providers value route <;> rfl

theorem outcomes_state (amount : Nat) (providers : List Candidate) (value : State)
    (action : Action) :
    outcomes providers (state amount value) action = outcomes providers value action := by
  simp only [outcomes,follow_state]
  cases follow providers value action.route <;> rfl

theorem clocked_core (amount : Nat) (value : Core) :
    clocked (core amount value) = core amount (clocked value) := by
  simp [clocked,core,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem executeMove_state (amount : Nat) (value : State) (move : Move) :
    executeMove (state amount value) move =
      (executeMove value move).map (state amount) := by
  cases move with
  | none =>
    simp only [executeMove,state,core]
    split
    · congr 1
      apply state_ext
      · exact clocked_core amount value.core
      · rfl
    · rfl
  | some edge =>
    have same := perform_core amount value.core edge
    simp only [executeMove,state]
    split
    next message left =>
      split
      next other right =>
        simp only [left,right,Except.map,Except.error.injEq] at same
        simpa only [Except.map] using congrArg (Except.error (α := State)) same
      next original receipt right =>
        simp only [left,right,Except.map] at same
        cases same
    next shifted receipt left =>
      split
      next message right =>
        simp only [left,right,Except.map] at same
        cases same
      next original other right =>
        simp only [left,right,Except.map,Except.ok.injEq] at same
        simp only [Except.map]
        apply congrArg Except.ok
        apply state_ext
        · change clocked shifted = core amount (clocked original)
          rw [same,clocked_core]
        · rfl

theorem commit_state (amount : Nat) (providers : List Candidate) (value : State)
    (action : Action) (outcome : Move) :
    commit providers (state amount value) action outcome =
      (commit providers value action outcome).map (state amount) := by
  simp only [commit,actions_state,outcomes_state,follow_state,bind,Except.bind,pure,Except.pure]
  split
  · rfl
  · split
    · rfl
    · cases followed : follow providers value action.route with
      | error message => rfl
      | ok destination => exact executeMove_state amount destination outcome

theorem next_state (amount : Nat) (providers : List Candidate) (value : State)
    (action : Action) (outcome : Move) :
    next providers (state amount value) action outcome =
      state amount (next providers value action outcome) := by
  simp only [next,commit_state]
  cases commit providers value action outcome <;> rfl

theorem enumerate_state (amount : Nat) (providers : List Candidate) (horizon : Nat)
    (value : State) :
    AdaptiveFrontier.enumerate (AdaptiveFrontier.resourceModel providers) horizon (state amount value) =
      AdaptiveFrontier.enumerate (AdaptiveFrontier.resourceModel providers) horizon value := by
  induction horizon generalizing value with
  | zero => rfl
  | succ horizon ih =>
    have acts (value : State) : (AdaptiveFrontier.resourceModel providers).actions (state amount value) =
        (AdaptiveFrontier.resourceModel providers).actions value := actions_state amount providers value
    have outs (value : State) (action : Action) :
        (AdaptiveFrontier.resourceModel providers).outcomes (state amount value) action =
        (AdaptiveFrontier.resourceModel providers).outcomes value action := outcomes_state amount providers value action
    have steps (value : State) (action : Action) (outcome : Move) :
        (AdaptiveFrontier.resourceModel providers).next (state amount value) action outcome =
        state amount ((AdaptiveFrontier.resourceModel providers).next value action outcome) :=
      next_state amount providers value action outcome
    simp only [AdaptiveFrontier.enumerate,acts,outs,steps,ih]

theorem policyLeaves_state (amount : Nat) (providers : List Candidate) (horizon : Nat)
    (value : State) (policy : OptimalController.Policy Action Move horizon) :
    AdaptiveFrontier.policyLeaves (AdaptiveFrontier.resourceModel providers) (state amount value) policy =
      (AdaptiveFrontier.policyLeaves (AdaptiveFrontier.resourceModel providers) value policy).map
        (state amount) := by
  induction horizon generalizing value with
  | zero => cases policy; rfl
  | succ horizon ih =>
    cases policy with
    | step action continuation =>
      have outs (value : State) (action : Action) :
          (AdaptiveFrontier.resourceModel providers).outcomes (state amount value) action =
          (AdaptiveFrontier.resourceModel providers).outcomes value action := outcomes_state amount providers value action
      have steps (value : State) (action : Action) (outcome : Move) :
          (AdaptiveFrontier.resourceModel providers).next (state amount value) action outcome =
          state amount ((AdaptiveFrontier.resourceModel providers).next value action outcome) :=
        next_state amount providers value action outcome
      simp only [AdaptiveFrontier.policyLeaves,outs,steps,ih,List.map_flatMap]

theorem maximum_map {X Y : Type} (values : List X) (f : X → Y) (g : Y → Nat) :
    OptimalController.maximum (values.map f) g =
      OptimalController.maximum values (fun value => g (f value)) := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp only [List.map_cons,OptimalController.maximum,ih]

theorem cost_state (amount : Nat) (providers : List Candidate) (horizon : Nat)
    (value : State) (tree : AdaptiveFrontier.Tree Action Move) (axis : Nat) :
    AdaptiveFrontier.cost (AdaptiveFrontier.resourceModel providers) horizon (state amount value) tree axis =
      AdaptiveFrontier.cost (AdaptiveFrontier.resourceModel providers) horizon value tree axis := by
  simp only [AdaptiveFrontier.cost,AdaptiveFrontier.leaves,policyLeaves_state,maximum_map]
  rfl

theorem encode_state (amount : Nat) (providers : List Candidate) (dimensions horizon first : Nat)
    (value : State) (trees : List (AdaptiveFrontier.Tree Action Move)) :
    AdaptiveFrontier.encode (AdaptiveFrontier.resourceModel providers) dimensions horizon
        (state amount value) first trees =
      AdaptiveFrontier.encode (AdaptiveFrontier.resourceModel providers) dimensions horizon value first trees := by
  induction trees generalizing first with
  | nil => rfl
  | cons tree rest ih =>
    simp only [AdaptiveFrontier.encode,AdaptiveFrontier.point,AdaptiveFrontier.profile,cost_state,ih]

theorem paretoState_state (amount : Nat) (providers : List Candidate) (dimensions horizon : Nat)
    (value : State) :
    AdaptiveFrontier.paretoState (AdaptiveFrontier.resourceModel providers) dimensions horizon (state amount value) =
      AdaptiveFrontier.paretoState (AdaptiveFrontier.resourceModel providers) dimensions horizon value := by
  simp only [AdaptiveFrontier.paretoState,AdaptiveFrontier.catalogue,enumerate_state,encode_state]

def advancePrepared (amount : Nat) (prepared : AdaptiveFrontier.Prepared) : AdaptiveFrontier.Prepared := {
  providers := prepared.providers,horizon := prepared.horizon,state := state amount prepared.state
  trees := prepared.trees
  treesExact := prepared.treesExact.trans (enumerate_state amount _ _ _).symm
  table := prepared.table
  tableExact := prepared.tableExact.trans (paretoState_state amount _ _ _ _).symm }

theorem advancePrepared_trees (amount : Nat) (prepared : AdaptiveFrontier.Prepared) :
    (advancePrepared amount prepared).trees = prepared.trees := rfl

theorem advancePrepared_table (amount : Nat) (prepared : AdaptiveFrontier.Prepared) :
    (advancePrepared amount prepared).table = prepared.table := rfl

theorem scalar_fresh_state (amount : Nat) (providers : List Candidate) (weights : List Nat)
    (dimensions horizon : Nat) (value : State) :
    IncrementalPolicy.fresh (IncrementalSystemPolicy.scalarModel providers weights)
        (fun _ => true) dimensions horizon (state amount value) =
      IncrementalPolicy.fresh (IncrementalSystemPolicy.scalarModel providers weights)
        (fun _ => true) dimensions horizon value := by
  induction horizon generalizing value with
  | zero => rfl
  | succ horizon ih =>
    have acts (value : State) : (IncrementalSystemPolicy.scalarModel providers weights).actions (state amount value) =
        (IncrementalSystemPolicy.scalarModel providers weights).actions value := actions_state amount providers value
    have outs (value : State) (action : Action) :
        (IncrementalSystemPolicy.scalarModel providers weights).outcomes (state amount value) action =
        (IncrementalSystemPolicy.scalarModel providers weights).outcomes value action := outcomes_state amount providers value action
    have steps (value : State) (action : Action) (outcome : Move) :
        (IncrementalSystemPolicy.scalarModel providers weights).next (state amount value) action outcome =
        state amount ((IncrementalSystemPolicy.scalarModel providers weights).next value action outcome) :=
      next_state amount providers value action outcome
    simp only [IncrementalPolicy.fresh,acts,outs,steps,ih]

def advanceScalar (amount : Nat) (prepared : IncrementalSystemPolicy.ScalarPrepared) :
    IncrementalSystemPolicy.ScalarPrepared := {
  providers := prepared.providers,weights := prepared.weights,horizon := prepared.horizon
  state := state amount prepared.state,samples := prepared.samples
  samplesExact := prepared.samplesExact.trans (scalar_fresh_state amount _ _ _ _ _).symm }

theorem advanceScalar_samples (amount : Nat) (prepared : IncrementalSystemPolicy.ScalarPrepared) :
    (advanceScalar amount prepared).samples = prepared.samples := rfl

end AdaptiveSequence
