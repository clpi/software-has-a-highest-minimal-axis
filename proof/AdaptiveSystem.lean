import SystemRuntimeProofs

namespace AdaptiveSystem

open Lean SystemSemantics OnlineSystems

structure Candidate where
  model : FiniteSystem.Model
  node : Nat
  overhead : List Nat
  deriving DecidableEq, Repr

structure State where
  core : Core
  remaining : Nat
  valid : SystemRuntimeProofs.Valid core

abbrev Move := Option FiniteSystem.Edge

structure Action where
  route : List Nat
  move : Move
  deriving DecidableEq, Repr, Inhabited

def validB (core : Core) : Bool :=
  (FiniteSystem.solve true core.baseline core.active).contains (core.referenceNode,core.node) &&
    FiniteSystem.costLE core.actualCost core.referenceCost

theorem validB_exact (core : Core) : validB core = true ↔ SystemRuntimeProofs.Valid core := by
  simp only [validB,Bool.and_eq_true,List.contains_iff_mem,FiniteSystem.costLE_exact,SystemRuntimeProofs.Valid]

def pack (core : Core) (remaining : Nat) : Except String State :=
  if valid : validB core = true then .ok ⟨core,remaining,(validB_exact core).mp valid⟩
  else .error "current system violates its reference obligation"

theorem pack_total (core : Core) (remaining : Nat) (valid : SystemRuntimeProofs.Valid core) :
    ∃ state, pack core remaining = .ok state ∧ state.core = core ∧ state.remaining = remaining := by
  simp only [pack, (validB_exact core).mpr valid, ↓reduceDIte]
  exact ⟨_,rfl,rfl,rfl⟩

def migrateOne (state : State) (candidate : Candidate) : Except String State :=
  match state.remaining with
  | 0 => .error "total migration budget exhausted"
  | n+1 =>
    match accepted : OnlineSystems.migrate state.core candidate.model candidate.node candidate.overhead with
    | .error message => .error message
    | .ok (core,_) => .ok ⟨core,n,SystemRuntimeProofs.migrate_valid _ _ _ _ _ _ accepted⟩

def follow (providers : List Candidate) : State → List Nat → Except String State
  | state, [] => .ok state
  | state, id :: route => do
    let some candidate := providers[id]? | throw "migration provider outside catalogue"
    let moved ← migrateOne state candidate
    follow providers moved route

def routes (ids : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: ids.flatMap (fun id => (routes ids n).map (List.cons id))

def schedules (providers : List Candidate) (state : State) : List (List Nat) :=
  routes (List.range providers.length) state.remaining

theorem routes_exact (ids : List Nat) (budget : Nat) (route : List Nat) :
    route ∈ routes ids budget ↔ route.length ≤ budget ∧ ∀ id ∈ route, id ∈ ids := by
  induction budget generalizing route with
  | zero => cases route <;> simp [routes]
  | succ budget ih =>
    cases route with
    | nil => simp [routes]
    | cons id rest =>
      simp only [routes,List.mem_cons,List.cons_ne_self,List.cons.injEq,List.mem_flatMap,List.mem_map]
      constructor
      · rintro (impossible | ⟨first,member,tail,listed,equal⟩)
        · cases impossible
        · have heads := equal.1
          have tails := equal.2
          subst first
          subst tail
          obtain ⟨bound,all⟩ := (ih rest).mp listed
          exact ⟨by simpa using Nat.succ_le_succ bound,
            fun value present => by rcases present with rfl | present; exact member; exact all value present⟩
      · rintro ⟨bound,all⟩
        right
        refine ⟨id,all id (Or.inl rfl),rest,(ih rest).mpr ⟨?_,?_⟩,rfl,rfl⟩
        · exact Nat.le_of_succ_le_succ bound
        · exact fun value present => all value (Or.inr present)

theorem schedules_complete (providers : List Candidate) (state : State) (route : List Nat) :
    route ∈ schedules providers state ↔
      route.length ≤ state.remaining ∧ ∀ id ∈ route, id < providers.length := by
  simpa only [schedules,List.mem_range] using routes_exact (List.range providers.length) state.remaining route

theorem empty_schedule (providers : List Candidate) (state : State) : [] ∈ schedules providers state :=
  (schedules_complete providers state []).mpr ⟨Nat.zero_le _,by simp⟩

def controlState (state : State) : AutomataControl.State := ⟨state.core.node,state.core.actualCost⟩

def actions (providers : List Candidate) (state : State) : List Action :=
  (schedules providers state).flatMap (fun route =>
    match follow providers state route with
    | .error _ => []
    | .ok destination =>
      (AutomataControl.actions destination.core.active (controlState destination)).map (fun move => ⟨route,move⟩))

def outcomes (providers : List Candidate) (state : State) (action : Action) : List Move :=
  match follow providers state action.route with
  | .error _ => [none]
  | .ok destination => AutomataControl.outcomes destination.core.active (controlState destination) action.move

theorem actions_exact (providers : List Candidate) (state : State) (action : Action) :
    action ∈ actions providers state ↔
      action.route ∈ schedules providers state ∧
      ∃ destination, follow providers state action.route = .ok destination ∧
        action.move ∈ AutomataControl.actions destination.core.active (controlState destination) := by
  constructor
  · intro present
    obtain ⟨route,listed,present⟩ := List.mem_flatMap.mp present
    cases followed : follow providers state route with
    | error message => simp [followed] at present
    | ok destination =>
      have mapped : action ∈ (AutomataControl.actions destination.core.active (controlState destination)).map
          (fun move => ({route := route,move := move} : Action)) := by simpa only [followed] using present
      obtain ⟨move,legal,equal⟩ := List.mem_map.mp mapped
      cases equal
      exact ⟨listed,destination,followed,legal⟩
  · rintro ⟨listed,destination,followed,legal⟩
    apply List.mem_flatMap.mpr
    refine ⟨action.route,listed,?_⟩
    rw [followed]
    exact List.mem_map.mpr ⟨action.move,legal,by cases action; rfl⟩

theorem actions_nonempty (providers : List Candidate) (state : State) : actions providers state ≠ [] := by
  obtain ⟨move,member⟩ := List.exists_mem_of_ne_nil _ (AutomataControl.actions_nonempty state.core.active (controlState state))
  have present : ({route := [],move := move} : Action) ∈ actions providers state :=
    (actions_exact providers state _).mpr ⟨empty_schedule providers state,state,rfl,member⟩
  intro empty
  simp only [empty,List.not_mem_nil] at present

theorem outcomes_nonempty (providers : List Candidate) (state : State) (action : Action) :
    outcomes providers state action ≠ [] := by
  unfold outcomes
  cases follow providers state action.route with
  | error message => simp
  | ok destination => exact AutomataControl.outcomes_nonempty _ _ _

def clocked (core : Core) : Core :=
  {core with horizon := core.horizon-1,nextSeq := core.nextSeq+1}

theorem clocked_valid (core : Core) (valid : SystemRuntimeProofs.Valid core) :
    SystemRuntimeProofs.Valid (clocked core) := valid

def executeMove (state : State) : Move → Except String State
  | none =>
    if FiniteSystem.outgoing state.core.active state.core.node = [] then
      .ok ⟨clocked state.core,state.remaining,clocked_valid state.core state.valid⟩
    else .error "halt is unavailable while an execution edge is enabled"
  | some edge =>
    match accepted : OnlineSystems.perform state.core edge with
    | .error message => .error message
    | .ok (core,_) => .ok ⟨clocked core,state.remaining,
        clocked_valid core (SystemRuntimeProofs.perform_valid _ _ _ _ accepted)⟩

def commit (providers : List Candidate) (state : State) (action : Action) (outcome : Move) : Except String State := do
  if !(actions providers state).contains action then throw "joint action is not admitted"
  if !(outcomes providers state action).contains outcome then throw "joint outcome is not admitted"
  let destination ← follow providers state action.route
  executeMove destination outcome

def next (providers : List Candidate) (state : State) (action : Action) (outcome : Move) : State :=
  (commit providers state action outcome).toOption.getD state

theorem executeMove_total (state : State) (move : Move)
    (legal : move ∈ AutomataControl.moves state.core.active (controlState state)) :
    ∃ successor, executeMove state move = .ok successor := by
  rcases (AutomataControl.moves_exact state.core.active (controlState state) move).mp legal with
    ⟨halt,empty⟩ | ⟨edge,equal,present⟩
  · subst move
    simp only [controlState] at empty
    refine ⟨⟨clocked state.core,state.remaining,clocked_valid state.core state.valid⟩,?_⟩
    simp only [executeMove,empty,↓reduceIte]
  · subst move
    have enabled := (FiniteSystem.outgoing_exact _ _ _).mp present
    obtain ⟨core,receipt,accepted⟩ := SystemRuntimeProofs.perform_total state.core edge state.valid enabled
    refine ⟨⟨clocked core,state.remaining,clocked_valid core (SystemRuntimeProofs.perform_valid _ _ _ _ accepted)⟩,?_⟩
    simp only [executeMove]
    split
    next message equation => rw [accepted] at equation; cases equation
    next moved receipt equation =>
      have same := Except.ok.inj (equation.symm.trans accepted)
      cases same
      rfl

theorem commit_total (providers : List Candidate) (state : State) (action : Action) (outcome : Move)
    (legal : action ∈ actions providers state) (possible : outcome ∈ outcomes providers state action) :
    ∃ successor, commit providers state action outcome = .ok successor := by
  obtain ⟨_,destination,followed,admitted⟩ := (actions_exact providers state action).mp legal
  have supported : outcome ∈ AutomataControl.outcomes destination.core.active (controlState destination) action.move := by
    simpa only [outcomes,followed] using possible
  obtain ⟨successor,accepted⟩ := executeMove_total destination outcome
    (AutomataControl.legal_outcome _ _ _ _ admitted supported)
  refine ⟨successor,?_⟩
  simp only [commit,List.contains_iff_mem.mpr legal,List.contains_iff_mem.mpr possible,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,followed,accepted,bind,Except.bind,pure,Except.pure]

theorem next_commit (providers : List Candidate) (state : State) (action : Action) (outcome : Move)
    (legal : action ∈ actions providers state) (possible : outcome ∈ outcomes providers state action) :
    commit providers state action outcome = .ok (next providers state action outcome) := by
  obtain ⟨successor,accepted⟩ := commit_total providers state action outcome legal possible
  simp only [next,accepted,Except.toOption,Option.getD_some]

theorem commit_guards (providers : List Candidate) (state : State) (action : Action) (outcome : Move)
    (successor : State) (accepted : commit providers state action outcome = .ok successor) :
    action ∈ actions providers state ∧ outcome ∈ outcomes providers state action ∧
      ∃ destination, follow providers state action.route = .ok destination ∧
        executeMove destination outcome = .ok successor := by
  simp only [commit,bind,Except.bind,pure,Except.pure] at accepted
  split at accepted
  next bad => cases accepted
  next good =>
    split at accepted
    next bad => cases accepted
    next supported =>
      have first : action ∈ actions providers state := by simpa using good
      have second : outcome ∈ outcomes providers state action := by simpa using supported
      cases followed : follow providers state action.route with
      | error message => simp only [followed,Except.bind] at accepted; cases accepted
      | ok destination =>
        exact ⟨first,second,destination,rfl,by simpa only [followed,Except.bind] using accepted⟩

def potential (weights : List Nat) (state : State) : Nat := AutomataControl.potential weights state.core.actualCost

def controller (providers : List Candidate) : OptimalController.Model (List Nat) State Action Move where
  actions := actions providers
  actionsNonempty := actions_nonempty providers
  outcomes := outcomes providers
  outcomesNonempty := fun state action _ => outcomes_nonempty providers state action
  next := next providers
  cost := fun _ _ _ _ => 0
  terminal := potential

abbrev model := controller

def value (providers : List Candidate) (weights : List Nat) (horizon : Nat) (state : State) : Nat :=
  OptimalController.value (controller providers) weights horizon state

def choose (providers : List Candidate) (weights : List Nat) (future : Nat) (state : State) : Action :=
  OptimalController.selectAction (controller providers) weights
    (OptimalController.value (controller providers) weights future) state

theorem choose_optimal (providers : List Candidate) (weights : List Nat) (future : Nat) (state : State) :
    choose providers weights future state ∈ actions providers state ∧
      ∀ alternative, alternative ∈ actions providers state →
        value providers weights (future+1) state ≤
          OptimalController.score (controller providers) weights
            (OptimalController.value (controller providers) weights future) state alternative :=
  OptimalController.selectAction_spec (controller providers) weights
    (OptimalController.value (controller providers) weights future) state

theorem selected_commit_total (providers : List Candidate) (weights : List Nat) (future : Nat) (state : State)
    (outcome : Move) (possible : outcome ∈ outcomes providers state (choose providers weights future state)) :
    ∃ successor, commit providers state (choose providers weights future state) outcome = .ok successor :=
  commit_total providers state _ outcome (choose_optimal providers weights future state).1 possible

theorem selected_outcome_bound (providers : List Candidate) (weights : List Nat) (future : Nat)
    (state : State) (outcome : Move)
    (possible : outcome ∈ outcomes providers state (choose providers weights future state)) :
    value providers weights future (next providers state (choose providers weights future state) outcome) ≤
      value providers weights (future+1) state := by
  simpa only [controller,Nat.zero_add,value] using
    OptimalController.selected_outcome_bound (controller providers) weights future state outcome possible

theorem policy_optimal (providers : List Candidate) (weights : List Nat) (horizon : Nat) (state : State)
    (policy : OptimalController.Policy Action Move horizon)
    (valid : OptimalController.Admissible (controller providers) state policy) :
    OptimalController.worst (controller providers) weights state
      (OptimalController.optimize (controller providers) weights horizon state) ≤
      OptimalController.worst (controller providers) weights state policy :=
  OptimalController.policy_optimal (controller providers) weights horizon state policy valid


theorem migrateOne_actual (state successor : State) (candidate : Candidate)
    (accepted : migrateOne state candidate = .ok successor) :
    ∃ receipt, OnlineSystems.migrate state.core candidate.model candidate.node candidate.overhead =
      .ok (successor.core,receipt) ∧ successor.remaining + 1 = state.remaining := by
  cases budget : state.remaining with
  | zero => simp only [migrateOne,budget] at accepted; cases accepted
  | succ n =>
    simp only [migrateOne,budget] at accepted
    split at accepted
    next message equation => cases accepted
    next core receipt equation =>
      have same := Except.ok.inj accepted
      rw [← same]
      exact ⟨receipt,equation,rfl⟩

theorem follow_cons (providers : List Candidate) (state successor : State) (id : Nat) (route : List Nat)
    (accepted : follow providers state (id :: route) = .ok successor) :
    ∃ candidate moved, providers[id]? = some candidate ∧ migrateOne state candidate = .ok moved ∧
      follow providers moved route = .ok successor := by
  simp only [follow,bind,Except.bind,pure,Except.pure] at accepted
  cases found : providers[id]? with
  | none => simp only [found] at accepted; cases accepted
  | some candidate =>
    cases moved : migrateOne state candidate with
    | error message => simp only [found,moved,Except.bind] at accepted; cases accepted
    | ok destination =>
      exact ⟨candidate,destination,rfl,moved,by simpa only [found,moved,Except.bind] using accepted⟩

theorem follow_budget (providers : List Candidate) (state successor : State) (route : List Nat)
    (accepted : follow providers state route = .ok successor) :
    successor.remaining + route.length = state.remaining := by
  induction route generalizing state with
  | nil =>
    have same := Except.ok.inj accepted
    cases same
    simp
  | cons id rest ih =>
    obtain ⟨candidate,moved,_,migration,continued⟩ := follow_cons providers state successor id rest accepted
    have one := (migrateOne_actual state moved candidate migration).choose_spec.2
    have tail := ih moved continued
    simp only [List.length_cons]
    omega

theorem follow_catalogue (providers : List Candidate) (state successor : State) (route : List Nat)
    (accepted : follow providers state route = .ok successor) :
    ∀ id ∈ route, id < providers.length := by
  induction route generalizing state with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨candidate,moved,found,_,continued⟩ := follow_cons providers state successor first rest accepted
    have bound : first < providers.length := by
      by_cases inside : first < providers.length
      · exact inside
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt inside)] at found
        cases found
    intro id present
    rcases List.mem_cons.mp present with rfl | present
    · exact bound
    · exact ih moved continued id present

theorem successful_schedule_complete (providers : List Candidate) (state successor : State) (route : List Nat)
    (accepted : follow providers state route = .ok successor) : route ∈ schedules providers state :=
  (schedules_complete providers state route).mpr
    ⟨by have bound := follow_budget providers state successor route accepted; omega,
      follow_catalogue providers state successor route accepted⟩

theorem successful_action_complete (providers : List Candidate) (state destination : State) (route : List Nat)
    (followed : follow providers state route = .ok destination) (move : Move)
    (legal : move ∈ AutomataControl.actions destination.core.active (controlState destination)) :
    ({route := route,move := move} : Action) ∈ actions providers state :=
  (actions_exact providers state _).mpr
    ⟨successful_schedule_complete providers state destination route followed,destination,followed,legal⟩

theorem follow_extends (providers : List Candidate) (state successor : State) (route : List Nat)
    (accepted : follow providers state route = .ok successor) (initial : Core) (labels : List Nat)
    (previous : SystemRuntimeProofs.Chain initial state.core labels) :
    SystemRuntimeProofs.Chain initial successor.core labels := by
  induction route generalizing state with
  | nil =>
    have same := Except.ok.inj accepted
    cases same
    exact previous
  | cons id rest ih =>
    obtain ⟨candidate,moved,_,migration,continued⟩ := follow_cons providers state successor id rest accepted
    obtain ⟨receipt,actual,_⟩ := migrateOne_actual state moved candidate migration
    exact ih moved continued (.migration previous actual)

theorem follow_chain (providers : List Candidate) (state successor : State) (route : List Nat)
    (accepted : follow providers state route = .ok successor) :
    SystemRuntimeProofs.Chain state.core successor.core [] :=
  follow_extends providers state successor route accepted state.core [] .begin

theorem executeMove_actual (state successor : State) (move : Move)
    (accepted : executeMove state move = .ok successor) :
    successor.remaining = state.remaining ∧
      ((move = none ∧ FiniteSystem.outgoing state.core.active state.core.node = [] ∧
        successor.core = clocked state.core) ∨
      ∃ edge core receipt, move = some edge ∧ OnlineSystems.perform state.core edge = .ok (core,receipt) ∧
        successor.core = clocked core) := by
  cases move with
  | none =>
    simp only [executeMove] at accepted
    split at accepted
    next halted =>
      have same := Except.ok.inj accepted
      rw [← same]
      exact ⟨rfl,Or.inl ⟨rfl,halted,rfl⟩⟩
    next live => cases accepted
  | some edge =>
    simp only [executeMove] at accepted
    split at accepted
    next message equation => cases accepted
    next core receipt equation =>
      have same := Except.ok.inj accepted
      rw [← same]
      exact ⟨rfl,Or.inr ⟨edge,core,receipt,rfl,equation,rfl⟩⟩

def moveLabels : Move → List Nat
  | none => []
  | some edge => [edge.label]

theorem commit_chain (providers : List Candidate) (state successor : State) (action : Action) (move : Move)
    (accepted : commit providers state action move = .ok successor) :
    ∃ core, successor.core = clocked core ∧
      SystemRuntimeProofs.Chain state.core core (moveLabels move) := by
  obtain ⟨_,_,destination,followed,performed⟩ := commit_guards providers state action move successor accepted
  have prior := follow_chain providers state destination action.route followed
  obtain ⟨_,details⟩ := executeMove_actual destination successor move performed
  rcases details with ⟨halt,_,same⟩ | ⟨edge,core,receipt,moved,actual,same⟩
  · exact ⟨destination.core,same,by simpa only [halt,moveLabels] using prior⟩
  · refine ⟨core,same,?_⟩
    simpa only [moved,moveLabels,List.nil_append] using SystemRuntimeProofs.Chain.move prior actual

theorem commit_budget (providers : List Candidate) (state successor : State) (action : Action) (move : Move)
    (accepted : commit providers state action move = .ok successor) :
    successor.remaining + action.route.length = state.remaining := by
  obtain ⟨_,_,destination,followed,performed⟩ := commit_guards providers state action move successor accepted
  rw [(executeMove_actual destination successor move performed).1]
  exact follow_budget providers state destination action.route followed

theorem commit_frame (providers : List Candidate) (state successor : State) (action : Action) (move : Move)
    (accepted : commit providers state action move = .ok successor) :
    successor.core.context = state.core.context ∧ successor.core.baseline = state.core.baseline ∧
      successor.core.word = state.core.word ++ moveLabels move ∧
      successor.core.moves = state.core.moves + (moveLabels move).length := by
  obtain ⟨core,same,chain⟩ := commit_chain providers state successor action move accepted
  rw [same]
  simpa only [clocked] using SystemRuntimeProofs.chain_frame state.core core (moveLabels move) chain

theorem commit_reference (providers : List Candidate) (state successor : State) (action : Action) (move : Move)
    (accepted : commit providers state action move = .ok successor) :
    ∃ cost, Path (listMixed state.core.context.modes) (FiniteSystem.machine state.core.baseline)
      state.core.referenceNode (moveLabels move) cost successor.core.referenceNode ∧
      successor.core.referenceCost = (listMixed state.core.context.modes).compose state.core.referenceCost cost ∧
      ListCost.LE successor.core.actualCost
        ((listMixed state.core.context.modes).compose state.core.referenceCost cost) := by
  obtain ⟨core,same,chain⟩ := commit_chain providers state successor action move accepted
  rw [same]
  simpa only [clocked] using SystemRuntimeProofs.chain_cumulative state.core core (moveLabels move) chain state.valid

inductive Runs (providers : List Candidate) : State → List (Action × Move) → State → Prop where
  | nil (state : State) : Runs providers state [] state
  | cons {state successor final : State} {action : Action} {move : Move} {rest : List (Action × Move)}
      (accepted : commit providers state action move = .ok successor)
      (suffix : Runs providers successor rest final) :
      Runs providers state ((action,move) :: rest) final

def labels (history : List (Action × Move)) : List Nat := history.flatMap (fun entry => moveLabels entry.2)

def migrationsUsed (history : List (Action × Move)) : Nat := (history.map (fun entry => entry.1.route.length)).sum

theorem runs_budget (providers : List Candidate) (state final : State) (history : List (Action × Move))
    (executed : Runs providers state history final) :
    final.remaining + migrationsUsed history = state.remaining := by
  induction executed with
  | nil state => simp [migrationsUsed]
  | @cons state successor final action move rest accepted suffix ih =>
    have first := commit_budget providers state successor action move accepted
    simp only [migrationsUsed,List.map_cons,List.sum_cons] at *
    omega

theorem runs_reference (providers : List Candidate) (state final : State) (history : List (Action × Move))
    (executed : Runs providers state history final) :
    ∃ cost, Path (listMixed state.core.context.modes) (FiniteSystem.machine state.core.baseline)
      state.core.referenceNode (labels history) cost final.core.referenceNode ∧
      final.core.referenceCost = (listMixed state.core.context.modes).compose state.core.referenceCost cost ∧
      ListCost.LE final.core.actualCost
        ((listMixed state.core.context.modes).compose state.core.referenceCost cost) := by
  induction executed with
  | nil state =>
    exact ⟨[],Path.nil _,((listMixed _).compose_zero _).symm,
      by
        have same : (listMixed state.core.context.modes).compose state.core.referenceCost [] =
            state.core.referenceCost := (listMixed state.core.context.modes).compose_zero _
        rw [same]
        exact state.valid.2⟩
  | @cons state successor final action move rest accepted suffix ih =>
    obtain ⟨firstCost,firstPath,firstLedger,_⟩ := commit_reference providers state successor action move accepted
    obtain ⟨restCost,restPath,restLedger,restBound⟩ := ih
    have frame := commit_frame providers state successor action move accepted
    rw [frame.1,frame.2.1] at restPath
    rw [frame.1] at restLedger restBound
    refine ⟨(listMixed state.core.context.modes).compose firstCost restCost,
      path_append _ _ firstPath restPath,?_,?_⟩
    · rw [restLedger,firstLedger,(listMixed _).compose_assoc]
    · rw [firstLedger,(listMixed _).compose_assoc] at restBound
      exact restBound


theorem migrateOne_clocks (state successor : State) (candidate : Candidate)
    (accepted : migrateOne state candidate = .ok successor) :
    successor.core.nextSeq = state.core.nextSeq+1 ∧ successor.core.epoch = state.core.epoch+1 ∧
      successor.core.migrations = state.core.migrations+1 ∧ successor.core.horizon = state.core.horizon := by
  obtain ⟨receipt,actual,_⟩ := migrateOne_actual state successor candidate accepted
  obtain ⟨_,_,_,_,same,_⟩ := SystemRuntimeProofs.migrate_guards _ _ _ _ _ _ actual
  rw [same]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem follow_clocks (providers : List Candidate) (state successor : State) (route : List Nat)
    (accepted : follow providers state route = .ok successor) :
    successor.core.nextSeq = state.core.nextSeq+route.length ∧
      successor.core.epoch = state.core.epoch+route.length ∧
      successor.core.migrations = state.core.migrations+route.length ∧
      successor.core.horizon = state.core.horizon := by
  induction route generalizing state with
  | nil =>
    have same := Except.ok.inj accepted
    cases same
    simp
  | cons id rest ih =>
    obtain ⟨candidate,moved,_,migration,continued⟩ := follow_cons providers state successor id rest accepted
    have first := migrateOne_clocks state moved candidate migration
    have tail := ih moved continued
    simp only [List.length_cons]
    omega

theorem executeMove_clocks (state successor : State) (move : Move)
    (accepted : executeMove state move = .ok successor) :
    successor.core.nextSeq = state.core.nextSeq+1 ∧ successor.core.epoch = state.core.epoch ∧
      successor.core.migrations = state.core.migrations ∧ successor.core.horizon = state.core.horizon-1 := by
  obtain ⟨_,details⟩ := executeMove_actual state successor move accepted
  rcases details with ⟨_,_,same⟩ | ⟨edge,core,receipt,_,actual,same⟩
  · rw [same]; exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,witness,_,_,performed,_⟩ := SystemRuntimeProofs.perform_guards _ _ _ _ actual
    rw [same,performed]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem commit_clocks (providers : List Candidate) (state successor : State) (action : Action) (move : Move)
    (accepted : commit providers state action move = .ok successor) :
    successor.core.nextSeq = state.core.nextSeq+action.route.length+1 ∧
      successor.core.epoch = state.core.epoch+action.route.length ∧
      successor.core.migrations = state.core.migrations+action.route.length ∧
      successor.core.horizon = state.core.horizon-1 := by
  obtain ⟨_,_,destination,followed,performed⟩ := commit_guards providers state action move successor accepted
  have first := follow_clocks providers state destination action.route followed
  have last := executeMove_clocks destination successor move performed
  omega

theorem commit_deterministic (providers : List Candidate) (state first second : State)
    (action : Action) (move : Move)
    (one : commit providers state action move = .ok first)
    (two : commit providers state action move = .ok second) : first = second :=
  Except.ok.inj (one.symm.trans two)

theorem selected_commit_bound (providers : List Candidate) (weights : List Nat) (future : Nat)
    (state successor : State) (outcome : Move)
    (accepted : commit providers state (choose providers weights future state) outcome = .ok successor) :
    value providers weights future successor ≤ value providers weights (future+1) state := by
  have legal := commit_guards providers state _ outcome successor accepted
  have bounded := selected_outcome_bound providers weights future state outcome legal.2.1
  simpa only [next,accepted,Except.toOption,Option.getD_some] using bounded

theorem value_all_policies (providers : List Candidate) (weights : List Nat) (horizon : Nat) (state : State)
    (policy : OptimalController.Policy Action Move horizon)
    (valid : OptimalController.Admissible (controller providers) state policy) :
    value providers weights horizon state ≤ OptimalController.worst (controller providers) weights state policy :=
  OptimalController.value_optimal (controller providers) weights horizon state policy valid

theorem optimum_attained (providers : List Candidate) (weights : List Nat) (horizon : Nat) (state : State) :
    OptimalController.Admissible (controller providers) state
      (OptimalController.optimize (controller providers) weights horizon state) ∧
    OptimalController.worst (controller providers) weights state
      (OptimalController.optimize (controller providers) weights horizon state) = value providers weights horizon state :=
  ⟨OptimalController.optimize_admissible _ _ _ _,OptimalController.optimize_attains _ _ _ _⟩

namespace Controls

def edge (cost : Nat) : FiniteSystem.Edge := ⟨0,0,[cost],0⟩

def loop (cost : Nat) (owner : Nat := 0) : FiniteSystem.Model := ⟨[0],[owner],[edge cost]⟩

def initialCore : Core where
  context := ⟨"joint-controls",["work"],["system","environment"],[⟨"units","declared",false⟩]⟩
  baseline := loop 10
  active := loop 10
  referenceNode := 0
  node := 0
  referenceCost := []
  actualCost := []
  word := []
  moves := 0
  migrations := 0
  archive := ⟨EvidenceArchive.empty,EvidenceArchive.empty_valid evaluateKey⟩
  queries := 0
  evaluations := 0
  pairChecks := 0
  horizon := 2
  weights := [1]
  nextSeq := 1
  epoch := 0

def initial : State := ⟨initialCore,2,(validB_exact initialCore).mp (by decide)⟩

def providers : List Candidate := [⟨loop 4,0,[0]⟩,⟨loop 1,0,[2]⟩]

def firstAction : Action := ⟨[0],some (edge 4)⟩

def afterFirst : State := next providers initial firstAction (some (edge 4))

def secondAction : Action := ⟨[1],some (edge 1)⟩

def finished : State := next providers afterFirst secondAction (some (edge 1))

theorem complete_route_universe : routes [0,1] 2 = [[],[0],[0,0],[0,1],[1],[1,0],[1,1]] := by decide

theorem unfunded_setup_is_refused :
    (migrateOne initial ⟨loop 1,0,[2]⟩).toOption.isNone = true := by decide

theorem funded_schedule_is_globally_better :
    value providers [1] 2 initial = 7 ∧ value [] [1] 2 initial = 20 := by decide

theorem exact_first_choice : choose providers [1] 1 initial = firstAction := by decide

theorem actual_first_step :
    (commit providers initial firstAction (some (edge 4))).toOption.map
      (fun state => (state.remaining,state.core.actualCost,state.core.referenceCost)) = some (1,[4],[10]) := by decide

theorem exact_second_choice : choose providers [1] 0 afterFirst = secondAction := by decide

theorem cumulative_budget_and_reference :
    finished.remaining = 0 ∧ finished.core.actualCost = [7] ∧
      finished.core.referenceCost = [20] ∧ finished.core.moves = 2 ∧
      finished.core.migrations = 2 ∧ finished.core.nextSeq = 5 ∧
      finished.core.epoch = 2 ∧ finished.core.horizon = 0 := by decide

def oneMigration : State := ⟨initialCore,1,(validB_exact initialCore).mp (by decide)⟩

theorem budget_is_total_across_rounds : value providers [1] 2 oneMigration = 8 := by decide

theorem exhausted_budget_refuses_more_migration :
    (migrateOne finished ⟨loop 1,0,[0]⟩).toOption.isNone = true := by decide

theorem no_live_halt : executeMove initial none =
    .error "halt is unavailable while an execution edge is enabled" := rfl

def adversarialCore : Core := {
  initialCore with
  baseline := ⟨[0],[1],[edge 10]⟩
  active := ⟨[0],[1],[edge 1,edge 9]⟩
}

def adversarial : State := ⟨adversarialCore,0,(validB_exact adversarialCore).mp (by decide)⟩

theorem every_environment_outcome_counts :
    outcomes [] adversarial ⟨[],none⟩ = [some (edge 1),some (edge 9)] ∧
      value [] [1] 1 adversarial = 9 := by decide

def peakCore : Core := {initialCore with
  context := ⟨"peak-controls",["work"],["system","environment"],[⟨"units","declared",true⟩]⟩,
  active := loop 2,actualCost := [5],referenceCost := [10]}

def peakState : State := ⟨peakCore,1,(validB_exact peakCore).mp (by decide)⟩

theorem carried_peak_is_not_added_again : value [] [1] 2 peakState = 5 := by decide

theorem migration_fee_uses_peak_composition :
    (migrateOne peakState ⟨loop 1,0,[6]⟩).toOption.map (fun state => state.core.actualCost) = some [6] := by decide

end Controls

end AdaptiveSystem
