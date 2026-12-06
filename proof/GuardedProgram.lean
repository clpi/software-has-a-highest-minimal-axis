import AdaptiveFrontier
import SystemSemantics
import GoalFrontier

namespace GuardedProgram

open SystemSemantics

structure State where
  control : Nat
  registers : List Nat
  accumulated : List Nat
  deriving DecidableEq, Repr

inductive Expr where
  | const (value : Nat)
  | reg (index : Nat)
  | control
  | add (left right : Expr)
  | mul (left right : Expr)
  | sub (left right : Expr)
  | max (left right : Expr)
  deriving DecidableEq, Repr

def evalExpr (state : State) : Expr → Nat
  | .const value => value
  | .reg index => ListCost.read state.registers index
  | .control => state.control
  | .add left right => evalExpr state left + evalExpr state right
  | .mul left right => evalExpr state left * evalExpr state right
  | .sub left right => evalExpr state left - evalExpr state right
  | .max left right => Nat.max (evalExpr state left) (evalExpr state right)

inductive Guard where
  | truth
  | eq (left right : Expr)
  | le (left right : Expr)
  | lt (left right : Expr)
  | and (left right : Guard)
  deriving DecidableEq, Repr

def evalGuard (state : State) : Guard → Bool
  | .truth => true
  | .eq left right => decide (evalExpr state left = evalExpr state right)
  | .le left right => decide (evalExpr state left ≤ evalExpr state right)
  | .lt left right => decide (evalExpr state left < evalExpr state right)
  | .and left right => evalGuard state left && evalGuard state right

structure Instruction where
  action : Nat
  outcome : Nat
  guard : Guard
  target : Expr
  updates : List (Nat × Expr)
  costs : List Expr
  deriving DecidableEq, Repr

structure Program where
  owner : Expr
  goal : Guard
  modes : List Accumulation
  dimensions : Nat
  instructions : List Instruction
  deriving DecidableEq, Repr

def ValidProgram (program : Program) : Prop :=
  program.modes.length = program.dimensions ∧
  (program.instructions.map Instruction.outcome).Nodup ∧
  ∀ instruction ∈ program.instructions,
    instruction.costs.length = program.dimensions ∧ (instruction.updates.map Prod.fst).Nodup

def validProgram (program : Program) : Bool :=
  decide (program.modes.length = program.dimensions) &&
  decide ((program.instructions.map Instruction.outcome).Nodup) &&
  program.instructions.all (fun instruction =>
    decide (instruction.costs.length = program.dimensions) &&
    decide ((instruction.updates.map Prod.fst).Nodup))

theorem validProgram_exact (program : Program) :
    validProgram program = true ↔ ValidProgram program := by
  simp [validProgram,ValidProgram,List.all_eq_true,and_assoc]

def ValidState (program : Program) (state : State) : Prop := state.accumulated.length = program.dimensions

def validState (program : Program) (state : State) : Bool := decide (state.accumulated.length = program.dimensions)

theorem validState_exact (program : Program) (state : State) :
    validState program state = true ↔ ValidState program state := by simp [validState,ValidState]

def goalHolds (program : Program) (state : State) : Bool := evalGuard state program.goal

def guardEnabled (program : Program) (state : State) : List Instruction :=
  program.instructions.filter (fun instruction => evalGuard state instruction.guard)

def enabled (program : Program) (state : State) : List Instruction :=
  if goalHolds program state then [] else guardEnabled program state

def owner (program : Program) (state : State) : Nat := evalExpr state program.owner

abbrev Action := Option Nat
abbrev Outcome := Option Nat

def actions (program : Program) (state : State) : List Action :=
  if enabled program state = [] then [none]
  else if owner program state = 0 then
    (EvidenceArchive.distinct ((enabled program state).map Instruction.action)).map some
  else [none]

def outcomes (program : Program) (state : State) (action : Action) : List Outcome :=
  if enabled program state = [] then [none]
  else ((enabled program state).filter (fun instruction =>
    decide (owner program state ≠ 0) || decide (action = some instruction.action))).map
      (fun instruction => some instruction.outcome)

def findInstruction (program : Program) (state : State) (id : Nat) : Option Instruction :=
  (enabled program state).find? (fun instruction => instruction.outcome == id)

def writeRegister (registers : List Nat) (index value : Nat) : List Nat :=
  (List.range (Nat.max registers.length (index+1))).map (fun i =>
    if i = index then value else ListCost.read registers i)

def updateRegisters (state : State) (updates : List (Nat × Expr)) : List Nat :=
  updates.foldl (fun registers update => writeRegister registers update.1 (evalExpr state update.2)) state.registers

def instructionCharge (state : State) (instruction : Instruction) : List Nat :=
  instruction.costs.map (evalExpr state)

def advance (program : Program) (state : State) (instruction : Instruction) : State :=
  ⟨evalExpr state instruction.target,updateRegisters state instruction.updates,
    (listMixed program.modes).compose state.accumulated (instructionCharge state instruction)⟩

def zeroCharge (program : Program) : List Nat := List.replicate program.dimensions 0

def charge (program : Program) (state : State) : Outcome → Option (List Nat)
  | none => if enabled program state = [] then some (zeroCharge program) else none
  | some id => (findInstruction program state id).map (instructionCharge state)

def execute (program : Program) (state : State) (action : Action) (outcome : Outcome) : Except String State := do
  if !(actions program state).contains action then throw "action is not enabled"
  if !(outcomes program state action).contains outcome then
    throw "outcome is not supported by the enabled action"
  match outcome with
  | none => return state
  | some id =>
    let some instruction := findInstruction program state id
      | throw "enabled outcome has no instruction"
    return advance program state instruction

def next (program : Program) (state : State) (action : Action) (outcome : Outcome) : State :=
  (execute program state action outcome).toOption.getD state

theorem enabled_exact (program : Program) (state : State) (instruction : Instruction) :
    instruction ∈ enabled program state ↔ goalHolds program state = false ∧
      instruction ∈ program.instructions ∧ evalGuard state instruction.guard = true := by
  cases goal : goalHolds program state <;> simp [enabled,guardEnabled,goal]

theorem actions_exact (program : Program) (state : State) (action : Action) :
    action ∈ actions program state ↔
      (enabled program state = [] ∧ action = none) ∨
      (enabled program state ≠ [] ∧
        ((owner program state = 0 ∧ ∃ instruction ∈ enabled program state, action = some instruction.action) ∨
         (owner program state ≠ 0 ∧ action = none))) := by
  by_cases terminal : enabled program state = []
  · simp [actions,terminal]
  · by_cases system : owner program state = 0
    · simp only [actions,if_neg terminal,if_pos system]
      constructor
      · intro present
        obtain ⟨id,listed,equal⟩ := List.mem_map.mp present
        obtain ⟨instruction,member,idEq⟩ := List.mem_map.mp ((EvidenceArchive.distinct_members _ _).mp listed)
        exact Or.inr ⟨terminal,Or.inl ⟨system,instruction,member,by rw [idEq]; exact equal.symm⟩⟩
      · rintro (⟨impossible,_⟩ | ⟨_,alternatives⟩)
        · contradiction
        · rcases alternatives with ⟨_,instruction,member,equal⟩ | ⟨impossible,_⟩
          · exact List.mem_map.mpr ⟨instruction.action,
              (EvidenceArchive.distinct_members _ _).mpr (List.mem_map.mpr ⟨instruction,member,rfl⟩),equal.symm⟩
          · contradiction
    · simp [actions,terminal,system]

theorem actions_nonempty (program : Program) (state : State) : actions program state ≠ [] := by
  by_cases terminal : enabled program state = []
  · simp [actions,terminal]
  · by_cases system : owner program state = 0
    · obtain ⟨instruction,member⟩ := List.exists_mem_of_ne_nil _ terminal
      have present : some instruction.action ∈ actions program state :=
        (actions_exact program state _).mpr (Or.inr ⟨terminal,Or.inl ⟨system,instruction,member,rfl⟩⟩)
      intro empty
      simp only [empty,List.not_mem_nil] at present
    · simp [actions,terminal,system]

theorem outcomes_exact (program : Program) (state : State) (action : Action) (outcome : Outcome) :
    outcome ∈ outcomes program state action ↔
      (enabled program state = [] ∧ outcome = none) ∨
      (enabled program state ≠ [] ∧ ∃ instruction ∈ enabled program state,
        (owner program state ≠ 0 ∨ action = some instruction.action) ∧ outcome = some instruction.outcome) := by
  by_cases terminal : enabled program state = []
  · simp [outcomes,terminal]
  · simp only [outcomes,if_neg terminal,List.mem_map,List.mem_filter,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨instruction,⟨member,group⟩,equal⟩
      exact Or.inr ⟨terminal,instruction,member,group,equal.symm⟩
    · rintro (⟨impossible,_⟩ | ⟨_,instruction,member,group,equal⟩)
      · contradiction
      · exact ⟨instruction,⟨member,group⟩,equal.symm⟩

theorem outcomes_nonempty (program : Program) (state : State) (action : Action)
    (legal : action ∈ actions program state) : outcomes program state action ≠ [] := by
  rcases (actions_exact program state action).mp legal with ⟨terminal,_⟩ | ⟨running,alternatives⟩
  · simp [outcomes,terminal]
  · obtain ⟨instruction,member,group⟩ : ∃ instruction ∈ enabled program state,
        owner program state ≠ 0 ∨ action = some instruction.action := by
      rcases alternatives with ⟨_,instruction,member,group⟩ | ⟨environment,_⟩
      · exact ⟨instruction,member,Or.inr group⟩
      · obtain ⟨instruction,member⟩ := List.exists_mem_of_ne_nil _ running
        exact ⟨instruction,member,Or.inl environment⟩
    have present : some instruction.outcome ∈ outcomes program state action :=
      (outcomes_exact program state action _).mpr (Or.inr ⟨running,instruction,member,group,rfl⟩)
    intro empty
    simp only [empty,List.not_mem_nil] at present

theorem findInstruction_sound (program : Program) (state : State) (id : Nat) (instruction : Instruction)
    (found : findInstruction program state id = some instruction) :
    instruction ∈ enabled program state ∧ instruction.outcome = id := by
  exact ⟨List.mem_of_find?_eq_some found,by simpa only [beq_iff_eq] using List.find?_some found⟩

theorem findInstruction_exists (program : Program) (state : State) (instruction : Instruction)
    (member : instruction ∈ enabled program state) :
    ∃ actual, findInstruction program state instruction.outcome = some actual := by
  have available : (findInstruction program state instruction.outcome).isSome = true :=
    List.find?_isSome.mpr ⟨instruction,member,by simp⟩
  cases found : findInstruction program state instruction.outcome with
  | none => simp [found] at available
  | some actual => exact ⟨actual,rfl⟩

theorem outcome_instruction (program : Program) (state : State) (action : Action) (id : Nat)
    (supported : some id ∈ outcomes program state action) :
    ∃ instruction ∈ enabled program state, instruction.outcome = id ∧
      (owner program state ≠ 0 ∨ action = some instruction.action) := by
  rcases (outcomes_exact program state action (some id)).mp supported with ⟨_,impossible⟩ |
    ⟨_,instruction,member,group,equal⟩
  · cases impossible
  · exact ⟨instruction,member,(Option.some.inj equal).symm,group⟩

theorem execute_total (program : Program) (state : State) (action : Action) (outcome : Outcome)
    (legal : action ∈ actions program state) (supported : outcome ∈ outcomes program state action) :
    ∃ successor, execute program state action outcome = .ok successor := by
  have first := List.contains_iff_mem.mpr legal
  have second := List.contains_iff_mem.mpr supported
  cases outcome with
  | none => exact ⟨state,by simp [execute,first,second,legal,supported,pure,Except.pure,bind,Except.bind]⟩
  | some id =>
    obtain ⟨instruction,member,equal,_⟩ := outcome_instruction program state action id supported
    obtain ⟨actual,found⟩ := findInstruction_exists program state instruction member
    rw [equal] at found
    exact ⟨advance program state actual,by simp [execute,first,second,legal,supported,found,pure,Except.pure,bind,Except.bind]⟩

theorem next_executes (program : Program) (state : State) (action : Action) (outcome : Outcome)
    (legal : action ∈ actions program state) (supported : outcome ∈ outcomes program state action) :
    execute program state action outcome = .ok (next program state action outcome) := by
  obtain ⟨successor,accepted⟩ := execute_total program state action outcome legal supported
  simp only [next,accepted,Except.toOption,Option.getD_some]

def model (program : Program) : OptimalController.Model Nat State Action Outcome where
  actions := actions program
  actionsNonempty := actions_nonempty program
  outcomes := outcomes program
  outcomesNonempty := outcomes_nonempty program
  next := next program
  cost := fun _ _ _ _ => 0
  terminal := fun axis state => ListCost.read state.accumulated axis

theorem execute_sound (program : Program) (state successor : State) (action : Action) (outcome : Outcome)
    (accepted : execute program state action outcome = .ok successor) :
    action ∈ actions program state ∧ outcome ∈ outcomes program state action ∧
      ((outcome = none ∧ successor = state) ∨
        ∃ id instruction, outcome = some id ∧ findInstruction program state id = some instruction ∧
          successor = advance program state instruction) := by
  simp only [execute,bind,Except.bind,pure,Except.pure] at accepted
  split at accepted
  next bad => cases accepted
  next good =>
    split at accepted
    next bad => cases accepted
    next possible =>
      have legal : action ∈ actions program state := by simpa using good
      have supported : outcome ∈ outcomes program state action := by simpa using possible
      refine ⟨legal,supported,?_⟩
      cases outcome with
      | none => exact Or.inl ⟨rfl,(Except.ok.inj accepted).symm⟩
      | some id =>
        cases found : findInstruction program state id with
        | none => simp only [found] at accepted; cases accepted
        | some instruction =>
          exact Or.inr ⟨id,instruction,rfl,found,(Except.ok.inj (by simpa only [found] using accepted)).symm⟩


theorem map_nodup_injective {X Y : Type} (f : X → Y) (values : List X)
    (unique : (values.map f).Nodup) (first second : X)
    (one : first ∈ values) (two : second ∈ values) (equal : f first = f second) : first = second := by
  induction values with
  | nil => simp at one
  | cons head tail ih =>
    have distinct := List.nodup_cons.mp unique
    rcases List.mem_cons.mp one with firstEq | firstTail
    · subst first
      rcases List.mem_cons.mp two with secondEq | secondTail
      · exact secondEq.symm
      · exact False.elim (distinct.1 (List.mem_map.mpr ⟨second,secondTail,equal.symm⟩))
    · rcases List.mem_cons.mp two with secondEq | secondTail
      · subst second
        exact False.elim (distinct.1 (List.mem_map.mpr ⟨first,firstTail,equal⟩))
      · exact ih distinct.2 firstTail secondTail

theorem instruction_unique (program : Program) (valid : ValidProgram program)
    (first second : Instruction) (one : first ∈ program.instructions) (two : second ∈ program.instructions)
    (equal : first.outcome = second.outcome) : first = second :=
  map_nodup_injective Instruction.outcome program.instructions valid.2.1 first second one two equal

theorem findInstruction_exact (program : Program) (valid : ValidProgram program) (state : State)
    (instruction : Instruction) (member : instruction ∈ enabled program state) :
    findInstruction program state instruction.outcome = some instruction := by
  obtain ⟨actual,found⟩ := findInstruction_exists program state instruction member
  have sound := findInstruction_sound program state instruction.outcome actual found
  have same := instruction_unique program valid instruction actual
    ((enabled_exact program state instruction).mp member).2.1
    ((enabled_exact program state actual).mp sound.1).2.1 sound.2.symm
  cases same
  exact found

def AllowedAction (program : Program) (state : State) (action : Action) (instruction : Instruction) : Prop :=
  (owner program state = 0 ∧ action = some instruction.action) ∨
    (owner program state ≠ 0 ∧ action = none)

def ListedStep (program : Program) (state : State) (action : Action) (outcome : Outcome)
    (cost : List Nat) (successor : State) : Prop :=
  (enabled program state = [] ∧ action = none ∧ outcome = none ∧ cost = zeroCharge program ∧ successor = state) ∨
  ∃ instruction ∈ enabled program state, AllowedAction program state action instruction ∧
    outcome = some instruction.outcome ∧ cost = instructionCharge state instruction ∧
    successor = advance program state instruction

theorem instruction_menu (program : Program) (state : State) (action : Action) (instruction : Instruction)
    (member : instruction ∈ enabled program state) (allowed : AllowedAction program state action instruction) :
    action ∈ actions program state ∧ some instruction.outcome ∈ outcomes program state action := by
  have running : enabled program state ≠ [] := by intro empty; simp only [empty,List.not_mem_nil] at member
  constructor
  · apply (actions_exact program state action).mpr
    right
    refine ⟨running,?_⟩
    rcases allowed with ⟨system,equal⟩ | ⟨environment,equal⟩
    · exact Or.inl ⟨system,instruction,member,equal⟩
    · exact Or.inr ⟨environment,equal⟩
  · apply (outcomes_exact program state action _).mpr
    right
    refine ⟨running,instruction,member,?_,rfl⟩
    rcases allowed with ⟨_,equal⟩ | ⟨environment,_⟩
    · exact Or.inr equal
    · exact Or.inl environment

theorem actual_group (program : Program) (valid : ValidProgram program) (state : State)
    (action : Action) (id : Nat) (instruction : Instruction)
    (legal : action ∈ actions program state) (supported : some id ∈ outcomes program state action)
    (found : findInstruction program state id = some instruction) :
    AllowedAction program state action instruction := by
  obtain ⟨listed,member,equal,group⟩ := outcome_instruction program state action id supported
  have actual := findInstruction_sound program state id instruction found
  have same := instruction_unique program valid listed instruction
    ((enabled_exact program state listed).mp member).2.1
    ((enabled_exact program state instruction).mp actual.1).2.1 (equal.trans actual.2.symm)
  subst listed
  by_cases system : owner program state = 0
  · exact Or.inl ⟨system,group.resolve_left (fun impossible => impossible system)⟩
  · have running : enabled program state ≠ [] := by
      intro empty
      simp only [empty,List.not_mem_nil] at member
    exact Or.inr ⟨system,by simpa only [actions,if_neg running,if_neg system,List.mem_singleton] using legal⟩

theorem execute_listed (program : Program) (valid : ValidProgram program) (state successor : State)
    (action : Action) (outcome : Outcome) (cost : List Nat) :
    (execute program state action outcome = .ok successor ∧ charge program state outcome = some cost) ↔
      ListedStep program state action outcome cost successor := by
  constructor
  · rintro ⟨accepted,charged⟩
    obtain ⟨legal,supported,details⟩ := execute_sound program state successor action outcome accepted
    rcases details with ⟨halt,same⟩ | ⟨id,instruction,moved,found,same⟩
    · subst outcome
      have terminal : enabled program state = [] := by
        rcases (outcomes_exact program state action none).mp supported with yes | ⟨_,_,_,_,impossible⟩
        · exact yes.1
        · cases impossible
      have costEq : zeroCharge program = cost := Option.some.inj
        (by simpa only [charge,terminal,↓reduceIte] using charged)
      exact Or.inl ⟨terminal,by simpa only [actions,terminal,↓reduceIte,List.mem_singleton] using legal,
        rfl,costEq.symm,same⟩
    · subst outcome
      have sound := findInstruction_sound program state id instruction found
      have costEq : instructionCharge state instruction = cost := Option.some.inj
        (by simpa only [charge,found,Option.map] using charged)
      exact Or.inr ⟨instruction,sound.1,actual_group program valid state action id instruction legal supported found,
        congrArg some sound.2.symm,costEq.symm,same⟩
  · rintro (⟨terminal,actionEq,outcomeEq,costEq,stateEq⟩ |
      ⟨instruction,member,allowed,outcomeEq,costEq,stateEq⟩)
    · subst action
      subst outcome
      subst cost
      subst successor
      simp [execute,actions,outcomes,terminal,charge,pure,Except.pure,bind,Except.bind]
    · rw [outcomeEq,costEq,stateEq]
      obtain ⟨legal,supported⟩ := instruction_menu program state action instruction member allowed
      have found := findInstruction_exact program valid state instruction member
      constructor
      · simp [execute,legal,supported,found,pure,Except.pure,bind,Except.bind]
      · simp only [charge,found,Option.map]

theorem advance_valid (program : Program) (valid : ValidProgram program) (state : State)
    (stateValid : ValidState program state) (instruction : Instruction) (member : instruction ∈ program.instructions) :
    ValidState program (advance program state instruction) := by
  change state.accumulated.length = program.dimensions at stateValid
  change ((listMixed program.modes).compose state.accumulated (instructionCharge state instruction)).length = _
  rw [mixed_width]
  simp only [instructionCharge,List.length_map,stateValid,(valid.2.2 instruction member).1,Nat.max_self]

theorem execute_valid (program : Program) (valid : ValidProgram program) (state successor : State)
    (stateValid : ValidState program state) (action : Action) (outcome : Outcome)
    (accepted : execute program state action outcome = .ok successor) : ValidState program successor := by
  obtain ⟨_,_,details⟩ := execute_sound program state successor action outcome accepted
  rcases details with ⟨_,same⟩ | ⟨id,instruction,_,found,same⟩
  · rw [same]; exact stateValid
  · rw [same]
    exact advance_valid program valid state stateValid instruction
      ((enabled_exact program state instruction).mp (findInstruction_sound program state id instruction found).1).2.1

theorem execute_cost (program : Program) (state successor : State) (action : Action) (outcome : Outcome)
    (accepted : execute program state action outcome = .ok successor) :
    ListCost.LE state.accumulated successor.accumulated := by
  obtain ⟨_,_,details⟩ := execute_sound program state successor action outcome accepted
  rcases details with ⟨_,same⟩ | ⟨_,instruction,_,_,same⟩
  · rw [same]; exact fun _ => Nat.le_refl _
  · rw [same]; exact mixed_grows program.modes state.accumulated (instructionCharge state instruction)

theorem goal_absorbing (program : Program) (state : State) (completed : goalHolds program state = true) :
    actions program state = [none] ∧ outcomes program state none = [none] ∧
      execute program state none none = .ok state ∧ charge program state none = some (zeroCharge program) := by
  simp [actions,outcomes,execute,charge,enabled,completed,pure,Except.pure,bind,Except.bind]

theorem non_goal_halt (program : Program) (state successor : State) (action : Action)
    (unfinished : goalHolds program state = false)
    (accepted : execute program state action none = .ok successor) :
    guardEnabled program state = [] ∧ successor = state := by
  obtain ⟨_,supported,details⟩ := execute_sound program state successor action none accepted
  have terminal : enabled program state = [] := by
    rcases (outcomes_exact program state action none).mp supported with yes | ⟨_,_,_,_,impossible⟩
    · exact yes.1
    · cases impossible
  refine ⟨by simpa only [enabled,unfinished,Bool.false_eq_true,↓reduceIte] using terminal,?_⟩
  rcases details with yes | ⟨_,_,impossible,_,_⟩
  · exact yes.2
  · cases impossible


theorem writeRegister_read (registers : List Nat) (index value query : Nat) :
    ListCost.read (writeRegister registers index value) query =
      if query = index then value else ListCost.read registers query := by
  by_cases inside : query < Nat.max registers.length (index+1)
  · simp [writeRegister,ListCost.read,inside]
  · have bound : Nat.max registers.length (index+1) ≤ query := Nat.le_of_not_gt inside
    have outside := Nat.le_trans (Nat.le_max_left _ _) bound
    have above := Nat.le_trans (Nat.le_max_right _ _) bound
    have different : query ≠ index := by omega
    have missing : (writeRegister registers index value)[query]? = none :=
      List.getElem?_eq_none (by simp only [writeRegister,List.length_map,List.length_range]; exact bound)
    simp only [ListCost.read,missing,Option.getD_none,if_neg different,List.getElem?_eq_none outside]

theorem writes_untouched (state : State) (updates : List (Nat × Expr)) (registers : List Nat)
    (index : Nat) (absent : index ∉ updates.map Prod.fst) :
    ListCost.read (updates.foldl (fun current update =>
      writeRegister current update.1 (evalExpr state update.2)) registers) index =
      ListCost.read registers index := by
  induction updates generalizing registers with
  | nil => rfl
  | cons head tail ih =>
    have headDifferent : index ≠ head.1 := by
      intro equal
      exact absent (List.mem_cons.mpr (Or.inl equal))
    have tailAbsent : index ∉ tail.map Prod.fst := by
      intro present
      exact absent (List.mem_cons_of_mem head.1 present)
    rw [List.foldl_cons,ih _ tailAbsent,writeRegister_read,if_neg headDifferent]

theorem writes_assigned (state : State) (updates : List (Nat × Expr))
    (unique : (updates.map Prod.fst).Nodup) (registers : List Nat) (index : Nat) (expression : Expr)
    (member : (index,expression) ∈ updates) :
    ListCost.read (updates.foldl (fun current update =>
      writeRegister current update.1 (evalExpr state update.2)) registers) index = evalExpr state expression := by
  induction updates generalizing registers with
  | nil => simp at member
  | cons head tail ih =>
    have distinct := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with equal | present
    · cases equal
      rw [List.foldl_cons,writes_untouched state tail _ index distinct.1,writeRegister_read,if_pos rfl]
    · rw [List.foldl_cons]
      exact ih distinct.2 _ present

theorem simultaneous_update (state : State) (updates : List (Nat × Expr))
    (unique : (updates.map Prod.fst).Nodup) (index : Nat) (expression : Expr)
    (member : (index,expression) ∈ updates) :
    ListCost.read (updateRegisters state updates) index = evalExpr state expression :=
  writes_assigned state updates unique state.registers index expression member

theorem unchanged_register (state : State) (updates : List (Nat × Expr)) (index : Nat)
    (absent : index ∉ updates.map Prod.fst) :
    ListCost.read (updateRegisters state updates) index = ListCost.read state.registers index :=
  writes_untouched state updates state.registers index absent

theorem evalExpr_data (left right : State) (control : left.control = right.control)
    (registers : left.registers = right.registers) (expression : Expr) :
    evalExpr left expression = evalExpr right expression := by
  induction expression with
  | const value => rfl
  | reg index => simp only [evalExpr,registers]
  | control => exact control
  | add first second one two => simp only [evalExpr,one,two]
  | mul first second one two => simp only [evalExpr,one,two]
  | sub first second one two => simp only [evalExpr,one,two]
  | max first second one two => simp only [evalExpr,one,two]

theorem advance_frame (program : Program) (valid : ValidProgram program) (state : State)
    (instruction : Instruction) (member : instruction ∈ program.instructions) :
    (advance program state instruction).control = evalExpr state instruction.target ∧
    (advance program state instruction).accumulated =
      (listMixed program.modes).compose state.accumulated (instructionCharge state instruction) ∧
    (∀ index expression, (index,expression) ∈ instruction.updates →
      ListCost.read (advance program state instruction).registers index = evalExpr state expression) ∧
    (∀ index, index ∉ instruction.updates.map Prod.fst →
      ListCost.read (advance program state instruction).registers index = ListCost.read state.registers index) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · exact fun index expression present => simultaneous_update state instruction.updates
      (valid.2.2 instruction member).2 index expression present
  · exact fun index absent => unchanged_register state instruction.updates index absent

theorem charge_width (program : Program) (valid : ValidProgram program) (state : State)
    (outcome : Outcome) (cost : List Nat) (charged : charge program state outcome = some cost) :
    cost.length = program.dimensions := by
  cases outcome with
  | none =>
    simp only [charge] at charged
    split at charged
    next terminal =>
      have equal := Option.some.inj charged
      rw [← equal]
      simp [zeroCharge]
    next running => cases charged
  | some id =>
    cases found : findInstruction program state id with
    | none => simp only [charge,found,Option.map] at charged; cases charged
    | some instruction =>
      have equal : instructionCharge state instruction = cost :=
        Option.some.inj (by simpa only [charge,found,Option.map] using charged)
      rw [← equal]
      exact (List.length_map _).trans (valid.2.2 instruction
        ((enabled_exact program state instruction).mp (findInstruction_sound program state id instruction found).1).2.1).1

theorem execute_has_charge (program : Program) (state successor : State) (action : Action) (outcome : Outcome)
    (accepted : execute program state action outcome = .ok successor) :
    ∃ cost, charge program state outcome = some cost := by
  obtain ⟨_,supported,details⟩ := execute_sound program state successor action outcome accepted
  rcases details with ⟨halted,_⟩ | ⟨id,instruction,moved,found,_⟩
  · subst outcome
    have terminal : enabled program state = [] := by
      rcases (outcomes_exact program state action none).mp supported with yes | ⟨_,_,_,_,impossible⟩
      · exact yes.1
      · cases impossible
    exact ⟨zeroCharge program,by simp only [charge,terminal,↓reduceIte]⟩
  · subst outcome
    exact ⟨instructionCharge state instruction,by simp only [charge,found,Option.map]⟩

theorem execute_deterministic (program : Program) (state first second : State) (action : Action) (outcome : Outcome)
    (one : execute program state action outcome = .ok first)
    (two : execute program state action outcome = .ok second) : first = second :=
  Except.ok.inj (one.symm.trans two)

theorem execute_charge_deterministic (program : Program) (state : State) (outcome : Outcome)
    (first second : List Nat) (one : charge program state outcome = some first)
    (two : charge program state outcome = some second) : first = second :=
  Option.some.inj (one.symm.trans two)

theorem read_ext (left right : List Nat) (width : left.length = right.length)
    (same : ∀ index, ListCost.read left index = ListCost.read right index) : left = right := by
  apply List.ext_getElem width
  intro index leftBound rightBound
  simpa [ListCost.read,leftBound,rightBound] using same index

theorem zeroCharge_read (program : Program) (index : Nat) : ListCost.read (zeroCharge program) index = 0 := by
  by_cases inside : index < program.dimensions
  · simp [zeroCharge,ListCost.read,inside]
  · have absent : (List.replicate program.dimensions 0)[index]? = none :=
      List.getElem?_eq_none (by simp only [List.length_replicate]; omega)
    simp only [zeroCharge,ListCost.read,absent,Option.getD_none]

theorem zeroCharge_right (program : Program) (state : State) (valid : ValidState program state) :
    (listMixed program.modes).compose state.accumulated (zeroCharge program) = state.accumulated := by
  change state.accumulated.length = program.dimensions at valid
  apply read_ext
  · rw [mixed_width]
    change max state.accumulated.length (List.replicate program.dimensions 0).length = _
    simp only [List.length_replicate,← valid,Nat.max_self]
  · intro index
    rw [mixed_coordinate,zeroCharge_read,Accumulation.right_zero]

theorem execute_resource (program : Program) (valid : ValidProgram program) (state successor : State)
    (stateValid : ValidState program state) (action : Action) (outcome : Outcome) (cost : List Nat)
    (accepted : execute program state action outcome = .ok successor)
    (charged : charge program state outcome = some cost) :
    successor.accumulated = (listMixed program.modes).compose state.accumulated cost := by
  rcases (execute_listed program valid state successor action outcome cost).mp ⟨accepted,charged⟩ with
    ⟨_,_,_,costEq,stateEq⟩ | ⟨instruction,_,_,_,costEq,stateEq⟩
  · rw [costEq,stateEq]
    exact (zeroCharge_right program state stateValid).symm
  · rw [costEq,stateEq]; rfl


def machine (program : Program) : Machine State (Action × Outcome) (List Nat) where
  step := fun state label cost successor => ListedStep program state label.1 label.2 cost successor

theorem machine_step_exact (program : Program) (valid : ValidProgram program) (state successor : State)
    (action : Action) (outcome : Outcome) (cost : List Nat) :
    (machine program).step state (action,outcome) cost successor ↔
      execute program state action outcome = .ok successor ∧ charge program state outcome = some cost :=
  (execute_listed program valid state successor action outcome cost).symm

inductive Executes (program : Program) : {horizon : Nat} → State →
    OptimalController.Policy Action Outcome horizon → State → Prop where
  | stop (state : State) : Executes program state .stop state
  | step {future : Nat} {state successor final : State} {action : Action}
      {after : Outcome → OptimalController.Policy Action Outcome future} (outcome : Outcome)
      (accepted : execute program state action outcome = .ok successor)
      (suffix : Executes program successor (after outcome) final) :
      Executes program state (.step action after) final

theorem execution_exact (program : Program) {horizon : Nat} (state final : State)
    (policy : OptimalController.Policy Action Outcome horizon) :
    AdaptiveFrontier.Execution (model program) state policy final ↔ Executes program state policy final := by
  constructor
  · intro executed
    induction executed with
    | stop state => exact .stop state
    | step available outcome possible suffix ih =>
      exact .step outcome (next_executes program _ _ _ available possible) ih
  · intro executed
    induction executed with
    | stop state => exact .stop state
    | @step future state successor final action after outcome accepted suffix ih =>
      have legal := execute_sound program state successor action outcome accepted
      have equal : next program state action outcome = successor := by
        simp only [next,accepted,Except.toOption,Option.getD]
      exact .step legal.1 outcome legal.2.1 (by simpa only [model,equal] using ih)

theorem execution_valid (program : Program) (valid : ValidProgram program) {horizon : Nat}
    (state final : State) (policy : OptimalController.Policy Action Outcome horizon)
    (stateValid : ValidState program state) (executed : Executes program state policy final) :
    ValidState program final := by
  induction executed with
  | stop state => exact stateValid
  | @step future state successor final action after outcome accepted suffix ih =>
    exact ih (execute_valid program valid state successor stateValid action outcome accepted)

theorem execution_path (program : Program) (valid : ValidProgram program) {horizon : Nat}
    (state final : State) (policy : OptimalController.Policy Action Outcome horizon)
    (stateValid : ValidState program state) (executed : Executes program state policy final) :
    ∃ labels cost, labels.length = horizon ∧
      Path (listMixed program.modes) (machine program) state labels cost final ∧
      final.accumulated = (listMixed program.modes).compose state.accumulated cost := by
  induction executed with
  | stop state => exact ⟨[],[],rfl,.nil state,((listMixed program.modes).compose_zero _).symm⟩
  | @step future state successor final action after outcome accepted suffix ih =>
    obtain ⟨labels,restCost,length,path,ledger⟩ := ih
      (execute_valid program valid state successor stateValid action outcome accepted)
    obtain ⟨firstCost,charged⟩ := execute_has_charge program state successor action outcome accepted
    refine ⟨(action,outcome) :: labels,(listMixed program.modes).compose firstCost restCost,
      by simp only [List.length_cons,length],?_,?_⟩
    · exact .cons ((machine_step_exact program valid state successor action outcome firstCost).mpr
        ⟨accepted,charged⟩) path
    · rw [ledger,execute_resource program valid state successor stateValid action outcome firstCost accepted charged,
        (listMixed program.modes).compose_assoc]

theorem execution_growth (program : Program) {horizon : Nat} (state final : State)
    (policy : OptimalController.Policy Action Outcome horizon) (executed : Executes program state policy final) :
    ListCost.LE state.accumulated final.accumulated := by
  induction executed with
  | stop state => exact fun _ => Nat.le_refl _
  | @step future state successor final action after outcome accepted suffix ih =>
    exact fun index => Nat.le_trans (execute_cost program state successor action outcome accepted index) (ih index)

abbrev Tree := AdaptiveFrontier.Tree Action Outcome

def trees (program : Program) (horizon : Nat) (state : State) : List Tree :=
  AdaptiveFrontier.enumerate (model program) horizon state

def profile (program : Program) (horizon : Nat) (state : State) (tree : Tree) : List Int :=
  AdaptiveFrontier.profile (model program) program.dimensions horizon state tree

theorem leaves_exact (program : Program) (horizon : Nat) (state : State) (tree : Tree)
    (member : tree ∈ trees program horizon state) (final : State) :
    final ∈ AdaptiveFrontier.leaves (model program) horizon state tree ↔
      Executes program state (AdaptiveFrontier.interpret horizon tree) final := by
  exact (AdaptiveFrontier.policyLeaves_exact (model program) horizon state _
    (AdaptiveFrontier.enumerate_sound (model program) horizon state tree member) final).trans
      (execution_exact program state final _)

theorem profile_execution_bound (program : Program) (horizon : Nat) (state : State) (tree : Tree)
    (member : tree ∈ trees program horizon state) (final : State)
    (executed : Executes program state (AdaptiveFrontier.interpret horizon tree) final) (axis : Nat) :
    ListCost.read final.accumulated axis ≤ AdaptiveFrontier.cost (model program) horizon state tree axis :=
  AdaptiveFrontier.cost_upper (model program) horizon state tree final
    ((leaves_exact program horizon state tree member final).mpr executed) axis

theorem profile_execution_attained (program : Program) (horizon : Nat) (state : State) (tree : Tree)
    (member : tree ∈ trees program horizon state) (axis : Nat) :
    ∃ final, Executes program state (AdaptiveFrontier.interpret horizon tree) final ∧
      AdaptiveFrontier.cost (model program) horizon state tree axis = ListCost.read final.accumulated axis := by
  obtain ⟨final,executed,equal⟩ := AdaptiveFrontier.cost_attained (model program) horizon state tree member axis
  exact ⟨final,(execution_exact program state final _).mp executed,equal⟩

theorem profile_coordinate (program : Program) (horizon : Nat) (state : State) (tree : Tree)
    (axis : Nat) (bounded : axis < program.dimensions) :
    ((profile program horizon state tree)[axis]?).getD 0 =
      (AdaptiveFrontier.cost (model program) horizon state tree axis : Int) := by
  simpa only [profile,AdaptiveFrontier.point,ParametricPareto.cost] using
    AdaptiveFrontier.profile_cost (model program) program.dimensions horizon 0 state tree axis bounded

theorem goal_execution_exact (program : Program) (horizon : Nat) (state : State) (tree : Tree)
    (member : tree ∈ trees program horizon state) :
    (AdaptiveFrontier.leaves (model program) horizon state tree).all (goalHolds program) = true ↔
      ∀ final, Executes program state (AdaptiveFrontier.interpret horizon tree) final → goalHolds program final = true := by
  simp only [List.all_eq_true]
  constructor
  · intro all final executed
    exact all final ((leaves_exact program horizon state tree member final).mpr executed)
  · intro all final present
    exact all final ((leaves_exact program horizon state tree member final).mp present)


namespace Controls

def counter : Program := {
  owner := .const 0
  goal := .lt (.const 0) (.const 0)
  modes := [.additive]
  dimensions := 1
  instructions := [{
    action := 0, outcome := 0, guard := .truth
    target := .add .control (.const 1)
    updates := [(0,.add (.reg 0) (.const 1))]
    costs := [.const 1]
  }]
}

def counterState (n : Nat) : State := ⟨n,[n],[n]⟩

theorem counter_valid : ValidProgram counter := (validProgram_exact counter).mp (by decide)

theorem counter_step (n : Nat) :
    execute counter (counterState n) (some 0) (some 0) = .ok (counterState (n+1)) := by
  rfl

def counterPolicy : (n : Nat) → OptimalController.Policy Action Outcome n
  | 0 => .stop
  | n+1 => .step (some 0) (fun _ => counterPolicy n)

theorem counter_runs (steps start : Nat) :
    Executes counter (counterState start) (counterPolicy steps) (counterState (start+steps)) := by
  induction steps generalizing start with
  | zero => exact .stop _
  | succ steps ih =>
    have suffix := ih (start+1)
    have arithmetic : start+1+steps = start+(steps+1) := by omega
    rw [arithmetic] at suffix
    exact .step (some 0) (counter_step start) suffix

theorem counter_unbounded (bound : Nat) :
    ∃ final, Executes counter (counterState 0) (counterPolicy (bound+1)) final ∧
      bound < final.control ∧ bound < ListCost.read final.registers 0 := by
  refine ⟨counterState (bound+1),?_,?_,?_⟩
  · simpa only [Nat.zero_add] using counter_runs (bound+1) 0
  · exact Nat.lt_succ_self bound
  · exact Nat.lt_succ_self bound

def dataDependent : Program := {
  owner := .const 0
  goal := .eq .control (.const 1)
  modes := [.additive,.peak]
  dimensions := 2
  instructions := [
    {action := 4, outcome := 7, guard := .lt (.reg 0) (.const 5),
      target := .const 1, updates := [(0,.reg 1),(1,.reg 0),(3,.const 9)],
      costs := [.mul (.reg 0) (.reg 1),.max (.reg 0) (.reg 1)]},
    {action := 5, outcome := 8, guard := .le (.const 5) (.reg 0),
      target := .const 1, updates := [(0,.sub (.reg 0) (.const 5))],
      costs := [.add (.reg 0) (.const 1),.reg 0]}
  ]
}

theorem data_dependent_valid : ValidProgram dataDependent := (validProgram_exact dataDependent).mp (by decide)

theorem simultaneous_updates_and_carried_peak :
    execute dataDependent ⟨0,[2,3],[10,8]⟩ (some 4) (some 7) =
      .ok ⟨1,[3,2,0,9],[16,8]⟩ := rfl

theorem old_state_cost_is_reported :
    charge dataDependent ⟨0,[2,3],[10,8]⟩ (some 7) = some [6,3] := by decide

theorem guard_changes_the_menu :
    actions dataDependent ⟨0,[6,3],[0,0]⟩ = [some 5] ∧
    execute dataDependent ⟨0,[6,3],[0,0]⟩ (some 5) (some 8) =
      .ok ⟨1,[1,3],[7,6]⟩ := ⟨rfl,rfl⟩

theorem completed_goal_absorbs_live_guard :
    guardEnabled dataDependent ⟨1,[2,3],[10,8]⟩ ≠ [] ∧
    execute dataDependent ⟨1,[2,3],[10,8]⟩ none none = .ok ⟨1,[2,3],[10,8]⟩ ∧
    charge dataDependent ⟨1,[2,3],[10,8]⟩ none = some [0,0] := ⟨by decide,rfl,rfl⟩

def branching : Program := {
  owner := .reg 1
  goal := .eq .control (.const 1)
  modes := [.additive,.peak]
  dimensions := 2
  instructions := [
    {action := 0, outcome := 0, guard := .truth, target := .const 1, updates := [],
      costs := [.const 1,.const 9]},
    {action := 0, outcome := 1, guard := .truth, target := .const 1, updates := [],
      costs := [.const 9,.const 1]},
    {action := 1, outcome := 2, guard := .truth, target := .const 1, updates := [],
      costs := [.const 6,.const 6]}
  ]
}

theorem branching_valid : ValidProgram branching := (validProgram_exact branching).mp (by decide)

theorem grouped_outcomes_and_environment_owner :
    actions branching ⟨0,[0,0],[0,0]⟩ = [some 0,some 1] ∧
    outcomes branching ⟨0,[0,0],[0,0]⟩ (some 0) = [some 0,some 1] ∧
    actions branching ⟨0,[0,1],[0,0]⟩ = [none] ∧
    outcomes branching ⟨0,[0,1],[0,0]⟩ none = [some 0,some 1,some 2] := by decide

theorem separate_coordinates_have_separate_worst_executions :
    GoalFrontier.catalogue (model branching) (goalHolds branching) 2 1 ⟨0,[0,0],[0,0]⟩ =
      [⟨0,[9,9]⟩,⟨1,[6,6]⟩] ∧
    GoalFrontier.catalogue (model branching) (goalHolds branching) 2 1 ⟨0,[0,1],[0,0]⟩ =
      [⟨0,[9,9]⟩] := by decide

def specialization : Program := {
  owner := .const 0
  goal := .eq (.reg 0) (.const 0)
  modes := [.additive]
  dimensions := 1
  instructions := [
    {action := 0, outcome := 0,
      guard := .and (.lt (.const 0) (.reg 0)) (.eq (.reg 1) (.const 0)),
      target := .control, updates := [(0,.sub (.reg 0) (.const 1))], costs := [.const 6]},
    {action := 0, outcome := 1,
      guard := .and (.lt (.const 0) (.reg 0)) (.lt (.const 0) (.reg 1)),
      target := .control, updates := [(0,.sub (.reg 0) (.const 1))], costs := [.const 1]},
    {action := 1, outcome := 2,
      guard := .and (.lt (.const 0) (.reg 0)) (.eq (.reg 1) (.const 0)),
      target := .control, updates := [(1,.const 1)], costs := [.const 8]}
  ]
}

def specializeState (work : Nat) : State := ⟨0,[work,0],[0]⟩

def selectedSpecialization (horizon work : Nat) : Option (List Int × Option Action) :=
  (GoalFrontier.select (model specialization) (goalHolds specialization) 1 horizon
    (specializeState work) (.linear [1])).bind (fun point =>
      (AdaptiveFrontier.recover (model specialization) horizon (specializeState work) point.id).map
        (fun tree => (point.profile,AdaptiveFrontier.rootAction tree)))

theorem specialization_valid : ValidProgram specialization := (validProgram_exact specialization).mp (by decide)

theorem completion_rules_out_unfinished_setup : selectedSpecialization 4 4 =
    some ([24],some (some 0)) := by decide

theorem larger_horizon_funds_useful_specialization : selectedSpecialization 5 4 =
    some ([12],some (some 1)) := by decide

theorem smaller_state_changes_the_optimum : selectedSpecialization 5 1 =
    some ([6],some (some 0)) := by decide

theorem impossible_completion_has_no_plan : selectedSpecialization 3 4 = none := by decide

theorem live_noop_is_rejected :
    execute specialization (specializeState 4) none none = .error "action is not enabled" := rfl

end Controls

end GuardedProgram
