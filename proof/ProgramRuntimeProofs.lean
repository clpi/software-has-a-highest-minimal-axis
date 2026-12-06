import OnlineProgram

namespace ProgramRuntimeProofs
open Lean GuardedProgram OnlineProgram
set_option linter.unusedSectionVars false

theorem prepared_catalogue (prepared : Prepared) :
    prepared.table.catalogue = GoalFrontier.catalogue (model prepared.program) (goalHolds prepared.program)
      prepared.program.dimensions prepared.horizon prepared.state := by
  rw [prepared.tableExact]
  rfl

theorem prepared_frontier (prepared : Prepared) (entry : ParametricPareto.Point) :
    entry ∈ ParametricPareto.frontier prepared.table ↔
      entry ∈ GoalFrontier.catalogue (model prepared.program) (goalHolds prepared.program)
        prepared.program.dimensions prepared.horizon prepared.state ∧
      ∀ other ∈ GoalFrontier.catalogue (model prepared.program) (goalHolds prepared.program)
        prepared.program.dimensions prepared.horizon prepared.state,
        ParametricPareto.dominates (List.range prepared.program.dimensions) other entry = false := by
  rw [prepared.tableExact]
  exact GoalFrontier.frontier_exact _ _ _ _ _ _

theorem prepared_count (prepared : Prepared) :
    prepared.trees.length = (AdaptiveFrontier.enumerate (model prepared.program) prepared.horizon prepared.state).length ∧
    prepared.table.comparisons.length = prepared.table.catalogue.length * prepared.table.catalogue.length := by
  constructor
  · rw [prepared.treesExact]
  · rw [prepared.tableExact]
    exact ParametricPareto.build_storage _ _

theorem selectPrepared_projection (prepared : Prepared) (preference : ParetoAspiration.Preference)
    (selected : Selection) (accepted : selectPrepared prepared preference = some selected) :
    selected.program = prepared.program ∧ selected.horizon = prepared.horizon ∧ selected.state = prepared.state ∧
    preference.select prepared.table = some selected.entry ∧ prepared.trees[selected.entry.id]? = some selected.tree := by
  unfold selectPrepared at accepted
  split at accepted
  · cases accepted
  · rename_i entry chosen
    split at accepted
    · cases accepted
    · rename_i tree found
      cases accepted
      exact ⟨rfl,rfl,rfl,chosen,found⟩

theorem selectPrepared_origin (prepared : Prepared) (preference : ParetoAspiration.Preference)
    (selected : Selection) (accepted : selectPrepared prepared preference = some selected) :
    selected.entry = AdaptiveFrontier.point (model prepared.program) prepared.program.dimensions
      prepared.horizon selected.entry.id prepared.state selected.tree ∧
    selected.entry ∈ GoalFrontier.frontier (model prepared.program) (goalHolds prepared.program)
      prepared.program.dimensions prepared.horizon prepared.state := by
  obtain ⟨_,_,_,chosen,found⟩ := selectPrepared_projection prepared preference selected accepted
  have choice : GoalFrontier.select (model prepared.program) (goalHolds prepared.program)
      prepared.program.dimensions prepared.horizon prepared.state preference = some selected.entry := by
    simpa only [GoalFrontier.select,prepared.tableExact] using chosen
  obtain ⟨tree,lookup,equal,_,_,front,_⟩ := GoalFrontier.selected_witness _ _ _ _ _ _ _ choice
  have lookup' : AdaptiveFrontier.recover (model prepared.program) prepared.horizon prepared.state selected.entry.id =
      some selected.tree := by simpa only [prepared.treesExact,AdaptiveFrontier.recover] using found
  have same : tree = selected.tree := Option.some.inj (lookup.symm.trans lookup')
  subst tree
  exact ⟨equal,front⟩

theorem selectPrepared_none_exact (prepared : Prepared) (preference : ParetoAspiration.Preference) :
    selectPrepared prepared preference = none ↔
      GoalFrontier.catalogue (model prepared.program) (goalHolds prepared.program)
        prepared.program.dimensions prepared.horizon prepared.state = [] := by
  have choice := GoalFrontier.select_none_exact (model prepared.program) (goalHolds prepared.program)
    prepared.program.dimensions prepared.horizon prepared.state preference
  constructor
  · intro absent
    apply choice.mp
    unfold selectPrepared at absent
    split at absent
    · rename_i missing
      simpa only [GoalFrontier.select,prepared.tableExact] using missing
    · rename_i entry chosen
      have selected : GoalFrontier.select (model prepared.program) (goalHolds prepared.program)
          prepared.program.dimensions prepared.horizon prepared.state preference = some entry := by
        simpa only [GoalFrontier.select,prepared.tableExact] using chosen
      obtain ⟨tree,found,_,_,_,_,_⟩ := GoalFrontier.selected_witness _ _ _ _ _ _ _ selected
      have lookup : prepared.trees[entry.id]? = some tree := by
        simpa only [prepared.treesExact,AdaptiveFrontier.recover] using found
      split at absent
      · rename_i missing
        rw [lookup] at missing
        cases missing
      · cases absent
  · intro empty
    have missing : preference.select prepared.table = none := by
      simpa only [GoalFrontier.select,prepared.tableExact] using choice.mpr empty
    unfold selectPrepared
    split
    · rfl
    · rename_i entry found
      rw [missing] at found
      cases found

theorem selection_goal_bound (selected : Selection) (final : State)
    (ran : AdaptiveFrontier.Execution (model selected.program) selected.state
      (AdaptiveFrontier.interpret selected.horizon selected.tree) final) :
    goalHolds selected.program final = true ∧
      ∀ axis, axis < selected.program.dimensions →
        (SystemSemantics.ListCost.read final.accumulated axis : Int) ≤ ParametricPareto.cost selected.entry axis := by
  have leaf := (AdaptiveFrontier.policyLeaves_exact (model selected.program) selected.horizon selected.state _
    (AdaptiveFrontier.enumerate_sound _ _ _ _ selected.member) final).mpr ran
  refine ⟨List.all_eq_true.mp selected.reaches final leaf,?_⟩
  intro axis bounded
  exact Int.le_trans (Int.ofNat_le.mpr (AdaptiveFrontier.cost_upper _ _ _ _ final leaf axis))
    (selected.bound axis bounded)

theorem selection_finished_goal (selected : Selection) (finished : selected.horizon = 0) :
    goalHolds selected.program selected.state = true := by
  have reaches := selected.reaches
  rw [finished] at reaches
  simpa [GoalFrontier.feasible,AdaptiveFrontier.leaves,finished,AdaptiveFrontier.interpret,
    AdaptiveFrontier.policyLeaves] using reaches

theorem continueSelected_prefix (selected : Selection) (outcome : Outcome) (committed : Committed)
    (accepted : continueSelected selected outcome = .ok committed) :
    ∃ n action branches child,
      selected.horizon = n+1 ∧ selected.tree = AdaptiveFrontier.Tree.step action branches ∧
      AdaptiveFrontier.continuation (.step action branches) outcome = some child ∧
      committed.selected.horizon = n ∧ committed.selected.tree = child ∧
      committed.selected.program = selected.program ∧ committed.selected.entry = selected.entry ∧
      committed.action = action ∧ committed.outcome = outcome ∧
      execute selected.program selected.state action outcome = .ok committed.selected.state ∧
      charge selected.program selected.state outcome = some committed.charged := by
  unfold continueSelected at accepted
  split at accepted
  · cases accepted
  · rename_i n horizonEq
    split at accepted
    · cases accepted
    · rename_i action branches shape
      split at accepted
      · cases accepted
      · rename_i child found
        split at accepted
        · cases accepted
        · rename_i successor executed
          split at accepted
          · cases accepted
          · rename_i charged chargedEq
            cases accepted
            exact ⟨n,action,branches,child,horizonEq,shape,found,rfl,rfl,rfl,rfl,rfl,rfl,executed,chargedEq⟩

theorem continueSelected_original_bound (selected : Selection) (outcome : Outcome) (committed : Committed)
    (accepted : continueSelected selected outcome = .ok committed) (final : State)
    (ran : AdaptiveFrontier.Execution (model committed.selected.program) committed.selected.state
      (AdaptiveFrontier.interpret committed.selected.horizon committed.selected.tree) final) :
    goalHolds selected.program final = true ∧
      ∀ axis, axis < selected.program.dimensions →
        (SystemSemantics.ListCost.read final.accumulated axis : Int) ≤ ParametricPareto.cost selected.entry axis := by
  obtain ⟨_,_,_,_,_,_,_,_,_,program,entry,_,_,_,_⟩ :=
    continueSelected_prefix selected outcome committed accepted
  have result := selection_goal_bound committed.selected final ran
  simpa only [program,entry] using result

theorem checkPrepared_exact (core : Core) (prepared : Prepared) :
    checkPrepared core prepared = .ok () ↔
      prepared.program = core.program ∧ prepared.state = core.state ∧ prepared.horizon = core.horizon := by
  unfold checkPrepared
  split
  · rename_i bad
    constructor
    · intro accepted
      cases accepted
    · rintro ⟨program,state,horizon⟩
      simp [program,state,horizon] at bad
  · rename_i good
    constructor
    · intro _
      simpa [Bool.or_eq_true,not_or,and_assoc] using good
    · intro _
      rfl

theorem checkSelected_exact (core : Core) (selected : Selection) :
    checkSelected core selected = .ok () ↔
      selected.program = core.program ∧ selected.state = core.state ∧ selected.horizon = core.horizon := by
  unfold checkSelected
  split
  · rename_i bad
    constructor
    · intro accepted
      cases accepted
    · rintro ⟨program,state,horizon⟩
      simp [program,state,horizon] at bad
  · rename_i good
    constructor
    · intro _
      simpa [Bool.or_eq_true,not_or,and_assoc] using good
    · intro _
      rfl

theorem prepare_cached_reuses (old : Core) (cached : Prepared)
    (present : old.prepared = some cached) (current : checkPrepared old cached = .ok ()) :
    ∃ next receipt, prepare old = .ok (next,receipt) ∧ next.prepared = some cached ∧
      next.work = old.work ∧ next.nextSeq = old.nextSeq+1 ∧ next.epoch = old.epoch ∧
      next.state = old.state ∧ next.program = old.program ∧ next.horizon = old.horizon ∧ next.saved = none := by
  simp only [prepare,present,current,bind,Except.bind,pure,Except.pure]
  exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem prepare_cold_work (old : Core) (empty : old.prepared = none) :
    ∃ next receipt, prepare old = .ok (next,receipt) ∧
      next.prepared = some (prepareProgram old.program old.horizon old.state) ∧
      next.work.preparations = old.work.preparations+1 ∧
      next.work.policies = old.work.policies +
        (AdaptiveFrontier.enumerate (model old.program) old.horizon old.state).length ∧
      next.work.cells = old.work.cells +
        (GoalFrontier.catalogue (model old.program) (goalHolds old.program) old.program.dimensions old.horizon old.state).length ^ 2 ∧
      next.work.commits = old.work.commits ∧ next.nextSeq = old.nextSeq+1 ∧ next.epoch = old.epoch := by
  simp only [prepare,empty,bind,Except.bind,pure,Except.pure]
  refine ⟨_,_,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  have size := ParametricPareto.build_storage (List.range old.program.dimensions)
    (GoalFrontier.catalogue (model old.program) (goalHolds old.program) old.program.dimensions old.horizon old.state)
  simpa only [Nat.pow_two] using congrArg (old.work.cells + ·) size


theorem bind_success {E X Y : Type} (first : Except E X) (after : X → Except E Y) (result : Y)
    (accepted : first.bind after = .ok result) : ∃ value, first = .ok value ∧ after value = .ok result := by
  cases first with
  | error message => cases accepted
  | ok value => exact ⟨value,rfl,accepted⟩

theorem checkObserved_sound (expected : State) (charged : List Nat) (value : Json)
    (accepted : checkObserved expected charged value = .ok ()) :
    (value.getObjVal? "control").bind Json.getNat? = .ok expected.control ∧
    (value.getObjVal? "registers").bind naturals = .ok expected.registers ∧
    (value.getObjVal? "accumulated").bind naturals = .ok expected.accumulated ∧
    (value.getObjVal? "charged").bind naturals = .ok charged := by
  unfold checkObserved at accepted
  obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨rawControl,getControl,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨control,parsedControl,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨rawRegisters,getRegisters,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨registers,parsedRegisters,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨rawAccumulated,getAccumulated,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨accumulated,parsedAccumulated,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨rawCharge,getCharge,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨charge,parsedCharge,accepted⟩ := bind_success _ _ _ accepted
  simp only [bind,Except.bind,pure,Except.pure] at accepted
  split at accepted
  · cases accepted
  · rename_i correctState
    split at accepted
    · cases accepted
    · rename_i correctCharge
      have stateEq : ({control := control,registers := registers,accumulated := accumulated} : State) = expected := by
        simpa using correctState
      have chargeEq : charge = charged := by simpa using correctCharge
      rw [← stateEq,← chargeEq]
      simp [Except.bind,getControl,parsedControl,getRegisters,parsedRegisters,getAccumulated,parsedAccumulated,getCharge,parsedCharge]

theorem commitSelected_frame (old : Core) (selected : Selection) (outcome : Outcome) (observed : Json)
    (next : Core) (receipt : Json) (accepted : commitSelected old selected outcome observed = .ok (next,receipt)) :
    ∃ committed,
      checkSelected old selected = .ok () ∧ continueSelected selected outcome = .ok committed ∧
      checkObserved committed.selected.state committed.charged observed = .ok () ∧
      next.program = old.program ∧ next.state = committed.selected.state ∧
      next.horizon = committed.selected.horizon ∧ next.prepared = none ∧
      next.saved = some committed.selected ∧
      next.work = {old.work with commits := old.work.commits+1} ∧
      next.nextSeq = old.nextSeq+1 ∧ next.epoch = old.epoch+1 := by
  unfold commitSelected at accepted
  obtain ⟨checked,source,accepted⟩ := bind_success _ _ _ accepted
  cases checked
  obtain ⟨committed,continued,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨checked,observation,accepted⟩ := bind_success _ _ _ accepted
  cases checked
  split at accepted
  · cases accepted
    exact ⟨committed,source,continued,observation,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · cases accepted

theorem commitSelected_actual (old : Core) (selected : Selection) (outcome : Outcome) (observed : Json)
    (next : Core) (receipt : Json) (accepted : commitSelected old selected outcome observed = .ok (next,receipt)) :
    ∃ action charged,
      execute old.program old.state action outcome = .ok next.state ∧
      charge old.program old.state outcome = some charged ∧
      (observed.getObjVal? "charged").bind naturals = .ok charged ∧
      next.horizon + 1 = old.horizon ∧
      (observed.getObjVal? "control").bind Json.getNat? = .ok next.state.control ∧
      (observed.getObjVal? "registers").bind naturals = .ok next.state.registers ∧
      (observed.getObjVal? "accumulated").bind naturals = .ok next.state.accumulated := by
  obtain ⟨committed,current,continued,observation,_,state,horizon,_,_,_,_,_⟩ :=
    commitSelected_frame old selected outcome observed next receipt accepted
  obtain ⟨program,source,sourceHorizon⟩ := (checkSelected_exact old selected).mp current
  obtain ⟨n,action,_,_,oldHorizon,_,_,newHorizon,_,_,_,_,_,executed,charged⟩ :=
    continueSelected_prefix selected outcome committed continued
  obtain ⟨control,registers,accumulated,measured⟩ :=
    checkObserved_sound committed.selected.state committed.charged observed observation
  refine ⟨action,committed.charged,?_,?_,measured,?_,?_,?_,?_⟩
  · simpa only [program,source,← state] using executed
  · simpa only [program,source] using charged
  · rw [horizon,newHorizon,← sourceHorizon,oldHorizon]
  · simpa only [state] using control
  · simpa only [state] using registers
  · simpa only [state] using accumulated

theorem commitSelected_goal_bound (old : Core) (selected : Selection) (outcome : Outcome) (observed : Json)
    (next : Core) (receipt : Json) (accepted : commitSelected old selected outcome observed = .ok (next,receipt)) :
    ∃ saved, next.saved = some saved ∧ saved.entry = selected.entry ∧ saved.program = old.program ∧
      saved.state = next.state ∧ saved.horizon = next.horizon ∧
      ∀ final, AdaptiveFrontier.Execution (model saved.program) saved.state
        (AdaptiveFrontier.interpret saved.horizon saved.tree) final →
        goalHolds old.program final = true ∧
        ∀ axis, axis < old.program.dimensions →
          (SystemSemantics.ListCost.read final.accumulated axis : Int) ≤ ParametricPareto.cost selected.entry axis := by
  obtain ⟨committed,current,continued,_,_,state,horizon,_,saved,_,_,_⟩ :=
    commitSelected_frame old selected outcome observed next receipt accepted
  obtain ⟨program,_,_⟩ := (checkSelected_exact old selected).mp current
  obtain ⟨_,_,_,_,_,_,_,_,_,preserves,entry,_,_,_,_⟩ :=
    continueSelected_prefix selected outcome committed continued
  refine ⟨committed.selected,saved,entry,preserves.trans program,state.symm,horizon.symm,?_⟩
  intro final ran
  have bound := continueSelected_original_bound selected outcome committed continued final ran
  simpa only [program] using bound


def Recorded (session : Session) : Prop := replay session.recipe = .ok session.core

theorem replay_success (recipe : List Json) (core : Core) :
    replay recipe = .ok core ↔ recipe.foldlM replayAction none = .ok (some core) := by
  unfold replay
  cases result : recipe.foldlM replayAction none with
  | error message => simp [bind,Except.bind]
  | ok value =>
    cases value with
    | none => simp [bind,Except.bind]
    | some actual => simp [bind,Except.bind,pure,Except.pure]

theorem replay_extend (recipe : List Json) (old next : Core) (request : Json)
    (before : replay recipe = .ok old)
    (after : replayAction (some old) request = .ok (some next)) :
    replay (recipe ++ [request]) = .ok next := by
  apply (replay_success _ _).mpr
  rw [List.foldlM_append,(replay_success recipe old).mp before]
  simp [List.foldlM_cons,List.foldlM_nil,after,bind,Except.bind,pure,Except.pure]

theorem replay_single (request : Json) (core : Core)
    (accepted : replayAction none request = .ok (some core)) :
    replay [request] = .ok core := by
  apply (replay_success _ _).mpr
  simp [List.foldlM_cons,List.foldlM_nil,accepted,bind,Except.bind,pure,Except.pure]

theorem replayAction_accepts (old : Option Core) (request raw : Json) (op : String)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (mutation : readOnly op = false) (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore")
    (next : Core) (receipt : Json) (accepted : transition old request = .ok (next,receipt)) :
    replayAction old request = .ok (some next) := by
  simp [replayAction,field,operation,mutation,notSnapshot,notRestore,accepted,
    bind,Except.bind,pure,Except.pure]

theorem operation_step (old : Option Session) (request raw : Json) (op : String)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore") :
    step old request =
      (transition (old.map Session.core) request).bind (fun result =>
        .ok (⟨result.1,if readOnly op then (old.map Session.recipe).getD []
          else (old.map Session.recipe).getD [] ++ [request]⟩,result.2)) := by
  simp [step,field,operation,notSnapshot,notRestore,bind,Except.bind,pure,Except.pure]

theorem mutation_step_frame (old : Option Session) (request raw : Json) (op : String)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (mutation : readOnly op = false) (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore")
    (next : Session) (receipt : Json) (accepted : step old request = .ok (next,receipt)) :
    transition (old.map Session.core) request = .ok (next.core,receipt) ∧
      next.recipe = (old.map Session.recipe).getD [] ++ [request] := by
  rw [operation_step old request raw op field operation notSnapshot notRestore] at accepted
  obtain ⟨result,ran,equal⟩ := bind_success _ _ _ accepted
  rcases result with ⟨core,output⟩
  simp only [mutation,Bool.false_eq_true,if_false] at equal
  cases equal
  exact ⟨ran,rfl⟩

theorem mutation_step_replays (old next : Session) (request raw : Json) (op : String) (receipt : Json)
    (recorded : Recorded old)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (mutation : readOnly op = false) (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore")
    (accepted : step (some old) request = .ok (next,receipt)) : Recorded next := by
  obtain ⟨ran,recipe⟩ := mutation_step_frame (some old) request raw op field operation mutation
    notSnapshot notRestore next receipt accepted
  have action := replayAction_accepts (some old.core) request raw op field operation mutation
    notSnapshot notRestore next.core receipt ran
  change replay next.recipe = .ok next.core
  rw [recipe]
  exact replay_extend old.recipe old.core next.core request recorded action

theorem first_mutation_replays (next : Session) (request raw : Json) (op : String) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (mutation : readOnly op = false) (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore")
    (accepted : step none request = .ok (next,receipt)) : Recorded next := by
  obtain ⟨ran,recipe⟩ := mutation_step_frame none request raw op field operation mutation
    notSnapshot notRestore next receipt accepted
  have action := replayAction_accepts none request raw op field operation mutation
    notSnapshot notRestore next.core receipt ran
  change replay next.recipe = .ok next.core
  rw [recipe]
  exact replay_single request next.core action

theorem readOnly_transition_identity (old next : Core) (request raw : Json) (op : String) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (reading : readOnly op = true) (accepted : transition (some old) request = .ok (next,receipt)) :
    next = old := by
  have which : op = "inspect" ∨ op = "frontier" := by simpa [readOnly] using reading
  rcases which with rfl | rfl
  · simp only [transition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
    obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
    obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
    exact (congrArg Prod.fst (Except.ok.inj accepted)).symm
  · simp only [transition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
    obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
    obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
    cases prepared : old.prepared with
    | none => simp only [prepared] at accepted; cases accepted
    | some cached =>
      simp only [prepared] at accepted
      obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
      obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
      obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
      exact (congrArg Prod.fst (Except.ok.inj accepted)).symm

theorem readOnly_step_identity (old next : Session) (request raw : Json) (op : String) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (reading : readOnly op = true) (accepted : step (some old) request = .ok (next,receipt)) :
    next = old := by
  have which : op = "inspect" ∨ op = "frontier" := by simpa [readOnly] using reading
  have notSnapshot : op ≠ "snapshot" := by rcases which with rfl | rfl <;> decide
  have notRestore : op ≠ "restore" := by rcases which with rfl | rfl <;> decide
  rw [operation_step (some old) request raw op field operation notSnapshot notRestore] at accepted
  obtain ⟨result,ran,equal⟩ := bind_success _ _ _ accepted
  rcases result with ⟨core,output⟩
  have same := readOnly_transition_identity old.core core request raw op output field operation reading ran
  simp only [reading,if_true,Option.map_some,Option.getD_some] at equal
  cases equal
  cases old
  simp_all


theorem selection_actual_goal_bound (selected : Selection) (final : State)
    (ran : GuardedProgram.Executes selected.program selected.state
      (AdaptiveFrontier.interpret selected.horizon selected.tree) final) :
    goalHolds selected.program final = true ∧
      ∀ axis, axis < selected.program.dimensions →
        (SystemSemantics.ListCost.read final.accumulated axis : Int) ≤ ParametricPareto.cost selected.entry axis :=
  selection_goal_bound selected final
    ((GuardedProgram.execution_exact selected.program selected.state final _).mpr ran)

theorem selection_actual_path (selected : Selection) (programValid : ValidProgram selected.program)
    (stateValid : ValidState selected.program selected.state) (final : State)
    (ran : GuardedProgram.Executes selected.program selected.state
      (AdaptiveFrontier.interpret selected.horizon selected.tree) final) :
    ∃ labels cost, labels.length = selected.horizon ∧
      SystemSemantics.Path (SystemSemantics.listMixed selected.program.modes)
        (GuardedProgram.machine selected.program) selected.state labels cost final ∧
      final.accumulated = (SystemSemantics.listMixed selected.program.modes).compose selected.state.accumulated cost :=
  GuardedProgram.execution_path selected.program programValid selected.state final _ stateValid ran

theorem checkClock_sound (core : Core) (request : Json) (accepted : checkClock core request = .ok ()) :
    (request.getObjVal? "seq").bind Json.getNat? = .ok core.nextSeq ∧
      (request.getObjVal? "epoch").bind Json.getNat? = .ok core.epoch := by
  unfold checkClock at accepted
  obtain ⟨rawSequence,getSequence,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨sequence,parsedSequence,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨rawEpoch,getEpoch,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨epoch,parsedEpoch,accepted⟩ := bind_success _ _ _ accepted
  simp only [bind,Except.bind,pure,Except.pure] at accepted
  split at accepted
  · cases accepted
  · rename_i sequenceSame
    split at accepted
    · cases accepted
    · rename_i epochSame
      have hs : sequence = core.nextSeq := by simpa using sequenceSame
      have he : epoch = core.epoch := by simpa using epochSame
      simp [Except.bind,getSequence,parsedSequence,getEpoch,parsedEpoch,hs,he]

theorem readOnly_preserves_recording (old next : Session) (request raw : Json) (op : String) (receipt : Json)
    (recorded : Recorded old)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (reading : readOnly op = true) (accepted : step (some old) request = .ok (next,receipt)) :
    Recorded next := by
  rw [readOnly_step_identity old next request raw op receipt field operation reading accepted]
  exact recorded

theorem snapshot_preserves (old next : Session) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "snapshot")
    (accepted : step (some old) request = .ok (next,receipt)) : next = old := by
  simp only [step,field,operation,bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
  exact (congrArg Prod.fst (Except.ok.inj accepted)).symm

theorem restore_reconstructs (next : Session) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "restore")
    (accepted : step none request = .ok (next,receipt)) : Recorded next := by
  simp only [step,field,operation,bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨snapshot,_,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨_,_,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨rawSchema,_,accepted⟩ := bind_success _ _ _ accepted
  obtain ⟨schema,_,accepted⟩ := bind_success _ _ _ accepted
  split at accepted
  · cases accepted
  · try simp only [bind,Except.bind,pure,Except.pure] at accepted
    obtain ⟨rawRecipe,_,accepted⟩ := bind_success _ _ _ accepted
    obtain ⟨recipe,_,accepted⟩ := bind_success _ _ _ accepted
    obtain ⟨core,reconstructed,accepted⟩ := bind_success _ _ _ accepted
    cases accepted
    exact reconstructed


theorem continueSelected_accepts (selected : Selection) (n : Nat) (horizon : selected.horizon = n+1)
    (action : Action) (branches : List (Outcome × OnlineProgram.Tree))
    (shape : selected.tree = AdaptiveFrontier.Tree.step action branches)
    (outcome : Outcome) (possible : outcome ∈ outcomes selected.program selected.state action) :
    ∃ committed, continueSelected selected outcome = .ok committed := by
  have member : AdaptiveFrontier.Tree.step action branches ∈
      AdaptiveFrontier.enumerate (model selected.program) (n+1) selected.state := by
    simpa only [horizon,shape] using selected.member
  obtain ⟨legal,listed⟩ := (AdaptiveFrontier.enumerate_step _ _ _ _ _).mp member
  have key : outcome ∈ branches.map Prod.fst := by
    rw [AdaptiveFrontier.sections_keys _ _ _ listed]
    exact (EvidenceArchive.distinct_members _ _).mpr possible
  obtain ⟨child,found⟩ := AdaptiveFrontier.branch_exists branches outcome key
  obtain ⟨successor,executed⟩ := execute_total selected.program selected.state action outcome legal possible
  obtain ⟨charged,chargedEq⟩ := execute_has_charge selected.program selected.state successor action outcome executed
  unfold continueSelected
  split
  · rename_i zero
    omega
  · rename_i future futureEq
    have equal : future = n := Nat.succ.inj (futureEq.symm.trans horizon)
    subst future
    split
    · rename_i empty
      rw [shape] at empty
      cases empty
    · rename_i actual actualBranches actualEq
      have equal := AdaptiveFrontier.Tree.step.inj (actualEq.symm.trans shape)
      rcases equal with ⟨sameAction,sameBranches⟩
      subst actual
      subst actualBranches
      split
      · rename_i missing
        change AdaptiveFrontier.branch branches outcome = none at missing
        rw [found] at missing
        cases missing
      · split
        · rename_i message failure
          rw [executed] at failure
          cases failure
        · split
          · rename_i missing
            rw [chargedEq] at missing
            cases missing
          · exact ⟨_,rfl⟩

end ProgramRuntimeProofs
