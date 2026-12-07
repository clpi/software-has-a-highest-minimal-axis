import IncrementalProgramRuntime

namespace IncrementalProgramRuntimeProofs

open Lean GuardedProgram IncrementalProgramRuntime

theorem readOnly_transition_identity (old next : Body) (request raw : Json) (op : String) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (reading : readOnly op = true) (accepted : transition (some old) request = .ok (next,receipt)) :
    next = old := by
  have which : op = "inspect" ∨ op = "frontier" := by simpa [readOnly,OnlineProgram.readOnly] using reading
  have ordinary : op ≠ "incremental" := by rcases which with rfl | rfl <;> decide
  cases old with
  | legacy core =>
      change transition ((some core).map Body.legacy) request = _ at accepted
      rw [transition_legacy (some core) request raw op field operation ordinary] at accepted
      cases ran : OnlineProgram.transition (some core) request with
      | error message => simp only [ran,Except.map] at accepted; cases accepted
      | ok result =>
          rcases result with ⟨current,wire⟩
          simp only [ran,Except.map] at accepted
          cases accepted
          exact congrArg Body.legacy
            (ProgramRuntimeProofs.readOnly_transition_identity core current request raw op receipt field operation reading ran)
  | incremental state =>
      simp only [transition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
      obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      rcases result with ⟨current,wire⟩
      cases equal
      exact congrArg Body.incremental
        (extended_readOnly_identity state current request raw op wire field operation reading ran)

theorem readOnly_step_identity (old next : Session) (request raw : Json) (op : String) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (reading : readOnly op = true) (accepted : step (some old) request = .ok (next,receipt)) :
    next = old := by
  have which : op = "inspect" ∨ op = "frontier" := by simpa [readOnly,OnlineProgram.readOnly] using reading
  have notSnapshot : op ≠ "snapshot" := by rcases which with rfl | rfl <;> decide
  have notRestore : op ≠ "restore" := by rcases which with rfl | rfl <;> decide
  rw [operation_step (some old) request raw op field operation notSnapshot notRestore] at accepted
  obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  rcases result with ⟨body,wire⟩
  have same := readOnly_transition_identity old.body body request raw op wire field operation reading ran
  simp only [reading,if_true,Option.map_some,Option.getD_some] at equal
  cases equal
  cases old
  simp_all

theorem readOnly_preserves_recording (old next : Session) (request raw : Json) (op : String) (receipt : Json)
    (recorded : Recorded old)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (reading : readOnly op = true) (accepted : step (some old) request = .ok (next,receipt)) :
    Recorded next := by
  rw [readOnly_step_identity old next request raw op receipt field operation reading accepted]
  exact recorded

theorem extended_revise_frame (old next : Extended) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "revise")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    next.core.state = old.core.state ∧ next.core.horizon = old.core.horizon ∧
    next.core.work = old.core.work ∧ next.core.prepared = none ∧ next.core.saved = none ∧
    next.core.nextSeq = old.core.nextSeq+1 ∧ next.core.epoch = old.core.epoch+1 ∧
    next.core.program.dimensions = old.core.program.dimensions ∧
    next.core.program.modes = old.core.program.modes ∧
    next.extra.archive = old.extra.archive ∧ next.extra.dominance = old.extra.dominance ∧
    next.extra.work = old.extra.work ∧ next.extra.rootVersion = none := by
  simp only [extendedTransition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨encoded,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨program,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨core,revised,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  cases accepted
  obtain ⟨sameProgram,sameState,horizon,work,prepared,saved,sequence,epoch⟩ :=
    reviseCore_frames old.core core program revised
  obtain ⟨dimensions,modes⟩ := reviseCore_resource_schema old.core core program revised
  exact ⟨sameState,horizon,work,prepared,saved,sequence,epoch,
    sameProgram ▸ dimensions,sameProgram ▸ modes,rfl,rfl,rfl,rfl⟩

theorem extended_prepare_frame (old next : Extended) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "prepare")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    prepare old = .ok (next,receipt) := by
  simp only [extendedTransition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  exact accepted

theorem prepare_preserves_source (old next : Extended) (receipt : Json)
    (accepted : prepare old = .ok (next,receipt)) :
    next.core.program = old.core.program ∧ next.core.state = old.core.state ∧
    next.core.horizon = old.core.horizon ∧ next.core.epoch = old.core.epoch ∧
    next.core.nextSeq = old.core.nextSeq+1 ∧ next.core.saved = none ∧
    IncrementalPolicy.Extends old.extra.archive next.extra.archive ∧
    ∃ suffix, next.extra.dominance = old.extra.dominance ++ suffix := by
  unfold prepare at accepted
  cases found : old.core.prepared with
  | none =>
      simp only [found,bind,Except.bind,pure,Except.pure] at accepted
      cases accepted
      obtain ⟨program,state,horizon,epoch,sequence,saved,_⟩ := prepareFresh_frames old
      exact ⟨program,state,horizon,epoch,sequence,saved,prepareFresh_policy_extension old,
        prepareFresh_dominance_extension old⟩
  | some cached =>
      simp only [found,bind,Except.bind,pure,Except.pure] at accepted
      obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      cases accepted
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,IncrementalPolicy.extends_refl _,[],by simp⟩

theorem prepare_installs_current (old next : Extended) (receipt : Json)
    (accepted : prepare old = .ok (next,receipt)) :
    ∃ prepared, next.core.prepared = some prepared ∧
      prepared.program = next.core.program ∧ prepared.state = next.core.state ∧
      prepared.horizon = next.core.horizon := by
  unfold prepare at accepted
  cases found : old.core.prepared with
  | none =>
      simp only [found,bind,Except.bind,pure,Except.pure] at accepted
      cases accepted
      obtain ⟨prepared,stored,program,horizon,state,_,_⟩ := prepareFresh_source_exact old
      exact ⟨prepared,stored,program,state,horizon⟩
  | some cached =>
      simp only [found,bind,Except.bind,pure,Except.pure] at accepted
      obtain ⟨checked,current,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      cases checked
      cases accepted
      obtain ⟨program,state,horizon⟩ := (ProgramRuntimeProofs.checkPrepared_exact old.core cached).mp current
      exact ⟨cached,rfl,program,state,horizon⟩

theorem prepared_frontier_is_full_goal_frontier (old next : Extended) (receipt : Json)
    (accepted : prepare old = .ok (next,receipt)) :
    ∃ prepared, next.core.prepared = some prepared ∧
      ParametricPareto.frontier prepared.table =
        GoalFrontier.frontier (model next.core.program) (goalHolds next.core.program)
          next.core.program.dimensions next.core.horizon next.core.state := by
  obtain ⟨prepared,stored,program,state,horizon⟩ := prepare_installs_current old next receipt accepted
  refine ⟨prepared,stored,?_⟩
  rw [prepared.tableExact,program,state,horizon]
  rfl

theorem prepare_parameter_exact (old next : Extended) (receipt : Json)
    (accepted : prepare old = .ok (next,receipt)) (preference : ParetoAspiration.Preference) :
    ∃ prepared, next.core.prepared = some prepared ∧
      preference.select prepared.table =
        GoalFrontier.select (model next.core.program) (goalHolds next.core.program)
          next.core.program.dimensions next.core.horizon next.core.state preference := by
  obtain ⟨prepared,stored,program,state,horizon⟩ := prepare_installs_current old next receipt accepted
  refine ⟨prepared,stored,?_⟩
  rw [prepared.tableExact,program,state,horizon]
  rfl

theorem cached_prepare_no_new_archive_work (old next : Extended) (cached : OnlineProgram.Prepared) (receipt : Json)
    (hit : old.core.prepared = some cached) (accepted : prepare old = .ok (next,receipt)) :
    next.extra = old.extra ∧ old.extra.work.delta next.extra.work = {} ∧
    next.core.work = old.core.work := by
  simp only [prepare,hit,bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  cases accepted
  exact ⟨rfl,work_delta_self _,rfl⟩

theorem restore_incremental_reconstructs (state : Extended) (recipe : List Json)
    (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "restore")
    (accepted : step none request = .ok (⟨.incremental state,recipe⟩,receipt)) :
    replay recipe = .ok (.incremental state) := by
  simp only [step,field,operation,bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨snapshot,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨incremental,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  split at accepted
  · obtain ⟨result,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    rcases result with ⟨legacy,wire⟩
    cases accepted
  · obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    obtain ⟨rawSchema,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    obtain ⟨schema,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    split at accepted
    · cases accepted
    · try simp only [bind,Except.bind,pure,Except.pure] at accepted
      obtain ⟨rawRecipe,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      obtain ⟨entries,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      obtain ⟨body,reconstructed,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      cases body with
      | legacy core => cases accepted
      | incremental current =>
          cases accepted
          exact reconstructed

theorem legacy_restore_untagged (request raw snapshot : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "restore")
    (keys : OnlineHma.keys request ["op","snapshot"] = .ok ())
    (found : request.getObjVal? "snapshot" = .ok snapshot) (untagged : snapshotKind snapshot = .ok false) :
    step none request = liftResponse (OnlineProgram.step none request) := by
  simp only [step,field,operation,keys,found,untagged,bind,Except.bind,pure,Except.pure]
  cases actual : OnlineProgram.step none request <;>
    simp [actual,liftResponse,bind,Except.bind,pure,Except.pure,liftSession,Except.map]

theorem selected_current_optimum (core : OnlineProgram.Core) (prepared : OnlineProgram.Prepared)
    (current : OnlineProgram.checkPrepared core prepared = .ok ())
    (preference : ParetoAspiration.Preference) (selected : OnlineProgram.Selection)
    (chosen : OnlineProgram.selectPrepared prepared preference = some selected) :
    selected.entry ∈ GoalFrontier.frontier (model core.program) (goalHolds core.program)
      core.program.dimensions core.horizon core.state ∧
    ∀ other ∈ GoalFrontier.catalogue (model core.program) (goalHolds core.program)
      core.program.dimensions core.horizon core.state,
      preference.objective (List.range core.program.dimensions) selected.entry ≤
        preference.objective (List.range core.program.dimensions) other := by
  obtain ⟨program,state,horizon⟩ := (ProgramRuntimeProofs.checkPrepared_exact core prepared).mp current
  obtain ⟨_,_,_,choice,_⟩ := ProgramRuntimeProofs.selectPrepared_projection prepared preference selected chosen
  have exactChoice : GoalFrontier.select (model core.program) (goalHolds core.program)
      core.program.dimensions core.horizon core.state preference = some selected.entry := by
    simpa only [GoalFrontier.select,prepared.tableExact,program,state,horizon] using choice
  obtain ⟨_,_,_,_,_,frontier,optimal⟩ := GoalFrontier.selected_witness
    (model core.program) (goalHolds core.program) core.program.dimensions core.horizon core.state
    preference selected.entry exactChoice
  exact ⟨frontier,optimal⟩

theorem extended_continue_commits (old next : Extended) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "continue")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ selected outcome observed wire,
      old.core.saved = some selected ∧
      (request.getObjVal? "outcome").bind OnlineProgram.decodeOutcome = .ok outcome ∧
      request.getObjVal? "observed" = .ok observed ∧
      OnlineProgram.commitSelected old.core selected outcome observed = .ok (next.core,wire) := by
  obtain ⟨wire,ran,_,_,_,_⟩ := extended_forwarded old next request raw "continue" receipt
    field operation (by decide) (by decide) (by decide) accepted
  simp only [OnlineProgram.transition,field,operation,bind,Except.bind,pure,Except.pure] at ran
  obtain ⟨_,_,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
  obtain ⟨_,_,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
  cases saved : old.core.saved with
  | none => simp only [saved] at ran; cases ran
  | some selected =>
      simp only [saved] at ran
      obtain ⟨rawOutcome,foundOutcome,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
      obtain ⟨outcome,decodedOutcome,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
      obtain ⟨observed,foundObserved,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
      exact ⟨selected,outcome,observed,wire,rfl,by rw [foundOutcome]; exact decodedOutcome,foundObserved,ran⟩

theorem extended_continue_actual (old next : Extended) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "continue")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ action outcome charged observed,
      execute old.core.program old.core.state action outcome = .ok next.core.state ∧
      charge old.core.program old.core.state outcome = some charged ∧
      request.getObjVal? "observed" = .ok observed ∧
      (observed.getObjVal? "charged").bind OnlineProgram.naturals = .ok charged ∧
      next.core.horizon+1 = old.core.horizon ∧
      (observed.getObjVal? "control").bind Json.getNat? = .ok next.core.state.control ∧
      (observed.getObjVal? "registers").bind OnlineProgram.naturals = .ok next.core.state.registers ∧
      (observed.getObjVal? "accumulated").bind OnlineProgram.naturals = .ok next.core.state.accumulated := by
  obtain ⟨selected,outcome,observed,wire,_,_,input,committed⟩ :=
    extended_continue_commits old next request raw receipt field operation accepted
  obtain ⟨action,charged,executed,cost,measured,horizon,control,registers,accumulated⟩ :=
    ProgramRuntimeProofs.commitSelected_actual old.core selected outcome observed next.core wire committed
  exact ⟨action,outcome,charged,observed,executed,cost,input,measured,horizon,control,registers,accumulated⟩

theorem extended_continue_preserves_original_bound (old next : Extended) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "continue")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ prior saved, old.core.saved = some prior ∧ next.core.saved = some saved ∧
      saved.entry = prior.entry ∧ saved.program = old.core.program ∧
      saved.state = next.core.state ∧ saved.horizon = next.core.horizon ∧
      ∀ final, AdaptiveFrontier.Execution (model saved.program) saved.state
        (AdaptiveFrontier.interpret saved.horizon saved.tree) final →
        goalHolds old.core.program final = true ∧
        ∀ axis, axis < old.core.program.dimensions →
          (SystemSemantics.ListCost.read final.accumulated axis : Int) ≤ ParametricPareto.cost prior.entry axis := by
  obtain ⟨selected,outcome,observed,wire,prior,_,_,committed⟩ :=
    extended_continue_commits old next request raw receipt field operation accepted
  obtain ⟨saved,present,entry,program,state,horizon,bound⟩ :=
    ProgramRuntimeProofs.commitSelected_goal_bound old.core selected outcome observed next.core wire committed
  exact ⟨selected,saved,prior,present,entry,program,state,horizon,bound⟩

theorem extended_tick_commits (old next : Extended) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "tick")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ prepared preference selected outcome observed wire,
      old.core.prepared = some prepared ∧ OnlineProgram.checkPrepared old.core prepared = .ok () ∧
      (request.getObjVal? "preference").bind (OnlinePareto.decodePreference old.core.program.dimensions) = .ok preference ∧
      OnlineProgram.selectPrepared prepared preference = some selected ∧
      (request.getObjVal? "outcome").bind OnlineProgram.decodeOutcome = .ok outcome ∧
      request.getObjVal? "observed" = .ok observed ∧
      OnlineProgram.commitSelected old.core selected outcome observed = .ok (next.core,wire) := by
  obtain ⟨wire,ran,_,_,_,_⟩ := extended_forwarded old next request raw "tick" receipt
    field operation (by decide) (by decide) (by decide) accepted
  simp only [OnlineProgram.transition,field,operation,bind,Except.bind,pure,Except.pure] at ran
  obtain ⟨_,_,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
  obtain ⟨_,_,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
  cases prepared : old.core.prepared with
  | none => simp only [prepared] at ran; cases ran
  | some current =>
      simp only [prepared] at ran
      obtain ⟨checked,source,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
      cases checked
      obtain ⟨rawPreference,foundPreference,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
      obtain ⟨preference,decodedPreference,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
      cases chosen : OnlineProgram.selectPrepared current preference with
      | none => simp only [chosen] at ran; cases ran
      | some selected =>
          simp only [chosen] at ran
          obtain ⟨rawOutcome,foundOutcome,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
          obtain ⟨outcome,decodedOutcome,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
          obtain ⟨observed,foundObserved,ran⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
          exact ⟨current,preference,selected,outcome,observed,wire,rfl,source,
            by rw [foundPreference]; exact decodedPreference,chosen,
            by rw [foundOutcome]; exact decodedOutcome,foundObserved,ran⟩

theorem extended_tick_is_goal_frontier_optimum (old next : Extended) (request raw : Json) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "tick")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ (preference : ParetoAspiration.Preference) (selected : OnlineProgram.Selection)
      (outcome : Outcome) (observed wire : Json),
      (request.getObjVal? "preference").bind (OnlinePareto.decodePreference old.core.program.dimensions) = .ok preference ∧
      OnlineProgram.commitSelected old.core selected outcome observed = .ok (next.core,wire) ∧
      selected.entry ∈ GoalFrontier.frontier (model old.core.program) (goalHolds old.core.program)
        old.core.program.dimensions old.core.horizon old.core.state ∧
      ∀ other ∈ GoalFrontier.catalogue (model old.core.program) (goalHolds old.core.program)
        old.core.program.dimensions old.core.horizon old.core.state,
        preference.objective (List.range old.core.program.dimensions) selected.entry ≤
          preference.objective (List.range old.core.program.dimensions) other := by
  obtain ⟨prepared,preference,selected,outcome,observed,wire,_,current,parameter,chosen,_,_,committed⟩ :=
    extended_tick_commits old next request raw receipt field operation accepted
  have optimal := selected_current_optimum old.core prepared current preference selected chosen
  exact ⟨preference,selected,outcome,observed,wire,parameter,committed,optimal⟩

theorem snapshot_incremental_identity (old next : Session) (state : Extended) (request raw : Json) (receipt : Json)
    (body : old.body = .incremental state)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "snapshot")
    (accepted : step (some old) request = .ok (next,receipt)) : next = old := by
  simp only [step,field,operation,bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  simp only [body] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  exact (congrArg Prod.fst (Except.ok.inj accepted)).symm

end IncrementalProgramRuntimeProofs
