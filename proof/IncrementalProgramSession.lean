import IncrementalProgramRuntimeProofs
import IncrementalPolicyEvidence
import IncrementalPolicyReuse

namespace IncrementalProgramSession

open Lean GuardedProgram IncrementalProgramRuntime

theorem decoded_step (old : Option Session) (request : Json) (next : Session) (receipt : Json)
    (accepted : step old request = .ok (next,receipt)) :
    ∃ raw op, request.getObjVal? "op" = .ok raw ∧ raw.getStr? = .ok op := by
  unfold step at accepted
  obtain ⟨raw,field,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨op,operation,_⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  exact ⟨raw,op,field,operation⟩

theorem legacy_transition_not_incremental (old : Option OnlineProgram.Core) (request raw : Json)
    (core : OnlineProgram.Core) (wire : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "incremental")
    (accepted : OnlineProgram.transition old request = .ok (core,wire)) : False := by
  cases old with
  | none => simp [OnlineProgram.transition,field,operation,bind,Except.bind] at accepted
  | some prior =>
      simp only [OnlineProgram.transition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
      obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      cases accepted

theorem legacy_replayAction (old next : Option OnlineProgram.Core) (request : Json)
    (accepted : OnlineProgram.replayAction old request = .ok next) :
    replayAction (old.map Body.legacy) request = .ok (next.map Body.legacy) := by
  unfold OnlineProgram.replayAction at accepted
  obtain ⟨raw,field,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨op,operation,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  simp only [bind,Except.bind,pure,Except.pure] at accepted
  split at accepted
  · cases accepted
  · rename_i mutation
    obtain ⟨result,ran,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    rcases result with ⟨core,wire⟩
    cases accepted
    have ordinary : op ≠ "incremental" := by
      intro equal
      subst op
      exact legacy_transition_not_incremental old request raw core wire field operation ran
    have delegate := transition_legacy old request raw op field operation ordinary
    simp [replayAction,field,operation,readOnly,mutation,delegate,ran,
      bind,Except.bind,pure,Except.pure,Except.map]

theorem legacy_replay_fold (recipe : List Json) (old next : Option OnlineProgram.Core)
    (accepted : recipe.foldlM OnlineProgram.replayAction old = .ok next) :
    recipe.foldlM replayAction (old.map Body.legacy) = .ok (next.map Body.legacy) := by
  induction recipe generalizing old with
  | nil =>
      simpa only [List.foldlM_nil,Except.ok.injEq] using congrArg (fun result => result.map (Option.map Body.legacy)) accepted
  | cons request rest ih =>
      rw [List.foldlM_cons] at accepted ⊢
      obtain ⟨middle,first,later⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      rw [legacy_replayAction old middle request first]
      exact ih middle later

theorem legacy_replay (recipe : List Json) (core : OnlineProgram.Core)
    (accepted : OnlineProgram.replay recipe = .ok core) :
    replay recipe = .ok (.legacy core) := by
  apply (replay_success _ _).mpr
  exact legacy_replay_fold recipe none (some core)
    ((ProgramRuntimeProofs.replay_success recipe core).mp accepted)

theorem legacy_recorded (session : OnlineProgram.Session)
    (recorded : ProgramRuntimeProofs.Recorded session) : Recorded (liftSession session) :=
  legacy_replay session.recipe session.core recorded

theorem restore_fresh (old : Option Session) (next : Session) (request raw receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "restore")
    (accepted : step old request = .ok (next,receipt)) : old = none := by
  cases old with
  | none => rfl
  | some prior =>
      simp only [step,field,operation,bind,Except.bind,pure,Except.pure] at accepted
      obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      cases accepted

theorem restore_recorded (next : Session) (request raw receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "restore")
    (accepted : step none request = .ok (next,receipt)) : Recorded next := by
  have original := accepted
  simp only [step,field,operation,bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,keys,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨snapshot,found,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨incremental,kind,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  cases incremental with
  | false =>
      simp only [Bool.not_false,if_true] at accepted
      obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      rcases result with ⟨legacy,wire⟩
      cases equal
      exact legacy_recorded legacy
        (ProgramRuntimeProofs.restore_reconstructs legacy request raw wire field operation ran)
  | true =>
      cases next with
      | mk body recipe =>
        cases body with
        | incremental state =>
          exact IncrementalProgramRuntimeProofs.restore_incremental_reconstructs
            state recipe request raw receipt field operation original
        | legacy core =>
          simp only [Bool.not_true,Bool.false_eq_true,if_false] at accepted
          obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
          obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
          obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
          split at accepted
          · cases accepted
          · try simp only [bind,Except.bind,pure,Except.pure] at accepted
            obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
            obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
            obtain ⟨body,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
            cases body <;> cases accepted

theorem snapshot_identity (old : Option Session) (next : Session) (request raw receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "snapshot")
    (accepted : step old request = .ok (next,receipt)) : old = some next := by
  cases old with
  | none =>
      simp only [step,field,operation,bind,Except.bind,pure,Except.pure] at accepted
      obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      cases accepted
  | some prior =>
      cases body : prior.body with
      | incremental state =>
        rw [IncrementalProgramRuntimeProofs.snapshot_incremental_identity
          prior next state request raw receipt body field operation accepted]
      | legacy core =>
        simp only [step,field,operation,bind,Except.bind,pure,Except.pure] at accepted
        obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
        simp only [body] at accepted
        obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
        rcases result with ⟨legacy,wire⟩
        cases equal
        have same := ProgramRuntimeProofs.snapshot_preserves
          ⟨core,prior.recipe⟩ legacy request raw wire field operation ran
        rw [same]
        cases prior
        simp_all

theorem readOnly_needs_session (request raw receipt : Json) (op : String) (next : Session)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (reading : readOnly op = true) (accepted : step none request = .ok (next,receipt)) : False := by
  have which : op = "inspect" ∨ op = "frontier" := by simpa [readOnly,OnlineProgram.readOnly] using reading
  rcases which with rfl | rfl <;>
    simp [step,transition,OnlineProgram.transition,field,operation,bind,Except.bind] at accepted

def OptionalRecorded : Option Session → Prop
  | none => True
  | some session => Recorded session

theorem accepted_step_recorded (old : Option Session) (next : Session) (request receipt : Json)
    (before : OptionalRecorded old) (accepted : step old request = .ok (next,receipt)) :
    Recorded next := by
  obtain ⟨raw,op,field,operation⟩ := decoded_step old request next receipt accepted
  by_cases restoring : op = "restore"
  · subst op
    have fresh := restore_fresh old next request raw receipt field operation accepted
    subst old
    exact restore_recorded next request raw receipt field operation accepted
  · by_cases snapshot : op = "snapshot"
    · subst op
      have same := snapshot_identity old next request raw receipt field operation accepted
      simpa [same,OptionalRecorded] using before
    · by_cases reading : readOnly op = true
      · cases old with
        | none => exact False.elim (readOnly_needs_session request raw receipt op next field operation reading accepted)
        | some prior =>
            exact IncrementalProgramRuntimeProofs.readOnly_preserves_recording
              prior next request raw op receipt before field operation reading accepted
      · have mutation : readOnly op = false := Bool.eq_false_iff.mpr reading
        cases old with
        | none => exact first_mutation_replays next request raw op receipt field operation mutation snapshot restoring accepted
        | some prior =>
            exact mutation_step_replays prior next request raw op receipt before
              field operation mutation snapshot restoring accepted

def advance (old : Option Session) (request : Json) : Option Session :=
  match step old request with
  | .error _ => old
  | .ok (next,_) => some next

theorem rejected_atomic (old : Option Session) (request : Json) (message : String)
    (rejected : step old request = .error message) : advance old request = old := by
  simp [advance,rejected]

theorem accepted_commit (old : Option Session) (next : Session) (request receipt : Json)
    (accepted : step old request = .ok (next,receipt)) : advance old request = some next := by
  simp [advance,accepted]

theorem advance_recorded (old : Option Session) (request : Json) (before : OptionalRecorded old) :
    OptionalRecorded (advance old request) := by
  cases result : step old request with
  | error message => simpa [advance,result] using before
  | ok response =>
      rcases response with ⟨next,receipt⟩
      simpa [advance,result,OptionalRecorded] using
        accepted_step_recorded old next request receipt before result

def runRequests (requests : List Json) (old : Option Session := none) : Option Session :=
  requests.foldl advance old

theorem runRequests_recorded (requests : List Json) (old : Option Session)
    (before : OptionalRecorded old) : OptionalRecorded (runRequests requests old) := by
  induction requests generalizing old with
  | nil => exact before
  | cons request rest ih => exact ih (advance old request) (advance_recorded old request before)

theorem every_trace_reconstructs (requests : List Json) (session : Session)
    (finished : runRequests requests = some session) : replay session.recipe = .ok session.body := by
  have recorded := runRequests_recorded requests none trivial
  rw [finished] at recorded
  exact recorded

def RootSound (state : Extended) : Prop :=
  ∀ version, state.extra.rootVersion = some version →
    version < state.extra.archive.size ∧ ∃ prepared,
      state.core.prepared = some prepared ∧
      prepared.program = state.core.program ∧ prepared.state = state.core.state ∧
      prepared.horizon = state.core.horizon ∧
      prepared.trees = (IncrementalPolicy.valuesAt state.extra.archive.entries version).map
        IncrementalPolicy.Sample.tree

def BodySound : Body → Prop
  | .legacy _ => True
  | .incremental state => RootSound state

def OptionalBodySound : Option Body → Prop
  | none => True
  | some body => BodySound body

theorem activation_sound (core : OnlineProgram.Core) : RootSound (activate core) := by
  intro version impossible
  cases impossible

theorem prepareFresh_sound (state : Extended) : RootSound (prepareFresh state).1 := by
  intro version marked
  have same := Option.some.inj marked
  subst version
  refine ⟨IncrementalPolicy.repair_version _ _ _ _ _ _,_,rfl,rfl,rfl,rfl,?_⟩
  rfl

theorem prepare_sound (old next : Extended) (receipt : Json)
    (before : RootSound old) (accepted : prepare old = .ok (next,receipt)) : RootSound next := by
  unfold prepare at accepted
  cases found : old.core.prepared with
  | none =>
      simp only [found,bind,Except.bind,pure,Except.pure] at accepted
      cases accepted
      exact prepareFresh_sound old
  | some cached =>
      simp only [found,bind,Except.bind,pure,Except.pure] at accepted
      obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      cases accepted
      simpa only [RootSound,found] using before

theorem extended_sound (old next : Extended) (request receipt : Json)
    (before : RootSound old) (accepted : extendedTransition old request = .ok (next,receipt)) :
    RootSound next := by
  have shape := accepted
  unfold extendedTransition at shape
  obtain ⟨raw,field,shape⟩ := ProgramRuntimeProofs.bind_success _ _ _ shape
  obtain ⟨op,operation,_⟩ := ProgramRuntimeProofs.bind_success _ _ _ shape
  by_cases incremental : op = "incremental"
  · subst op
    simp only [extendedTransition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
    obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    cases accepted
  · by_cases revising : op = "revise"
    · subst op
      have frame := IncrementalProgramRuntimeProofs.extended_revise_frame
        old next request raw receipt field operation accepted
      intro version marked
      rw [frame.2.2.2.2.2.2.2.2.2.2.2.2] at marked
      cases marked
    · by_cases preparing : op = "prepare"
      · subst op
        exact prepare_sound old next receipt before
          (IncrementalProgramRuntimeProofs.extended_prepare_frame old next request raw receipt field operation accepted)
      · by_cases reading : readOnly op = true
        · rw [extended_readOnly_identity old next request raw op receipt field operation reading accepted]
          exact before
        · obtain ⟨_,_,_,_,_,root⟩ := extended_forwarded old next request raw op receipt
            field operation incremental revising preparing accepted
          have notReading : OnlineProgram.readOnly op = false := Bool.eq_false_iff.mpr reading
          rw [notReading] at root
          intro version marked
          rw [root] at marked
          cases marked

theorem transition_sound (old : Option Body) (next : Body) (request receipt : Json)
    (before : OptionalBodySound old) (accepted : transition old request = .ok (next,receipt)) :
    BodySound next := by
  have shape := accepted
  unfold transition at shape
  obtain ⟨raw,field,shape⟩ := ProgramRuntimeProofs.bind_success _ _ _ shape
  obtain ⟨op,operation,_⟩ := ProgramRuntimeProofs.bind_success _ _ _ shape
  cases old with
  | none =>
      by_cases incremental : op = "incremental"
      · subst op
        simp only [transition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
        obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
        cases accepted
      · rw [show (none : Option Body) = (none : Option OnlineProgram.Core).map Body.legacy from rfl,
          transition_legacy none request raw op field operation incremental] at accepted
        cases ran : OnlineProgram.transition none request with
        | error message => simp only [ran,Except.map] at accepted; cases accepted
        | ok result =>
          rcases result with ⟨core,wire⟩
          simp only [ran,Except.map] at accepted
          cases accepted
          trivial
  | some body =>
      cases body with
      | legacy core =>
        by_cases incremental : op = "incremental"
        · subst op
          simp only [transition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
          obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
          obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
          cases accepted
          exact activation_sound core
        · rw [show some (Body.legacy core) = (some core).map Body.legacy from rfl,
            transition_legacy (some core) request raw op field operation incremental] at accepted
          cases ran : OnlineProgram.transition (some core) request with
          | error message => simp only [ran,Except.map] at accepted; cases accepted
          | ok result =>
            rcases result with ⟨core,wire⟩
            simp only [ran,Except.map] at accepted
            cases accepted
            trivial
      | incremental state =>
        simp only [transition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
        obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
        rcases result with ⟨current,wire⟩
        cases equal
        exact extended_sound state current request wire before ran

theorem replayAction_sound (old next : Option Body) (request : Json)
    (before : OptionalBodySound old) (accepted : replayAction old request = .ok next) :
    OptionalBodySound next := by
  unfold replayAction at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  simp only [bind,Except.bind,pure,Except.pure] at accepted
  split at accepted
  · cases accepted
  · obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    rcases result with ⟨body,wire⟩
    cases equal
    exact transition_sound old body request wire before ran

theorem replay_fold_sound (recipe : List Json) (old next : Option Body)
    (before : OptionalBodySound old)
    (accepted : recipe.foldlM replayAction old = .ok next) : OptionalBodySound next := by
  induction recipe generalizing old with
  | nil =>
    have same : old = next := by simpa only [List.foldlM_nil,pure,Except.pure,Except.ok.injEq] using accepted
    simpa only [same] using before
  | cons request rest ih =>
    rw [List.foldlM_cons] at accepted
    obtain ⟨middle,first,later⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    exact ih middle (replayAction_sound old middle request before first) later

theorem replay_sound (recipe : List Json) (body : Body)
    (accepted : replay recipe = .ok body) : BodySound body :=
  replay_fold_sound recipe none (some body) trivial ((replay_success recipe body).mp accepted)

theorem recorded_root_sound (session : Session) (recorded : Recorded session) : BodySound session.body :=
  replay_sound session.recipe session.body recorded

theorem every_trace_root_sound (requests : List Json) (session : Session)
    (finished : runRequests requests = some session) : BodySound session.body :=
  recorded_root_sound session (every_trace_reconstructs requests session finished)

theorem every_trace_root_supported (requests : List Json) (session : Session) (state : Extended)
    (finished : runRequests requests = some session) (body : session.body = .incremental state)
    (version : Nat) (marked : state.extra.rootVersion = some version) :
    HypergraphIncremental.derives (IncrementalPolicyEvidence.graph state.extra.archive) version ∧
    ∃ prepared, state.core.prepared = some prepared ∧
      prepared.trees = (IncrementalPolicy.valuesAt state.extra.archive.entries version).map
        IncrementalPolicy.Sample.tree ∧
      prepared.trees = AdaptiveFrontier.enumerate (model state.core.program) state.core.horizon state.core.state ∧
      prepared.table = GoalFrontier.paretoState (model state.core.program) (goalHolds state.core.program)
        state.core.program.dimensions state.core.horizon state.core.state := by
  have sound := every_trace_root_sound requests session finished
  rw [body] at sound
  obtain ⟨bounded,prepared,stored,program,current,horizon,payload⟩ := sound version marked
  refine ⟨IncrementalPolicyEvidence.stored_supported _ _ bounded,prepared,stored,payload,?_,?_⟩
  · simpa only [program,current,horizon] using prepared.treesExact
  · simpa only [program,current,horizon] using prepared.tableExact

def ArchivesExtend (before after : Extended) : Prop :=
  IncrementalPolicy.Extends before.extra.archive after.extra.archive ∧
    ∃ suffix, after.extra.dominance = before.extra.dominance ++ suffix

theorem archives_refl (state : Extended) : ArchivesExtend state state :=
  ⟨IncrementalPolicy.extends_refl _,[],by simp⟩

theorem archives_trans {first middle last : Extended}
    (one : ArchivesExtend first middle) (two : ArchivesExtend middle last) :
    ArchivesExtend first last := by
  obtain ⟨left,firstAppend⟩ := one.2
  obtain ⟨right,secondAppend⟩ := two.2
  exact ⟨IncrementalPolicy.extends_trans one.1 two.1,left ++ right,
    by simp only [secondAppend,firstAppend,List.append_assoc]⟩

theorem extended_archives (old next : Extended) (request receipt : Json)
    (accepted : extendedTransition old request = .ok (next,receipt)) : ArchivesExtend old next := by
  have shape := accepted
  unfold extendedTransition at shape
  obtain ⟨raw,field,shape⟩ := ProgramRuntimeProofs.bind_success _ _ _ shape
  obtain ⟨op,operation,_⟩ := ProgramRuntimeProofs.bind_success _ _ _ shape
  by_cases incremental : op = "incremental"
  · subst op
    simp only [extendedTransition,field,operation,bind,Except.bind,pure,Except.pure] at accepted
    obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    cases accepted
  · by_cases revising : op = "revise"
    · subst op
      obtain ⟨_,_,_,_,_,_,_,_,_,policy,dominance,_,_⟩ :=
        IncrementalProgramRuntimeProofs.extended_revise_frame old next request raw receipt field operation accepted
      exact ⟨by rw [policy]; exact IncrementalPolicy.extends_refl _,[],by simp [dominance]⟩
    · by_cases preparing : op = "prepare"
      · subst op
        obtain ⟨_,_,_,_,_,_,policy,dominance⟩ :=
          IncrementalProgramRuntimeProofs.prepare_preserves_source old next receipt
            (IncrementalProgramRuntimeProofs.extended_prepare_frame old next request raw receipt field operation accepted)
        exact ⟨policy,dominance⟩
      · obtain ⟨_,_,policy,dominance,_,_⟩ := extended_forwarded old next request raw op receipt
          field operation incremental revising preparing accepted
        exact ⟨by rw [policy]; exact IncrementalPolicy.extends_refl _,[],by simp [dominance]⟩

theorem incremental_step_archives (old next : Session) (state : Extended) (request receipt : Json)
    (body : old.body = .incremental state) (accepted : step (some old) request = .ok (next,receipt)) :
    ∃ current, next.body = .incremental current ∧ ArchivesExtend state current := by
  obtain ⟨raw,op,field,operation⟩ := decoded_step (some old) request next receipt accepted
  by_cases restoring : op = "restore"
  · subst op
    have impossible := restore_fresh (some old) next request raw receipt field operation accepted
    cases impossible
  · by_cases snapshot : op = "snapshot"
    · subst op
      have same := Option.some.inj (snapshot_identity (some old) next request raw receipt field operation accepted)
      rw [← same]
      exact ⟨state,body,archives_refl state⟩
    · rw [operation_step (some old) request raw op field operation snapshot restoring] at accepted
      obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
      rcases result with ⟨actual,wire⟩
      change transition (some old.body) request = _ at ran
      rw [body] at ran
      simp only [transition,field,operation,
        bind,Except.bind,pure,Except.pure] at ran
      obtain ⟨result,transitioned,identified⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
      rcases result with ⟨current,output⟩
      cases identified
      cases equal
      exact ⟨current,rfl,extended_archives state current request output transitioned⟩

theorem incremental_advance_archives (old : Session) (state : Extended) (request : Json)
    (body : old.body = .incremental state) :
    ∃ next current, advance (some old) request = some next ∧
      next.body = .incremental current ∧ ArchivesExtend state current := by
  cases result : step (some old) request with
  | error message => exact ⟨old,state,by simp [advance,result],body,archives_refl state⟩
  | ok response =>
    rcases response with ⟨next,receipt⟩
    obtain ⟨current,identified,extension⟩ := incremental_step_archives old next state request receipt body result
    exact ⟨next,current,by simp [advance,result],identified,extension⟩

theorem incremental_trace_archives (requests : List Json) (old : Session) (state : Extended)
    (body : old.body = .incremental state) :
    ∃ next current, runRequests requests (some old) = some next ∧
      next.body = .incremental current ∧ ArchivesExtend state current := by
  induction requests generalizing old state with
  | nil => exact ⟨old,state,rfl,body,archives_refl state⟩
  | cons request rest ih =>
    obtain ⟨middle,current,advanced,identified,extension⟩ := incremental_advance_archives old state request body
    obtain ⟨next,last,ran,final,later⟩ := ih middle current identified
    refine ⟨next,last,?_,final,archives_trans extension later⟩
    simpa only [runRequests,List.foldl_cons,advanced] using ran

theorem every_later_trace_retains_evidence (requests : List Json) (old : Session) (state : Extended)
    (body : old.body = .incremental state) (version : Nat)
    (supported : HypergraphIncremental.derives (IncrementalPolicyEvidence.graph state.extra.archive) version) :
    ∃ next current, runRequests requests (some old) = some next ∧
      next.body = .incremental current ∧
      HypergraphIncremental.derives (IncrementalPolicyEvidence.graph current.extra.archive) version ∧
      IncrementalPolicy.valuesAt current.extra.archive.entries version =
        IncrementalPolicy.valuesAt state.extra.archive.entries version ∧
      (∃ suffix, current.extra.dominance = state.extra.dominance ++ suffix) := by
  obtain ⟨next,current,ran,identified,extension⟩ := incremental_trace_archives requests old state body
  exact ⟨next,current,ran,identified,
    IncrementalPolicyEvidence.support_extension extension.1 version supported,
    IncrementalPolicyEvidence.payload_extension extension.1 version supported,extension.2⟩

def Retained (core : OnlineProgram.Core) (program : Program) (entry : ParametricPareto.Point) : Prop :=
  ∃ saved, core.saved = some saved ∧ saved.program = program ∧ saved.program = core.program ∧
    saved.state = core.state ∧ saved.horizon = core.horizon ∧ saved.entry = entry

theorem tick_establishes_retained (old next : Extended) (request raw receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "tick")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ entry, Retained next.core old.core.program entry := by
  obtain ⟨_,_,selected,outcome,observed,wire,_,_,_,_,_,_,committed⟩ :=
    IncrementalProgramRuntimeProofs.extended_tick_commits old next request raw receipt field operation accepted
  obtain ⟨_,_,_,_,program,_,_,_,_,_,_,_⟩ :=
    ProgramRuntimeProofs.commitSelected_frame old.core selected outcome observed next.core wire committed
  obtain ⟨saved,stored,entry,source,state,horizon,_⟩ :=
    ProgramRuntimeProofs.commitSelected_goal_bound old.core selected outcome observed next.core wire committed
  exact ⟨selected.entry,saved,stored,source,source.trans program.symm,state,horizon,entry⟩

theorem continue_retained (old next : Extended) (request raw receipt : Json)
    (program : Program) (entry : ParametricPareto.Point) (before : Retained old.core program entry)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "continue")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    Retained next.core program entry := by
  obtain ⟨prior,present,origin,current,_,_,identity⟩ := before
  obtain ⟨selected,outcome,observed,wire,stored,_,_,committed⟩ :=
    IncrementalProgramRuntimeProofs.extended_continue_commits old next request raw receipt field operation accepted
  have same := Option.some.inj (stored.symm.trans present)
  subst selected
  obtain ⟨_,_,_,_,unchanged,_,_,_,_,_,_,_⟩ :=
    ProgramRuntimeProofs.commitSelected_frame old.core prior outcome observed next.core wire committed
  obtain ⟨saved,nextStored,kept,source,state,horizon,_⟩ :=
    ProgramRuntimeProofs.commitSelected_goal_bound old.core prior outcome observed next.core wire committed
  exact ⟨saved,nextStored,source.trans (current.symm.trans origin),
    source.trans unchanged.symm,state,horizon,kept.trans identity⟩

def CommitmentRequest (request : Json) : Prop :=
  ∃ raw op, request.getObjVal? "op" = .ok raw ∧ raw.getStr? = .ok op ∧
    (op = "continue" ∨ readOnly op = true ∨ op = "snapshot")

theorem retained_step (old next : Session) (state : Extended) (request receipt : Json)
    (program : Program) (entry : ParametricPareto.Point)
    (body : old.body = .incremental state) (before : Retained state.core program entry)
    (permitted : CommitmentRequest request) (accepted : step (some old) request = .ok (next,receipt)) :
    ∃ current, next.body = .incremental current ∧ Retained current.core program entry := by
  obtain ⟨raw,op,field,operation,kind⟩ := permitted
  rcases kind with continuing | reading | snapshot
  · subst op
    rw [operation_step (some old) request raw "continue" field operation (by decide) (by decide)] at accepted
    obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
    rcases result with ⟨actual,wire⟩
    change transition (some old.body) request = _ at ran
    rw [body] at ran
    simp only [transition,field,operation,bind,Except.bind,pure,Except.pure] at ran
    obtain ⟨result,transitioned,identified⟩ := ProgramRuntimeProofs.bind_success _ _ _ ran
    rcases result with ⟨current,output⟩
    cases identified
    cases equal
    exact ⟨current,rfl,continue_retained state current request raw output program entry
      before field operation transitioned⟩
  · rw [IncrementalProgramRuntimeProofs.readOnly_step_identity old next request raw op receipt
      field operation reading accepted]
    exact ⟨state,body,before⟩
  · subst op
    rw [IncrementalProgramRuntimeProofs.snapshot_incremental_identity old next state request raw receipt
      body field operation accepted]
    exact ⟨state,body,before⟩

theorem retained_advance (old : Session) (state : Extended) (request : Json)
    (program : Program) (entry : ParametricPareto.Point)
    (body : old.body = .incremental state) (before : Retained state.core program entry)
    (permitted : CommitmentRequest request) :
    ∃ next current, advance (some old) request = some next ∧
      next.body = .incremental current ∧ Retained current.core program entry := by
  cases result : step (some old) request with
  | error message => exact ⟨old,state,by simp [advance,result],body,before⟩
  | ok response =>
    rcases response with ⟨next,receipt⟩
    obtain ⟨current,identified,retained⟩ := retained_step old next state request receipt
      program entry body before permitted result
    exact ⟨next,current,by simp [advance,result],identified,retained⟩

theorem retained_trace (requests : List Json) (old : Session) (state : Extended)
    (program : Program) (entry : ParametricPareto.Point)
    (body : old.body = .incremental state) (before : Retained state.core program entry)
    (permitted : ∀ request ∈ requests, CommitmentRequest request) :
    ∃ next current, runRequests requests (some old) = some next ∧
      next.body = .incremental current ∧ Retained current.core program entry := by
  induction requests generalizing old state with
  | nil => exact ⟨old,state,rfl,body,before⟩
  | cons request rest ih =>
    obtain ⟨middle,current,advanced,identified,retained⟩ := retained_advance old state request program entry
      body before (permitted request (by simp))
    obtain ⟨next,last,ran,final,continued⟩ := ih middle current identified retained
      (fun request member => permitted request (by simp [member]))
    exact ⟨next,last,by simpa only [runRequests,List.foldl_cons,advanced] using ran,final,continued⟩

theorem retained_trace_original_bound (requests : List Json) (old : Session) (state : Extended)
    (program : Program) (entry : ParametricPareto.Point)
    (body : old.body = .incremental state) (before : Retained state.core program entry)
    (permitted : ∀ request ∈ requests, CommitmentRequest request) :
    ∃ next current saved, runRequests requests (some old) = some next ∧
      next.body = .incremental current ∧ current.core.saved = some saved ∧ saved.entry = entry ∧
      saved.program = program ∧ saved.state = current.core.state ∧ saved.horizon = current.core.horizon ∧
      ∀ final, AdaptiveFrontier.Execution (model program) current.core.state
        (AdaptiveFrontier.interpret current.core.horizon saved.tree) final →
        goalHolds program final = true ∧ ∀ axis, axis < program.dimensions →
          (SystemSemantics.ListCost.read final.accumulated axis : Int) ≤ ParametricPareto.cost entry axis := by
  obtain ⟨next,current,ran,identified,saved,stored,source,_,state,horizon,identity⟩ :=
    retained_trace requests old state program entry body before permitted
  refine ⟨next,current,saved,ran,identified,stored,identity,source,state,horizon,?_⟩
  intro final executed
  have actual : AdaptiveFrontier.Execution (model saved.program) saved.state
      (AdaptiveFrontier.interpret saved.horizon saved.tree) final := by
    rw [source,state]
    have horizonEq : saved.horizon = current.core.horizon := horizon
    rw [horizonEq]
    exact executed
  simpa only [source,identity] using ProgramRuntimeProofs.selection_goal_bound saved final actual

end IncrementalProgramSession
