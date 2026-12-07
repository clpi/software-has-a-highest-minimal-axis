import OnlineAdaptive

namespace AdaptiveRuntimeProofs
open Lean OnlineAdaptive

def ArchivesExtend (before after : Extra) : Prop :=
  (∃ added, after.comparisons = before.comparisons ++ added) ∧
  (∃ added, after.explanations = before.explanations ++ added)

theorem archives_refl (extra : Extra) : ArchivesExtend extra extra :=
  ⟨⟨[],by simp⟩,⟨[],by simp⟩⟩

theorem archives_trans (first middle last : Extra)
    (earlier : ArchivesExtend first middle) (later : ArchivesExtend middle last) :
    ArchivesExtend first last := by
  obtain ⟨⟨comparisons,one⟩,⟨explanations,two⟩⟩ := earlier
  obtain ⟨⟨more,three⟩,⟨additional,four⟩⟩ := later
  exact ⟨⟨comparisons ++ more,by simp [three,one,List.append_assoc]⟩,
    ⟨explanations ++ additional,by simp [four,two,List.append_assoc]⟩⟩

theorem archives_members (before after : Extra) (extended : ArchivesExtend before after) :
    (∀ saved, saved ∈ before.comparisons → saved ∈ after.comparisons) ∧
    (∀ saved, saved ∈ before.explanations → saved ∈ after.explanations) := by
  obtain ⟨⟨added,one⟩,⟨more,two⟩⟩ := extended
  constructor
  · intro saved member
    rw [one]
    exact List.mem_append_left _ member
  · intro saved member
    rw [two]
    exact List.mem_append_left _ member

theorem invalidate_archives (extra : Extra) : ArchivesExtend extra (invalidate extra) :=
  archives_refl extra

theorem lookup_key (problem : IncrementalSystem.Problem) (entries : List IncrementalSystem.State)
    (state : IncrementalSystem.State) (found : (lookupComparison problem entries).1 = some state) :
    state.problem = problem := by
  induction entries with
  | nil => cases found
  | cons head rest ih =>
    simp only [lookupComparison] at found
    split at found
    · have same := Option.some.inj found
      subst state
      assumption
    · exact ih found

theorem lookup_member (problem : IncrementalSystem.Problem) (entries : List IncrementalSystem.State)
    (state : IncrementalSystem.State) (found : (lookupComparison problem entries).1 = some state) :
    state ∈ entries := by
  induction entries with
  | nil => cases found
  | cons head rest ih =>
    simp only [lookupComparison] at found
    split at found
    · have same := Option.some.inj found
      subst state
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem head (ih found)

theorem lookup_work (problem : IncrementalSystem.Problem) (entries : List IncrementalSystem.State) :
    (lookupComparison problem entries).2 ≤ entries.length := by
  induction entries with
  | nil => simp [lookupComparison]
  | cons head rest ih =>
    simp only [lookupComparison]
    split <;> simp_all <;> omega

theorem lookup_relation (problem : IncrementalSystem.Problem) (entries : List IncrementalSystem.State)
    (state : IncrementalSystem.State) (found : (lookupComparison problem entries).1 = some state) :
    state.relation = problem.solution := by
  rw [state.correct,lookup_key problem entries state found]

theorem cold_exists (problem : IncrementalSystem.Problem)
    (wellFormed : IncrementalSystem.WellFormed problem) :
    ∃ update, IncrementalSystem.coldChecked problem = some update := by
  simp only [IncrementalSystem.coldChecked,
    (IncrementalSystem.valid_exact problem).mpr wellFormed, ↓reduceDIte]
  exact ⟨_,rfl⟩

theorem repair_exists (previous : IncrementalSystem.State) (problem : IncrementalSystem.Problem)
    (wellFormed : IncrementalSystem.WellFormed problem) :
    ∃ update, IncrementalSystem.repairChecked previous problem = some update := by
  simp only [IncrementalSystem.repairChecked,
    (IncrementalSystem.valid_exact problem).mpr wellFormed, ↓reduceDIte]
  exact ⟨_,rfl⟩

theorem comparison_result (extra next : Extra) (problem : IncrementalSystem.Problem)
    (affected retained : List FiniteSystem.Pair) (hit : Bool)
    (accepted : resolveComparison extra problem = .ok (next,affected,retained,hit)) :
    ∃ current, next.current = some current ∧ current.problem = problem ∧
      current.relation = problem.solution := by
  unfold resolveComparison at accepted
  cases found : (lookupComparison problem extra.comparisons).1 with
  | some state =>
    simp only [found,pure,Except.pure] at accepted
    have same := congrArg Prod.fst (Except.ok.inj accepted)

    dsimp only at same
    rw [← same]
    exact ⟨state,rfl,lookup_key _ _ _ found,lookup_relation _ _ _ found⟩
  | none =>
    simp only [found] at accepted
    cases previous : extra.current with
    | none =>
      simp only [previous] at accepted
      cases checked : IncrementalSystem.coldChecked problem with
      | none => simp only [checked,bind,Except.bind] at accepted; cases accepted
      | some update =>
        simp only [checked,bind,Except.bind,pure,Except.pure] at accepted
        have same := congrArg Prod.fst (Except.ok.inj accepted)

        dsimp only at same
        rw [← same]
        have correct := IncrementalSystem.coldChecked_correct problem update checked
        exact ⟨update.state,rfl,correct⟩
    | some prior =>
      simp only [previous] at accepted
      cases checked : IncrementalSystem.repairChecked prior problem with
      | none => simp only [checked,bind,Except.bind] at accepted; cases accepted
      | some update =>
        simp only [checked,bind,Except.bind,pure,Except.pure] at accepted
        have same := congrArg Prod.fst (Except.ok.inj accepted)

        dsimp only at same
        rw [← same]
        have correct := IncrementalSystem.repairChecked_correct prior problem update checked
        exact ⟨update.state,rfl,correct⟩

theorem comparison_archives (extra next : Extra) (problem : IncrementalSystem.Problem)
    (affected retained : List FiniteSystem.Pair) (hit : Bool)
    (accepted : resolveComparison extra problem = .ok (next,affected,retained,hit)) :
    ArchivesExtend extra next := by
  unfold resolveComparison at accepted
  cases found : (lookupComparison problem extra.comparisons).1 with
  | some state =>
    simp only [found,pure,Except.pure] at accepted
    have same := congrArg Prod.fst (Except.ok.inj accepted)

    dsimp only at same
    rw [← same]
    exact archives_refl extra
  | none =>
    simp only [found] at accepted
    cases previous : extra.current with
    | none =>
      simp only [previous] at accepted
      cases checked : IncrementalSystem.coldChecked problem with
      | none => simp only [checked,bind,Except.bind] at accepted; cases accepted
      | some update =>
        simp only [checked,bind,Except.bind,pure,Except.pure] at accepted
        have same := congrArg Prod.fst (Except.ok.inj accepted)

        dsimp only at same
        rw [← same]
        exact ⟨⟨[update.state],rfl⟩,⟨[],by simp⟩⟩
    | some prior =>
      simp only [previous] at accepted
      cases checked : IncrementalSystem.repairChecked prior problem with
      | none => simp only [checked,bind,Except.bind] at accepted; cases accepted
      | some update =>
        simp only [checked,bind,Except.bind,pure,Except.pure] at accepted
        have same := congrArg Prod.fst (Except.ok.inj accepted)

        dsimp only at same
        rw [← same]
        exact ⟨⟨[update.state],rfl⟩,⟨[],by simp⟩⟩

theorem comparison_frame (extra next : Extra) (problem : IncrementalSystem.Problem)
    (affected retained : List FiniteSystem.Pair) (hit : Bool)
    (accepted : resolveComparison extra problem = .ok (next,affected,retained,hit)) :
    next.catalogue = extra.catalogue ∧ next.remaining = extra.remaining ∧
      next.granted = extra.granted ∧ next.explanations = extra.explanations ∧
      next.prepared = extra.prepared ∧ next.saved = extra.saved := by
  unfold resolveComparison at accepted
  cases found : (lookupComparison problem extra.comparisons).1 with
  | some state =>
    simp only [found,pure,Except.pure] at accepted
    have same := congrArg Prod.fst (Except.ok.inj accepted)
    dsimp only at same
    rw [← same]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | none =>
    simp only [found] at accepted
    cases previous : extra.current with
    | none =>
      simp only [previous] at accepted
      cases checked : IncrementalSystem.coldChecked problem with
      | none => simp only [checked,bind,Except.bind] at accepted; cases accepted
      | some update =>
        simp only [checked,bind,Except.bind,pure,Except.pure] at accepted
        have same := congrArg Prod.fst (Except.ok.inj accepted)
        dsimp only at same
        rw [← same]
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    | some prior =>
      simp only [previous] at accepted
      cases checked : IncrementalSystem.repairChecked prior problem with
      | none => simp only [checked,bind,Except.bind] at accepted; cases accepted
      | some update =>
        simp only [checked,bind,Except.bind,pure,Except.pure] at accepted
        have same := congrArg Prod.fst (Except.ok.inj accepted)
        dsimp only at same
        rw [← same]
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem comparison_hit_work (extra : Extra) (problem : IncrementalSystem.Problem)
    (state : IncrementalSystem.State)
    (found : (lookupComparison problem extra.comparisons).1 = some state) :
    resolveComparison extra problem =
      .ok ({extra with current := some state, work := {extra.work with cacheProbes := extra.work.cacheProbes + (lookupComparison problem extra.comparisons).2}},[],problem.carrier,true) := by
  simp only [resolveComparison,found,pure,Except.pure]

theorem comparison_total (extra : Extra) (problem : IncrementalSystem.Problem)
    (wellFormed : IncrementalSystem.WellFormed problem) :
    ∃ next affected retained hit, resolveComparison extra problem = .ok (next,affected,retained,hit) := by
  simp only [resolveComparison,bind,Except.bind,pure,Except.pure]
  cases found : (lookupComparison problem extra.comparisons).1 with
  | some state =>
    simp only [found]
    exact ⟨_,_,_,_,rfl⟩
  | none =>
    simp only [found]
    cases previous : extra.current with
    | none =>
      obtain ⟨update,checked⟩ := cold_exists problem wellFormed
      simp only [checked,bind,Except.bind,pure,Except.pure]
      exact ⟨_,_,_,_,rfl⟩
    | some prior =>
      obtain ⟨update,checked⟩ := repair_exists prior problem wellFormed
      simp only [checked,bind,Except.bind,pure,Except.pure]
      exact ⟨_,_,_,_,rfl⟩

theorem explanation_key (extra : Extra) (problem : IncrementalSystem.Problem) :
    (resolveExplanation extra problem).2.1.problem = problem := by
  unfold resolveExplanation
  split
  · rename_i saved found
    exact by simpa only [beq_iff_eq] using List.find?_some found
  · rfl

theorem explanation_exact (extra : Extra) (problem : IncrementalSystem.Problem) :
    (resolveExplanation extra problem).2.1.result =
      RefutationExtraction.extract problem.costMode problem.before problem.after := by
  rw [(resolveExplanation extra problem).2.1.exact,explanation_key]

theorem explanation_archives (extra : Extra) (problem : IncrementalSystem.Problem) :
    ArchivesExtend extra (resolveExplanation extra problem).1 := by
  unfold resolveExplanation
  split
  · exact archives_refl extra
  · exact ⟨⟨[],by simp⟩,⟨[_],rfl⟩⟩

theorem explanation_frame (extra : Extra) (problem : IncrementalSystem.Problem) :
    let next := (resolveExplanation extra problem).1
    next.catalogue = extra.catalogue ∧ next.remaining = extra.remaining ∧
      next.granted = extra.granted ∧ next.current = extra.current ∧
      next.comparisons = extra.comparisons ∧ next.prepared = extra.prepared ∧ next.saved = extra.saved := by
  unfold resolveExplanation
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem explanation_verifies (extra : Extra) (problem : IncrementalSystem.Problem)
    (wellFormed : IncrementalSystem.WellFormed problem) (pair : FiniteSystem.Pair) :
    SystemRefutation.verify problem.costMode problem.before problem.after
      (resolveExplanation extra problem).2.1.result.rows pair = true ↔
      pair ∈ problem.carrier ∧ pair ∉ problem.solution := by
  rw [explanation_exact]
  exact RefutationExtraction.rejection_has_generated_explanation problem.costMode
    problem.before problem.after wellFormed.1 wellFormed.2 pair

theorem historical_comparison (extra : Extra) (saved : IncrementalSystem.State)
    (_member : saved ∈ extra.comparisons) : saved.relation = saved.problem.solution :=
  saved.correct

theorem historical_explanation (extra : Extra) (saved : Explanation)
    (_member : saved ∈ extra.explanations) :
    saved.result = RefutationExtraction.extract saved.problem.costMode saved.problem.before saved.problem.after :=
  saved.exact

def replayAction (current : Option Body) (request : Json) : Except String (Option Body) := do
  let op ← (← request.getObjVal? "op").getStr?
  if OnlineAdaptive.readOnly op || op = "snapshot" || op = "restore" then
    throw "non-mutating or nested replay entry"
  let next ← OnlineAdaptive.transition current request
  return some next.1

def replayFold (recipe : List Json) : Except String (Option Body) :=
  recipe.foldlM replayAction none

def replayFinish : Option Body → Except String Body
  | some body => .ok body
  | none => .error "empty reconstruction recipe"

theorem replay_equation (recipe : List Json) :
    OnlineAdaptive.replay recipe = (replayFold recipe).bind replayFinish := by
  unfold OnlineAdaptive.replay replayFold replayAction replayFinish
  simp only [bind,Except.bind,pure,Except.pure]
  split
  · rfl
  · rename_i current _
    cases current <;> rfl

theorem replay_success (recipe : List Json) (body : Body) :
    OnlineAdaptive.replay recipe = .ok body ↔ replayFold recipe = .ok (some body) := by
  rw [replay_equation]
  cases folded : replayFold recipe with
  | error message => simp [Except.bind]
  | ok current => cases current <;> simp [Except.bind,replayFinish]

theorem replay_action_success (current : Option Body) (request : Json) (op : String)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : OnlineAdaptive.readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : Body) (receipt : Json)
    (accepted : OnlineAdaptive.transition current request = .ok (next,receipt)) :
    replayAction current request = .ok (some next) := by
  simp only [replayAction,parsed,bind,Except.bind,Json.getStr?,recordable.1,
    recordable.2.1,recordable.2.2,Bool.false_or,decide_false,Bool.false_eq_true,
    ↓reduceIte,accepted,pure,Except.pure]

theorem replay_single (request : Json) (op : String)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : OnlineAdaptive.readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : Body) (receipt : Json)
    (accepted : OnlineAdaptive.transition none request = .ok (next,receipt)) :
    OnlineAdaptive.replay [request] = .ok next := by
  apply (replay_success _ _).mpr
  have action := replay_action_success none request op parsed recordable next receipt accepted
  simp only [replayFold,List.foldlM_cons,List.foldlM_nil,action,bind,Except.bind,pure,Except.pure]

theorem replay_extend (recipe : List Json) (current : Body) (request : Json) (op : String)
    (previous : OnlineAdaptive.replay recipe = .ok current)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : OnlineAdaptive.readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : Body) (receipt : Json)
    (accepted : OnlineAdaptive.transition (some current) request = .ok (next,receipt)) :
    OnlineAdaptive.replay (recipe ++ [request]) = .ok next := by
  have folded := (replay_success recipe current).mp previous
  change recipe.foldlM replayAction none = .ok (some current) at folded
  have action := replay_action_success (some current) request op parsed recordable next receipt accepted
  apply (replay_success _ _).mpr
  simp only [replayFold,List.foldlM_append,folded,bind,Except.bind,
    List.foldlM_cons,List.foldlM_nil,action,pure,Except.pure]

theorem mutation_step_replays (old : OnlineAdaptive.Session) (request : Json) (op : String)
    (recorded : OnlineAdaptive.replay old.recipe = .ok old.body)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : OnlineAdaptive.readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : OnlineAdaptive.Session) (receipt : Json)
    (accepted : OnlineAdaptive.step (some old) request = .ok (next,receipt)) :
    OnlineAdaptive.replay next.recipe = .ok next.body := by
  simp only [OnlineAdaptive.step,parsed,bind,Except.bind,Json.getStr?,recordable.2.1,
    recordable.2.2,↓reduceIte,Option.map,pure,Except.pure] at accepted
  cases performed : OnlineAdaptive.transition (some old.body) request with
  | error message => simp only [performed,Except.bind] at accepted; cases accepted
  | ok value =>
    rcases value with ⟨body,response⟩
    simp only [performed,Except.bind,recordable.1,Bool.false_eq_true,↓reduceIte,
      Option.getD_some,pure,Except.pure] at accepted
    have state : ({body := body,recipe := old.recipe ++ [request]} : OnlineAdaptive.Session) = next :=
      congrArg Prod.fst (Except.ok.inj accepted)
    rw [← state]
    exact replay_extend old.recipe old.body request op recorded parsed recordable body response performed

theorem first_mutation_replays (request : Json) (op : String)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : OnlineAdaptive.readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : OnlineAdaptive.Session) (receipt : Json)
    (accepted : OnlineAdaptive.step none request = .ok (next,receipt)) :
    OnlineAdaptive.replay next.recipe = .ok next.body := by
  simp only [OnlineAdaptive.step,parsed,bind,Except.bind,Json.getStr?,recordable.2.1,
    recordable.2.2,↓reduceIte,Option.map,pure,Except.pure] at accepted
  cases performed : OnlineAdaptive.transition none request with
  | error message => simp only [performed,Except.bind] at accepted; cases accepted
  | ok value =>
    rcases value with ⟨body,response⟩
    simp only [performed,Except.bind,recordable.1,Bool.false_eq_true,↓reduceIte,
      Option.getD_none,List.nil_append,pure,Except.pure] at accepted
    have state : ({body := body,recipe := [request]} : OnlineAdaptive.Session) = next :=
      congrArg Prod.fst (Except.ok.inj accepted)
    rw [← state]
    exact replay_single request op parsed recordable body response performed

inductive Recorded : OnlineAdaptive.Session → Prop where
  | first {request : Json} {op : String} {next : OnlineAdaptive.Session} {receipt : Json}
      (parsed : request.getObjVal? "op" = .ok (.str op))
      (recordable : OnlineAdaptive.readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
      (accepted : OnlineAdaptive.step none request = .ok (next,receipt)) : Recorded next
  | append {old next : OnlineAdaptive.Session} {request : Json} {op : String} {receipt : Json}
      (previous : Recorded old)
      (parsed : request.getObjVal? "op" = .ok (.str op))
      (recordable : OnlineAdaptive.readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
      (accepted : OnlineAdaptive.step (some old) request = .ok (next,receipt)) : Recorded next

theorem recorded_replays (session : OnlineAdaptive.Session) (recorded : Recorded session) :
    OnlineAdaptive.replay session.recipe = .ok session.body := by
  induction recorded with
  | first parsed recordable accepted => exact first_mutation_replays _ _ parsed recordable _ _ accepted
  | append previous parsed recordable accepted ih =>
    exact mutation_step_replays _ _ _ ih parsed recordable _ _ accepted

theorem replay_deterministic (recipe : List Json) (first second : Body)
    (one : OnlineAdaptive.replay recipe = .ok first) (two : OnlineAdaptive.replay recipe = .ok second) :
    first = second := Except.ok.inj (one.symm.trans two)

theorem recorded_reconstruction_unique (session : OnlineAdaptive.Session) (recorded : Recorded session)
    (other : Body) (reconstructed : OnlineAdaptive.replay session.recipe = .ok other) :
    other = session.body :=
  replay_deterministic session.recipe other session.body reconstructed (recorded_replays session recorded)

theorem legacy_transition (old : Option OnlineSystems.Core) (request : Json) (op : String)
    (parsed : request.getObjVal? "op" = .ok (.str op)) (ordinary : op ≠ "adapt") :
    OnlineAdaptive.transition (old.map Body.legacy) request =
      (OnlineSystems.transition old request).map (fun result => (Body.legacy result.1,result.2)) := by
  cases old <;> simp [OnlineAdaptive.transition,parsed,Json.getStr?,ordinary,
    bind,Except.bind,pure,Except.pure,Body.core,Except.map]
  all_goals cases OnlineSystems.transition _ request <;> rfl

theorem legacy_transition_receipt (old : Option OnlineSystems.Core) (request : Json) (op : String)
    (parsed : request.getObjVal? "op" = .ok (.str op)) (ordinary : op ≠ "adapt")
    (next : OnlineSystems.Core) (receipt : Json)
    (accepted : OnlineSystems.transition old request = .ok (next,receipt)) :
    OnlineAdaptive.transition (old.map Body.legacy) request = .ok (.legacy next,receipt) := by
  rw [legacy_transition old request op parsed ordinary,accepted]
  rfl

theorem prepared_source (state : Extended) (prepared : AdaptiveFrontier.Prepared) :
    preparedCurrent state prepared = true ↔
      prepared.providers = state.extra.catalogue ∧ prepared.state.core = state.core ∧
      prepared.state.remaining = state.extra.remaining ∧ prepared.horizon = state.core.horizon := by
  simp [preparedCurrent]

theorem selection_source (state : Extended) (selected : AdaptiveFrontier.Selection) :
    selectionCurrent state selected = true ↔
      selected.providers = state.extra.catalogue ∧ selected.state.core = state.core ∧
      selected.state.remaining = state.extra.remaining ∧ selected.horizon = state.core.horizon := by
  simp [selectionCurrent]

theorem prepared_selection_current (state : Extended) (prepared : AdaptiveFrontier.Prepared)
    (preference : ParetoAspiration.Preference) (selected : AdaptiveFrontier.Selection)
    (current : preparedCurrent state prepared = true)
    (chosen : AdaptiveFrontier.selectPrepared prepared preference = some selected) :
    selectionCurrent state selected = true := by
  have source := (prepared_source state prepared).mp current
  obtain ⟨providers,horizon,sameState,_,_,_⟩ := AdaptiveFrontier.selectPrepared_projection prepared preference selected chosen
  apply (selection_source state selected).mpr
  simp only [providers,horizon,sameState]
  exact source

theorem continue_selected_details (state next : Extended) (selected : AdaptiveFrontier.Selection)
    (index : Nat) (receipt : Json)
    (accepted : continueSelected state selected index = .ok (next,receipt)) :
    selectionCurrent state selected = true ∧ ∃ outcome continued,
      selectedOutcome selected index = .ok outcome ∧
      AdaptiveFrontier.continueChecked selected outcome = .ok continued ∧
      next = ⟨continued.state.core,{invalidate state.extra with
        remaining := continued.state.remaining,saved := some continued}⟩ := by
  simp only [continueSelected,bind,Except.bind,pure,Except.pure] at accepted
  split at accepted
  · cases accepted
  · rename_i checked
    have current : selectionCurrent state selected = true := by
      cases h : selectionCurrent state selected <;> simp_all
    cases picked : selectedOutcome selected index with
    | error message => simp only [picked] at accepted; cases accepted
    | ok outcome =>
      simp only [picked] at accepted
      cases advanced : AdaptiveFrontier.continueChecked selected outcome with
      | error message => simp only [advanced] at accepted; cases accepted
      | ok continued =>
        simp only [advanced] at accepted
        have same := congrArg Prod.fst (Except.ok.inj accepted)
        dsimp only at same
        exact ⟨current,outcome,continued,rfl,advanced,same.symm⟩

theorem continue_selected_valid (state next : Extended) (selected : AdaptiveFrontier.Selection)
    (index : Nat) (receipt : Json)
    (accepted : continueSelected state selected index = .ok (next,receipt)) :
    SystemRuntimeProofs.Valid next.core := by
  obtain ⟨_,_,continued,_,_,same⟩ := continue_selected_details state next selected index receipt accepted
  rw [same]
  exact continued.state.valid

theorem continue_selected_archives (state next : Extended) (selected : AdaptiveFrontier.Selection)
    (index : Nat) (receipt : Json)
    (accepted : continueSelected state selected index = .ok (next,receipt)) :
    ArchivesExtend state.extra next.extra := by
  obtain ⟨_,_,_,_,_,same⟩ := continue_selected_details state next selected index receipt accepted
  rw [same]
  exact archives_refl state.extra

theorem continue_selected_current (state next : Extended) (selected : AdaptiveFrontier.Selection)
    (index : Nat) (receipt : Json)
    (accepted : continueSelected state selected index = .ok (next,receipt)) :
    ∃ continued, next.extra.saved = some continued ∧ selectionCurrent next continued = true ∧
      continued.entry = selected.entry ∧ continued.horizon + 1 = selected.horizon := by
  obtain ⟨current,outcome,continued,_,advanced,same⟩ :=
    continue_selected_details state next selected index receipt accepted
  have source := (selection_source state selected).mp current
  obtain ⟨n,action,branches,child,horizon,_,_,remaining,_,providers,entry,_,committed⟩ :=
    AdaptiveFrontier.continueChecked_prefix selected outcome continued advanced
  have clocks := AdaptiveSystem.commit_clocks selected.providers selected.state continued.state action outcome committed
  rw [same]
  refine ⟨continued,rfl,?_,entry,by omega⟩
  apply (selection_source _ _).mpr
  refine ⟨providers.trans source.1,rfl,rfl,?_⟩
  have alignment : selected.state.core.horizon = n+1 := by
    rw [source.2.1,← source.2.2.2,horizon]
  rw [remaining,clocks.2.2.2,alignment]
  simp

theorem continue_selected_frame (state next : Extended) (selected : AdaptiveFrontier.Selection)
    (index : Nat) (receipt : Json)
    (accepted : continueSelected state selected index = .ok (next,receipt)) :
    next.extra.catalogue = state.extra.catalogue ∧ next.extra.granted = state.extra.granted ∧
      next.extra.comparisons = state.extra.comparisons ∧ next.extra.explanations = state.extra.explanations ∧
      next.extra.current = state.extra.current ∧ next.extra.work = state.extra.work ∧ next.extra.prepared = none := by
  obtain ⟨_,_,_,_,_,same⟩ := continue_selected_details state next selected index receipt accepted
  rw [same]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem continue_selected_budget (state next : Extended) (selected : AdaptiveFrontier.Selection)
    (index : Nat) (receipt : Json)
    (accepted : continueSelected state selected index = .ok (next,receipt)) :
    ∃ action outcome successor,
      successor.core = next.core ∧ successor.remaining = next.extra.remaining ∧
      AdaptiveSystem.commit selected.providers selected.state action outcome = .ok successor ∧
      next.extra.remaining + action.route.length = state.extra.remaining := by
  obtain ⟨current,outcome,continued,_,advanced,same⟩ :=
    continue_selected_details state next selected index receipt accepted
  have source := (selection_source state selected).mp current
  obtain ⟨_,action,_,_,_,_,_,_,_,_,_,_,committed⟩ :=
    AdaptiveFrontier.continueChecked_prefix selected outcome continued advanced
  have budget := AdaptiveSystem.commit_budget selected.providers selected.state continued.state action outcome committed
  rw [same]
  exact ⟨action,outcome,continued.state,rfl,rfl,committed,by simpa only [source.2.2.1] using budget⟩

theorem continue_selected_original_bound (state next : Extended) (selected : AdaptiveFrontier.Selection)
    (index : Nat) (receipt : Json)
    (accepted : continueSelected state selected index = .ok (next,receipt)) :
    ∃ continued, next.extra.saved = some continued ∧ ∀ final,
      AdaptiveFrontier.Execution (AdaptiveFrontier.resourceModel continued.providers) continued.state
        (AdaptiveFrontier.interpret continued.horizon continued.tree) final →
      ∀ axis, axis < selected.dimensions →
        (SystemSemantics.ListCost.read final.core.actualCost axis : Int) ≤ ParametricPareto.cost selected.entry axis := by
  obtain ⟨_,outcome,continued,_,advanced,same⟩ := continue_selected_details state next selected index receipt accepted
  rw [same]
  exact ⟨continued,rfl,fun final ran axis bound =>
    AdaptiveFrontier.continueChecked_original_bound selected outcome continued advanced final ran axis bound⟩

theorem continue_selected_reference (state next : Extended) (selected : AdaptiveFrontier.Selection)
    (index : Nat) (receipt : Json)
    (accepted : continueSelected state selected index = .ok (next,receipt)) :
    ∃ outcome cost,
      SystemSemantics.Path (SystemSemantics.listMixed state.core.context.modes)
        (FiniteSystem.machine state.core.baseline) state.core.referenceNode
        (AdaptiveSystem.moveLabels outcome) cost next.core.referenceNode ∧
      next.core.referenceCost = (SystemSemantics.listMixed state.core.context.modes).compose state.core.referenceCost cost ∧
      SystemSemantics.ListCost.LE next.core.actualCost
        ((SystemSemantics.listMixed state.core.context.modes).compose state.core.referenceCost cost) := by
  obtain ⟨current,outcome,continued,_,advanced,same⟩ := continue_selected_details state next selected index receipt accepted
  have source := (selection_source state selected).mp current
  obtain ⟨_,action,_,_,_,_,_,_,_,_,_,_,committed⟩ :=
    AdaptiveFrontier.continueChecked_prefix selected outcome continued advanced
  obtain ⟨cost,path,reference,bound⟩ :=
    AdaptiveSystem.commit_reference selected.providers selected.state continued.state action outcome committed
  rw [source.2.1] at path reference bound
  rw [same]
  exact ⟨outcome,cost,path,reference,bound⟩

theorem native_continue_delegates (old next : Extended) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "joint_continue"))
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ selected index, old.extra.saved = some selected ∧
      continueSelected old selected index = .ok (next,receipt) := by
  simp [extendedTransition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | contradiction | (change Except.error _ = Except.ok _ at accepted; cases accepted) | split at accepted
  all_goals first | exact ⟨_,_,by assumption,accepted⟩ | cases accepted

theorem native_continue_valid (old next : Extended) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "joint_continue"))
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    SystemRuntimeProofs.Valid next.core := by
  obtain ⟨selected,index,_,continued⟩ := native_continue_delegates old next request receipt parsed accepted
  exact continue_selected_valid old next selected index receipt continued

theorem native_frontier_tick_valid (old next : Extended) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "joint_frontier_tick"))
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    SystemRuntimeProofs.Valid next.core := by
  simp [extendedTransition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | contradiction | split at accepted
  all_goals first
  | (have same := congrArg Prod.fst (Except.ok.inj accepted)
     dsimp only at same
     cases same
     exact continue_selected_valid _ _ _ _ _ (by assumption))
  | cases accepted

theorem native_frontier_query_preserves (old next : Extended) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "joint_frontier"))
    (accepted : extendedTransition old request = .ok (next,receipt)) : next = old := by
  simp [extendedTransition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | contradiction | split at accepted
  all_goals first
  | (exact (congrArg Prod.fst (Except.ok.inj accepted)).symm)
  | cases accepted

theorem native_joint_plan_preserves (old next : Extended) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "joint_plan"))
    (accepted : extendedTransition old request = .ok (next,receipt)) : next = old := by
  simp [extendedTransition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | contradiction | split at accepted
  all_goals first
  | (exact (congrArg Prod.fst (Except.ok.inj accepted)).symm)
  | cases accepted

theorem native_joint_tick_valid (old next : Extended) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "joint_tick"))
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    SystemRuntimeProofs.Valid next.core := by
  simp [extendedTransition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | contradiction | split at accepted
  all_goals first
  | (have same := congrArg Prod.fst (Except.ok.inj accepted)
     dsimp only at same
     cases same
     exact AdaptiveSystem.State.valid _)
  | cases accepted

theorem scalar_source (old : Extended) (prepared : IncrementalSystemPolicy.ScalarPrepared) :
    scalarCurrent old prepared = true ↔
      prepared.providers = old.extra.catalogue ∧ prepared.weights = old.core.weights ∧
      prepared.state.core = old.core ∧ prepared.state.remaining = old.extra.remaining ∧
      prepared.horizon = old.core.horizon := by
  simp [scalarCurrent]

theorem scalar_current_pack (old : Extended) (prepared : IncrementalSystemPolicy.ScalarPrepared)
    (current : scalarCurrent old prepared = true) :
    AdaptiveSystem.pack old.core old.extra.remaining = .ok prepared.state := by
  have source := (scalar_source old prepared).mp current
  rw [← source.2.2.1,← source.2.2.2.1]
  simp only [AdaptiveSystem.pack,
    (AdaptiveSystem.validB_exact prepared.state.core).mpr prepared.state.valid,↓reduceDIte]

theorem cached_scalar_witness (old : Extended)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (cached : old.extra.scalar.bind (fun prepared =>
      if scalarCurrent old prepared then IncrementalSystemPolicy.queryScalar prepared else none) = some sample) :
    ∃ prepared, old.extra.scalar = some prepared ∧ scalarCurrent old prepared = true ∧
      IncrementalSystemPolicy.queryScalar prepared = some sample := by
  cases found : old.extra.scalar with
  | none => simp [found] at cached
  | some prepared =>
      by_cases current : scalarCurrent old prepared = true
      · exact ⟨prepared,rfl,current,by simpa [found,current] using cached⟩
      · simp [found,current] at cached

theorem scalar_query_root_minimax (prepared : IncrementalSystemPolicy.ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (selected : IncrementalSystemPolicy.queryScalar prepared = some sample)
    (future : Nat) (rounds : prepared.horizon = future+1) :
    let action := (AdaptiveFrontier.rootAction sample.tree).getD default
    action ∈ AdaptiveSystem.actions prepared.providers prepared.state ∧
      OptimalController.score (AdaptiveSystem.controller prepared.providers) prepared.weights
        (AdaptiveSystem.value prepared.providers prepared.weights future) prepared.state action =
        AdaptiveSystem.value prepared.providers prepared.weights (future+1) prepared.state := by
  obtain ⟨action,branches,shape,legal⟩ :=
    IncrementalSystemPolicy.queryScalar_step prepared sample selected future rounds
  have admitted := (IncrementalSystemPolicy.scalar_admissible_iff _ _ _ _ _).mp
    (AdaptiveFrontier.enumerate_sound _ _ _ sample.tree
      (IncrementalSystemPolicy.queryScalar_tree prepared sample selected))
  rw [rounds,shape] at admitted
  have attained := IncrementalSystemPolicy.queryScalar_value prepared sample selected
  rw [IncrementalSystemPolicy.scalar_score_exact prepared sample
    (IncrementalSystemPolicy.queryScalar_spec prepared sample selected).1,
    IncrementalSystemPolicy.scalar_cost_worst,rounds,shape] at attained
  have bounded : OptimalController.score (AdaptiveSystem.controller prepared.providers) prepared.weights
      (AdaptiveSystem.value prepared.providers prepared.weights future) prepared.state action ≤
      OptimalController.worst (AdaptiveSystem.controller prepared.providers) prepared.weights prepared.state
        (AdaptiveFrontier.interpret (future+1) (.step action branches)) := by
    apply OptimalController.maximum_mono
    intro outcome possible
    exact Nat.add_le_add_left
      (AdaptiveSystem.value_all_policies prepared.providers prepared.weights future _ _
        (admitted.2 outcome possible)) 0
  have best := (OptimalController.selectAction_spec (AdaptiveSystem.controller prepared.providers)
    prepared.weights (AdaptiveSystem.value prepared.providers prepared.weights future) prepared.state).2 action legal
  have optimum := Nat.le_antisymm (Nat.le_trans bounded (Nat.le_of_eq attained)) best
  simpa only [shape,AdaptiveFrontier.rootAction,Option.getD_some] using And.intro legal optimum

theorem cached_scalar_current_minimax (old : Extended)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (cached : old.extra.scalar.bind (fun prepared =>
      if scalarCurrent old prepared then IncrementalSystemPolicy.queryScalar prepared else none) = some sample)
    (positive : 0 < old.core.horizon) :
    ∃ state, AdaptiveSystem.pack old.core old.extra.remaining = .ok state ∧
      state.core = old.core ∧ state.remaining = old.extra.remaining ∧
      (AdaptiveFrontier.rootAction sample.tree).getD default ∈ AdaptiveSystem.actions old.extra.catalogue state ∧
      IncrementalSystemPolicy.scalarScore sample =
        AdaptiveSystem.value old.extra.catalogue old.core.weights old.core.horizon state ∧
      OptimalController.score (AdaptiveSystem.controller old.extra.catalogue) old.core.weights
        (AdaptiveSystem.value old.extra.catalogue old.core.weights (old.core.horizon-1)) state
          ((AdaptiveFrontier.rootAction sample.tree).getD default) =
        AdaptiveSystem.value old.extra.catalogue old.core.weights old.core.horizon state := by
  obtain ⟨prepared,_,current,selected⟩ := cached_scalar_witness old sample cached
  have source := (scalar_source old prepared).mp current
  have rounds : old.core.horizon = (old.core.horizon-1)+1 := by omega
  have root := scalar_query_root_minimax prepared sample selected (old.core.horizon-1)
    (source.2.2.2.2.trans rounds)
  have value := IncrementalSystemPolicy.queryScalar_value prepared sample selected
  refine ⟨prepared.state,scalar_current_pack old prepared current,source.2.2.1,source.2.2.2.1,?_,?_,?_⟩
  · simpa only [source.1] using root.1
  · simpa only [source.1,source.2.1,source.2.2.2.2] using value
  · simpa only [source.1,source.2.1,← rounds] using root.2

theorem native_joint_positive (old next : Extended) (request receipt : Json) (op : String)
    (joint : op = "joint_plan" ∨ op = "joint_tick")
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (accepted : extendedTransition old request = .ok (next,receipt)) : 0 < old.core.horizon := by
  rcases joint with rfl | rfl
  all_goals
    by_cases positive : 0 < old.core.horizon
    · exact positive
    · have zero : old.core.horizon = 0 := by omega
      simp [extendedTransition,parsed,zero,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
      repeat (any_goals first | contradiction | split at accepted)
      all_goals cases accepted

/- This identifies the full receipt produced by the actual cached protocol
   branch.  A wrong action extraction or returned score breaks this theorem,
   even when the standalone policy-archive theorems remain valid. -/
theorem native_cached_joint_plan_correct (old next : Extended) (request receipt : Json)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (parsed : request.getObjVal? "op" = .ok (.str "joint_plan"))
    (accepted : extendedTransition old request = .ok (next,receipt))
    (cached : old.extra.scalar.bind (fun prepared =>
      if scalarCurrent old prepared then IncrementalSystemPolicy.queryScalar prepared else none) = some sample) :
    ∃ state, AdaptiveSystem.pack old.core old.extra.remaining = .ok state ∧
      state.core = old.core ∧ state.remaining = old.extra.remaining ∧ next = old ∧
      (AdaptiveFrontier.rootAction sample.tree).getD default ∈ AdaptiveSystem.actions old.extra.catalogue state ∧
      OptimalController.score (AdaptiveSystem.controller old.extra.catalogue) old.core.weights
        (AdaptiveSystem.value old.extra.catalogue old.core.weights (old.core.horizon-1)) state
          ((AdaptiveFrontier.rootAction sample.tree).getD default) =
        AdaptiveSystem.value old.extra.catalogue old.core.weights old.core.horizon state ∧
      receipt = observe old (some old) [("joint_policy",Json.mkObj [
        ("action",actionJson ((AdaptiveFrontier.rootAction sample.tree).getD default)),
        ("outcomes",toJson ((AdaptiveSystem.outcomes old.extra.catalogue state
          ((AdaptiveFrontier.rootAction sample.tree).getD default)).map moveJson)),
        ("worst_final_value",toJson (AdaptiveSystem.value old.extra.catalogue old.core.weights old.core.horizon state))])] := by
  have positive := native_joint_positive old next request receipt "joint_plan" (Or.inl rfl) parsed accepted
  obtain ⟨state,packed,core,budget,legal,value,optimum⟩ := cached_scalar_current_minimax old sample cached positive
  have nonzero : old.core.horizon ≠ 0 := by omega
  have response : (old,observe old (some old) [("joint_policy",Json.mkObj [
      ("action",actionJson ((AdaptiveFrontier.rootAction sample.tree).getD default)),
      ("outcomes",toJson ((AdaptiveSystem.outcomes old.extra.catalogue state
        ((AdaptiveFrontier.rootAction sample.tree).getD default)).map moveJson)),
      ("worst_final_value",toJson (IncrementalSystemPolicy.scalarScore sample))])]) = (next,receipt) := by
    simp [extendedTransition,parsed,nonzero,packed,cached,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
    repeat (any_goals first | contradiction | split at accepted)
    all_goals first
    | exact Except.ok.inj accepted
    | cases accepted
  refine ⟨state,packed,core,budget,(congrArg Prod.fst response).symm,legal,optimum,?_⟩
  have wire := (congrArg Prod.snd response).symm
  simpa only [value] using wire

theorem native_cached_joint_tick_correct (old next : Extended) (request receipt : Json)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (parsed : request.getObjVal? "op" = .ok (.str "joint_tick"))
    (accepted : extendedTransition old request = .ok (next,receipt))
    (cached : old.extra.scalar.bind (fun prepared =>
      if scalarCurrent old prepared then IncrementalSystemPolicy.queryScalar prepared else none) = some sample) :
    ∃ state outcome successor, AdaptiveSystem.pack old.core old.extra.remaining = .ok state ∧
      state.core = old.core ∧ state.remaining = old.extra.remaining ∧
      (AdaptiveFrontier.rootAction sample.tree).getD default ∈ AdaptiveSystem.actions old.extra.catalogue state ∧
      OptimalController.score (AdaptiveSystem.controller old.extra.catalogue) old.core.weights
        (AdaptiveSystem.value old.extra.catalogue old.core.weights (old.core.horizon-1)) state
          ((AdaptiveFrontier.rootAction sample.tree).getD default) =
        AdaptiveSystem.value old.extra.catalogue old.core.weights old.core.horizon state ∧
      AdaptiveSystem.commit old.extra.catalogue state
        ((AdaptiveFrontier.rootAction sample.tree).getD default) outcome = .ok successor ∧
      next.core = successor.core ∧ next.extra.remaining = successor.remaining ∧ next.extra.scalar = none ∧
      next.extra.remaining + ((AdaptiveFrontier.rootAction sample.tree).getD default).route.length = old.extra.remaining := by
  have positive := native_joint_positive old next request receipt "joint_tick" (Or.inr rfl) parsed accepted
  obtain ⟨state,packed,core,budget,legal,_,optimum⟩ := cached_scalar_current_minimax old sample cached positive
  have nonzero : old.core.horizon ≠ 0 := by omega
  simp [extendedTransition,parsed,nonzero,packed,cached,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat (any_goals first | contradiction | split at accepted)
  all_goals first
  | (rename_i outcome found result successor committed
     have same := congrArg Prod.fst (Except.ok.inj accepted)
     dsimp only at same
     cases same
     refine ⟨state,outcome,successor,packed,core,budget,legal,optimum,committed,rfl,rfl,rfl,?_⟩
     exact (AdaptiveSystem.commit_budget _ _ _ _ _ committed).trans budget)
  | cases accepted

theorem extended_op (old next : Extended) (request receipt : Json)
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ op, request.getObjVal? "op" = .ok (.str op) := by
  cases parsed : request.getObjVal? "op" with
  | error message => simp [extendedTransition,parsed,bind,Except.bind] at accepted
  | ok value =>
    cases value <;> try { simp [extendedTransition,parsed,bind,Except.bind,Json.getStr?] at accepted }
    exact ⟨_,rfl⟩

theorem install_frontier_archives (old : Extended) (prepared : AdaptiveFrontier.Prepared)
    (cache : IncrementalSystemPolicy.Cache) (root : IncrementalPolicy.Ref cache.policies)
    (policyWork : IncrementalPolicy.Work) (dominanceWork : IncrementalDominance.Work)
    (current : Bool) :
    ArchivesExtend old.extra
      (installFrontier old prepared cache root policyWork dominanceWork current).1.extra :=
  archives_refl old.extra

theorem install_scalar_archives (old : Extended) (prepared : IncrementalSystemPolicy.ScalarPrepared)
    (cache : IncrementalSystemPolicy.Cache) (root : IncrementalPolicy.Ref cache.policies)
    (policyWork : IncrementalPolicy.Work) (current : Bool) :
    ArchivesExtend old.extra
      (installScalar old prepared cache root policyWork current).1.extra :=
  archives_refl old.extra

theorem prepare_frontier_archives (old next : Extended) (receipt : Json)
    (accepted : prepareFrontier old = .ok (next,receipt)) :
    ArchivesExtend old.extra next.extra := by
  simp only [prepareFrontier,installFrontier,bind,Except.bind,pure,Except.pure] at accepted
  repeat (any_goals first | contradiction | split at accepted)
  all_goals first
  | (have same := congrArg Prod.fst (Except.ok.inj accepted)
     dsimp only at same
     cases same
     exact archives_refl old.extra)
  | cases accepted

theorem prepare_scalar_archives (old next : Extended) (receipt : Json)
    (accepted : prepareScalar old = .ok (next,receipt)) :
    ArchivesExtend old.extra next.extra := by
  simp only [prepareScalar,installScalar,bind,Except.bind,pure,Except.pure] at accepted
  repeat (any_goals first | contradiction | split at accepted)
  all_goals first
  | (have same := congrArg Prod.fst (Except.ok.inj accepted)
     dsimp only at same
     cases same
     exact archives_refl old.extra)
  | cases accepted

theorem extended_archives (old next : Extended) (request receipt : Json)
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ArchivesExtend old.extra next.extra := by
  obtain ⟨op,parsed⟩ := extended_op old next request receipt accepted
  by_cases known : op ∈ ["adapt","catalogue","comparison_start","comparison_edit","explain",
      "joint_plan","joint_tick","frontier_prepare","scalar_prepare","joint_frontier","joint_frontier_tick","joint_continue"]
  · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at known
    rcases known with h | h | h | h | h | h | h | h | h | h | h | h <;> subst op
    all_goals simp [extendedTransition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
    all_goals repeat (any_goals first | contradiction | split at accepted)
    all_goals first
    | exact continue_selected_archives _ _ _ _ _ accepted
    | exact prepare_frontier_archives _ _ _ accepted
    | exact prepare_scalar_archives _ _ _ accepted
    | (have same := congrArg Prod.fst (Except.ok.inj accepted)
       dsimp only at same
       cases same
       first
       | exact archives_refl old.extra
       | (rename_i result resolved
          exact comparison_archives old.extra result.1 _ result.2.1 result.2.2.1 result.2.2.2 resolved)
       | exact explanation_archives _ _
       | exact continue_selected_archives _ _ _ _ _ (by assumption))
    | cases accepted
  · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,not_or] at known
    by_cases migration : op = "migrate" <;>
      by_cases exhausted : old.extra.remaining = 0 <;>
      by_cases reading : OnlineSystems.readOnly op = true
    all_goals
      simp [extendedTransition,parsed,known,migration,exhausted,reading,
        bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
      repeat (any_goals first | contradiction | split at accepted)
      all_goals first
      | (have same := congrArg Prod.fst (Except.ok.inj accepted)
         dsimp only at same
         cases same
         exact archives_refl old.extra)
      | cases accepted

theorem adaptive_transition_archives (old next : Extended) (request receipt : Json)
    (accepted : OnlineAdaptive.transition (some (.adaptive old)) request = .ok (.adaptive next,receipt)) :
    ArchivesExtend old.extra next.extra := by
  simp only [OnlineAdaptive.transition,bind,Except.bind,pure,Except.pure] at accepted
  repeat first | contradiction | split at accepted
  all_goals first
  | (have same := congrArg Prod.fst (Except.ok.inj accepted)
     dsimp only at same
     have eq := Body.adaptive.inj same
     cases eq
     exact extended_archives _ _ _ _ (by assumption))
  | cases accepted

theorem adaptive_restore_replays (request receipt : Json) (state : Extended) (recipe : List Json)
    (parsed : request.getObjVal? "op" = .ok (.str "restore"))
    (accepted : OnlineAdaptive.step none request = .ok (⟨.adaptive state,recipe⟩,receipt)) :
    OnlineAdaptive.replay recipe = .ok (.adaptive state) := by
  simp [OnlineAdaptive.step,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat (any_goals first | contradiction | split at accepted)
  all_goals first
  | (cases accepted; assumption)
  | cases accepted

theorem adaptive_snapshot_preserves (session next : OnlineAdaptive.Session)
    (state : Extended) (request receipt : Json)
    (body : session.body = .adaptive state)
    (parsed : request.getObjVal? "op" = .ok (.str "snapshot"))
    (accepted : OnlineAdaptive.step (some session) request = .ok (next,receipt)) :
    next = session := by
  simp [OnlineAdaptive.step,parsed,body,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | contradiction | split at accepted
  all_goals first | exact (congrArg Prod.fst (Except.ok.inj accepted)).symm | cases accepted

end AdaptiveRuntimeProofs
