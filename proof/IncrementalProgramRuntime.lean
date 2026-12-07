import ProgramRuntimeProofs
import IncrementalPolicy
import IncrementalDominance

namespace IncrementalProgramRuntime

open Lean GuardedProgram

abbrev PolicyArchive := IncrementalPolicy.Archive State Action Outcome

structure Work where
  cacheProbes : Nat := 0
  localChecks : Nat := 0
  reusedSubproblems : Nat := 0
  recomputedSubproblems : Nat := 0
  producedPolicies : Nat := 0
  dominanceProbes : Nat := 0
  reusedDominanceCells : Nat := 0
  computedDominanceCells : Nat := 0
  deriving DecidableEq, Repr

def Work.add (before after : Work) : Work :=
  ⟨before.cacheProbes+after.cacheProbes,before.localChecks+after.localChecks,
    before.reusedSubproblems+after.reusedSubproblems,before.recomputedSubproblems+after.recomputedSubproblems,
    before.producedPolicies+after.producedPolicies,before.dominanceProbes+after.dominanceProbes,
    before.reusedDominanceCells+after.reusedDominanceCells,before.computedDominanceCells+after.computedDominanceCells⟩

def Work.delta (before after : Work) : Work :=
  ⟨after.cacheProbes-before.cacheProbes,after.localChecks-before.localChecks,
    after.reusedSubproblems-before.reusedSubproblems,after.recomputedSubproblems-before.recomputedSubproblems,
    after.producedPolicies-before.producedPolicies,after.dominanceProbes-before.dominanceProbes,
    after.reusedDominanceCells-before.reusedDominanceCells,after.computedDominanceCells-before.computedDominanceCells⟩

def Work.fromRepair (policy : IncrementalPolicy.Work) (dominance : IncrementalDominance.Work) : Work :=
  ⟨policy.probes,policy.localChecks,policy.reused,policy.recomputed,policy.producedPolicies,
    dominance.probes,dominance.reused,dominance.computed⟩

structure Extra where
  archive : PolicyArchive := IncrementalPolicy.Archive.empty
  dominance : IncrementalDominance.Archive := []
  dominanceValid : IncrementalDominance.Valid dominance
  work : Work := {}
  rootVersion : Option Nat := none

def Extra.empty : Extra := {dominanceValid := IncrementalDominance.empty_valid}

structure Extended where
  core : OnlineProgram.Core
  extra : Extra

inductive Body where
  | legacy : OnlineProgram.Core → Body
  | incremental : Extended → Body

def Body.core : Body → OnlineProgram.Core
  | .legacy core => core
  | .incremental state => state.core

structure Session where
  body : Body
  recipe : List Json

def workJson (work : Work) : Json := Json.mkObj [
  ("cache_probes",toJson work.cacheProbes),("local_checks",toJson work.localChecks),
  ("reused_subproblems",toJson work.reusedSubproblems),("recomputed_subproblems",toJson work.recomputedSubproblems),
  ("produced_policies",toJson work.producedPolicies),("dominance_probes",toJson work.dominanceProbes),
  ("reused_dominance_cells",toJson work.reusedDominanceCells),("computed_dominance_cells",toJson work.computedDominanceCells)]

def extraJson (extra : Extra) (before : Work := {}) : Json := Json.mkObj [
  ("policy_archive_entries",toJson extra.archive.size),
  ("dominance_archive_entries",toJson extra.dominance.length),
  ("root_version",OnlineProgram.optionalJson extra.rootVersion),
  ("cumulative_work",workJson extra.work),("new_work",workJson (before.delta extra.work))]

def observe (state : Extended) (old : Option Extended := none)
    (fields : List (String × Json) := []) : Json :=
  OnlineProgram.observe state.core (old.map Extended.core)
    (("incremental",extraJson state.extra ((old.map (fun prior => prior.extra.work)).getD {})) :: fields)

def extendObservation (wire : Json) (extra : Extra) (old : Work) : Except String Json := do
  let fields ← wire.getObj?
  return Json.mkObj ((fields.fold (fun acc key value => acc ++ [(key,value)]) []) ++
    [("incremental",extraJson extra old)])

def clearRoot (extra : Extra) : Extra := {extra with rootVersion := none}

def activate (core : OnlineProgram.Core) : Extended :=
  ⟨{core with prepared := none,saved := none,nextSeq := core.nextSeq+1,epoch := core.epoch+1},Extra.empty⟩

def reviseCore (old : OnlineProgram.Core) (program : Program) : Except String OnlineProgram.Core := do
  if program.dimensions != old.program.dimensions || program.modes != old.program.modes then
    throw "program revision changes resource dimensions or accumulation modes"
  if valid : validProgram program = true then
    if current : validState program old.state = true then
      return {old with
        program := program,programValid := (validProgram_exact program).mp valid
        stateValid := (validState_exact program old.state).mp current
        prepared := none,saved := none,nextSeq := old.nextSeq+1,epoch := old.epoch+1}
    else throw "current resource state is invalid under the revised program"
  else throw "invalid guarded program"

def prepareFresh (old : Extended) : Extended × Bool :=
  let repaired := IncrementalPolicy.repair (model old.core.program) (goalHolds old.core.program)
    old.core.program.dimensions old.core.horizon old.core.state old.extra.archive
  let dominance := IncrementalDominance.prepare old.extra.dominance
    (List.range old.core.program.dimensions) repaired.catalogue
  let prepared : OnlineProgram.Prepared := {
    program := old.core.program,horizon := old.core.horizon,state := old.core.state
    trees := repaired.trees
    treesExact := IncrementalPolicy.repair_trees (model old.core.program) (goalHolds old.core.program)
      old.core.program.dimensions old.core.horizon old.core.state old.extra.archive
    table := dominance.table
    tableExact := by
      rw [IncrementalDominance.prepare_exact old.extra.dominance old.extra.dominanceValid]
      rw [IncrementalPolicy.repair_catalogue]
      rfl }
  let fresh := decide (old.extra.archive.size ≤ repaired.version)
  let work : OnlineProgram.Work := {old.core.work with
    preparations := old.core.work.preparations+1
    policies := old.core.work.policies+(if fresh then prepared.trees.length else 0)
    cells := old.core.work.cells+dominance.work.computed}
  let core := {old.core with prepared := some prepared,saved := none,work := work,nextSeq := old.core.nextSeq+1}
  let extra : Extra := {
    archive := repaired.archive
    dominance := dominance.archive
    dominanceValid := IncrementalDominance.prepare_valid old.extra.dominance old.extra.dominanceValid
      (List.range old.core.program.dimensions) repaired.catalogue
    work := old.extra.work.add (Work.fromRepair repaired.work dominance.work)
    rootVersion := some repaired.version}
  (⟨core,extra⟩,!fresh)

def prepare (old : Extended) : Except String (Extended × Json) := do
  match old.core.prepared with
  | some prepared =>
      OnlineProgram.checkPrepared old.core prepared
      let next : Extended := ⟨{old.core with saved := none,nextSeq := old.core.nextSeq+1},old.extra⟩
      return (next,observe next (some old) [("prepared_new",toJson false),("root_reused",toJson true)])
  | none =>
      let (next,reused) := prepareFresh old
      return (next,observe next (some old) [("prepared_new",toJson true),("root_reused",toJson reused)])

def extendedTransition (old : Extended) (request : Json) : Except String (Extended × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  OnlineProgram.checkClock old.core request
  if op = "incremental" then throw "incremental program mode already enabled"
  else if op = "revise" then
    OnlineHma.keys request ["op","seq","epoch","program"]
    let program ← OnlineProgram.decodeProgram (← request.getObjVal? "program")
    let core ← reviseCore old.core program
    let next : Extended := ⟨core,clearRoot old.extra⟩
    return (next,observe next (some old))
  else if op = "prepare" then
    OnlineHma.keys request ["op","seq","epoch"]
    prepare old
  else
    let (core,wire) ← OnlineProgram.transition (some old.core) request
    let extra := if OnlineProgram.readOnly op then old.extra else clearRoot old.extra
    return (⟨core,extra⟩,← extendObservation wire extra old.extra.work)

def transition (old : Option Body) (request : Json) : Except String (Body × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  match old with
  | some (.incremental state) =>
      let (next,wire) ← extendedTransition state request
      return (.incremental next,wire)
  | _ =>
      if op = "incremental" then
        OnlineHma.keys request ["op","seq","epoch"]
        let some body := old | throw "program session not started"
        OnlineProgram.checkClock body.core request
        let next := activate body.core
        return (.incremental next,observe next (some ⟨body.core,Extra.empty⟩))
      else
        let (core,wire) ← OnlineProgram.transition (old.map Body.core) request
        return (.legacy core,wire)

def readOnly (op : String) : Bool := OnlineProgram.readOnly op

def replayAction (old : Option Body) (request : Json) : Except String (Option Body) := do
  let op ← (← request.getObjVal? "op").getStr?
  if readOnly op || op = "snapshot" || op = "restore" then throw "non-mutating or nested replay entry"
  return some (← transition old request).1

def replay (recipe : List Json) : Except String Body := do
  let some body ← recipe.foldlM replayAction none | throw "empty reconstruction recipe"
  return body

def snapshotKind (snapshot : Json) : Except String Bool :=
  match snapshot.getObjVal? "kind" with
  | .error _ => .ok false
  | .ok (.str kind) =>
      if kind = "incremental-program" then .ok true else .error "unknown program snapshot schema"
  | .ok _ => .error "unknown program snapshot schema"

def step (old : Option Session) (request : Json) : Except String (Session × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "restore" then
    OnlineHma.keys request ["op","snapshot"]
    if old.isSome then throw "restore requires a fresh program session"
    let snapshot ← request.getObjVal? "snapshot"
    let incremental ← snapshotKind snapshot
    if !incremental then
      let (legacy,wire) ← OnlineProgram.step none request
      return (⟨.legacy legacy.core,legacy.recipe⟩,wire)
    OnlineHma.keys snapshot ["schema","kind","recipe"]
    let schema ← (← snapshot.getObjVal? "schema").getNat?
    if schema != 2 then throw "unknown program snapshot schema"
    let recipe := (← (← snapshot.getObjVal? "recipe").getArr?).toList
    let body ← replay recipe
    let .incremental state := body | throw "incremental snapshot has no incremental state"
    return (⟨body,recipe⟩,observe state (some state) [("restored",toJson true),
      ("replayed_requests",toJson recipe.length),("replay_work",workJson state.extra.work)])
  else if op = "snapshot" then
    OnlineHma.keys request ["op","seq","epoch"]
    let some old := old | throw "program session not started"
    match old.body with
    | .legacy core =>
        let (legacy,wire) ← OnlineProgram.step (some ⟨core,old.recipe⟩) request
        return (⟨.legacy legacy.core,legacy.recipe⟩,wire)
    | .incremental state =>
        OnlineProgram.checkClock state.core request
        return (old,observe state (some state) [("snapshot",Json.mkObj [
          ("schema",toJson (2 : Nat)),("kind",toJson "incremental-program"),("recipe",toJson old.recipe)])])
  else
    let (body,wire) ← transition (old.map Session.body) request
    let recipe := (old.map Session.recipe).getD []
    return (⟨body,if readOnly op then recipe else recipe ++ [request]⟩,wire)

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut state : Option Session := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do
      let request ← Json.parse line
      step state request
    match result with
    | .error message =>
        output.putStrLn (Json.compress (Json.mkObj [("ok",toJson false),("error",toJson message)]))
    | .ok (next,observation) =>
        state := some next
        output.putStrLn (Json.compress (Json.mkObj [("ok",toJson true),("observation",observation)]))
    output.flush


theorem work_delta_self (work : Work) : work.delta work = {} := by
  cases work
  simp [Work.delta]

theorem clearRoot_frames (extra : Extra) :
    (clearRoot extra).archive = extra.archive ∧
    (clearRoot extra).dominance = extra.dominance ∧
    (clearRoot extra).work = extra.work ∧
    (clearRoot extra).rootVersion = none := ⟨rfl,rfl,rfl,rfl⟩

theorem activation_frames (core : OnlineProgram.Core) :
    (activate core).core.program = core.program ∧
    (activate core).core.state = core.state ∧
    (activate core).core.horizon = core.horizon ∧
    (activate core).core.work = core.work ∧
    (activate core).core.prepared = none ∧
    (activate core).core.saved = none ∧
    (activate core).core.nextSeq = core.nextSeq+1 ∧
    (activate core).core.epoch = core.epoch+1 ∧
    (activate core).extra.archive.size = 0 ∧
    (activate core).extra.dominance = [] ∧
    (activate core).extra.work = {} :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reviseCore_frames (old next : OnlineProgram.Core) (program : Program)
    (accepted : reviseCore old program = .ok next) :
    next.program = program ∧ next.state = old.state ∧ next.horizon = old.horizon ∧
    next.work = old.work ∧ next.prepared = none ∧ next.saved = none ∧
    next.nextSeq = old.nextSeq+1 ∧ next.epoch = old.epoch+1 := by
  by_cases schema : (program.dimensions != old.program.dimensions || program.modes != old.program.modes) = true
  · simp [reviseCore,schema,bind,Except.bind] at accepted
  · by_cases valid : validProgram program = true
    · by_cases current : validState program old.state = true
      · simp only [reviseCore,schema,valid,current,↓reduceIte,bind,Except.bind,pure,Except.pure] at accepted
        have same := Except.ok.inj accepted
        cases same
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · simp [reviseCore,schema,valid,current] at accepted
    · simp [reviseCore,schema,valid] at accepted

theorem reviseCore_resource_schema (old next : OnlineProgram.Core) (program : Program)
    (accepted : reviseCore old program = .ok next) :
    program.dimensions = old.program.dimensions ∧ program.modes = old.program.modes := by
  by_cases schema : (program.dimensions != old.program.dimensions || program.modes != old.program.modes) = true
  · simp [reviseCore,schema,bind,Except.bind] at accepted
  · simpa only [Bool.or_eq_true,bne_iff_ne,not_or,Decidable.not_not] using schema

theorem reviseCore_preserves_incurred_resources (old next : OnlineProgram.Core) (program : Program)
    (accepted : reviseCore old program = .ok next) :
    next.state.accumulated = old.state.accumulated ∧
    next.state.control = old.state.control ∧
    next.state.registers = old.state.registers := by
  have state := (reviseCore_frames old next program accepted).2.1
  exact ⟨congrArg State.accumulated state,congrArg State.control state,congrArg State.registers state⟩

theorem reviseCore_total (old : OnlineProgram.Core) (program : Program)
    (valid : ValidProgram program) (dimensions : program.dimensions = old.program.dimensions)
    (modes : program.modes = old.program.modes) :
    ∃ next, reviseCore old program = .ok next := by
  have programValid := (validProgram_exact program).mpr valid
  have stateValid : validState program old.state = true := by
    apply (validState_exact program old.state).mpr
    change old.state.accumulated.length = program.dimensions
    rw [dimensions]
    exact old.stateValid
  simp only [reviseCore,dimensions,modes,bne_self_eq_false,Bool.false_or,Bool.false_eq_true,
    ↓reduceIte,programValid,stateValid,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

theorem prepareFresh_frames (old : Extended) :
    (prepareFresh old).1.core.program = old.core.program ∧
    (prepareFresh old).1.core.state = old.core.state ∧
    (prepareFresh old).1.core.horizon = old.core.horizon ∧
    (prepareFresh old).1.core.epoch = old.core.epoch ∧
    (prepareFresh old).1.core.nextSeq = old.core.nextSeq+1 ∧
    (prepareFresh old).1.core.saved = none ∧
    (prepareFresh old).1.core.work.commits = old.core.work.commits :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem prepareFresh_policy_archive (old : Extended) :
    (prepareFresh old).1.extra.archive =
      (IncrementalPolicy.repair (model old.core.program) (goalHolds old.core.program)
        old.core.program.dimensions old.core.horizon old.core.state old.extra.archive).archive := rfl

theorem prepareFresh_root_version (old : Extended) :
    (prepareFresh old).1.extra.rootVersion =
      some (IncrementalPolicy.repair (model old.core.program) (goalHolds old.core.program)
        old.core.program.dimensions old.core.horizon old.core.state old.extra.archive).version := rfl

theorem prepareFresh_policy_extension (old : Extended) :
    IncrementalPolicy.Extends old.extra.archive (prepareFresh old).1.extra.archive :=
  IncrementalPolicy.repair_extension (model old.core.program) (goalHolds old.core.program)
    old.core.program.dimensions old.core.horizon old.core.state old.extra.archive

theorem prepareFresh_dominance_extension (old : Extended) :
    ∃ suffix, (prepareFresh old).1.extra.dominance = old.extra.dominance ++ suffix :=
  IncrementalDominance.prepare_extends old.extra.dominance (List.range old.core.program.dimensions)
    (IncrementalPolicy.repair (model old.core.program) (goalHolds old.core.program)
      old.core.program.dimensions old.core.horizon old.core.state old.extra.archive).catalogue

theorem prepareFresh_source_exact (old : Extended) :
    ∃ prepared, (prepareFresh old).1.core.prepared = some prepared ∧
      prepared.program = old.core.program ∧ prepared.horizon = old.core.horizon ∧
      prepared.state = old.core.state ∧
      prepared.trees = AdaptiveFrontier.enumerate (model old.core.program) old.core.horizon old.core.state ∧
      prepared.table = GoalFrontier.paretoState (model old.core.program) (goalHolds old.core.program)
        old.core.program.dimensions old.core.horizon old.core.state := by
  refine ⟨_,rfl,rfl,rfl,rfl,?_,?_⟩
  · exact IncrementalPolicy.repair_trees (model old.core.program) (goalHolds old.core.program)
      old.core.program.dimensions old.core.horizon old.core.state old.extra.archive
  · exact (show OnlineProgram.Prepared from ((prepareFresh old).1.core.prepared.getD
      (OnlineProgram.prepareProgram old.core.program old.core.horizon old.core.state))).tableExact

theorem prepare_cached_reuses (old : Extended) (prepared : OnlineProgram.Prepared)
    (hit : old.core.prepared = some prepared)
    (current : OnlineProgram.checkPrepared old.core prepared = .ok ()) :
    ∃ receipt, prepare old = .ok
      (⟨{old.core with saved := none,nextSeq := old.core.nextSeq+1},old.extra⟩,receipt) := by
  simp only [prepare,hit,current,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩


def liftSession (legacy : OnlineProgram.Session) : Session := ⟨.legacy legacy.core,legacy.recipe⟩

def liftResponse (reply : Except String (OnlineProgram.Session × Json)) : Except String (Session × Json) :=
  reply.map (fun (session,wire) => (liftSession session,wire))

theorem transition_legacy (old : Option OnlineProgram.Core) (request raw : Json) (op : String)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (ordinary : op ≠ "incremental") :
    transition (old.map Body.legacy) request =
      (OnlineProgram.transition old request).map (fun (core,wire) => (Body.legacy core,wire)) := by
  cases old with
  | none =>
      simp only [Option.map,transition,field,operation,bind,Except.bind,pure,Except.pure,ordinary,↓reduceIte]
      cases OnlineProgram.transition none request <;> rfl
  | some core =>
      simp only [Option.map,transition,field,operation,bind,Except.bind,pure,Except.pure,ordinary,↓reduceIte,Body.core]
      cases OnlineProgram.transition (some core) request <;> rfl

theorem legacy_operation (old : Option OnlineProgram.Session) (request raw : Json) (op : String)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (ordinary : op ≠ "incremental") (notRestore : op ≠ "restore") (notSnapshot : op ≠ "snapshot") :
    step (old.map liftSession) request = liftResponse (OnlineProgram.step old request) := by
  have delegated := transition_legacy (old.map OnlineProgram.Session.core) request raw op field operation ordinary
  have sources : (old.map liftSession).map Session.body = (old.map OnlineProgram.Session.core).map Body.legacy := by
    cases old <;> rfl
  simp only [step,field,operation,bind,Except.bind,pure,Except.pure,notRestore,notSnapshot,↓reduceIte]
  rw [sources,delegated]
  cases old with
  | none =>
      cases actual : OnlineProgram.transition none request <;>
        simp [liftResponse,OnlineProgram.step,field,operation,notRestore,notSnapshot,
          actual,bind,Except.bind,pure,Except.pure,liftSession,readOnly,Except.map]
  | some prior =>
      cases actual : OnlineProgram.transition (some prior.core) request <;>
        simp [liftResponse,OnlineProgram.step,field,operation,notRestore,notSnapshot,
          actual,bind,Except.bind,pure,Except.pure,liftSession,readOnly,Except.map]

theorem legacy_snapshot (old : OnlineProgram.Session) (request raw : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok "snapshot")
    (keys : OnlineHma.keys request ["op","seq","epoch"] = .ok ()) :
    step (some (liftSession old)) request = liftResponse (OnlineProgram.step (some old) request) := by
  simp only [step,field,operation,bind,Except.bind,pure,Except.pure,keys,liftSession]
  cases actual : OnlineProgram.step (some old) request <;>
    simp [actual,liftResponse,bind,Except.bind,pure,Except.pure,liftSession,Except.map]


theorem prepareFresh_root_bounded (old : Extended) :
    ∃ version, (prepareFresh old).1.extra.rootVersion = some version ∧
      version < (prepareFresh old).1.extra.archive.size := by
  refine ⟨_,rfl,?_⟩
  exact IncrementalPolicy.repair_version (model old.core.program) (goalHolds old.core.program)
    old.core.program.dimensions old.core.horizon old.core.state old.extra.archive

theorem prepareFresh_archive_work (old : Extended) :
    (prepareFresh old).1.extra.work =
      old.extra.work.add (Work.fromRepair
        (IncrementalPolicy.repair (model old.core.program) (goalHolds old.core.program)
          old.core.program.dimensions old.core.horizon old.core.state old.extra.archive).work
        (IncrementalDominance.prepare old.extra.dominance (List.range old.core.program.dimensions)
          (IncrementalPolicy.repair (model old.core.program) (goalHolds old.core.program)
            old.core.program.dimensions old.core.horizon old.core.state old.extra.archive).catalogue).work) := rfl

theorem prepareFresh_frontier_exact (old : Extended) :
    (prepareFresh old).1.core.prepared.map (fun prepared => ParametricPareto.frontier prepared.table) =
      some (GoalFrontier.frontier (model old.core.program) (goalHolds old.core.program)
        old.core.program.dimensions old.core.horizon old.core.state) := by
  obtain ⟨prepared,stored,_,_,_,_,table⟩ := prepareFresh_source_exact old
  rw [stored]
  simp only [Option.map,table,GoalFrontier.frontier]

theorem prepareFresh_parameter_exact (old : Extended) (preference : ParetoAspiration.Preference) :
    (prepareFresh old).1.core.prepared.map (fun prepared => preference.select prepared.table) =
      some (GoalFrontier.select (model old.core.program) (goalHolds old.core.program)
        old.core.program.dimensions old.core.horizon old.core.state preference) := by
  obtain ⟨prepared,stored,_,_,_,_,table⟩ := prepareFresh_source_exact old
  rw [stored]
  simp only [Option.map,table,GoalFrontier.select]

theorem extended_forwarded (old next : Extended) (request raw : Json) (op : String) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (ordinary : op ≠ "incremental") (notRevise : op ≠ "revise") (notPrepare : op ≠ "prepare")
    (accepted : extendedTransition old request = .ok (next,receipt)) :
    ∃ wire, OnlineProgram.transition (some old.core) request = .ok (next.core,wire) ∧
      next.extra.archive = old.extra.archive ∧ next.extra.dominance = old.extra.dominance ∧
      next.extra.work = old.extra.work ∧
      next.extra.rootVersion = if OnlineProgram.readOnly op then old.extra.rootVersion else none := by
  simp only [extendedTransition,field,operation,ordinary,notRevise,notPrepare,↓reduceIte,
    bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨result,ran,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  rcases result with ⟨core,wire⟩
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  cases accepted
  refine ⟨wire,ran,?_,?_,?_,?_⟩ <;>
    split <;> rfl

theorem extended_readOnly_identity (old next : Extended) (request raw : Json) (op : String) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (reading : readOnly op = true) (accepted : extendedTransition old request = .ok (next,receipt)) :
    next = old := by
  have which : op = "inspect" ∨ op = "frontier" := by simpa [readOnly,OnlineProgram.readOnly] using reading
  have ordinary : op ≠ "incremental" := by rcases which with rfl | rfl <;> decide
  have notRevise : op ≠ "revise" := by rcases which with rfl | rfl <;> decide
  have notPrepare : op ≠ "prepare" := by rcases which with rfl | rfl <;> decide
  simp only [extendedTransition,field,operation,ordinary,notRevise,notPrepare,↓reduceIte,
    bind,Except.bind,pure,Except.pure] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  obtain ⟨result,ran,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  rcases result with ⟨core,wire⟩
  have same := ProgramRuntimeProofs.readOnly_transition_identity old.core core request raw op wire
    field operation reading ran
  have read : OnlineProgram.readOnly op = true := reading
  simp only [read,↓reduceIte] at accepted
  obtain ⟨_,_,accepted⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  cases accepted
  cases old
  simp_all

def Recorded (session : Session) : Prop := replay session.recipe = .ok session.body

theorem replay_success (recipe : List Json) (body : Body) :
    replay recipe = .ok body ↔ recipe.foldlM replayAction none = .ok (some body) := by
  unfold replay
  cases result : recipe.foldlM replayAction none with
  | error message => simp [bind,Except.bind]
  | ok value =>
    cases value with
    | none => simp [bind,Except.bind]
    | some actual => simp [bind,Except.bind,pure,Except.pure]

theorem replay_extend (recipe : List Json) (old next : Body) (request : Json)
    (before : replay recipe = .ok old)
    (after : replayAction (some old) request = .ok (some next)) :
    replay (recipe ++ [request]) = .ok next := by
  apply (replay_success _ _).mpr
  rw [List.foldlM_append,(replay_success recipe old).mp before]
  simp [List.foldlM_cons,List.foldlM_nil,after,bind,Except.bind,pure,Except.pure]

theorem replay_single (request : Json) (body : Body)
    (accepted : replayAction none request = .ok (some body)) :
    replay [request] = .ok body := by
  apply (replay_success _ _).mpr
  simp [List.foldlM_cons,List.foldlM_nil,accepted,bind,Except.bind,pure,Except.pure]

theorem replayAction_accepts (old : Option Body) (request raw : Json) (op : String)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (mutation : readOnly op = false) (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore")
    (next : Body) (receipt : Json) (accepted : transition old request = .ok (next,receipt)) :
    replayAction old request = .ok (some next) := by
  simp [replayAction,field,operation,mutation,notSnapshot,notRestore,accepted,
    bind,Except.bind,pure,Except.pure]

theorem operation_step (old : Option Session) (request raw : Json) (op : String)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore") :
    step old request =
      (transition (old.map Session.body) request).bind (fun result =>
        .ok (⟨result.1,if readOnly op then (old.map Session.recipe).getD []
          else (old.map Session.recipe).getD [] ++ [request]⟩,result.2)) := by
  simp [step,field,operation,notSnapshot,notRestore,bind,Except.bind,pure,Except.pure]

theorem mutation_step_frame (old : Option Session) (request raw : Json) (op : String)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (mutation : readOnly op = false) (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore")
    (next : Session) (receipt : Json) (accepted : step old request = .ok (next,receipt)) :
    transition (old.map Session.body) request = .ok (next.body,receipt) ∧
      next.recipe = (old.map Session.recipe).getD [] ++ [request] := by
  rw [operation_step old request raw op field operation notSnapshot notRestore] at accepted
  obtain ⟨result,ran,equal⟩ := ProgramRuntimeProofs.bind_success _ _ _ accepted
  rcases result with ⟨body,output⟩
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
  have action := replayAction_accepts (some old.body) request raw op field operation mutation
    notSnapshot notRestore next.body receipt ran
  change replay next.recipe = .ok next.body
  rw [recipe]
  exact replay_extend old.recipe old.body next.body request recorded action

theorem first_mutation_replays (next : Session) (request raw : Json) (op : String) (receipt : Json)
    (field : request.getObjVal? "op" = .ok raw) (operation : raw.getStr? = .ok op)
    (mutation : readOnly op = false) (notSnapshot : op ≠ "snapshot") (notRestore : op ≠ "restore")
    (accepted : step none request = .ok (next,receipt)) : Recorded next := by
  obtain ⟨ran,recipe⟩ := mutation_step_frame none request raw op field operation mutation
    notSnapshot notRestore next receipt accepted
  have action := replayAction_accepts none request raw op field operation mutation
    notSnapshot notRestore next.body receipt ran
  change replay next.recipe = .ok next.body
  rw [recipe]
  exact replay_single request next.body action

end IncrementalProgramRuntime
