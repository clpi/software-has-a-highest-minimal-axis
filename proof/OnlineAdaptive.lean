import AdaptiveFrontier
import IncrementalSystem
import OnlinePareto
import IncrementalSystemPolicy
import AdaptiveSequence

deriving instance DecidableEq for EvidenceArchive.State
instance {K V : Type} [DecidableEq K] [DecidableEq V] (evaluate : K → V) :
    DecidableEq (EvidenceArchive.Certified evaluate) :=
  inferInstanceAs (DecidableEq {state : EvidenceArchive.State K V // EvidenceArchive.Valid evaluate state})

deriving instance DecidableEq for OnlineSystems.Core

namespace OnlineAdaptive
open Lean OnlineSystems

structure Work where
  cacheProbes : Nat := 0
  coldRuns : Nat := 0
  repairRuns : Nat := 0
  problemComparisons : Nat := 0
  deltaMembershipTests : Nat := 0
  dependencyRowTests : Nat := 0
  pairChecks : Nat := 0
  rounds : Nat := 0
  extractionRuns : Nat := 0
  extractionRowTests : Nat := 0
  verificationRows : Nat := 0
  preparations : Nat := 0
  policies : Nat := 0
  cells : Nat := 0
  deriving DecidableEq, Repr

structure Explanation where
  problem : IncrementalSystem.Problem
  result : RefutationExtraction.Result
  exact : result = RefutationExtraction.extract problem.costMode problem.before problem.after

structure Extra where
  catalogue : List AdaptiveSystem.Candidate
  remaining : Nat
  granted : Nat
  current : Option IncrementalSystem.State := none
  comparisons : List IncrementalSystem.State := []
  explanations : List Explanation := []
  work : Work := {}
  prepared : Option AdaptiveFrontier.Prepared := none
  saved : Option AdaptiveFrontier.Selection := none
  planning : IncrementalSystemPolicy.Cache := {}
  rootVersion : Option (IncrementalPolicy.Ref planning.policies) := none
  scalar : Option IncrementalSystemPolicy.ScalarPrepared := none

structure Extended where
  core : OnlineSystems.Core
  extra : Extra

inductive Body where
  | legacy : OnlineSystems.Core → Body
  | adaptive : Extended → Body

def Body.core : Body → OnlineSystems.Core
  | .legacy core => core
  | .adaptive state => state.core

structure Session where
  body : Body
  recipe : List Json

def workJson (work : Work) : Json := Json.mkObj [
  ("cache_probes",toJson work.cacheProbes),("cold_runs",toJson work.coldRuns), ("repair_runs",toJson work.repairRuns),("problem_comparisons",toJson work.problemComparisons), ("delta_membership_tests",toJson work.deltaMembershipTests), ("dependency_row_tests",toJson work.dependencyRowTests),("pair_checks",toJson work.pairChecks), ("rounds",toJson work.rounds),("extraction_runs",toJson work.extractionRuns), ("extraction_row_tests",toJson work.extractionRowTests),("verification_rows",toJson work.verificationRows), ("preparations",toJson work.preparations),("policy_roots",toJson work.policies),("dominance_cells",toJson work.cells)]

def Work.subtract (a b : Work) : Work :=
  ⟨a.cacheProbes-b.cacheProbes,a.coldRuns-b.coldRuns,a.repairRuns-b.repairRuns, a.problemComparisons-b.problemComparisons,a.deltaMembershipTests-b.deltaMembershipTests, a.dependencyRowTests-b.dependencyRowTests,a.pairChecks-b.pairChecks,a.rounds-b.rounds, a.extractionRuns-b.extractionRuns,a.extractionRowTests-b.extractionRowTests, a.verificationRows-b.verificationRows,a.preparations-b.preparations,a.policies-b.policies,a.cells-b.cells⟩

def Work.addRepair (work : Work) (delta : IncrementalSystem.Work) : Work :=
  {work with problemComparisons := work.problemComparisons+delta.problemComparisons, deltaMembershipTests := work.deltaMembershipTests+delta.deltaMembershipTests, dependencyRowTests := work.dependencyRowTests+delta.dependencyRowTests, pairChecks := work.pairChecks+delta.pairChecks,rounds := work.rounds+delta.rounds}

def pairsJson (pairs : List FiniteSystem.Pair) : Json :=
  toJson (pairs.map fun pair => [pair.1,pair.2])

def problemJson (problem : IncrementalSystem.Problem) : Json := Json.mkObj [
  ("cost_mode",toJson problem.costMode),("before",modelJson problem.before),("after",modelJson problem.after)]

def comparisonJson (state : IncrementalSystem.State) : Json := Json.mkObj [
  ("problem",problemJson state.problem),("relation",pairsJson state.relation)]

def rowJson (row : SystemRefutation.WitnessRow) : Json := Json.mkObj [
  ("head",toJson [row.head.1,row.head.2]),("premises",pairsJson row.premises),("from_root",toJson row.fromRoot)]

def candidateJson (candidate : AdaptiveSystem.Candidate) : Json := Json.mkObj [
  ("model",modelJson candidate.model),("state",toJson candidate.node),("overhead",toJson candidate.overhead)]

def moveJson : AdaptiveSystem.Move → Json
  | none => Json.null
  | some edge => edgeJson edge

def actionJson (action : AdaptiveSystem.Action) : Json := Json.mkObj [
  ("route",toJson action.route),("move",moveJson action.move)]

def treeJson : Nat → AdaptiveFrontier.Tree AdaptiveSystem.Action AdaptiveSystem.Move → Json
  | 0, _ => Json.mkObj [("stop",toJson true)]
  | _+1, .stop => Json.mkObj [("stop",toJson true)]
  | n+1, .step action branches => Json.mkObj [("action",actionJson action), ("branches",toJson (branches.map (fun branch => Json.mkObj [
        ("outcome",moveJson branch.1),("tree",treeJson n branch.2)])))]

def preparedJson (prepared : AdaptiveFrontier.Prepared) : Json := Json.mkObj [
  ("horizon",toJson prepared.horizon),("policy_count",toJson prepared.trees.length), ("matrix_cells",toJson prepared.table.comparisons.length)]

def selectionJson (selected : AdaptiveFrontier.Selection) : Json := Json.mkObj [
  ("remaining_horizon",toJson selected.horizon),("original_point",OnlinePareto.pointJson selected.entry), ("tree",treeJson selected.horizon selected.tree)]

def extraJson (extra : Extra) (old : Work := {}) : Json := Json.mkObj [
  ("catalogue",toJson (extra.catalogue.map candidateJson)), ("migration_budget_remaining",toJson extra.remaining),("migration_budget_granted",toJson extra.granted), ("current_comparison",match extra.current with | none => Json.null | some state => comparisonJson state), ("comparison_archive_entries",toJson extra.comparisons.length), ("explanation_archive_entries",toJson extra.explanations.length), ("prepared",match extra.prepared with | none => Json.null | some prepared => preparedJson prepared), ("saved",match extra.saved with | none => Json.null | some saved => selectionJson saved), ("cumulative_work",workJson extra.work),("new_work",workJson (extra.work.subtract old))]

def observe (state : Extended) (old : Option Extended := none) (fields : List (String × Json) := []) : Json :=
  OnlineSystems.observe state.core (old.map Extended.core)
    (("adaptive",extraJson state.extra ((old.map (fun old => old.extra.work)).getD {})) :: fields)

def invalidate (extra : Extra) : Extra :=
  {extra with prepared := none,saved := none,scalar := none,rootVersion := none}

def decodeCatalogue (context : Context) (raw : Json) : Except String (List AdaptiveSystem.Candidate) :=
  (do (← raw.getArr?).toList.mapM fun value => do
    OnlineHma.keys value ["model","state","overhead"]
    let model ← decodeModel context (← value.getObjVal? "model")
    let node ← (← value.getObjVal? "state").getNat?
    if node ≥ model.observations.length then throw "migration state outside model"
    let overhead ← vector context.metrics.length (← value.getObjVal? "overhead")
    pure ⟨model,node,overhead⟩)

def decodeProblem (context : Context) (request : Json) : Except String IncrementalSystem.Problem := do
  let before ← decodeModel context (← request.getObjVal? "before")
  let after ← decodeModel context (← request.getObjVal? "after")
  let mode ← (← request.getObjVal? "cost_mode").getBool?
  return ⟨mode,before,after⟩

def lookupComparison (problem : IncrementalSystem.Problem) :
    List IncrementalSystem.State → Option IncrementalSystem.State × Nat
  | [] => (none,0)
  | state :: rest =>
      if state.problem = problem then (some state,1)
      else let later := lookupComparison problem rest; (later.1,later.2+1)

def resolveComparison (extra : Extra) (problem : IncrementalSystem.Problem) :
    Except String (Extra × List FiniteSystem.Pair × List FiniteSystem.Pair × Bool) := do
  let found := lookupComparison problem extra.comparisons
  let work := {extra.work with cacheProbes := extra.work.cacheProbes+found.2}
  match found.1 with
  | some state =>
      return ({extra with current := some state,work := work},[],problem.carrier,true)
  | none =>
      let update ← match extra.current with
        | none => match IncrementalSystem.coldChecked problem with
          | none => throw "invalid comparison problem"
          | some update => pure update
        | some previous => match IncrementalSystem.repairChecked previous problem with
          | none => throw "invalid comparison problem"
          | some update => pure update
      let work := work.addRepair update.work
      let work := if extra.current.isSome then {work with repairRuns := work.repairRuns+1}
        else {work with coldRuns := work.coldRuns+1}
      return ({extra with current := some update.state,comparisons := extra.comparisons ++ [update.state], work := work},update.affected,update.retained,false)

def resolveExplanation (extra : Extra) (problem : IncrementalSystem.Problem) : Extra × Explanation × Bool :=
  match extra.explanations.find? (fun saved => saved.problem == problem) with
  | some saved => (extra,saved,true)
  | none =>
      let result := RefutationExtraction.extract problem.costMode problem.before problem.after
      let saved : Explanation := ⟨problem,result,rfl⟩
      ({extra with explanations := extra.explanations ++ [saved], work := {extra.work with extractionRuns := extra.work.extractionRuns+1, extractionRowTests := extra.work.extractionRowTests+result.rowTests}},saved,false)

def preparedCurrent (state : Extended) (prepared : AdaptiveFrontier.Prepared) : Bool :=
  decide (prepared.providers = state.extra.catalogue ∧ prepared.state.core = state.core ∧
    prepared.state.remaining = state.extra.remaining ∧ prepared.horizon = state.core.horizon)

def selectionCurrent (state : Extended) (selected : AdaptiveFrontier.Selection) : Bool :=
  decide (selected.providers = state.extra.catalogue ∧ selected.state.core = state.core ∧
    selected.state.remaining = state.extra.remaining ∧ selected.horizon = state.core.horizon)

def scalarCurrent (state : Extended) (prepared : IncrementalSystemPolicy.ScalarPrepared) : Bool :=
  decide (prepared.providers = state.extra.catalogue ∧ prepared.weights = state.core.weights ∧
    prepared.state.core = state.core ∧ prepared.state.remaining = state.extra.remaining ∧
    prepared.horizon = state.core.horizon)

def planningRepairJson (cache : IncrementalSystemPolicy.Cache) (version : Nat)
    (reused current : Bool) (policy : IncrementalPolicy.Work)
    (dominance : IncrementalDominance.Work := {}) : Json := Json.mkObj [
  ("root_reused",toJson reused),("current_prepared_reused",toJson current),
  ("policy_archive_entries",toJson cache.policies.size),
  ("dominance_archive_entries",toJson cache.dominance.length),("root_version",toJson version),
  ("policy_work",Json.mkObj [("probes",toJson policy.probes),("local_checks",toJson policy.localChecks),
    ("reused",toJson policy.reused),("recomputed",toJson policy.recomputed),
    ("produced_policies",toJson policy.producedPolicies)]),
  ("dominance_work",Json.mkObj [("probes",toJson dominance.probes),
    ("reused",toJson dominance.reused),("computed",toJson dominance.computed)])]

def installFrontier (old : Extended) (prepared : AdaptiveFrontier.Prepared)
    (cache : IncrementalSystemPolicy.Cache) (root : IncrementalPolicy.Ref cache.policies)
    (policyWork : IncrementalPolicy.Work) (dominanceWork : IncrementalDominance.Work)
    (current : Bool) : Extended × Json :=
  let next : Extended := ⟨AdaptiveSequence.core 1 old.core,
    {old.extra with
      prepared := some prepared
      saved := none
      scalar := none
      planning := cache
      rootVersion := some root
      work := {old.extra.work with
        preparations := old.extra.work.preparations+1
        policies := old.extra.work.policies+prepared.trees.length
        cells := old.extra.work.cells+prepared.table.comparisons.length}}⟩
  (next,observe next (some old) [("planning_repair",planningRepairJson cache root.index
    (decide (root.index < old.extra.planning.policies.size)) current policyWork dominanceWork)])

def prepareFrontier (old : Extended) : Except String (Extended × Json) := do
  if let some prepared := old.extra.prepared then
    if let some root := old.extra.rootVersion then
      if preparedCurrent old prepared then
        return installFrontier old (AdaptiveSequence.advancePrepared 1 prepared)
          old.extra.planning root {} {} true
  let core := AdaptiveSequence.core 1 old.core
  let state ← AdaptiveSystem.pack core old.extra.remaining
  let repaired := IncrementalSystemPolicy.prepare old.extra.catalogue core.horizon state old.extra.planning
  return installFrontier old repaired.prepared repaired.cache
    ⟨repaired.version,repaired.versionBounded⟩ repaired.policyWork repaired.dominanceWork false

def installScalar (old : Extended) (prepared : IncrementalSystemPolicy.ScalarPrepared)
    (cache : IncrementalSystemPolicy.Cache) (root : IncrementalPolicy.Ref cache.policies)
    (policyWork : IncrementalPolicy.Work) (current : Bool) : Extended × Json :=
  let next : Extended := ⟨AdaptiveSequence.core 1 old.core,
    {old.extra with
      prepared := none
      saved := none
      scalar := some prepared
      planning := cache
      rootVersion := some root
      work := {old.extra.work with
        preparations := old.extra.work.preparations+1
        policies := old.extra.work.policies+prepared.samples.length}}⟩
  (next,observe next (some old) [("planning_repair",planningRepairJson cache root.index
    (decide (root.index < old.extra.planning.policies.size)) current policyWork)])

def prepareScalar (old : Extended) : Except String (Extended × Json) := do
  if let some prepared := old.extra.scalar then
    if let some root := old.extra.rootVersion then
      if scalarCurrent old prepared then
        return installScalar old (AdaptiveSequence.advanceScalar 1 prepared)
          old.extra.planning root {} true
  let core := AdaptiveSequence.core 1 old.core
  let state ← AdaptiveSystem.pack core old.extra.remaining
  let repaired := IncrementalSystemPolicy.prepareScalar old.extra.catalogue core.weights core.horizon state old.extra.planning
  return installScalar old repaired.prepared repaired.cache
    ⟨repaired.version,repaired.versionBounded⟩ repaired.policyWork false

def frontierJson (prepared : AdaptiveFrontier.Prepared) (preference : ParetoAspiration.Preference) : Json :=
  let selected := AdaptiveFrontier.selectPrepared prepared preference
  Json.mkObj [("points",toJson ((AdaptiveFrontier.preparedFrontier prepared).map OnlinePareto.pointJson)), ("selected",match selected with | none => Json.null | some choice => OnlinePareto.pointJson choice.entry), ("tree",match selected with | none => Json.null | some choice => treeJson choice.horizon choice.tree), ("preference",OnlinePareto.preferenceJson preference), ("profile_scope",toJson "coordinatewise worst final declared resources over every admitted outcome")]

def selectedOutcome (selected : AdaptiveFrontier.Selection) (index : Nat) : Except String AdaptiveSystem.Move := do
  match selected.tree with
  | .stop => throw "selected policy is complete"
  | .step action _ =>
    let some outcome := (AdaptiveSystem.outcomes selected.providers selected.state action)[index]?
      | throw "outcome outside selected action"
    return outcome

def continueSelected (state : Extended) (selected : AdaptiveFrontier.Selection) (index : Nat) :
    Except String (Extended × Json) := do
  if !selectionCurrent state selected then throw "stale retained policy source"
  let outcome ← selectedOutcome selected index
  let continued ← AdaptiveFrontier.continueChecked selected outcome
  let next : Extended := ⟨continued.state.core,{invalidate state.extra with
    remaining := continued.state.remaining
    saved := some continued}⟩
  return (next,observe next (some state) [("continued_outcome",moveJson outcome), ("original_point",OnlinePareto.pointJson selected.entry)])

def extendedTransition (old : Extended) (request : Json) : Except String (Extended × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  checkClock old.core request
  if op = "adapt" then throw "migration budget has already been granted"
  else if op = "catalogue" then
    OnlineHma.keys request ["op","seq","epoch","catalogue"]
    let catalogue ← decodeCatalogue old.core.context (← request.getObjVal? "catalogue")
    let next : Extended := ⟨{old.core with nextSeq := old.core.nextSeq+1}, {invalidate old.extra with catalogue := catalogue}⟩
    return (next,observe next (some old))
  else if op = "comparison_start" || op = "comparison_edit" then
    OnlineHma.keys request ["op","seq","epoch","before","after","cost_mode"]
    if op = "comparison_edit" && old.extra.current.isNone then throw "comparison edit needs a prior problem"
    let problem ← decodeProblem old.core.context request
    let (extra,affected,retained,hit) ← resolveComparison old.extra problem
    let next : Extended := ⟨{old.core with nextSeq := old.core.nextSeq+1},invalidate extra⟩
    return (next,observe next (some old) [("repair",Json.mkObj [
      ("cache_hit",toJson hit),("affected",pairsJson affected),("retained",pairsJson retained)])])
  else if op = "explain" then
    OnlineHma.keys request ["op","seq","epoch","pair"]
    let values ← vector 2 (← request.getObjVal? "pair")
    let pair := (values[0]?.getD 0,values[1]?.getD 0)
    let some current := old.extra.current | throw "explanation needs a comparison"
    if !current.problem.carrier.contains pair then throw "pair outside comparison carrier"
    let (extra,saved,hit) := resolveExplanation old.extra current.problem
    let accepted := current.relation.contains pair
    let verified := SystemRefutation.verify current.problem.costMode current.problem.before current.problem.after saved.result.rows pair
    if accepted == verified then throw "generated witness disagrees with proved relation"
    let extra := {invalidate extra with work := {extra.work with verificationRows := extra.work.verificationRows+saved.result.rows.length}}
    let next : Extended := ⟨{old.core with nextSeq := old.core.nextSeq+1},extra⟩
    return (next,observe next (some old) [("explanation",Json.mkObj [
      ("pair",toJson values),("accepted",toJson accepted),("verified_rejection",toJson verified), ("cache_hit",toJson hit),("rows",toJson (saved.result.rows.map rowJson)), ("known",pairsJson saved.result.known)])])
  else if op = "joint_plan" || op = "joint_tick" then
    OnlineHma.keys request (if op = "joint_plan" then ["op","seq","epoch"] else ["op","seq","epoch","outcome"])
    if old.core.horizon = 0 then throw "zero remaining planning horizon"
    let state ← AdaptiveSystem.pack old.core old.extra.remaining
    let cached := old.extra.scalar.bind (fun prepared =>
      if scalarCurrent old prepared then IncrementalSystemPolicy.queryScalar prepared else none)
    let action := match cached with
      | some sample => (AdaptiveFrontier.rootAction sample.tree).getD default
      | none => AdaptiveSystem.choose old.extra.catalogue old.core.weights (old.core.horizon-1) state
    let value := match cached with
      | some sample => IncrementalSystemPolicy.scalarScore sample
      | none => AdaptiveSystem.value old.extra.catalogue old.core.weights old.core.horizon state
    let outcomes := AdaptiveSystem.outcomes old.extra.catalogue state action
    let policy := Json.mkObj [("action",actionJson action),("outcomes",toJson (outcomes.map moveJson)), ("worst_final_value",toJson value)]
    if op = "joint_plan" then return (old,observe old (some old) [("joint_policy",policy)])
    let index ← (← request.getObjVal? "outcome").getNat?
    let some outcome := outcomes[index]? | throw "outcome outside selected action"
    let successor ← AdaptiveSystem.commit old.extra.catalogue state action outcome
    let next : Extended := ⟨successor.core,{invalidate old.extra with remaining := successor.remaining}⟩
    return (next,observe next (some old) [("joint_policy",policy),("committed_outcome",moveJson outcome)])
  else if op = "frontier_prepare" then
    OnlineHma.keys request ["op","seq","epoch"]
    prepareFrontier old
  else if op = "scalar_prepare" then
    OnlineHma.keys request ["op","seq","epoch"]
    prepareScalar old
  else if op = "joint_frontier" || op = "joint_frontier_tick" then
    OnlineHma.keys request (if op = "joint_frontier" then ["op","seq","epoch","preference"]
      else ["op","seq","epoch","preference","outcome"])
    let some prepared := old.extra.prepared | throw "frontier has not been prepared"
    if !preparedCurrent old prepared then throw "stale prepared frontier source"
    let preference ← OnlinePareto.decodePreference old.core.context.metrics.length (← request.getObjVal? "preference")
    let fields := frontierJson prepared preference
    if op = "joint_frontier" then return (old,observe old (some old) [("joint_frontier",fields)])
    let some selected := AdaptiveFrontier.selectPrepared prepared preference | throw "no selected policy"
    let index ← (← request.getObjVal? "outcome").getNat?
    let (next,_) ← continueSelected old selected index
    return (next,observe next (some old) [("joint_frontier",fields),("original_point",OnlinePareto.pointJson selected.entry)])
  else if op = "joint_continue" then
    OnlineHma.keys request ["op","seq","epoch","outcome"]
    let some selected := old.extra.saved | throw "no retained policy"
    let index ← (← request.getObjVal? "outcome").getNat?
    continueSelected old selected index
  else
    if op = "migrate" && old.extra.remaining = 0 then throw "total migration budget exhausted"
    let (core,wire) ← OnlineSystems.transition (some old.core) request
    let extra := if OnlineSystems.readOnly op then old.extra else invalidate old.extra
    let extra := if op = "migrate" then {extra with remaining := extra.remaining-1} else extra
    let next : Extended := ⟨core,extra⟩
    let fields ← wire.getObj?
    return (next,Json.mkObj ((fields.fold (fun acc key value => acc ++ [(key,value)]) []) ++ [("adaptive",extraJson extra old.extra.work)]))

def readOnly (op : String) : Bool :=
  OnlineSystems.readOnly op || op = "joint_plan" || op = "joint_frontier"

def transition (old : Option Body) (request : Json) : Except String (Body × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  match old with
  | some (.adaptive state) =>
      let (next,wire) ← extendedTransition state request
      return (.adaptive next,wire)
  | _ =>
      if op = "adapt" then
        OnlineHma.keys request ["op","seq","epoch","catalogue","migration_budget"]
        let some body := old | throw "systems session not started"
        let core := body.core
        checkClock core request
        let catalogue ← decodeCatalogue core.context (← request.getObjVal? "catalogue")
        let budget ← (← request.getObjVal? "migration_budget").getNat?
        let next : Extended := ⟨{core with nextSeq := core.nextSeq+1},{catalogue := catalogue,remaining := budget,granted := budget}⟩
        return (.adaptive next,observe next)
      else
        let (core,wire) ← OnlineSystems.transition (old.map Body.core) request
        return (.legacy core,wire)

def replay (recipe : List Json) : Except String Body := do
  let current ← recipe.foldlM (fun current request => do
    let op ← (← request.getObjVal? "op").getStr?
    if readOnly op || op = "snapshot" || op = "restore" then throw "non-mutating or nested replay entry"
    let next ← transition current request
    return some next.1) none
  let some body := current | throw "empty reconstruction recipe"
  return body

def step (old : Option Session) (request : Json) : Except String (Session × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "restore" then
    OnlineHma.keys request ["op","snapshot"]
    if old.isSome then throw "restore requires a fresh systems session"
    let raw ← request.getObjVal? "snapshot"
    OnlineHma.keys raw ["schema","recipe"]
    let schema ← (← raw.getObjVal? "schema").getNat?
    if schema = 1 then
      let (legacy,wire) ← OnlineSystems.step none request
      return (⟨.legacy legacy.core,legacy.recipe⟩,wire)
    if schema != 3 then throw "unknown systems snapshot schema"
    let recipe := (← (← raw.getObjVal? "recipe").getArr?).toList
    let body ← replay recipe
    let .adaptive state := body | throw "adaptive snapshot has no adaptive state"
    return (⟨body,recipe⟩,observe state (some state) [("restored",toJson true), ("replayed_requests",toJson recipe.length),("replay_work",workJson state.extra.work)])
  else if op = "snapshot" then
    OnlineHma.keys request ["op","seq","epoch"]
    let some old := old | throw "systems session not started"
    match old.body with
    | .legacy core =>
        let (legacy,wire) ← OnlineSystems.step (some ⟨core,old.recipe⟩) request
        return (⟨.legacy legacy.core,legacy.recipe⟩,wire)
    | .adaptive state =>
        checkClock state.core request
        return (old,observe state (some state) [("snapshot",Json.mkObj [
          ("schema",toJson (3 : Nat)),("recipe",toJson old.recipe)])])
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

end OnlineAdaptive
