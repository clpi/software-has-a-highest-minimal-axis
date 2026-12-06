import FiniteSystem
import AutomataControl
import SystemWorkloads
import PortfolioSynthesis
import OnlineCircuit

namespace OnlineSystems

open Lean SystemSemantics

structure Metric where
  name : String
  unit : String
  peak : Bool
  deriving DecidableEq, Repr

structure Context where
  scope : String
  labels : List String
  actors : List String
  metrics : List Metric
  deriving DecidableEq, Repr

def Context.modes (context : Context) : List Accumulation :=
  context.metrics.map (fun m => if m.peak then .peak else .additive)

structure Key where
  context : Context
  costMode : Bool
  before : FiniteSystem.Model
  after : FiniteSystem.Model
  deriving DecidableEq, Repr

def evaluateKey (key : Key) : FiniteSystem.Run :=
  FiniteSystem.evaluate key.costMode key.before key.after

abbrev Archive := EvidenceArchive.Certified evaluateKey

structure WorkloadKey where
  context : Context
  model : FiniteSystem.Model
  initial : Nat
  word : List Nat
  deriving DecidableEq, Repr

def evaluateWorkload (key : WorkloadKey) : SystemWorkloads.Work :=
  SystemWorkloads.walk key.context.modes key.model key.word [⟨key.initial,[]⟩]

abbrev WorkloadArchive := EvidenceArchive.Certified evaluateWorkload

structure Core where
  context : Context
  baseline : FiniteSystem.Model
  active : FiniteSystem.Model
  referenceNode : Nat
  node : Nat
  referenceCost : List Nat
  actualCost : List Nat
  word : List Nat
  moves : Nat
  migrations : Nat
  archive : Archive
  queries : Nat
  evaluations : Nat
  pairChecks : Nat
  horizon : Nat
  weights : List Nat
  nextSeq : Nat
  epoch : Nat
  workloads : WorkloadArchive := ⟨EvidenceArchive.empty,EvidenceArchive.empty_valid evaluateWorkload⟩
  workloadQueries : Nat := 0
  workloadEvaluations : Nat := 0
  inspectedEdges : Nat := 0
  producedTransitions : Nat := 0
  portfolioArchive : ParetoCircuit.Archive := ParetoCircuit.emptyArchive
  portfolioWork : ParetoCircuit.Work := {}

structure Session where
  core : Core
  recipe : List Json

def metricJson (metric : Metric) : Json := Json.mkObj [
  ("name",toJson metric.name),("unit",toJson metric.unit),("peak",toJson metric.peak)]

def contextJson (context : Context) : Json := Json.mkObj [
  ("scope",toJson context.scope),("labels",toJson context.labels),("actors",toJson context.actors),
  ("metrics",toJson (context.metrics.map metricJson))]

def decodeContext (value : Json) : Except String Context := do
  OnlineHma.keys value ["scope","labels","actors","metrics"]
  let scope ← (← value.getObjVal? "scope").getStr?
  let labels ← (← (← value.getObjVal? "labels").getArr?).toList.mapM Json.getStr?
  let actors ← (← (← value.getObjVal? "actors").getArr?).toList.mapM Json.getStr?
  let metrics ← (← (← value.getObjVal? "metrics").getArr?).toList.mapM (fun value => do
    OnlineHma.keys value ["name","unit","peak"]
    return (⟨(← (← value.getObjVal? "name").getStr?),
      (← (← value.getObjVal? "unit").getStr?),
      (← (← value.getObjVal? "peak").getBool?)⟩ : Metric))
  if scope.isEmpty || actors.isEmpty then throw "scope and actors must be nonempty"
  if !(labels.Nodup && actors.Nodup && (metrics.map Metric.name).Nodup) then
    throw "duplicate semantic names"
  if labels.any String.isEmpty || actors.any String.isEmpty ||
      metrics.any (fun m => m.name.isEmpty || m.unit.isEmpty) then throw "empty semantic name or unit"
  return ⟨scope,labels,actors,metrics⟩

def naturals (value : Json) : Except String (List Nat) :=
  value.getArr? >>= fun values => values.toList.mapM Json.getNat?

def vector (dimensions : Nat) (value : Json) : Except String (List Nat) := do
  let values ← naturals value
  if values.length != dimensions then throw "wrong resource dimensions"
  return values

def edgeJson (edge : FiniteSystem.Edge) : Json := Json.mkObj [
  ("source",toJson edge.source),("label",toJson edge.label),
  ("cost",toJson edge.cost),("target",toJson edge.target)]

def modelJson (model : FiniteSystem.Model) : Json := Json.mkObj [
  ("observations",toJson model.observations),("owners",toJson model.owners),
  ("edges",toJson (model.edges.map edgeJson))]

def decodeModel (context : Context) (value : Json) : Except String FiniteSystem.Model := do
  OnlineHma.keys value ["observations","owners","edges"]
  let observations ← naturals (← value.getObjVal? "observations")
  let owners ← naturals (← value.getObjVal? "owners")
  let edges ← (← (← value.getObjVal? "edges").getArr?).toList.mapM (fun value => do
    OnlineHma.keys value ["source","label","cost","target"]
    return (⟨(← (← value.getObjVal? "source").getNat?),
      (← (← value.getObjVal? "label").getNat?),
      (← vector context.metrics.length (← value.getObjVal? "cost")),
      (← (← value.getObjVal? "target").getNat?)⟩ : FiniteSystem.Edge))
  let model : FiniteSystem.Model := ⟨observations,owners,edges⟩
  if !FiniteSystem.validInput model then throw "invalid finite-system state or endpoint"
  if owners.any (fun owner => owner ≥ context.actors.length) then throw "owner outside actor schema"
  if edges.any (fun edge => edge.label ≥ context.labels.length) then throw "label outside alphabet"
  if !edges.Nodup then throw "duplicate edge record"
  return model

def runJson (result : FiniteSystem.Run) : Json := Json.mkObj [
  ("relation",toJson (result.relation.map (fun pair => [pair.1,pair.2]))),
  ("rounds",toJson result.rounds),("pair_checks",toJson result.pairChecks)]

def keyJson (key : Key) : Json := Json.mkObj [
  ("context",contextJson key.context),("cost_mode",toJson key.costMode),
  ("before",modelJson key.before),("after",modelJson key.after)]

def archiveJson (archive : Archive) : Json :=
  toJson (archive.val.entries.map (fun entry =>
    Json.mkObj [("key",keyJson entry.1),("value",runJson entry.2)]))

def resolve (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) :
    Core × FiniteSystem.Run :=
  let next := EvidenceArchive.demand evaluateKey core.archive ⟨core.context,costMode,before,after⟩
  ({core with archive := next.1, queries := core.queries + 1, evaluations := core.evaluations + next.2.2, pairChecks := core.pairChecks + next.2.2 * next.2.1.pairChecks},next.2.1)

def resolveWorkload (core : Core) (model : FiniteSystem.Model) (initial : Nat) (word : List Nat) :
    Core × SystemWorkloads.Work :=
  let next := EvidenceArchive.demand evaluateWorkload core.workloads ⟨core.context,model,initial,word⟩
  ({core with workloads := next.1, workloadQueries := core.workloadQueries+1, workloadEvaluations := core.workloadEvaluations+next.2.2, inspectedEdges := core.inspectedEdges+next.2.2*next.2.1.inspectedEdges, producedTransitions := core.producedTransitions+next.2.2*next.2.1.transitions},next.2.1)

def workloadJson (dimensions : Nat) (work : SystemWorkloads.Work) : Json :=
  Json.mkObj [("uniformly_enabled",toJson work.enabled),
    ("executions",toJson (work.executions.map (fun e => Json.mkObj [("state",toJson e.state),("cost",toJson e.cost)]))),
    ("profile",if work.enabled then toJson (SystemWorkloads.envelope dimensions work.executions) else Json.null),
    ("inspected_edges",toJson work.inspectedEdges),("produced_transitions",toJson work.transitions)]

def pad (core : Core) (cost : List Nat) : List Nat :=
  (List.range core.context.metrics.length).map (ListCost.read cost)

def observe (core : Core) (old : Option Core := none) (extra : List (String × Json) := []) : Json :=
  let queries := old.map Core.queries |>.getD 0
  let evaluations := old.map Core.evaluations |>.getD 0
  let pairChecks := old.map Core.pairChecks |>.getD 0
  Json.mkObj ([
    ("next_seq",toJson core.nextSeq),("epoch",toJson core.epoch),
    ("context",contextJson core.context),("model",modelJson core.active),
    ("baseline",modelJson core.baseline),("state",toJson core.node),
    ("reference_state",toJson core.referenceNode),
    ("observation",toJson (core.active.observations[core.node]?.getD 0)),
    ("owner",toJson (core.active.owners[core.node]?.getD 0)),
    ("actual_cost",toJson (pad core core.actualCost)),
    ("reference_cost",toJson (pad core core.referenceCost)),
    ("word",toJson core.word),("moves",toJson core.moves),("migrations",toJson core.migrations),
    ("horizon",toJson core.horizon),("weights",toJson core.weights),
    ("archive_entries",toJson core.archive.val.entries.length),
    ("queries",toJson (core.queries - queries)),
    ("new_evaluations",toJson (core.evaluations - evaluations)),
    ("pair_checks",toJson (core.pairChecks - pairChecks)),
    ("cumulative_queries",toJson core.queries),("cumulative_evaluations",toJson core.evaluations),
    ("cumulative_pair_checks",toJson core.pairChecks),
    ("workload_archive_entries",toJson core.workloads.val.entries.length),
    ("workload_queries",toJson (core.workloadQueries-(old.map Core.workloadQueries).getD 0)),
    ("new_workload_evaluations",toJson (core.workloadEvaluations-(old.map Core.workloadEvaluations).getD 0)),
    ("inspected_edges",toJson (core.inspectedEdges-(old.map Core.inspectedEdges).getD 0)),
    ("produced_transitions",toJson (core.producedTransitions-(old.map Core.producedTransitions).getD 0)),
    ("cumulative_workload_queries",toJson core.workloadQueries),
    ("cumulative_workload_evaluations",toJson core.workloadEvaluations),
    ("cumulative_inspected_edges",toJson core.inspectedEdges),
    ("cumulative_produced_transitions",toJson core.producedTransitions),
    ("portfolio_archive_entries",toJson core.portfolioArchive.val.entries.length),
    ("cumulative_portfolio_work",OnlineCircuit.workJson core.portfolioWork),
    ("cost_scope",toJson "declared resource charges of interpreted transitions and accepted migration overhead"),
    ("checker_scope",toJson "greatest observation-and-owner-preserving two-way local relation; all finite trace lengths")
  ] ++ extra)

def checkClock (core : Core) (request : Json) : Except String Unit := do
  let seq ← (← request.getObjVal? "seq").getNat?
  let epoch ← (← request.getObjVal? "epoch").getNat?
  if seq != core.nextSeq || epoch != core.epoch then throw "stale systems sequence or epoch"

def perform (core : Core) (edge : FiniteSystem.Edge) : Except String (Core × Json) := do
  if edge.source != core.node || !core.active.edges.contains edge then
    throw "transition is not enabled at current state"
  let (core,result) := resolve core true core.baseline core.active
  if !result.relation.contains (core.referenceNode,core.node) then
    throw "current implementation lost its reference correspondence"
  let some (witness,index) := core.baseline.edges.zipIdx.find? (fun (candidate,_) =>
    candidate.source == core.referenceNode && candidate.label == edge.label &&
    FiniteSystem.costLE edge.cost candidate.cost &&
    result.relation.contains (candidate.target,edge.target))
    | throw "reference transition witness unavailable"
  let actual := (listMixed core.context.modes).compose core.actualCost edge.cost
  let reference := (listMixed core.context.modes).compose core.referenceCost witness.cost
  if !FiniteSystem.costLE actual reference then throw "cumulative cost exceeds reference execution"
  let next := {core with node := edge.target, referenceNode := witness.target, actualCost := actual, referenceCost := reference, word := core.word ++ [edge.label], moves := core.moves + 1}
  return (next, Json.mkObj [("edge",edgeJson edge),("reference_edge",toJson index),
    ("reference_charge",toJson witness.cost),("measured_charge",toJson edge.cost)])

def migrate (old : Core) (model : FiniteSystem.Model) (node : Nat) (overhead : List Nat) :
    Except String (Core × Json) := do
  if !FiniteSystem.validInput model then throw "invalid migration model"
  if node ≥ model.observations.length then throw "migration state outside model"
  let (core,localProof) := resolve old true old.active model
  if !localProof.relation.contains (old.node,node) then
    throw "migration lacks cost-improving current-state correspondence"
  let (core,referenceProof) := resolve core true old.baseline model
  if !referenceProof.relation.contains (old.referenceNode,node) then
    throw "migration lacks reference-state correspondence"
  let actual := (listMixed old.context.modes).compose old.actualCost overhead
  if !FiniteSystem.costLE actual old.referenceCost then
    throw "migration overhead exceeds accumulated resource savings"
  let core := {core with active := model, node := node, actualCost := actual, migrations := old.migrations + 1, nextSeq := old.nextSeq + 1, epoch := old.epoch + 1}
  return (core,observe core (some old) [("migration_overhead",toJson overhead),
    ("state_correspondence",toJson [old.node,node])])

structure Capability where
  id : Nat
  contract : FiniteSystem.Model
  initial : Nat
  word : List Nat

def integers (dimensions : Nat) (value : Json) : Except String (List Int) := do
  let values ← (← value.getArr?).toList.mapM Json.getInt?
  if values.length != dimensions then throw "wrong objective dimensions"
  return values

def offerJson (offer : CapabilityPortfolio.Offer) : Json := Json.mkObj [
  ("provider",toJson offer.provider),("implementation",toJson offer.implementation),
  ("capability",toJson offer.capability),("boundary",OnlineCircuit.boundaryJson offer.boundary),
  ("profile",toJson offer.profile)]

def planJson (peaks : List Bool) (request : CapabilityPortfolio.Request)
    (plan : CapabilityPortfolio.Plan) : Json :=
  let route := match plan.route with
    | .direct provider => Json.mkObj [("kind",toJson "direct"),("provider",toJson provider)]
    | .hybrid => Json.mkObj [("kind",toJson "hybrid")]
  Json.mkObj [("route",route),("choices",toJson (plan.choices.map offerJson)),
    ("profile",toJson (CapabilityPortfolio.mixedProfile peaks request plan)),
    ("dispatches",toJson (CapabilityPortfolio.charges plan).1),
    ("switches",toJson (CapabilityPortfolio.charges plan).2),
    ("bindings",OnlineCircuit.boundaryJson (CapabilityPortfolio.bindings plan.choices)),
    ("events",toJson (CapabilityPortfolio.events request plan))]

def portfolio (old : Core) (request : Json) : Except String (Core × Json) := do
  OnlineHma.keys request ["op","seq","epoch","capabilities","offers","request","preference"]
  let capabilities ← (← (← request.getObjVal? "capabilities").getArr?).toList.mapM (fun raw => do
    OnlineHma.keys raw ["id","contract","state","word"]
    let id ← (← raw.getObjVal? "id").getNat?
    let contract ← decodeModel old.context (← raw.getObjVal? "contract")
    let initial ← (← raw.getObjVal? "state").getNat?
    if initial ≥ contract.observations.length then throw "capability state outside contract"
    let word ← naturals (← raw.getObjVal? "word")
    if word.any (fun label => label ≥ old.context.labels.length) then throw "capability word outside alphabet"
    return (⟨id,contract,initial,word⟩ : Capability))
  if !(capabilities.map Capability.id).Nodup then throw "duplicate capability identity"
  let raw ← request.getObjVal? "request"
  OnlineHma.keys raw ["capabilities","dispatch","switching","budget"]
  let requested ← naturals (← raw.getObjVal? "capabilities")
  if requested.any (fun id => !capabilities.any (fun capability => capability.id == id)) then
    throw "requested capability has no contract"
  let dimensions := old.context.metrics.length
  let dispatch ← integers dimensions (← raw.getObjVal? "dispatch")
  let switching ← integers dimensions (← raw.getObjVal? "switching")
  let budget ← match ← raw.getObjVal? "budget" with
    | .null => pure none
    | value => do pure (some (← integers dimensions value))
  let query : CapabilityPortfolio.Request := ⟨dimensions,requested,dispatch,switching,budget⟩
  if !CapabilityPortfolio.validRequest query then throw "invalid portfolio fee or budget schema"
  let preference ← OnlinePareto.decodePreference dimensions (← request.getObjVal? "preference")
  let core ← capabilities.foldlM (fun core capability => do
    let (core,measurement) := resolveWorkload core capability.contract capability.initial capability.word
    if !measurement.enabled then throw "capability word is not uniformly enabled by its contract"
    return core) old
  let rawOffers := (← (← request.getObjVal? "offers").getArr?).toList
  let result ← rawOffers.foldlM (fun (core,catalogue,verdicts,identities) raw => do
    OnlineHma.keys raw ["provider","implementation","capability","boundary","model","state"]
    let provider ← (← raw.getObjVal? "provider").getNat?
    let implementation ← (← raw.getObjVal? "implementation").getNat?
    let id ← (← raw.getObjVal? "capability").getNat?
    let identity := (provider,implementation,id)
    if identities.contains identity then throw "duplicate provider implementation capability identity"
    let some capability := capabilities.find? (fun capability => capability.id == id)
      | throw "offer capability has no contract"
    let boundary ← OnlineCircuit.boundary (← raw.getObjVal? "boundary")
    let model ← decodeModel old.context (← raw.getObjVal? "model")
    let initial ← (← raw.getObjVal? "state").getNat?
    if initial ≥ model.observations.length then throw "offer state outside model"
    let (core,certificate) := resolve core false capability.contract model
    let admitted := certificate.relation.contains (capability.initial,initial)
    let fields := [("provider",toJson provider),("implementation",toJson implementation),("capability",toJson id)]
    if !admitted then
      return (core,catalogue,verdicts ++ [Json.mkObj (fields ++ [("qualified",toJson false),("reason",toJson "no observation-and-owner-preserving bisimulation")])],identity :: identities)
    let (core,measurement) := resolveWorkload core model initial capability.word
    if !measurement.enabled then throw "qualified provider lost a uniformly enabled workload"
    let profile := (SystemWorkloads.envelope dimensions measurement.executions).map Int.ofNat
    let offer : CapabilityPortfolio.Offer := ⟨provider,implementation,id,boundary,profile⟩
    return (core,catalogue ++ [offer],verdicts ++ [Json.mkObj (fields ++ [
      ("qualified",toJson true),("measurement",workloadJson dimensions measurement),
      ("offer",offerJson offer)])],identity :: identities))
      (core,([] : List CapabilityPortfolio.Offer),([] : List Json),([] : List (Nat × Nat × Nat)))
  let core := result.1
  let catalogue := result.2.1
  let verdicts := result.2.2.1
  let peaks := old.context.metrics.map Metric.peak
  let solution := PortfolioSynthesis.solve peaks query catalogue core.portfolioArchive
  let selected := ParetoCircuit.select (PortfolioSynthesis.compile peaks query catalogue) solution preference
  let witness ← match selected with
    | none => pure Json.null
    | some point => do
      let some plan := PortfolioSynthesis.recover peaks query catalogue point.id
        | throw "selected portfolio identity has no execution witness"
      if point.profile != CapabilityPortfolio.mixedProfile peaks query plan then
        throw "portfolio witness has wrong cost profile"
      pure (planJson peaks query plan)
  let witnesses ← solution.frontier.entries.mapM (fun point => do
    let some plan := PortfolioSynthesis.recover peaks query catalogue point.id
      | throw "frontier identity has no execution witness"
    return Json.mkObj [("id",toJson point.id),("plan",planJson peaks query plan)])
  let core := {core with portfolioArchive := solution.archive, portfolioWork := core.portfolioWork.add solution.work, nextSeq := old.nextSeq+1}
  return (core,observe core (some old) [("portfolio",Json.mkObj [
    ("admissions",toJson verdicts),("qualified_offers",toJson (catalogue.map offerJson)),
    ("feasible_plans",toJson solution.frontier.capacity),
    ("frontier",OnlineCircuit.entriesJson solution.frontier.entries),
    ("witnesses",toJson witnesses),("selected",match selected with | none => Json.null | some p => OnlinePareto.pointJson p),
    ("selected_plan",witness),("work",OnlineCircuit.workJson solution.work),
    ("preference",OnlinePareto.preferenceJson preference),
    ("scope",toJson "independent capability invocations; complete feasible plan enumeration; measured finite-model profiles and explicit route fees")])])

def transition (old : Option Core) (request : Json) : Except String (Core × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "start" then
    OnlineHma.keys request ["op","context","model","state","horizon","weights"]
    if old.isSome then throw "systems session already started"
    let context ← decodeContext (← request.getObjVal? "context")
    let model ← decodeModel context (← request.getObjVal? "model")
    let node ← (← request.getObjVal? "state").getNat?
    if node ≥ model.observations.length then throw "initial state outside model"
    let horizon ← (← request.getObjVal? "horizon").getNat?
    let weights ← vector context.metrics.length (← request.getObjVal? "weights")
    let core : Core := {context := context, baseline := model, active := model, referenceNode := node, node := node, referenceCost := [], actualCost := [], word := [], moves := 0, migrations := 0, archive := ⟨EvidenceArchive.empty,EvidenceArchive.empty_valid evaluateKey⟩, queries := 0, evaluations := 0, pairChecks := 0, horizon := horizon, weights := weights, nextSeq := 1, epoch := 0}
    let (core,result) := resolve core true model model
    if !result.relation.contains (node,node) then throw "self correspondence rejected"
    return (core,observe core)
  else
    let some old := old | throw "systems session not started"
    checkClock old request
    if op = "inspect" then
      OnlineHma.keys request ["op","seq","epoch"]
      return (old,observe old (some old))
    else if op = "evidence" then
      OnlineHma.keys request ["op","seq","epoch"]
      return (old,observe old (some old) [("archive",archiveJson old.archive)])
    else if op = "compare" then
      OnlineHma.keys request ["op","seq","epoch","before","after","cost_mode"]
      let before ← decodeModel old.context (← request.getObjVal? "before")
      let after ← decodeModel old.context (← request.getObjVal? "after")
      let costMode ← (← request.getObjVal? "cost_mode").getBool?
      let (core,result) := resolve old costMode before after
      let core := {core with nextSeq := old.nextSeq + 1}
      return (core,observe core (some old) [("comparison",runJson result),("cost_mode",toJson costMode)])
    else if op = "advance" then
      OnlineHma.keys request ["op","seq","epoch","edge"]
      let index ← (← request.getObjVal? "edge").getNat?
      let some edge := old.active.edges[index]? | throw "transition index outside model"
      let (core,receipt) ← perform old edge
      let core := {core with nextSeq := old.nextSeq + 1, horizon := old.horizon - 1}
      return (core,observe core (some old) [("execution",receipt),("autonomous",toJson false)])
    else if op = "workload" then
      OnlineHma.keys request ["op","seq","epoch","model","state","word"]
      let model ← decodeModel old.context (← request.getObjVal? "model")
      let initial ← (← request.getObjVal? "state").getNat?
      if initial ≥ model.observations.length then throw "workload initial state outside model"
      let word ← naturals (← request.getObjVal? "word")
      if word.any (fun label => label ≥ old.context.labels.length) then throw "workload label outside alphabet"
      let (core,result) := resolveWorkload old model initial word
      let core := {core with nextSeq := old.nextSeq+1}
      return (core,observe core (some old) [("workload",workloadJson old.context.metrics.length result)])
    else if op = "migrate" then
      OnlineHma.keys request ["op","seq","epoch","model","state","overhead"]
      let model ← decodeModel old.context (← request.getObjVal? "model")
      let node ← (← request.getObjVal? "state").getNat?
      let overhead ← vector old.context.metrics.length (← request.getObjVal? "overhead")
      migrate old model node overhead
    else if op = "parameters" then
      OnlineHma.keys request ["op","seq","epoch","horizon","weights"]
      let horizon ← (← request.getObjVal? "horizon").getNat?
      let weights ← vector old.context.metrics.length (← request.getObjVal? "weights")
      let core := {old with horizon := horizon, weights := weights, nextSeq := old.nextSeq + 1}
      return (core,observe core (some old))
    else if op = "portfolio" then
      portfolio old request
    else if op = "plan" || op = "tick" then
      OnlineHma.keys request (if op = "plan" then ["op","seq","epoch"] else ["op","seq","epoch","outcome"])
      if old.horizon = 0 then throw "zero remaining planning horizon"
      let state : AutomataControl.State := ⟨old.node,old.actualCost⟩
      let action := AutomataControl.choose old.active old.context.modes old.weights (old.horizon-1) state
      let outcomes := AutomataControl.outcomes old.active state action
      let value := OptimalController.value (AutomataControl.model old.active old.context.modes)
        old.weights old.horizon state
      let moveJson := fun move : AutomataControl.Move => match move with
        | none => Json.null
        | some edge => edgeJson edge
      let policy := Json.mkObj [("action",moveJson action),
        ("outcomes",toJson (outcomes.map moveJson)),("worst_increment",toJson value),
        ("initial_potential",toJson (AutomataControl.potential old.weights old.actualCost))]
      if op = "plan" then return (old,observe old (some old) [("policy",policy)])
      let index ← (← request.getObjVal? "outcome").getNat?
      let some outcome := outcomes[index]? | throw "outcome outside selected action"
      let measurement := AutomataControl.execute old.context.modes old.weights state outcome
      if !(AutomataControl.checked old.active old.context.modes old.weights state action measurement) then
        throw "autonomous outcome admission rejected"
      let (core,receipt) ← match outcome with
        | none => pure (old,Json.mkObj [("halted",toJson true)])
        | some edge => perform old edge
      if core.node != measurement.next.node || core.actualCost != measurement.next.accumulated then
        throw "measured transition disagrees with actual interpreter"
      let core := {core with nextSeq := old.nextSeq + 1, horizon := old.horizon-1}
      return (core,observe core (some old) [("execution",receipt),("autonomous",toJson true),
        ("policy",policy),("measured_potential_increment",toJson measurement.cost)])
    else throw "unknown systems operation"

def readOnly (op : String) : Bool := op = "inspect" || op = "evidence" || op = "plan"

def replay (recipe : List Json) : Except String Core := do
  let current ← recipe.foldlM (fun current request => do
    let op ← (← request.getObjVal? "op").getStr?
    if readOnly op || op = "snapshot" || op = "restore" then throw "non-mutating or nested replay entry"
    let next ← transition current request
    return some next.1) none
  let some core := current | throw "empty reconstruction recipe"
  return core

def step (old : Option Session) (request : Json) : Except String (Session × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "restore" then
    OnlineHma.keys request ["op","snapshot"]
    if old.isSome then throw "restore requires a fresh systems session"
    let value ← request.getObjVal? "snapshot"
    OnlineHma.keys value ["schema","recipe"]
    if (← (← value.getObjVal? "schema").getNat?) != 1 then throw "unknown systems snapshot schema"
    let recipe := (← (← value.getObjVal? "recipe").getArr?).toList
    let core ← replay recipe
    return (⟨core,recipe⟩,observe core (some core) [("restored",toJson true),
      ("replayed_requests",toJson recipe.length),("replay_evaluations",toJson core.evaluations),
      ("replay_pair_checks",toJson core.pairChecks),("replay_workload_evaluations",toJson core.workloadEvaluations),
      ("replay_inspected_edges",toJson core.inspectedEdges),("replay_portfolio_work",OnlineCircuit.workJson core.portfolioWork)])
  else if op = "snapshot" then
    OnlineHma.keys request ["op","seq","epoch"]
    let some old := old | throw "systems session not started"
    checkClock old.core request
    return (old,observe old.core (some old.core) [("snapshot",Json.mkObj [
      ("schema",toJson (1 : Nat)),("recipe",toJson old.recipe)])])
  else
    let next ← transition (old.map Session.core) request
    let recipe := (old.map Session.recipe).getD []
    return (⟨next.1,if readOnly op then recipe else recipe ++ [request]⟩,next.2)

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

end OnlineSystems
