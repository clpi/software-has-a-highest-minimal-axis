import SymbolicProjection
import SymbolicDAG
import SymbolicDecode
import IncrementalProgramRuntime
import OnlineAdaptive

/- Equality compares the entire certified system state. Proof fields are
    irrelevant; baseline/active models, costs, clocks and budget are retained. -/
deriving instance DecidableEq for AdaptiveSystem.State

namespace OnlineSymbolic
open Lean OptimalController IncrementalPolicy SymbolicProjection

inductive Predicate where
  | truth
  | falsity
  | caps (values : List (Option Nat))
  | linear (weights : List Nat) (bound : Nat)
  | and (left right : Predicate)
  | or (left right : Predicate)
  | not (arg : Predicate)
  deriving Repr, DecidableEq

def dot (weights values : List Nat) : Nat :=
  (weights.zipWith Nat.mul values).sum

def Predicate.test : Predicate → List Nat → Bool
  | .truth,_ => true
  | .falsity,_ => false
  | .caps limits,values => (limits.zip values).all (fun pair =>
      match pair.1 with | none => true | some bound => decide (pair.2 ≤ bound))
  | .linear weights bound,values => decide (dot weights values ≤ bound)
  | .and left right,values => left.test values && right.test values
  | .or left right,values => left.test values || right.test values
  | .not arg,values => !(arg.test values)

def Predicate.size : Predicate → Nat
  | .truth | .falsity | .caps _ | .linear _ _ => 1
  | .and left right | .or left right => left.size + right.size + 1
  | .not arg => arg.size + 1

def natural (value : Json) : Except String Nat :=
  match value with
  | .str raw => do
      let digits := raw.data
      if digits.length > 40000 then throw "natural number exceeds input digit budget"
      if !(digits.all (fun c => decide (48 ≤ c.toNat ∧ c.toNat ≤ 57))) then
        throw "expected canonical nonnegative decimal"
      let result := digits.foldl (fun prior c => 10*prior+(c.toNat-48)) 0
      if toString result != raw then throw "expected canonical nonnegative decimal"
      return result
  | _ => value.getNat?

def naturals (raw : Json) : Except String (List Nat) := do
  (← raw.getArr?).toList.mapM natural

def decodePredicate (dimensions : Nat) : Nat → Json → Except String Predicate
  | 0,_ => .error "predicate nesting limit exceeded"
  | fuel+1,raw => do
      let op ← (← raw.getObjVal? "op").getStr?
      match op with
      | "true" => OnlineHma.keys raw ["op"]; return .truth
      | "false" => OnlineHma.keys raw ["op"]; return .falsity
      | "caps" =>
          OnlineHma.keys raw ["op","values"]
          let values ← (← (← raw.getObjVal? "values").getArr?).toList.mapM (fun value =>
            match value with | .null => pure none | _ => return some (← natural value))
          if values.length != dimensions then throw "wrong predicate dimensions"
          return .caps values
      | "linear" =>
          OnlineHma.keys raw ["op","weights","bound"]
          let weights ← naturals (← raw.getObjVal? "weights")
          if weights.length != dimensions then throw "wrong scalar dimensions"
          return .linear weights (← natural (← raw.getObjVal? "bound"))
      | "and" | "or" =>
          OnlineHma.keys raw ["op","args"]
          let values ← (← raw.getObjVal? "args").getArr?
          if values.size > 4096 then throw "predicate argument budget exceeded"
          let args ← values.toList.mapM (decodePredicate dimensions fuel)
          return if op = "and" then args.foldr .and .truth else args.foldr .or .falsity
      | "not" =>
          OnlineHma.keys raw ["op","arg"]
          return .not (← decodePredicate dimensions fuel (← raw.getObjVal? "arg"))
      | _ => throw "unknown terminal predicate"

def decimal (value : Nat) : Json := toJson (toString value)
def decimals (values : List Nat) : Json := toJson (values.map (fun value => toString value))

def predicateArgs (op : String) (encoded : Json) : List Json :=
  match encoded.getObjVal? "op",encoded.getObjVal? "args" with
  | .ok (.str actual),.ok (.arr args) => if actual = op then args.toList else [encoded]
  | _,_ => [encoded]

def Predicate.json : Predicate → Json
  | .truth => Json.mkObj [("op",toJson "true")]
  | .falsity => Json.mkObj [("op",toJson "false")]
  | .caps values => Json.mkObj [("op",toJson "caps"),("values",toJson (values.map fun value =>
      match value with | none => Json.null | some value => decimal value))]
  | .linear weights bound => Json.mkObj [("op",toJson "linear"),("weights",decimals weights),("bound",decimal bound)]
  | .and left right => Json.mkObj [("op",toJson "and"),("args",toJson
      (predicateArgs "and" left.json ++ predicateArgs "and" right.json))]
  | .or left right => Json.mkObj [("op",toJson "or"),("args",toJson
      (predicateArgs "or" left.json ++ predicateArgs "or" right.json))]
  | .not arg => Json.mkObj [("op",toJson "not"),("arg",arg.json)]

/-- Exact Nat arithmetic is retained. The preflight caps intermediate count
    sizes before running the exact, proved count fold. -/
def countBitLimit : Nat := 131072

def countBudget {S A O : Type} (nodes : List (Node S A O)) : Except String Unit := do
  let mut cached : Array Nat := #[]
  for node in nodes do
    let total ← match node.signature with
      | .leaf _ _ => pure 1
      | .step _ branches => do
          let mut total := 0
          for branch in branches do
            let values := branch.2.map (fun edge => cached[edge.2]?.getD 0)
            if !(values.contains 0) then
              let bits := (values.map SymbolicDAG.bitLength).sum
              if bits > countBitLimit then throw "exact policy count exceeds bit budget"
              let product := values.foldl Nat.mul 1
              total := total+product
              if SymbolicDAG.bitLength total > countBitLimit then throw "exact policy count exceeds bit budget"
          pure total
    cached := cached.push total

/-- A cursor is indexed by its checked graph and exact current node. Its
    cached arithmetic and original policy identity both carry erased proofs. -/
structure Cursor {S A O : Type} (nodes : List (Node S A O)) (index : Nat) where
  predicate : Predicate
  rank : Nat
  counts : Array SymbolicDAG.Summary
  countsExact : counts = SymbolicDAG.counts predicate.test (nodes.map Node.signature)
  ordinal : Nat
  selected : SymbolicFamily.select (SymbolicDAG.familyAt predicate.test
    (nodes.map Node.signature) index) ordinal = some rank

structure View {S A O : Type} [DecidableEq O] (M : Model Nat S A O)
    (goal : S → Bool) (dimensions : Nat) where
  graph : Graph M goal dimensions
  index : Nat
  horizon : Nat
  state : S
  exact : (graph.nodes[index]?).map key = some (horizon,state)
  cursor : Option (Cursor graph.nodes index) := none
  visits : Nat := 0
  hits : Nat := 0
  edges : Nat := 0

def View.ofRoot {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions horizon : Nat} {state : S}
    (root : Root M goal dimensions horizon state) : View M goal dimensions :=
  ⟨root.graph,root.index,horizon,state,root.exact,none,root.visits,root.hits,root.edges⟩

structure ProgramState where
  program : GuardedProgram.Program
  valid : GuardedProgram.ValidProgram program
  view : View (GuardedProgram.model program) (GuardedProgram.goalHolds program) program.dimensions
  stateValid : GuardedProgram.ValidState program view.state

structure SystemState where
  providers : List AdaptiveSystem.Candidate
  dimensions : Nat
  view : View (AdaptiveFrontier.resourceModel providers) (fun _ => true) dimensions

inductive Body where
  | program (state : ProgramState)
  | systems (state : SystemState)

structure Session where
  body : Body
  generation : Nat
  seq : Nat := 0

/-- Native labels encode the complete typed action/outcome. These total
    encoders are shared by executable output and ordinary kernel receipts. -/
structure Codec (A : Type) where
  value : A → Json
  text : A → String

instance {A : Type} : CoeFun (Codec A) (fun _ => A → Json) := ⟨Codec.value⟩

def naturalArrayText (values : List Nat) : String :=
  "[" ++ String.intercalate "," (values.map toString) ++ "]"

def programText : Option Nat → String
  | none => "null"
  | some value => toString value

def edgeText (edge : FiniteSystem.Edge) : String :=
  "{\"target\":" ++ toString edge.target ++ ",\"source\":" ++ toString edge.source ++
    ",\"label\":" ++ toString edge.label ++ ",\"cost\":" ++ naturalArrayText edge.cost ++ "}"

def systemMoveText : AdaptiveSystem.Move → String
  | none => "null"
  | some edge => edgeText edge

def systemActionText (action : AdaptiveSystem.Action) : String :=
  "{\"route\":" ++ naturalArrayText action.route ++ ",\"move\":" ++ systemMoveText action.move ++ "}"

def programCodec : Codec (Option Nat) := ⟨OnlineProgram.optionalJson,programText⟩
def systemActionCodec : Codec AdaptiveSystem.Action := ⟨OnlineAdaptive.actionJson,systemActionText⟩
def systemMoveCodec : Codec AdaptiveSystem.Move := ⟨OnlineAdaptive.moveJson,systemMoveText⟩

def label (position : Nat) (encoded : String) : Json :=
  toJson ("[" ++ toString position ++ "," ++ encoded ++ "]")

def nodeJson {S A O : Type} (actionJson : Codec A) (outcomeJson : Codec O)
    (node : Node S A O) : Json :=
  let (terminal,actions) : Json × List Json := match node.signature with
    | .leaf values feasible => (if feasible then decimals values else Json.null,[])
    | .step _ branches => (Json.null,branches.zipIdx.map (fun branch =>
        Json.mkObj [("id",label branch.2 (actionJson.text branch.1.1)),
          ("outcomes",toJson (branch.1.2.zipIdx.map fun edge =>
            Json.mkObj [("id",label edge.2 (outcomeJson.text edge.1.1)),("next",toJson edge.1.2)]))]))
  Json.mkObj [("horizon",toJson node.horizon),("terminal",terminal),("actions",toJson actions)]

def projectionJson {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (source : String)
    (actionJson : Codec A) (outcomeJson : Codec O) (view : View M goal dimensions) : Json :=
  Json.mkObj [("schema",toJson (1 : Nat)),("source",toJson source),("dimensions",toJson dimensions),
    ("root",toJson view.index),("horizon",toJson view.horizon),
    ("nodes",toJson (view.graph.nodes.map (nodeJson actionJson outcomeJson)))]

def viewJson {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (view : View M goal dimensions) : List (String × Json) :=
  [("node",toJson view.index),("horizon",toJson view.horizon),
   ("cursor",match view.cursor with
      | none => Json.null
      | some cursor => Json.mkObj [("id",decimal cursor.rank),("predicate",cursor.predicate.json)]),
   ("work",Json.mkObj [("reachable_nodes",toJson view.graph.nodes.length),
      ("source_visits",toJson view.visits),("memo_hits",toJson view.hits),("source_edges",toJson view.edges),
      ("materialized_policies",toJson (0 : Nat)),("max_count_bits",toJson countBitLimit)])]

def sourceJson : Body → Json
  | .program state => Json.mkObj [("kind",toJson "program"),("state",OnlineProgram.stateJson state.view.state)]
  | .systems state =>
      let core := state.view.state.core
      Json.mkObj [("kind",toJson "systems"),("state",toJson core.node),
        ("reference_state",toJson core.referenceNode),("actual_cost",decimals core.actualCost),
        ("reference_cost",decimals core.referenceCost),("migration_budget",toJson state.view.state.remaining)]

def observe (session : Session) (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("generation",toJson session.generation),("seq",toJson session.seq),
    ("source",sourceJson session.body)] ++ (match session.body with
      | .program state => viewJson state.view | .systems state => viewJson state.view) ++ fields)

/-- Reconstruction admits state edits only. An old eager planner can never
    execute before symbolic projection or be hidden by symbolic work counters. -/
def routeWorkLimit : Nat := 100000

def checkRouteWork (providers : Nat) : Nat → Nat → Nat → Except String Unit
  | 0,_,_ => .ok ()
  | remaining+1,count,entries =>
      if providers = 0 then .ok () else
      let nextCount := 1 + providers*count
      let nextEntries := providers*(entries+count)
      if nextCount > routeWorkLimit || nextEntries > routeWorkLimit then
        .error "funded migration routes exceed route work budget"
      else checkRouteWork providers remaining nextCount nextEntries

def checkSourceRecipe (source : String) (recipe : List Json) : Except String Unit := do
  let allowed := if source = "program" then ["start","incremental","revise","replan"]
    else if source = "systems" then ["start","adapt","catalogue","advance","migrate","parameters"] else []
  if recipe.length > 100000 then throw "source reconstruction request budget exceeded"
  let mut providers := 0
  let mut budget := 0
  for request in recipe do
    let op ← (← request.getObjVal? "op").getStr?
    if !allowed.contains op then throw "source recipe permits only state edits; planner replay is not admitted"
    if source = "systems" then
      if op = "adapt" then
        providers := (← (← request.getObjVal? "catalogue").getArr?).size
        budget := ← natural (← request.getObjVal? "migration_budget")
      else if op = "catalogue" then
        providers := (← (← request.getObjVal? "catalogue").getArr?).size
      else if op = "migrate" then budget := budget-1
      checkRouteWork providers budget 1 0

def project (old : Option Session) (request : Json) : Except String (Session × Json) := do
  OnlineHma.keys request ["op","source","recipe","limit"]
  let source ← (← request.getObjVal? "source").getStr?
  let recipe := (← (← request.getObjVal? "recipe").getArr?).toList
  checkSourceRecipe source recipe
  let limit ← natural (← request.getObjVal? "limit")
  if limit = 0 || limit > 100000 then throw "source node limit must be between 1 and 100000"
  let generation := ((old.map Session.generation).getD 0)+1
  match source with
  | "program" =>
      let core := (← IncrementalProgramRuntime.replay recipe).core
      if core.horizon > 512 then throw "symbolic horizon exceeds 512"
      let root ← SymbolicProjection.project (GuardedProgram.model core.program)
        (GuardedProgram.goalHolds core.program) core.program.dimensions limit core.horizon core.state
      countBudget root.graph.nodes
      let view := View.ofRoot root
      let next : Session := ⟨.program ⟨core.program,core.programValid,view,core.stateValid⟩,generation,0⟩
      return (next,observe next [("projection",projectionJson "program" programCodec programCodec view),
        ("authority",Json.mkObj [("program",OnlineProgram.programJson core.program)])])
  | "systems" =>
      let body ← OnlineAdaptive.replay recipe
      let (core,providers,budget) := match body with
        | .legacy core => (core,[],0)
        | .adaptive state => (state.core,state.extra.catalogue,state.extra.remaining)
      if core.horizon > 512 then throw "symbolic horizon exceeds 512"
      checkRouteWork providers.length budget 1 0
      let source ← AdaptiveSystem.pack core budget
      let dimensions := core.context.metrics.length
      let root ← SymbolicProjection.project (AdaptiveFrontier.resourceModel providers)
        (fun _ => true) dimensions limit core.horizon source
      countBudget root.graph.nodes
      let view := View.ofRoot root
      let next : Session := ⟨.systems ⟨providers,dimensions,view⟩,generation,0⟩
      return (next,observe next [("projection",projectionJson "systems" systemActionCodec systemMoveCodec view),
        ("authority",Json.mkObj [("baseline",OnlineSystems.modelJson core.baseline),
          ("active",OnlineSystems.modelJson core.active),("catalogue",toJson (providers.map OnlineAdaptive.candidateJson))])])
  | _ => throw "unknown native source"

def cell (counts : Array SymbolicDAG.Summary) (index : Nat) : SymbolicDAG.Summary :=
  counts[index]?.getD ⟨0,0⟩

def branchCount {O : Type} (counts : Array SymbolicDAG.Summary) (edges : List (O × Nat)) : SymbolicDAG.Summary :=
  SymbolicDAG.product (edges.map (fun edge => cell counts edge.2))

structure Branch (A O : Type) where
  action : A
  position : Nat
  children : List (O × Nat × Nat)
  qualifiedOffset : Nat

/-- One layer of an original catalogue rank, with mixed-radix child ranks. -/
def inspectNode {S A O : Type} (nodes : Array (Node S A O)) (counts : Array SymbolicDAG.Summary)
    (index rank : Nat) : Except String (Option (Branch A O)) := do
  if rank ≥ (cell counts index).total then throw "policy rank out of range"
  let some node := nodes[index]? | throw "missing source node"
  match node.signature with
  | .leaf _ _ => return none
  | .step _ branches =>
      let mut remainder := rank
      let mut offset := 0
      for entry in branches.zipIdx do
        let size := branchCount counts entry.1.2
        if remainder < size.total then
          let mut children := []
          let mut rest := entry.1.2
          for edge in entry.1.2 do
            rest := rest.drop 1
            let suffix := (branchCount counts rest).total
            if suffix = 0 then throw "empty policy radix"
            children := children ++ [(edge.1,edge.2,remainder / suffix)]
            remainder := remainder % suffix
          return some ⟨entry.1.1,entry.2,children,offset⟩
        remainder := remainder-size.total
        offset := offset+size.qualified
      throw "policy rank has no source action"

structure CheckedLayer {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (graph : Graph M goal dimensions) (index rank : Nat) where
  branch : Branch A O
  certificate : SymbolicDecode.LayerCertificate graph index rank branch.position branch.children
  aligned : branch.action = certificate.action

def certifiedInspection {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (graph : Graph M goal dimensions) (predicate : List Nat → Bool)
    (counts : Array SymbolicDAG.Summary)
    (countsExact : counts = SymbolicDAG.counts predicate (graph.nodes.map Node.signature))
    (index rank : Nat) : Except String (Option (CheckedLayer graph index rank)) := do
  let inspected ← inspectNode graph.nodes.toArray counts index rank
  match inspected with
  | none =>
      match graph.nodes[index]? with
      | some node =>
          match node.signature with
          | .leaf _ _ =>
              if rank = 0 then return none else throw "terminal layer has a nonzero original rank"
          | .step _ _ => throw "terminal layer disagrees with source branch signature"
      | none => throw "terminal layer references a missing source node"
  | some branch =>
      let certificate ← SymbolicDecode.certifyLayer graph predicate counts countsExact index rank
        branch.position branch.children
      return some ⟨{branch with action := certificate.action},certificate,rfl⟩

structure ChosenStep {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (view : View M goal dimensions) where
  cursor : Cursor view.graph.nodes view.index
  layer : CheckedLayer view.graph view.index cursor.rank
  position : Nat
  outcome : O
  childIndex : Nat
  childRank : Nat
  exact : layer.branch.children[position]? = some (outcome,childIndex,childRank)

structure RankWork where
  memo : List ((Nat × Nat) × Option Nat) := []
  visits : Nat := 0
  hits : Nat := 0

/-- Visits only the requested rank, memoizing repeated node/rank pairs. It
    never constructs a policy tree. The all-qualified case is the identity. -/
def transformRank {S A O : Type} (selecting : Bool) (nodes : Array (Node S A O))
    (counts : Array SymbolicDAG.Summary) : Nat → Nat → Nat → RankWork → Except String (Option Nat × RankWork)
  | 0,_,_,_ => .error "rank descent exceeded source horizon"
  | fuel+1,index,input,prior => do
      let prior := {prior with visits := prior.visits+1}
      if prior.visits > 200000 then throw "rank query exceeds work budget"
      match prior.memo.find? (fun entry => decide (entry.1 = (index,input))) with
      | some cached => return (cached.2,{prior with hits := prior.hits+1})
      | none =>
          let summary := cell counts index
          let finish (result : Option Nat) (work : RankWork) :=
            (result,{work with memo := ((index,input),result) :: work.memo})
          if input ≥ (if selecting then summary.qualified else summary.total) then
            return finish none prior
          if summary.qualified = summary.total then return finish (some input) prior
          if summary.qualified = 0 then return finish none prior
          let some node := nodes[index]? | throw "missing rank source node"
          match node.signature with
          | .leaf _ _ => return finish (some 0) prior
          | .step _ branches =>
              if selecting then
                let mut remainder := input
                let mut originalOffset := 0
                for branch in branches do
                  let size := branchCount counts branch.2
                  if remainder < size.qualified then
                    let mut result := 0
                    let mut work := prior
                    let mut rest := branch.2
                    for edge in branch.2 do
                      rest := rest.drop 1
                      let suffix := (branchCount counts rest).qualified
                      if suffix = 0 then throw "empty qualified policy radix"
                      let (child,next) ← transformRank selecting nodes counts fuel edge.2 (remainder/suffix) work
                      let some child := child | throw "qualified child selection failed"
                      work := next
                      result := result*(cell counts edge.2).total+child
                      remainder := remainder % suffix
                    return finish (some (originalOffset+result)) work
                  remainder := remainder-size.qualified
                  originalOffset := originalOffset+size.total
                throw "qualified ordinal has no source action"
              else
                let some branch ← inspectNode nodes counts index input | return finish (some 0) prior
                let mut result := 0
                let mut work := prior
                for child in branch.children do
                  let (ordinal,next) ← transformRank selecting nodes counts fuel child.2.1 child.2.2 work
                  work := next
                  let some ordinal := ordinal | return finish none work
                  result := result*(cell counts child.2.1).qualified+ordinal
                return finish (some (branch.qualifiedOffset+result)) work

/-- The inverse memo is untrusted data. Shared local recurrence checks produce
    the membership proof used to construct the only admitted cursor type. -/
def certifyCursor {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (graph : Graph M goal dimensions)
    (index : Nat) (predicate : Predicate) (counts : Array SymbolicDAG.Summary)
    (countsExact : counts = SymbolicDAG.counts predicate.test (graph.nodes.map Node.signature))
    (rank ordinal : Nat) (memo : List ((Nat × Nat) × Option Nat)) :
    Except String (Cursor graph.nodes index) := do
  let certificate ← SymbolicDAG.certifyRank predicate.test (graph.nodes.map Node.signature)
    counts countsExact graph.earlier_signatures index rank ordinal memo
  return ⟨predicate,rank,counts,countsExact,ordinal,certificate.selected⟩

def countJson (counts : Array SymbolicDAG.Summary) (index : Nat) : List (String × Json) :=
  [("total",decimal (cell counts index).total),("qualified",decimal (cell counts index).qualified),
   ("counted_nodes",toJson counts.size)]

def rankWorkJson (work : RankWork) : Json := Json.mkObj [
  ("visits",toJson work.visits),("memo_hits",toJson work.hits),("memo_entries",toJson work.memo.length)]

def inspectionJson {A O : Type} (actionJson : Codec A) (outcomeJson : Codec O)
    (rank : Nat) (branch : Option (Branch A O)) : Json :=
  match branch with
  | none => Json.mkObj [("id",decimal rank),("terminal",toJson true)]
  | some branch => Json.mkObj [("id",decimal rank),("terminal",toJson false),
      ("action",label branch.position (actionJson.text branch.action)),("action_position",toJson branch.position),
      ("native_action",actionJson branch.action),
      ("outcomes",toJson (branch.children.zipIdx.map (fun child => Json.mkObj [
        ("id",label child.2 (outcomeJson.text child.1.1)),("position",toJson child.2),
        ("native_outcome",outcomeJson child.1.1),("node",toJson child.1.2.1),("rank",decimal child.1.2.2)])))]

theorem View.counts_source {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (view : View M goal dimensions) (predicate : Predicate) :
    cell (SymbolicDAG.counts predicate.test (view.graph.nodes.map Node.signature)) view.index =
      SymbolicDAG.metrics (SymbolicFamily.source M
        (qualifiedGoal M goal dimensions predicate.test) view.horizon view.state) :=
  Root.counts_source ⟨view.graph,view.index,view.exact,0,0,0⟩ predicate.test

theorem threshold_goal {S A O : Type} (M : Model Nat S A O) (goal : S → Bool)
    (dimensions : Nat) (predicate : Predicate) (weights : List Nat) (bound : Nat) :
    qualifiedGoal M goal dimensions (Predicate.and predicate (.linear weights bound)).test =
      SymbolicFamily.thresholdGoal (qualifiedGoal M goal dimensions predicate.test)
        (fun state => dot weights (profile M dimensions state)) bound := by
  funext state
  simp only [qualifiedGoal,Predicate.test,SymbolicFamily.thresholdGoal,Bool.and_assoc]

theorem native_bound_exact {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (view : View M goal dimensions) (predicate : Predicate) (weights : List Nat) (bound : Nat)
    (checked : SymbolicFamily.acceptedBound
      (cell (SymbolicDAG.counts (Predicate.and predicate (.linear weights bound)).test
        (view.graph.nodes.map Node.signature)) view.index).qualified
      (cell (SymbolicDAG.counts (Predicate.and predicate (.linear weights (bound-1))).test
        (view.graph.nodes.map Node.signature)) view.index).qualified bound = true) :
    SymbolicFamily.optimum M (qualifiedGoal M goal dimensions predicate.test)
      (fun state => dot weights (profile M dimensions state)) view.horizon view.state = some bound := by
  rw [view.counts_source,view.counts_source] at checked
  simp only [SymbolicDAG.metrics,threshold_goal] at checked
  exact SymbolicFamily.acceptedBound_exact M _ _ view.horizon view.state bound checked

structure Optimum {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (view : View M goal dimensions) (predicate : Predicate) (weights : List Nat) where
  bound : Nat
  counts : Array SymbolicDAG.Summary
  exact : counts = SymbolicDAG.counts (Predicate.and predicate (.linear weights bound)).test
    (view.graph.nodes.map Node.signature)
  lower : Nat
  optimal : SymbolicFamily.optimum M (qualifiedGoal M goal dimensions predicate.test)
    (fun state => dot weights (profile M dimensions state)) view.horizon view.state = some bound

/-- The proposal DP is not trusted. This constructor proves its bound from
    source-correct cached qualification at b and b-1 before returning it. -/
def certifyOptimum {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (view : View M goal dimensions) (predicate : Predicate) (weights : List Nat) (bound : Nat) :
    Except String (Optimum view predicate weights) :=
  let counts := SymbolicDAG.counts (Predicate.and predicate (.linear weights bound)).test
    (view.graph.nodes.map Node.signature)
  let lower := (cell (SymbolicDAG.counts (Predicate.and predicate (.linear weights (bound-1))).test
    (view.graph.nodes.map Node.signature)) view.index).qualified
  if checked : SymbolicFamily.acceptedBound (cell counts view.index).qualified lower bound = true then
    .ok ⟨bound,counts,rfl,if bound = 0 then 0 else lower,
      native_bound_exact view predicate weights bound checked⟩
  else .error "scalar proposal failed independent optimality certificate"

def query {S A O : Type} [DecidableEq O] [Inhabited A] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (actionJson : Codec A) (outcomeJson : Codec O)
    (view : View M goal dimensions) (op : String) (request : Json) :
    Except String (Option (Cursor view.graph.nodes view.index) × List (String × Json) × Bool) := do
  let signatures := view.graph.nodes.map Node.signature
  let nodes := view.graph.nodes.toArray
  if op = "inspect" then
    OnlineHma.keys request ["op","generation","seq","rank"]
    let rank ← natural (← request.getObjVal? "rank")
    let counts := SymbolicDAG.counts (fun _ => true) signatures
    let inspected ← certifiedInspection view.graph (fun _ => true) counts rfl view.index rank
    return (view.cursor,[("inspection",inspectionJson actionJson outcomeJson rank (inspected.map CheckedLayer.branch))],false)
  let predicate ← decodePredicate dimensions 128 (← request.getObjVal? "predicate")
  if predicate.size > 4096 then throw "predicate node budget exceeded"
  if op = "qualify" then
    OnlineHma.keys request ["op","generation","seq","predicate"]
    let counts := SymbolicDAG.counts predicate.test signatures
    return (view.cursor,countJson counts view.index,false)
  if op = "select" || op = "accept" then
    OnlineHma.keys request (["op","generation","seq","predicate"] ++ [if op = "select" then "ordinal" else "rank"])
    let selecting := op = "select"
    let input ← natural (← request.getObjVal? (if selecting then "ordinal" else "rank"))
    let counts := SymbolicDAG.counts predicate.test signatures
    let (result,work) ← transformRank selecting nodes counts (view.horizon+1) view.index input {}
    let some result := result | throw "policy does not belong to the qualified family"
    let rank := if selecting then result else input
    let ordinal := if selecting then input else result
    -- Independently invert the proposed original identity before admission.
    let (inverse,checked) ← transformRank false nodes counts (view.horizon+1) view.index rank {}
    if inverse != some ordinal then throw "native policy rank admission check failed"
    let cursor ← certifyCursor view.graph view.index predicate counts rfl rank ordinal checked.memo
    return (some cursor,countJson counts view.index ++
      [("selected",Json.mkObj [("id",decimal rank),("ordinal",decimal ordinal),
        ("inspection",inspectionJson actionJson outcomeJson rank
          ((← certifiedInspection view.graph predicate.test counts rfl view.index rank).map CheckedLayer.branch)),
        ("rank_work",rankWorkJson work),("admission_work",rankWorkJson checked)])],true)
  if op = "optimal" then
    OnlineHma.keys request ["op","generation","seq","predicate","weights","ordinal"]
    let weights ← naturals (← request.getObjVal? "weights")
    if weights.length != dimensions then throw "wrong scalar dimensions"
    let ordinal ← natural (← request.getObjVal? "ordinal")
    let proposal := (SymbolicDAG.scores predicate.test (dot weights) signatures)[view.index]?.getD none
    let some bound := proposal | throw "no goal-feasible policy satisfies the predicate"
    let certified ← certifyOptimum view predicate weights bound
    let qualified := Predicate.and predicate (.linear weights certified.bound)
    let counts := certified.counts
    let lower := certified.lower
    let (selected,work) ← transformRank true nodes counts (view.horizon+1) view.index ordinal {}
    let some rank := selected | throw "optimal family ordinal out of range"
    let (inverse,checked) ← transformRank false nodes counts (view.horizon+1) view.index rank {}
    if inverse != some ordinal then throw "optimal policy failed native admission"
    let cursor ← certifyCursor view.graph view.index qualified counts certified.exact rank ordinal checked.memo
    return (some cursor,countJson counts view.index ++
      [("optimum",decimal certified.bound),("lower_qualified",decimal lower),
       ("selected",Json.mkObj [("id",decimal rank),("ordinal",decimal ordinal),
        ("inspection",inspectionJson actionJson outcomeJson rank
          ((← certifiedInspection view.graph qualified.test counts certified.exact view.index rank).map CheckedLayer.branch)),
        ("rank_work",rankWorkJson work),("admission_work",rankWorkJson checked)])],true)
  throw "unknown symbolic operation"

def selectedBranch {S A O : Type} [DecidableEq O] [Inhabited A] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (view : View M goal dimensions) (outcome : Nat) :
    Except String (ChosenStep view) := do
  let some cursor := view.cursor | throw "no admitted symbolic continuation"
  if view.horizon = 0 then throw "symbolic continuation is already terminal"
  let some layer ← certifiedInspection view.graph cursor.predicate.test cursor.counts cursor.countsExact view.index cursor.rank
    | throw "symbolic continuation is terminal"
  match found : layer.branch.children[outcome]? with
  | none => throw "outcome position out of range"
  | some child => return ⟨cursor,layer,outcome,child.1,child.2.1,child.2.2,found⟩

def continueView {S A O : Type} [DecidableEq S] [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (view : View M goal dimensions)
    (chosen : ChosenStep view) (successor : S) : Except String (View M goal dimensions) := do
  let cursor := chosen.cursor
  let index := chosen.childIndex
  let rank := chosen.childRank
  if exact : (view.graph.nodes[index]?).map key = some (view.horizon-1,successor) then
    let (accepted,work) ← transformRank false view.graph.nodes.toArray cursor.counts view.horizon index rank {}
    let some ordinal := accepted | throw "retained continuation violates original terminal predicate"
    let retained ← certifyCursor view.graph index cursor.predicate cursor.counts cursor.countsExact rank ordinal work.memo
    return ⟨view.graph,index,view.horizon-1,successor,exact,
      some retained,view.visits,view.hits,view.edges⟩
  else throw "native successor disagrees with source-certified projection"

def continueBody (body : Body) (request : Json) : Except String (Body × List (String × Json)) := do
  match body with
  | .program state =>
      OnlineHma.keys request ["op","generation","seq","outcome","observed"]
      let outcome ← natural (← request.getObjVal? "outcome")
      let chosen ← selectedBranch state.view outcome
      let action := chosen.layer.certificate.action
      let move := chosen.outcome
      let successor ← GuardedProgram.execute state.program state.view.state action move
      let some charge := GuardedProgram.charge state.program state.view.state move
        | throw "selected native outcome has no charge"
      OnlineProgram.checkObserved successor charge (← request.getObjVal? "observed")
      let view ← continueView state.view chosen successor
      if valid : GuardedProgram.validState state.program view.state = true then
        return (.program ⟨state.program,state.valid,view,(GuardedProgram.validState_exact _ _).mp valid⟩,
          [("committed",Json.mkObj [("action",OnlineProgram.optionalJson action),
            ("outcome",OnlineProgram.optionalJson move),("charged",decimals charge)])])
      else throw "native program successor has invalid resource dimensions"
  | .systems state =>
      OnlineHma.keys request ["op","generation","seq","outcome"]
      let outcome ← natural (← request.getObjVal? "outcome")
      let chosen ← selectedBranch state.view outcome
      let action := chosen.layer.certificate.action
      let move := chosen.outcome
      let successor ← AdaptiveSystem.commit state.providers state.view.state action move
      let view ← continueView state.view chosen successor
      return (.systems {state with view := view},[("committed",Json.mkObj [
        ("action",OnlineAdaptive.actionJson action),("outcome",OnlineAdaptive.moveJson move)])])

def step (old : Option Session) (request : Json) : Except String (Session × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "project" then return ← project old request
  let some prior := old | throw "symbolic source has not been projected"
  let generation ← natural (← request.getObjVal? "generation")
  let sequence ← natural (← request.getObjVal? "seq")
  if generation != prior.generation then throw "stale source projection generation"
  if sequence != prior.seq then throw "stale symbolic sequence"
  if op = "continue" then
    let (body,fields) ← continueBody prior.body request
    let next := {prior with body := body,seq := prior.seq+1}
    return (next,observe next fields)
  match prior.body with
  | .program state =>
      let (cursor,fields,changed) ← query programCodec programCodec state.view op request
      let body := Body.program {state with view := {state.view with cursor := cursor}}
      let next := {prior with body := body,seq := prior.seq+(if changed then 1 else 0)}
      return (next,observe next fields)
  | .systems state =>
      let (cursor,fields,changed) ← query systemActionCodec systemMoveCodec state.view op request
      let body := Body.systems {state with view := {state.view with cursor := cursor}}
      let next := {prior with body := body,seq := prior.seq+(if changed then 1 else 0)}
      return (next,observe next fields)

/-- This exact envelope is used by both native stdout and captured-output
    kernel certificates. Rejected requests preserve the prior session. -/
def reply (old : Option Session) (request : Json) : Option Session × Json :=
  match step old request with
  | .error message => (old,Json.mkObj [("ok",toJson false),("error",toJson message)])
  | .ok (next,observation) => (some next,Json.mkObj [("ok",toJson true),("observation",observation)])

def replay (requests : List Json) : Option Session × List Json :=
  requests.foldl (fun current request =>
    let (next,wire) := reply current.1 request
    (next,current.2 ++ [wire])) (none,[])

namespace StrictJson
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- Protocol numbers are canonical integers. Decimal strings carry large
    ranks; exponent notation cannot trigger unbounded power construction. -/
def number : Parser Json := do
  let sign ← if (← peek!) = '-' then skip; pure "-" else pure ""
  let digits ← many1Chars digit
  let raw := sign ++ digits
  if raw.length > 40000 then fail "integer digit budget exceeded"
  let some value := raw.toInt? | fail "invalid integer"
  if toString value != raw then fail "expected canonical integer"
  ws
  return Json.num (JsonNumber.fromInt value)

mutual
  def value : Nat → Nat → Parser Json
    | 0,_ => fail "JSON work budget exceeded"
    | fuel+1,depth => do
      if depth > 256 then fail "JSON nesting budget exceeded"
      let c ← peek!
      if c = '[' then
        skip; ws
        if (← peek!) = ']' then skip; ws; return Json.arr #[]
        return Json.arr (← array fuel (depth+1) #[])
      else if c = '{' then
        skip; ws
        if (← peek!) = '}' then skip; ws; return Json.mkObj []
        return Json.mkObj (← object fuel (depth+1) [])
      else if c = '"' then
        skip
        let result ← Lean.Json.Parser.str
        ws
        return Json.str result
      else if c = 't' then skipString "true"; ws; return Json.bool true
      else if c = 'f' then skipString "false"; ws; return Json.bool false
      else if c = 'n' then skipString "null"; ws; return Json.null
      else number

  def array : Nat → Nat → Array Json → Parser (Array Json)
    | 0,_,_ => fail "JSON work budget exceeded"
    | fuel+1,depth,prior => do
      let next := prior.push (← value fuel depth)
      let c ← any
      if c = ']' then ws; return next
      else if c = ',' then ws; array fuel depth next
      else fail "expected array separator"

  def object : Nat → Nat → List (String × Json) → Parser (List (String × Json))
    | 0,_,_ => fail "JSON work budget exceeded"
    | fuel+1,depth,prior => do
      if (← any) != '"' then fail "expected object key"
      let key ← Lean.Json.Parser.str
      if (prior.map Prod.fst).contains key then fail "duplicate object key"
      ws
      if (← any) != ':' then fail "expected object colon"
      ws
      let next := prior ++ [(key,← value fuel depth)]
      let c ← any
      if c = '}' then ws; return next
      else if c = ',' then ws; object fuel depth next
      else fail "expected object separator"

end

def parse (raw : String) : Except String Json :=
  if raw.length > 2000000 then .error "request character budget exceeded"
  else Parser.run (do ws; let result ← value (raw.length+1) 0; eof; pure result) raw
end StrictJson

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut state : Option Session := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parsed := StrictJson.parse line
    let (next,wire) := match parsed with
      | .error message => (state,Json.mkObj [("ok",toJson false),("error",toJson message)])
      | .ok request => reply state request
    state := next
    output.putStrLn (Json.compress wire)
    output.flush

/-- The next compact child is the actual outcome continuation of the exact
    selected original policy. Its state is the authoritative model successor. -/
theorem ChosenStep.source_continuation {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    {view : View M goal dimensions} (chosen : ChosenStep view) :
    ∃ parent child,
      AdaptiveFrontier.recover M view.horizon view.state chosen.cursor.rank = some parent ∧
      AdaptiveFrontier.continuation parent chosen.outcome = some child ∧
      AdaptiveFrontier.recover M (view.horizon-1)
        (M.next view.state chosen.layer.certificate.action chosen.outcome) chosen.childRank = some child := by
  obtain ⟨node,filled,childNode,child,nodeFound,recovered,continued,childFound,childRecovered⟩ :=
    chosen.layer.certificate.child_continuation chosen.position chosen.outcome chosen.childIndex chosen.childRank chosen.exact
  have rootKey := view.exact
  rw [nodeFound] at rootKey
  have rootEqual := Option.some.inj rootKey
  have rootDepth : node.horizon = view.horizon := congrArg Prod.fst rootEqual
  have rootState : node.state = view.state := congrArg Prod.snd rootEqual
  obtain ⟨sameNode,sameFound,childKey⟩ := chosen.layer.certificate.child_source
    chosen.position chosen.outcome chosen.childIndex chosen.childRank chosen.exact
  have same : sameNode = node := Option.some.inj (sameFound.symm.trans nodeFound)
  subst sameNode
  rw [childFound] at childKey
  have childEqual := Option.some.inj childKey
  have childDepth : childNode.horizon = node.horizon-1 := congrArg Prod.fst childEqual
  have childState : childNode.state = M.next node.state chosen.layer.certificate.action chosen.outcome :=
    congrArg Prod.snd childEqual
  refine ⟨.step chosen.layer.certificate.action filled,child,?_,continued,?_⟩
  · simpa only [rootDepth,rootState] using recovered
  · simpa only [childDepth,childState,rootDepth,rootState] using childRecovered

theorem Cursor.source_selected {S A O : Type} [DecidableEq O]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (view : View M goal dimensions) (cursor : Cursor view.graph.nodes view.index) :
    SymbolicFamily.select (SymbolicFamily.source M
      (qualifiedGoal M goal dimensions cursor.predicate.test) view.horizon view.state)
      cursor.ordinal = some cursor.rank := by
  have exact := cursor.selected
  change SymbolicFamily.select ((SymbolicDAG.expansions cursor.predicate.test
    (view.graph.nodes.map Node.signature))[view.index]?.getD .empty) cursor.ordinal = some cursor.rank at exact
  rw [Root.cached_source ⟨view.graph,view.index,view.exact,0,0,0⟩ cursor.predicate.test] at exact
  exact exact

/-- Every inhabitant of the native cursor type denotes its exact original
    policy and guarantees the original goal and terminal predicate on every
    actual source execution. No policy tree is needed to construct this proof. -/
theorem Cursor.source_policy {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (view : View M goal dimensions) (cursor : Cursor view.graph.nodes view.index) :
    ∃ tree, AdaptiveFrontier.recover M view.horizon view.state cursor.rank = some tree ∧
      OptimalController.Admissible M view.state (AdaptiveFrontier.interpret view.horizon tree) ∧
      ∀ final, AdaptiveFrontier.Execution M view.state (AdaptiveFrontier.interpret view.horizon tree) final →
        goal final = true ∧ cursor.predicate.test (profile M dimensions final) = true := by
  obtain ⟨tree,recovered,admissible,reaches⟩ := SymbolicFamily.source_selected_policy M
    (qualifiedGoal M goal dimensions cursor.predicate.test) view.horizon view.state cursor.ordinal cursor.rank
    (cursor.source_selected view)
  refine ⟨tree,recovered,admissible,?_⟩
  intro final execution
  simpa only [qualifiedGoal,Bool.and_eq_true] using reaches final execution

theorem program_executed_source (program : GuardedProgram.Program) (state successor : GuardedProgram.State)
    (action : GuardedProgram.Action) (outcome : GuardedProgram.Outcome)
    (executed : GuardedProgram.execute program state action outcome = .ok successor) :
    (GuardedProgram.model program).next state action outcome = successor := by
  simp only [GuardedProgram.model,GuardedProgram.next,executed,Except.toOption,Option.getD]

theorem systems_executed_source (providers : List AdaptiveSystem.Candidate)
    (state successor : AdaptiveSystem.State) (action : AdaptiveSystem.Action) (outcome : AdaptiveSystem.Move)
    (executed : AdaptiveSystem.commit providers state action outcome = .ok successor) :
    (AdaptiveFrontier.resourceModel providers).next state action outcome = successor := by
  simp only [AdaptiveFrontier.resourceModel,AdaptiveSystem.next,executed,Except.toOption,Option.getD]

/-- Source adapters instantiate the same checked generic construction. -/
theorem program_projection_correct (state : ProgramState) (predicate : Predicate) :
    SymbolicProjection.expand state.view.graph.nodes predicate.test (state.view.horizon+1) state.view.index =
      SymbolicFamily.source (GuardedProgram.model state.program)
        (qualifiedGoal (GuardedProgram.model state.program) (GuardedProgram.goalHolds state.program)
          state.program.dimensions predicate.test) state.view.horizon state.view.state :=
  (Root.source_correct ⟨state.view.graph,state.view.index,state.view.exact,0,0,0⟩ predicate.test)

theorem systems_projection_correct (state : SystemState) (predicate : Predicate) :
    SymbolicProjection.expand state.view.graph.nodes predicate.test (state.view.horizon+1) state.view.index =
      SymbolicFamily.source (AdaptiveFrontier.resourceModel state.providers)
        (qualifiedGoal (AdaptiveFrontier.resourceModel state.providers) (fun _ => true)
          state.dimensions predicate.test) state.view.horizon state.view.state :=
  (Root.source_correct ⟨state.view.graph,state.view.index,state.view.exact,0,0,0⟩ predicate.test)

theorem rejected_frame (old : Option Session) (request : Json) (message : String)
    (rejected : step old request = .error message) : (reply old request).1 = old := by
  simp only [reply,rejected]

end OnlineSymbolic
