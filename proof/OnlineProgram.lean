import GuardedProgram
import GoalFrontier
import OnlinePareto

namespace OnlineProgram

open Lean GuardedProgram

abbrev Tree := AdaptiveFrontier.Tree Action Outcome

structure Prepared where
  program : Program
  horizon : Nat
  state : State
  trees : List Tree
  treesExact : trees = AdaptiveFrontier.enumerate (model program) horizon state
  table : ParametricPareto.State
  tableExact : table = GoalFrontier.paretoState (model program) (goalHolds program) program.dimensions horizon state

def prepareProgram (program : Program) (horizon : Nat) (state : State) : Prepared :=
  let trees := AdaptiveFrontier.enumerate (model program) horizon state
  let points := GoalFrontier.catalogueFrom (model program) (goalHolds program) program.dimensions horizon state trees
  ⟨program,horizon,state,trees,rfl,ParametricPareto.build (List.range program.dimensions) points,rfl⟩

structure Selection where
  program : Program
  horizon : Nat
  state : State
  tree : Tree
  entry : ParametricPareto.Point
  profileLength : entry.profile.length = program.dimensions
  member : tree ∈ AdaptiveFrontier.enumerate (model program) horizon state
  reaches : GoalFrontier.feasible (model program) (goalHolds program) horizon state tree = true
  bound : ∀ axis, axis < program.dimensions →
    (AdaptiveFrontier.cost (model program) horizon state tree axis : Int) ≤ ParametricPareto.cost entry axis

def selectPrepared (prepared : Prepared) (preference : ParetoAspiration.Preference) : Option Selection :=
  match chosen : preference.select prepared.table with
  | none => none
  | some entry =>
    match found : prepared.trees[entry.id]? with
    | none => none
    | some tree =>
      have selected : GoalFrontier.select (model prepared.program) (goalHolds prepared.program)
          prepared.program.dimensions prepared.horizon prepared.state preference = some entry := by
        simpa only [GoalFrontier.select,prepared.tableExact] using chosen
      have lookup : AdaptiveFrontier.recover (model prepared.program) prepared.horizon prepared.state entry.id = some tree := by
        simpa only [prepared.treesExact,AdaptiveFrontier.recover] using found
      have identified : entry = AdaptiveFrontier.point (model prepared.program) prepared.program.dimensions
          prepared.horizon entry.id prepared.state tree ∧
          tree ∈ AdaptiveFrontier.enumerate (model prepared.program) prepared.horizon prepared.state ∧
          GoalFrontier.feasible (model prepared.program) (goalHolds prepared.program) prepared.horizon prepared.state tree = true := by
        obtain ⟨actual,actualLookup,equal,member,reaches,_,_⟩ := GoalFrontier.selected_witness (model prepared.program)
          (goalHolds prepared.program) prepared.program.dimensions prepared.horizon prepared.state preference entry selected
        have same : actual = tree := Option.some.inj (actualLookup.symm.trans lookup)
        subst actual
        exact ⟨equal,member,reaches⟩
      some {
        program := prepared.program,horizon := prepared.horizon,state := prepared.state,tree := tree,entry := entry
        profileLength := by rw [identified.1]; simp [AdaptiveFrontier.point,AdaptiveFrontier.profile]
        member := identified.2.1
        reaches := identified.2.2
        bound := by
          intro axis bounded
          rw [identified.1,AdaptiveFrontier.profile_cost _ _ _ _ _ _ axis bounded]
          exact Int.le_refl _ }

structure Committed where
  selected : Selection
  action : Action
  outcome : Outcome
  charged : List Nat

def continueSelected (selected : Selection) (outcome : Outcome) : Except String Committed :=
  match horizonEq : selected.horizon with
  | 0 => .error "selected policy is complete"
  | n + 1 =>
    match shape : selected.tree with
    | .stop => .error "selected policy has no continuation"
    | .step action branches =>
      match found : AdaptiveFrontier.continuation (.step action branches) outcome with
      | none => .error "outcome is not in the selected policy"
      | some child =>
        match executed : execute selected.program selected.state action outcome with
        | .error message => .error message
        | .ok successor =>
          match charge selected.program selected.state outcome with
          | none => .error "enabled outcome has no declared charge"
          | some charged =>
            have member : AdaptiveFrontier.Tree.step action branches ∈
                AdaptiveFrontier.enumerate (model selected.program) (n + 1) selected.state := by
              simpa only [horizonEq,shape] using selected.member
            have legal := AdaptiveFrontier.continuation_possible (model selected.program) n selected.state action branches member
              outcome child found
            have nextEq : GuardedProgram.next selected.program selected.state action outcome = successor := by
              simp only [GuardedProgram.next,executed,Except.toOption,Option.getD]
            .ok {
              action := action,outcome := outcome,charged := charged
              selected := {
                program := selected.program,horizon := n,state := successor,tree := child,entry := selected.entry
                profileLength := selected.profileLength
                member := by
                  have listed := AdaptiveFrontier.continuation_enumerated (model selected.program) n selected.state action branches member
                    outcome legal.2 child found
                  change child ∈ AdaptiveFrontier.enumerate (model selected.program) n
                    (GuardedProgram.next selected.program selected.state action outcome) at listed
                  simpa only [nextEq] using listed
                reaches := by
                  have reaches := selected.reaches
                  rw [horizonEq,shape] at reaches
                  have suffix := GoalFrontier.continuation_feasible (model selected.program) (goalHolds selected.program)
                    n selected.state action branches reaches outcome legal.2 child found
                  change GoalFrontier.feasible (model selected.program) (goalHolds selected.program) n
                    (GuardedProgram.next selected.program selected.state action outcome) child = true at suffix
                  simpa only [nextEq] using suffix
                bound := by
                  intro axis bounded
                  have previous := selected.bound axis bounded
                  rw [horizonEq,shape] at previous
                  have future := AdaptiveFrontier.continuation_cost_le (model selected.program) n selected.state action branches
                    outcome legal.2 child found axis
                  change AdaptiveFrontier.cost (model selected.program) n
                    (GuardedProgram.next selected.program selected.state action outcome) child axis ≤ _ at future
                  rw [nextEq] at future
                  exact Int.le_trans (Int.ofNat_le.mpr future) previous } }

structure Work where
  preparations : Nat := 0
  policies : Nat := 0
  cells : Nat := 0
  commits : Nat := 0
  deriving DecidableEq, Repr

structure Core where
  program : Program
  programValid : ValidProgram program
  state : State
  stateValid : ValidState program state
  horizon : Nat
  prepared : Option Prepared := none
  saved : Option Selection := none
  work : Work := {}
  nextSeq : Nat := 1
  epoch : Nat := 0

structure Session where
  core : Core
  recipe : List Json

def exprJson : Expr → Json
  | .const value => Json.mkObj [("const",toJson value)]
  | .reg index => Json.mkObj [("reg",toJson index)]
  | .control => Json.mkObj [("control",toJson true)]
  | .add left right => Json.mkObj [("op",toJson "add"),("left",exprJson left),("right",exprJson right)]
  | .mul left right => Json.mkObj [("op",toJson "mul"),("left",exprJson left),("right",exprJson right)]
  | .sub left right => Json.mkObj [("op",toJson "sub"),("left",exprJson left),("right",exprJson right)]
  | .max left right => Json.mkObj [("op",toJson "max"),("left",exprJson left),("right",exprJson right)]

def guardJson : Guard → Json
  | .truth => Json.mkObj [("true",toJson true)]
  | .eq left right => Json.mkObj [("op",toJson "eq"),("left",exprJson left),("right",exprJson right)]
  | .le left right => Json.mkObj [("op",toJson "le"),("left",exprJson left),("right",exprJson right)]
  | .lt left right => Json.mkObj [("op",toJson "lt"),("left",exprJson left),("right",exprJson right)]
  | .and left right => Json.mkObj [("op",toJson "and"),("left",guardJson left),("right",guardJson right)]

def instructionJson (instruction : Instruction) : Json := Json.mkObj [
  ("action",toJson instruction.action),("outcome",toJson instruction.outcome),("guard",guardJson instruction.guard),
  ("target",exprJson instruction.target),("updates",toJson (instruction.updates.map (fun update =>
    Json.mkObj [("register",toJson update.1),("value",exprJson update.2)]))),
  ("costs",toJson (instruction.costs.map exprJson))]

def modeJson : SystemSemantics.Accumulation → Json
  | .additive => toJson "additive"
  | .peak => toJson "peak"

def programJson (program : Program) : Json := Json.mkObj [
  ("dimensions",toJson program.dimensions),("modes",toJson (program.modes.map modeJson)),
  ("owner",exprJson program.owner),("goal",guardJson program.goal),
  ("instructions",toJson (program.instructions.map instructionJson))]

def stateJson (state : State) : Json := Json.mkObj [
  ("control",toJson state.control),("registers",toJson state.registers),("accumulated",toJson state.accumulated)]

def optionalJson : Option Nat → Json
  | none => Json.null
  | some value => toJson value

def treeJson : Nat → Tree → Json
  | 0, _ => Json.mkObj [("stop",toJson true)]
  | _ + 1, .stop => Json.mkObj [("stop",toJson true)]
  | n + 1, .step action branches => Json.mkObj [("action",optionalJson action),
      ("branches",toJson (branches.map (fun branch => Json.mkObj [
        ("outcome",optionalJson branch.1),("tree",treeJson n branch.2)])))]

def selectionJson (selected : Selection) : Json := Json.mkObj [
  ("remaining_horizon",toJson selected.horizon),("original_point",OnlinePareto.pointJson selected.entry),
  ("tree",treeJson selected.horizon selected.tree)]

def preparedJson (prepared : Prepared) : Json := Json.mkObj [
  ("horizon",toJson prepared.horizon),("policy_count",toJson prepared.trees.length),
  ("feasible_count",toJson prepared.table.catalogue.length),("matrix_cells",toJson prepared.table.comparisons.length)]

def workJson (work : Work) : Json := Json.mkObj [
  ("preparations",toJson work.preparations),("materialized_policy_roots",toJson work.policies),
  ("dominance_cells",toJson work.cells),("committed_steps",toJson work.commits)]

def workDelta (before after : Work) : Work :=
  ⟨after.preparations-before.preparations,after.policies-before.policies,after.cells-before.cells,after.commits-before.commits⟩

def terminal (program : Program) (state : State) : String :=
  if goalHolds program state then "goal" else if enabled program state = [] then "deadend" else "running"

def observe (core : Core) (old : Option Core := none) (extra : List (String × Json) := []) : Json := Json.mkObj ([
  ("next_seq",toJson core.nextSeq),("epoch",toJson core.epoch),("program",programJson core.program),
  ("state",stateJson core.state),("horizon",toJson core.horizon),("goal",toJson (goalHolds core.program core.state)),
  ("terminal",toJson (terminal core.program core.state)),("owner",toJson (owner core.program core.state)),
  ("available",toJson ((actions core.program core.state).map (fun action => Json.mkObj [
    ("action",optionalJson action),("outcomes",toJson ((outcomes core.program core.state action).map optionalJson))]))),
  ("prepared",match core.prepared with | none => Json.null | some prepared => preparedJson prepared),
  ("saved",match core.saved with | none => Json.null | some saved => selectionJson saved),
  ("cumulative_work",workJson core.work),("new_work",workJson (workDelta ((old.map Core.work).getD {}) core.work))] ++ extra)

def decodeExpr : Nat → Json → Except String Expr
  | 0, _ => .error "expression nesting exceeds its encoded size"
  | n + 1, value => do
    if let .ok literal := value.getObjVal? "const" then
      OnlineHma.keys value ["const"]
      return .const (← literal.getNat?)
    if let .ok index := value.getObjVal? "reg" then
      OnlineHma.keys value ["reg"]
      return .reg (← index.getNat?)
    if let .ok marker := value.getObjVal? "control" then
      OnlineHma.keys value ["control"]
      if !(← marker.getBool?) then throw "control expression marker must be true"
      return .control
    OnlineHma.keys value ["op","left","right"]
    let op ← (← value.getObjVal? "op").getStr?
    let left ← decodeExpr n (← value.getObjVal? "left")
    let right ← decodeExpr n (← value.getObjVal? "right")
    if op = "add" then return .add left right
    else if op = "mul" then return .mul left right
    else if op = "sub" then return .sub left right
    else if op = "max" then return .max left right
    else throw "unknown expression operation"

def decodeGuard : Nat → Json → Except String Guard
  | 0, _ => .error "guard nesting exceeds its encoded size"
  | n + 1, value => do
    if let .ok marker := value.getObjVal? "true" then
      OnlineHma.keys value ["true"]
      if !(← marker.getBool?) then throw "truth guard marker must be true"
      return .truth
    OnlineHma.keys value ["op","left","right"]
    let op ← (← value.getObjVal? "op").getStr?
    if op = "and" then
      return .and (← decodeGuard n (← value.getObjVal? "left")) (← decodeGuard n (← value.getObjVal? "right"))
    let left ← decodeExpr n (← value.getObjVal? "left")
    let right ← decodeExpr n (← value.getObjVal? "right")
    if op = "eq" then return .eq left right
    else if op = "le" then return .le left right
    else if op = "lt" then return .lt left right
    else throw "unknown guard operation"

def parserFuel : Json → Nat
  | .obj fields => objectFuel fields + 1
  | _ => 1
where
  objectFuel : RBNode String (fun _ => Json) → Nat
    | .leaf => 1
    | .node _ left _ value right =>
        objectFuel left + parserFuel value + objectFuel right + 1

def parseExpr (value : Json) : Except String Expr := decodeExpr (parserFuel value) value

def parseGuard (value : Json) : Except String Guard := decodeGuard (parserFuel value) value

def naturals (value : Json) : Except String (List Nat) := do (← value.getArr?).toList.mapM Json.getNat?

def decodeMode (value : Json) : Except String SystemSemantics.Accumulation := do
  let name ← value.getStr?
  if name = "additive" then return .additive
  else if name = "peak" then return .peak
  else throw "unknown resource accumulation mode"

def decodeProgram (value : Json) : Except String Program := do
  OnlineHma.keys value ["dimensions","modes","owner","goal","instructions"]
  let dimensions ← (← value.getObjVal? "dimensions").getNat?
  let modes ← (← (← value.getObjVal? "modes").getArr?).toList.mapM decodeMode
  let owner ← parseExpr (← value.getObjVal? "owner")
  let goal ← parseGuard (← value.getObjVal? "goal")
  let instructions ← (← (← value.getObjVal? "instructions").getArr?).toList.mapM (fun raw => do
    OnlineHma.keys raw ["action","outcome","guard","target","updates","costs"]
    let action ← (← raw.getObjVal? "action").getNat?
    let outcome ← (← raw.getObjVal? "outcome").getNat?
    let guard ← parseGuard (← raw.getObjVal? "guard")
    let target ← parseExpr (← raw.getObjVal? "target")
    let updates ← (← (← raw.getObjVal? "updates").getArr?).toList.mapM (fun update => do
      OnlineHma.keys update ["register","value"]
      return ((← (← update.getObjVal? "register").getNat?), (← parseExpr (← update.getObjVal? "value"))))
    let costs ← (← (← raw.getObjVal? "costs").getArr?).toList.mapM parseExpr
    return (⟨action,outcome,guard,target,updates,costs⟩ : Instruction))
  let program : Program := ⟨owner,goal,modes,dimensions,instructions⟩
  if !validProgram program then throw "invalid program dimensions, duplicate outcomes, or duplicate update registers"
  return program

def decodeInitial (program : Program) (value : Json) : Except String State := do
  OnlineHma.keys value ["control","registers"]
  return ⟨(← (← value.getObjVal? "control").getNat?), (← naturals (← value.getObjVal? "registers")),
    List.replicate program.dimensions 0⟩

def decodeOutcome : Json → Except String Outcome
  | .null => .ok none
  | value => return some (← value.getNat?)

def checkClock (core : Core) (request : Json) : Except String Unit := do
  let sequence ← (← request.getObjVal? "seq").getNat?
  let epoch ← (← request.getObjVal? "epoch").getNat?
  if sequence != core.nextSeq then throw "stale or out-of-order sequence"
  if epoch != core.epoch then throw "stale program epoch"

def checkPrepared (core : Core) (prepared : Prepared) : Except String Unit := do
  if prepared.program != core.program || prepared.state != core.state || prepared.horizon != core.horizon then
    throw "prepared frontier is stale"

def checkSelected (core : Core) (selected : Selection) : Except String Unit := do
  if selected.program != core.program || selected.state != core.state || selected.horizon != core.horizon then
    throw "selected continuation is stale"

def checkObserved (expected : State) (charge : List Nat) (value : Json) : Except String Unit := do
  OnlineHma.keys value ["control","registers","accumulated","charged"]
  let observed : State := ⟨(← (← value.getObjVal? "control").getNat?),
    (← naturals (← value.getObjVal? "registers")),(← naturals (← value.getObjVal? "accumulated"))⟩
  let measured ← naturals (← value.getObjVal? "charged")
  if observed != expected then throw "observed state disagrees with the program interpreter"
  if measured != charge then throw "observed charge disagrees with the declared cost expressions"

def prepare (old : Core) : Except String (Core × Json) := do
  let (prepared,fresh) ← match old.prepared with
    | some cached => do checkPrepared old cached; pure (cached,false)
    | none => pure (prepareProgram old.program old.horizon old.state,true)
  let work := if fresh then {old.work with
    preparations := old.work.preparations+1
    policies := old.work.policies+prepared.trees.length
    cells := old.work.cells+prepared.table.comparisons.length} else old.work
  let next := {old with prepared := some prepared,saved := none,work := work,nextSeq := old.nextSeq+1}
  return (next,observe next (some old) [("prepared_new",toJson fresh)])

def frontierJson (prepared : Prepared) (preference : ParetoAspiration.Preference) : Json :=
  let selected := selectPrepared prepared preference
  Json.mkObj [("status",toJson (if selected.isSome then "feasible" else "infeasible")),
    ("points",toJson ((ParametricPareto.frontier prepared.table).map OnlinePareto.pointJson)),
    ("selected",match selected with | none => Json.null | some choice => OnlinePareto.pointJson choice.entry),
    ("tree",match selected with | none => Json.null | some choice => treeJson choice.horizon choice.tree),
    ("profile_scope",toJson "coordinatewise worst final accumulated resources; every terminal outcome satisfies goal")]

def commitSelected (old : Core) (selected : Selection) (outcome : Outcome) (observed : Json) : Except String (Core × Json) := do
  checkSelected old selected
  let committed ← continueSelected selected outcome
  checkObserved committed.selected.state committed.charged observed
  if checked : validState old.program committed.selected.state = true then
    let next : Core := {old with
      state := committed.selected.state
      stateValid := (validState_exact _ _).mp checked
      horizon := committed.selected.horizon,prepared := none,saved := some committed.selected
      work := {old.work with commits := old.work.commits+1},nextSeq := old.nextSeq+1,epoch := old.epoch+1}
    return (next,observe next (some old) [("execution",Json.mkObj [
      ("action",optionalJson committed.action),("outcome",optionalJson outcome),("charged",toJson committed.charged),
      ("state",stateJson committed.selected.state)])])
  else throw "interpreter produced an invalid resource state"

def readOnly (op : String) : Bool := op = "inspect" || op = "frontier"

def transition (old : Option Core) (request : Json) : Except String (Core × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "start" then
    OnlineHma.keys request ["op","program","initial","horizon"]
    if old.isSome then throw "program session already started"
    let program ← decodeProgram (← request.getObjVal? "program")
    let state ← decodeInitial program (← request.getObjVal? "initial")
    let horizon ← (← request.getObjVal? "horizon").getNat?
    if valid : validProgram program = true then
      if initial : validState program state = true then
        let core : Core := {
          program := program,programValid := (validProgram_exact program).mp valid
          state := state,stateValid := (validState_exact program state).mp initial,horizon := horizon}
        return (core,observe core)
      else throw "invalid initial resource state"
    else throw "invalid guarded program"
  else
    let some old := old | throw "program session not started"
    checkClock old request
    if op = "inspect" then
      OnlineHma.keys request ["op","seq","epoch"]
      return (old,observe old (some old))
    else if op = "prepare" then
      OnlineHma.keys request ["op","seq","epoch"]
      prepare old
    else if op = "frontier" || op = "tick" then
      OnlineHma.keys request (if op = "tick" then ["op","seq","epoch","preference","outcome","observed"]
        else ["op","seq","epoch","preference"])
      let some prepared := old.prepared | throw "frontier preparation required"
      checkPrepared old prepared
      let preference ← OnlinePareto.decodePreference old.program.dimensions (← request.getObjVal? "preference")
      if op = "frontier" then return (old,observe old (some old) [("frontier",frontierJson prepared preference)])
      let some selected := selectPrepared prepared preference | throw "no policy satisfies the goal for every outcome"
      commitSelected old selected (← decodeOutcome (← request.getObjVal? "outcome")) (← request.getObjVal? "observed")
    else if op = "continue" then
      OnlineHma.keys request ["op","seq","epoch","outcome","observed"]
      let some selected := old.saved | throw "no retained policy"
      commitSelected old selected (← decodeOutcome (← request.getObjVal? "outcome")) (← request.getObjVal? "observed")
    else if op = "replan" then
      OnlineHma.keys request ["op","seq","epoch","horizon"]
      let horizon ← (← request.getObjVal? "horizon").getNat?
      let next := {old with horizon := horizon,prepared := none,saved := none,nextSeq := old.nextSeq+1,epoch := old.epoch+1}
      return (next,observe next (some old))
    else throw "unknown program operation"

def replayAction (old : Option Core) (request : Json) : Except String (Option Core) := do
  let op ← (← request.getObjVal? "op").getStr?
  if readOnly op || op = "snapshot" || op = "restore" then throw "non-mutating or nested replay entry"
  return some (← transition old request).1

def replay (recipe : List Json) : Except String Core := do
  let some core ← recipe.foldlM replayAction none | throw "empty reconstruction recipe"
  return core

def step (old : Option Session) (request : Json) : Except String (Session × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "restore" then
    OnlineHma.keys request ["op","snapshot"]
    if old.isSome then throw "restore requires a fresh program session"
    let snapshot ← request.getObjVal? "snapshot"
    OnlineHma.keys snapshot ["schema","recipe"]
    let schema ← (← snapshot.getObjVal? "schema").getNat?
    if schema != 1 then throw "unknown program snapshot schema"
    let recipe := (← (← snapshot.getObjVal? "recipe").getArr?).toList
    let core ← replay recipe
    return (⟨core,recipe⟩,observe core (some core) [("restored",toJson true),("replayed_requests",toJson recipe.length)])
  else if op = "snapshot" then
    OnlineHma.keys request ["op","seq","epoch"]
    let some session := old | throw "program session not started"
    checkClock session.core request
    return (session,observe session.core (some session.core) [("snapshot",Json.mkObj [
      ("schema",toJson (1 : Nat)),("recipe",toJson session.recipe)])])
  else
    let result ← transition (old.map Session.core) request
    let recipe := (old.map Session.recipe).getD []
    return (⟨result.1,if readOnly op then recipe else recipe ++ [request]⟩,result.2)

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
    | .error message => output.putStrLn (Json.compress (Json.mkObj [("ok",toJson false),("error",toJson message)]))
    | .ok (next,observation) =>
      state := some next
      output.putStrLn (Json.compress (Json.mkObj [("ok",toJson true),("observation",observation)]))
    output.flush

end OnlineProgram
