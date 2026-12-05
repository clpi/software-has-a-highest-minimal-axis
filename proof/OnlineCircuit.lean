import ParetoCircuit
import OnlinePareto

namespace OnlineCircuit

open Lean ParetoCircuit ParetoComposition

structure View where
  values : Array Table
  frontier : Table
  requests : List Key

structure Branch where
  name : String
  program : Program
  preference : ParetoAspiration.Preference
  view : View

structure Session where
  branches : List Branch
  current : String
  archive : Archive
  cumulative : Work
  verification : Work
  nextSeq : Nat
  epoch : Nat

def viewOf (result : Result) : View := ⟨result.values, result.frontier, result.requests⟩

def boundaryJson (boundary : Boundary) : Json :=
  toJson (boundary.map (fun b => [b.1,b.2]))

def entryJson (entry : Entry) : Json :=
  Json.mkObj [("id",toJson entry.id),("boundary",boundaryJson entry.boundary),
    ("profile",toJson entry.profile)]

def entriesJson (entries : List Entry) : Json := toJson (entries.map entryJson)

def tableJson (table : Table) : Json :=
  Json.mkObj [("capacity",toJson table.capacity),("entries",entriesJson table.entries)]

def workJson (work : Work) : Json :=
  Json.mkObj [("evaluations",toJson work.evaluations),
    ("normalization_tests",toJson work.normalizationTests),
    ("join_tests",toJson work.joinTests),("normalizer_inputs",toJson work.inputs)]

def boundary (value : Json) : Except String Boundary := do
  let pairs ← (← value.getArr?).toList.mapM (fun row => do
    let row ← row.getArr?
    match row.toList with
    | [slot,value] => pure ((← slot.getNat?), (← value.getNat?))
    | _ => throw "boundary binding needs variable and value")
  if !(pairs.map Prod.fst).Pairwise (fun a b => a < b) then
    throw "boundary variables must be unique and sorted"
  return pairs

def variables (value : Json) : Except String (List Nat) := do
  let values ← (← value.getArr?).toList.mapM Json.getNat?
  if !values.Pairwise (fun a b => a < b) then throw "variables must be unique and sorted"
  return values

def decodeEntries (dimensions capacity : Nat) (value : Json) : Except String (List Entry) := do
  let entries ← (← value.getArr?).toList.mapM (fun value => do
    OnlineHma.keys value ["id","boundary","profile"]
    let id ← (← value.getObjVal? "id").getNat?
    if id ≥ capacity then throw "identity outside declared capacity"
    let bindings ← boundary (← value.getObjVal? "boundary")
    let profile ← (← (← value.getObjVal? "profile").getArr?).toList.mapM Json.getInt?
    if profile.length != dimensions then throw "wrong cost dimensions"
    pure (⟨id,bindings,profile⟩ : Entry))
  if !(entries.map Entry.id).Pairwise (fun a b => a < b) then
    throw "entry identities must be unique and sorted"
  return entries

def facts (scope : List Nat) (value : Json) : Except String (List Boundary) := do
  let values ← (← value.getArr?).toList.mapM boundary
  if !values.all (fun b => decide (b.map Prod.fst = scope)) then
    throw "witness fact must bind exactly its declared scope"
  return values.eraseDups

def decodeNode (dimensions index : Nat) (value : Json) : Except String Node := do
  let kind ← (← value.getObjVal? "kind").getStr?
  let reference := fun name => do
    let i ← (← value.getObjVal? name).getNat?
    if i ≥ index then throw "dependency must refer to an earlier node"
    return i
  if kind = "leaf" then
    OnlineHma.keys value ["kind","capacity","entries"]
    let capacity ← (← value.getObjVal? "capacity").getNat?
    return .leaf capacity (← decodeEntries dimensions capacity (← value.getObjVal? "entries"))
  else if kind = "union" || kind = "join" then
    OnlineHma.keys value ["kind","left","right"]
    let left ← reference "left"
    let right ← reference "right"
    return if kind = "union" then .union left right else .join left right
  else if kind = "project" then
    OnlineHma.keys value ["kind","source","keep"]
    return .project (← reference "source") (← variables (← value.getObjVal? "keep"))
  else if kind = "witness" then
    OnlineHma.keys value ["kind","source","scope","positive","negative"]
    let source ← reference "source"
    let scope ← variables (← value.getObjVal? "scope")
    let positive ← facts scope (← value.getObjVal? "positive")
    let negative ← facts scope (← value.getObjVal? "negative")
    return .witness source scope ⟨positive,negative⟩
  else throw "unknown circuit operation"

def decodeProgram (value : Json) : Except String Program := do
  OnlineHma.keys value ["dimensions","nodes","root"]
  let dimensions ← (← value.getObjVal? "dimensions").getNat?
  let raw ← (← value.getObjVal? "nodes").getArr?
  let nodes ← raw.toList.zipIdx |>.mapM (fun (node,index) => decodeNode dimensions index node)
  let root ← (← value.getObjVal? "root").getNat?
  if root ≥ nodes.length then throw "root outside circuit"
  return ⟨dimensions,nodes,root⟩

def nodeJson : Node → Json
  | .leaf capacity entries => Json.mkObj [("kind",toJson "leaf"),
      ("capacity",toJson capacity),("entries",entriesJson entries)]
  | .union left right => Json.mkObj [("kind",toJson "union"),("left",toJson left),("right",toJson right)]
  | .join left right => Json.mkObj [("kind",toJson "join"),("left",toJson left),("right",toJson right)]
  | .project source keep => Json.mkObj [("kind",toJson "project"),("source",toJson source),("keep",toJson keep)]
  | .witness source scope evidence => Json.mkObj [("kind",toJson "witness"),
      ("source",toJson source),("scope",toJson scope),
      ("positive",toJson (evidence.positive.map boundaryJson)),
      ("negative",toJson (evidence.negative.map boundaryJson))]

def programJson (program : Program) : Json :=
  Json.mkObj [("dimensions",toJson program.dimensions),("nodes",toJson (program.nodes.map nodeJson)),
    ("root",toJson program.root)]

def keyJson : Key → Json
  | .normalize dimensions capacity entries => Json.mkObj [("kind",toJson "normalize"),
      ("dimensions",toJson dimensions),("capacity",toJson capacity),("entries",entriesJson entries)]
  | .union dimensions lc rc left right => Json.mkObj [("kind",toJson "union"),
      ("dimensions",toJson dimensions),("left_capacity",toJson lc),("right_capacity",toJson rc),
      ("left",entriesJson left),("right",entriesJson right)]
  | .join dimensions lc rc left right => Json.mkObj [("kind",toJson "join"),
      ("dimensions",toJson dimensions),("left_capacity",toJson lc),("right_capacity",toJson rc),
      ("left",entriesJson left),("right",entriesJson right)]
  | .project dimensions capacity keep entries => Json.mkObj [("kind",toJson "project"),
      ("dimensions",toJson dimensions),("capacity",toJson capacity),("keep",toJson keep),
      ("entries",entriesJson entries)]

def decodeKey (value : Json) : Except String Key := do
  let kind ← (← value.getObjVal? "kind").getStr?
  let dimensions ← (← value.getObjVal? "dimensions").getNat?
  if kind = "normalize" || kind = "project" then
    OnlineHma.keys value (if kind = "normalize" then ["kind","dimensions","capacity","entries"]
      else ["kind","dimensions","capacity","keep","entries"])
    let capacity ← (← value.getObjVal? "capacity").getNat?
    let entries ← decodeEntries dimensions capacity (← value.getObjVal? "entries")
    if kind = "normalize" then return .normalize dimensions capacity entries
    else return .project dimensions capacity (← variables (← value.getObjVal? "keep")) entries
  else if kind = "union" || kind = "join" then
    OnlineHma.keys value ["kind","dimensions","left_capacity","right_capacity","left","right"]
    let lc ← (← value.getObjVal? "left_capacity").getNat?
    let rc ← (← value.getObjVal? "right_capacity").getNat?
    let left ← decodeEntries dimensions lc (← value.getObjVal? "left")
    let right ← decodeEntries dimensions rc (← value.getObjVal? "right")
    return if kind = "union" then .union dimensions lc rc left right
      else .join dimensions lc rc left right
  else throw "unknown evidence key"

def evaluationJson (value : Evaluation) : Json :=
  Json.mkObj [("table",tableJson value.table),("normalization_tests",toJson value.normalizationTests),
    ("join_tests",toJson value.joinTests),("normalizer_inputs",toJson value.inputs)]

def decodeEvaluation (key : Key) (value : Json) : Except String Evaluation := do
  OnlineHma.keys value ["table","normalization_tests","join_tests","normalizer_inputs"]
  let table ← value.getObjVal? "table"
  OnlineHma.keys table ["capacity","entries"]
  let capacity ← (← table.getObjVal? "capacity").getNat?
  let entries ← decodeEntries key.dimensions capacity (← table.getObjVal? "entries")
  return ⟨⟨capacity,entries⟩,(← (← value.getObjVal? "normalization_tests").getNat?),
    (← (← value.getObjVal? "join_tests").getNat?),
    (← (← value.getObjVal? "normalizer_inputs").getNat?)⟩

def archiveJson (archive : Archive) : Json :=
  toJson (archive.val.entries.map (fun entry =>
    Json.mkObj [("key",keyJson entry.1),("value",evaluationJson entry.2)]))

def decodeArchive (value : Json) : Except String (Archive × Work) := do
  let entries ← (← value.getArr?).toList.mapM (fun value => do
    OnlineHma.keys value ["key","value"]
    let key ← decodeKey (← value.getObjVal? "key")
    return (key, ← decodeEvaluation key (← value.getObjVal? "value")))
  let some restored := EvidenceArchive.restore evaluateKey entries
    | throw "invalid or duplicate archived evidence"
  let work := entries.foldl (fun acc entry => acc.add (currentWork entry.2 1)) ({} : Work)
  return (restored.1,work)

def currentBranch (state : Session) : Except String Branch :=
  match state.branches.find? (fun b => b.name == state.current) with
  | some branch => .ok branch
  | none => .error "missing current branch"

def putBranch (branches : List Branch) (branch : Branch) : List Branch :=
  if branches.any (fun b => b.name == branch.name) then
    branches.map (fun b => if b.name == branch.name then branch else b)
  else branches ++ [branch]

def evaluated (state : Session) (branch : Branch) : Session × Work × Nat :=
  let result := ParetoCircuit.run branch.program state.archive
  let branch := {branch with view := viewOf result}
  ({state with branches := putBranch state.branches branch, archive := result.archive, cumulative := state.cumulative.add result.work}, result.work, result.requests.length)

def colorName : FiniteFrontier.Color → String
  | .unknown => "unknown"
  | .lawful => "lawful"
  | .unlawful => "unlawful"
  | .conflict => "conflict"

def witnessJson (branch : Branch) : Json :=
  toJson (branch.program.nodes.zipIdx.filterMap (fun (node,index) =>
    match node with
    | .witness source scope evidence => some (Json.mkObj [("node",toJson index),("scope",toJson scope),
        ("colors",toJson ((tableAt branch.view.values source).entries.map (fun e =>
          Json.mkObj [("id",toJson e.id),("status",toJson (match QualifiedEvidence.project scope e.boundary with
            | none => "missing-scope"
            | some key => colorName (QualifiedEvidence.color evidence key)))])))])
    | _ => none))

def observe (state : Session) (work : Work := {}) (requests : Nat := 0)
    (verified : Work := {}) (extra : List (String × Json) := []) : Except String Json := do
  let branch ← currentBranch state
  let selected := ParametricPareto.choose
    (branch.preference.ranking (List.range branch.program.dimensions)) (points branch.view.frontier)
  let realization ← match selected with
    | none => pure Json.null
    | some selected => do
        let some result := realize (branch.program.nodes.length + 1) branch.program branch.view.values
          branch.program.root selected.id | throw "selected identity has no circuit realization"
        if point result.entry != selected then throw "realized profile disagrees with selected profile"
        pure (Json.mkObj [("entry",entryJson result.entry),
          ("leaves",toJson (result.leaves.map (fun p => Json.mkObj [("node",toJson p.1),("id",toJson p.2)])))])
  return Json.mkObj ([("current_branch",toJson state.current),("next_seq",toJson state.nextSeq),
    ("epoch",toJson state.epoch),("dimensions",toJson branch.program.dimensions),
    ("capacity",toJson branch.view.frontier.capacity),("frontier",entriesJson branch.view.frontier.entries),
    ("selected",match selected with | none => Json.null | some p => OnlinePareto.pointJson p),
    ("realization",realization),("witnesses",witnessJson branch),
    ("preference",OnlinePareto.preferenceJson branch.preference),
    ("nodes",toJson (branch.view.values.toList.map tableJson)),
    ("archive_entries",toJson state.archive.val.entries.length),
    ("requests",toJson requests),("hits",toJson (requests - work.evaluations)),
    ("work",workJson work),("cumulative_work",workJson state.cumulative),
    ("verification_work",workJson verified),("cumulative_verification",workJson state.verification),
    ("work_scope",toJson "accepted operations in this process; verification reported separately"),
    ("branches",toJson (state.branches.map Branch.name))] ++ extra)

def emptyView : View := ⟨#[],emptyTable,[]⟩

def start (program : Program) (preference : ParetoAspiration.Preference) : Session × Work × Nat :=
  let initial : Session := ⟨[],"main",emptyArchive,{},{},1,0⟩
  evaluated initial ⟨"main",program,preference,emptyView⟩

def snapshot (state : Session) : Json :=
  Json.mkObj [("schema",toJson (1 : Nat)),("current",toJson state.current),
    ("next_seq",toJson state.nextSeq),("epoch",toJson state.epoch),
    ("archive",archiveJson state.archive),
    ("branches",toJson (state.branches.map (fun b => Json.mkObj [("name",toJson b.name),
      ("program",programJson b.program),("preference",OnlinePareto.preferenceJson b.preference)])))]

def restore (value : Json) : Except String (Session × Work × Nat × Work) := do
  OnlineHma.keys value ["schema","current","next_seq","epoch","archive","branches"]
  if (← (← value.getObjVal? "schema").getNat?) != 1 then throw "unknown circuit snapshot schema"
  let (archive,verified) ← decodeArchive (← value.getObjVal? "archive")
  let current ← (← value.getObjVal? "current").getStr?
  let nextSeq ← (← value.getObjVal? "next_seq").getNat?
  let epoch ← (← value.getObjVal? "epoch").getNat?
  if nextSeq = 0 || epoch ≥ nextSeq then throw "impossible snapshot clock"
  let raw ← (← value.getObjVal? "branches").getArr?
  let branches ← raw.toList.mapM (fun b => do
    OnlineHma.keys b ["name","program","preference"]
    let name ← (← b.getObjVal? "name").getStr?
    let program ← decodeProgram (← b.getObjVal? "program")
    let preference ← OnlinePareto.decodePreference program.dimensions (← b.getObjVal? "preference")
    return (⟨name,program,preference,emptyView⟩ : Branch))
  if !(branches.map Branch.name).Nodup then throw "duplicate snapshot branches"
  if epoch + branches.length > nextSeq then throw "impossible snapshot branch and epoch count"
  if !(branches.any (fun b => b.name == current)) then throw "snapshot current branch absent"
  let initial : Session := ⟨[],current,archive,{},verified,nextSeq,epoch⟩
  let result := branches.foldl (fun acc b =>
    let next := evaluated acc.1 b
    (next.1, acc.2.1.add next.2.1, acc.2.2 + next.2.2)) (initial, ({} : Work), (0 : Nat))
  return (result.1,result.2.1,result.2.2,verified)

def mergeNodes : List Node → List Node → Except String (List Node)
  | [], [] => .ok []
  | left :: ls, right :: rs => do
      let node ← match left, right with
        | .witness a scope p, .witness b scope' q =>
            if a = b ∧ scope = scope' then pure (.witness a scope (QualifiedEvidence.merge p q))
            else throw "branches have different witness scopes"
        | _, _ => if left = right then pure left else throw "branches have different circuit structure"
      return node :: (← mergeNodes ls rs)
  | _, _ => .error "branches have different node counts"

def step (old : Option Session) (request : Json) : Except String (Session × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "start" then
    OnlineHma.keys request ["op","program","preference"]
    if old.isSome then throw "circuit session already started"
    let program ← decodeProgram (← request.getObjVal? "program")
    let preference ← OnlinePareto.decodePreference program.dimensions (← request.getObjVal? "preference")
    let next := start program preference
    return (next.1, ← observe next.1 next.2.1 next.2.2)
  else if op = "restore" then
    OnlineHma.keys request ["op","snapshot"]
    if old.isSome then throw "restore requires a fresh circuit session"
    let next ← restore (← request.getObjVal? "snapshot")
    return (next.1, ← observe next.1 next.2.1 next.2.2.1 next.2.2.2
      [("restored",toJson true),("historical_work_retained",toJson false)])
  else
    let some old := old | throw "circuit session not started"
    let seq ← (← request.getObjVal? "seq").getNat?
    let epoch ← (← request.getObjVal? "epoch").getNat?
    if seq != old.nextSeq || epoch != old.epoch then throw "stale circuit sequence or epoch"
    let branch ← currentBranch old
    if op = "inspect" then
      OnlineHma.keys request ["op","seq","epoch"]
      return (old, ← observe old)
    else if op = "snapshot" then
      OnlineHma.keys request ["op","seq","epoch"]
      return (old, ← observe old {} 0 {} [("snapshot",snapshot old)])
    else if op = "preference" then
      OnlineHma.keys request ["op","seq","epoch","preference"]
      let preference ← OnlinePareto.decodePreference branch.program.dimensions (← request.getObjVal? "preference")
      let next := {old with branches := putBranch old.branches {branch with preference := preference}, nextSeq := old.nextSeq + 1}
      return (next, ← observe next)
    else if op = "revise" then
      OnlineHma.keys request ["op","seq","epoch","program","preference"]
      let program ← decodeProgram (← request.getObjVal? "program")
      let preference ← OnlinePareto.decodePreference program.dimensions (← request.getObjVal? "preference")
      let next := evaluated {old with nextSeq := old.nextSeq + 1, epoch := old.epoch + 1}
        {branch with program := program, preference := preference}
      return (next.1, ← observe next.1 next.2.1 next.2.2)
    else if op = "replace" then
      OnlineHma.keys request ["op","seq","epoch","index","node"]
      let index ← (← request.getObjVal? "index").getNat?
      if index ≥ branch.program.nodes.length then throw "replacement node outside circuit"
      let node ← decodeNode branch.program.dimensions index (← request.getObjVal? "node")
      let program := {branch.program with nodes := branch.program.nodes.set index node}
      let next := evaluated {old with nextSeq := old.nextSeq + 1, epoch := old.epoch + 1}
        {branch with program := program}
      return (next.1, ← observe next.1 next.2.1 next.2.2)
    else if op = "witness" then
      OnlineHma.keys request ["op","seq","epoch","index","positive","fact"]
      let index ← (← request.getObjVal? "index").getNat?
      let positive ← (← request.getObjVal? "positive").getBool?
      let fact ← boundary (← request.getObjVal? "fact")
      let some (.witness source scope evidence) := branch.program.nodes[index]?
        | throw "witness target is not a witness node"
      if fact.map Prod.fst != scope then throw "witness fact must bind exactly its declared scope"
      let node := Node.witness source scope (QualifiedEvidence.append evidence positive fact)
      let program := {branch.program with nodes := branch.program.nodes.set index node}
      let next := evaluated {old with nextSeq := old.nextSeq + 1} {branch with program := program}
      return (next.1, ← observe next.1 next.2.1 next.2.2)
    else if op = "fork" then
      OnlineHma.keys request ["op","seq","epoch","name"]
      let name ← (← request.getObjVal? "name").getStr?
      if name.isEmpty || old.branches.any (fun b => b.name == name) then throw "branch name empty or already used"
      let next := {old with branches := old.branches ++ [{branch with name := name}], current := name, nextSeq := old.nextSeq + 1}
      return (next, ← observe next)
    else if op = "switch" then
      OnlineHma.keys request ["op","seq","epoch","name"]
      let name ← (← request.getObjVal? "name").getStr?
      if !(old.branches.any (fun b => b.name == name)) then throw "unknown branch"
      let next := {old with current := name, nextSeq := old.nextSeq + 1}
      return (next, ← observe next)
    else if op = "merge" then
      OnlineHma.keys request ["op","seq","epoch","name"]
      let name ← (← request.getObjVal? "name").getStr?
      let some other := old.branches.find? (fun b => b.name == name) | throw "unknown merge branch"
      if branch.program.dimensions != other.program.dimensions || branch.program.root != other.program.root then
        throw "branches have different problem scopes"
      let nodes ← mergeNodes branch.program.nodes other.program.nodes
      let next := evaluated {old with nextSeq := old.nextSeq + 1}
        {branch with program := {branch.program with nodes := nodes}}
      return (next.1, ← observe next.1 next.2.1 next.2.2)
    else if op = "import" then
      OnlineHma.keys request ["op","seq","epoch","archive"]
      let (archive,verified) ← decodeArchive (← request.getObjVal? "archive")
      let merged := EvidenceArchive.mergeCertified evaluateKey old.archive archive
      let next := {old with archive := merged, verification := old.verification.add verified, nextSeq := old.nextSeq + 1}
      return (next, ← observe next {} 0 verified)
    else if op = "compact" then
      OnlineHma.keys request ["op","seq","epoch"]
      let keep := old.branches.flatMap (fun b => b.view.requests)
      let archive := EvidenceArchive.compactCertified evaluateKey old.archive (fun key => keep.contains key)
      let next := {old with archive := archive, nextSeq := old.nextSeq + 1}
      return (next, ← observe next)
    else throw "unknown circuit operation"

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

end OnlineCircuit
