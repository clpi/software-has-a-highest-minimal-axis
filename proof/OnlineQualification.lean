import HmaQualification
import OnlinePolicy

namespace OnlineQualification

open Lean OptimalController

/- The selected batch is executed here. Its cost comes from insertRows; a
   client cannot submit a measured-cost receipt or a policy outcome. -/

def scheduledCosts (processed batch : Nat) : List Nat :=
  [HmaReplay.insertWork processed batch, if batch = 0 then 0 else 1, batch ^ 2]

def allowedBatches (total processed slots : Nat) : List Nat :=
  let remaining := total - processed
  if remaining = 0 ∨ slots = 0 then [0]
  else if slots = 1 then [remaining]
  else (List.range remaining).map (· + 1)

def scheduleModel (total horizon : Nat) : Json :=
  let rows := (List.range (total + 1)).flatMap (fun processed =>
    (List.range (horizon + 1)).map (fun slots =>
      Json.mkObj [("terminal", toJson ([0, 0, 0] : List Nat)),
        ("actions", toJson ((allowedBatches total processed slots).map (fun batch =>
          Json.mkObj [("id", toJson batch), ("outcomes", toJson [Json.mkObj [
            ("id", toJson (0 : Nat)),
            ("next", toJson ((processed + batch) * (horizon + 1) + (slots - 1))),
            ("costs", toJson (scheduledCosts processed batch))]])])))]))
  Json.mkObj [("actions", toJson (total + 1)), ("outcomes", toJson (1 : Nat)),
    ("dimensions", toJson (3 : Nat)), ("states", toJson rows)]

structure Packed where
  n : Nat
  m : Nat
  table : OnlineHma.Table n m
  execution : HmaQualification.Session (OnlineHma.instanceOf table)
  policy : OnlinePolicy.Packed
  slots : Nat

def predicted (old : Packed) (action : Fin (old.policy.a + 1)) : List Nat :=
  (List.range 3).map (fun i =>
    (OnlineController.componentModel old.policy.table).cost i old.policy.state action 0)

structure Receipt (old : Packed) where
  record : ParetoPolicy.Record (Fin (old.policy.n + 1)) (old.policy.a + 1)
    (old.policy.o + 1) old.policy.horizon
  recordSelected : OnlinePolicy.selectedRecord old.policy = some record
  action : Fin (old.policy.a + 1)
  actionSelected : OnlinePolicy.rootAction record.policy = some action
  bounded : action.val ≤ old.execution.remaining.length
  execution : HmaQualification.Session (OnlineHma.instanceOf old.table) × List Nat
  executed : execution = HmaQualification.perform old.execution action.val
  measuredAgrees : execution.2 = predicted old action
  nextPolicy : OnlinePolicy.Packed
  accepted : OnlinePolicy.acceptOutcome old.policy 0 = .ok nextPolicy
  nextAligned : nextPolicy.state.val =
    execution.1.state.val.rows.length * (old.slots + 1) +
      nextPolicy.horizon
  horizonDecreased : nextPolicy.horizon + 1 = old.policy.horizon
  completed : nextPolicy.horizon = 0 → execution.1.remaining = []

def execute (old : Packed) : Except String (Receipt old) := do
  if old.policy.table.raw.dimensions != 3 then throw "qualification needs three cost dimensions"
  if old.policy.state.val != old.execution.state.val.rows.length * (old.slots + 1) + old.policy.horizon then
    throw "policy state does not match executed prefix"
  match hr : OnlinePolicy.selectedRecord old.policy with
  | none => throw "certified policy lookup failed"
  | some record =>
    match ha : OnlinePolicy.rootAction record.policy with
    | none => throw "no remaining decision horizon"
    | some action =>
      if bounded : action.val ≤ old.execution.remaining.length then
        let actual := HmaQualification.perform old.execution action.val
        if agrees : actual.2 = predicted old action then
          match accepted : OnlinePolicy.acceptOutcome old.policy 0 with
          | .error message => throw message
          | .ok next =>
            if aligned : next.state.val = actual.1.state.val.rows.length * (old.slots + 1) + next.horizon then
              if decreases : next.horizon + 1 = old.policy.horizon then
                if completed : next.horizon = 0 → actual.1.remaining.length = 0 then
                  return ⟨record, hr, action, ha, bounded, actual, rfl, agrees, next, accepted,
                    aligned, decreases, fun terminal => List.length_eq_zero_iff.mp (completed terminal)⟩
                else throw "terminal policy has not qualified the full corpus"
              else throw "policy horizon did not decrease by one"
            else throw "model successor disagrees with executed prefix"
        else throw "measured witness work disagrees with selected model branch"
      else throw "selected batch exceeds remaining corpus"

def applyReceipt (old : Packed) (receipt : Receipt old) : Packed :=
  { old with execution := receipt.execution.1
             policy := receipt.nextPolicy }

def receiptJson (old : Packed) (receipt : Receipt old) : Json :=
  let actual := receipt.execution
  Json.mkObj [("action", toJson receipt.action.val),
    ("before_rows", toJson old.execution.state.val.rows.length),
    ("after_rows", toJson actual.1.state.val.rows.length),
    ("measured_costs", toJson actual.2), ("predicted_costs", toJson (predicted old receipt.action)),
    ("outcome", toJson (0 : Nat)), ("next_state", toJson receipt.nextPolicy.state.val)]

def hmaObservation (packed : Packed) (pairWork : Nat) : Json := Id.run do
  let I := OnlineHma.instanceOf packed.table
  let s := packed.execution.state
  let result := HmaQualification.output packed.execution HmaCertified.finLexPrefer
  let mut cells : List Json := []
  for D in Hma.sublists I.axes do
    for b in I.comps do
      let count := HmaExecutable.read s.val.hist (D, b)
      if count > 0 then
        cells := Json.arr #[OnlineHma.numbers (D.map Fin.val), toJson b.val, toJson count] :: cells
  let rows := (s.val.rows.map (fun x =>
    Json.arr #[toJson (List.ofFn x), toJson (List.ofFn (I.beh x))])).mergeSort
      (fun left right => left.compress ≤ right.compress)
  let support := (Hma.sublists I.axes).map (fun S =>
    Json.arr #[OnlineHma.numbers (S.map Fin.val), OnlineHma.numbers (I.comps.map (fun b =>
      HmaReplay.occupancy I s.val (HmaCheck.axisSet S) b))])
  return Json.mkObj [("next_seq", toJson packed.policy.nextSeq), ("epoch", toJson packed.policy.epoch),
    ("pair_additions", toJson pairWork), ("pair_removals", toJson (0 : Nat)),
    ("rows", toJson rows), ("cells", toJson cells.reverse), ("support", toJson support),
    ("result", OnlineHma.resultJson result.value),
    ("minimal_rows", toJson ((OnlineHma.qualifiedRows result.value).map OnlineHma.minimalRowJson))]

def observe (packed : Packed) (policyJson : Json) (pairWork : Nat := 0)
    (receipt : Json := Json.null) : Json :=
  Json.mkObj [("next_seq", toJson packed.policy.nextSeq), ("epoch", toJson packed.policy.epoch),
    ("qualified_rows", toJson packed.execution.state.val.rows.length),
    ("total_rows", toJson (OnlineHma.instanceOf packed.table).contract.length),
    ("remaining_rows", toJson packed.execution.remaining.length),
    ("cumulative_pairs", toJson packed.execution.cumulative),
    ("nonempty_batches", toJson packed.execution.batches), ("tariff", toJson packed.execution.tariff),
    ("hma", hmaObservation packed pairWork), ("policy", policyJson), ("executed", receipt)]

def startWithModel (input : OnlineHma.Input) (model : OnlineController.Input) (horizon : Nat)
    (weights : List Nat) (aspiration : Option ParetoAspiration.Parameters := none) : Except String Packed := do
  if horizon = 0 ∧ input.table.rows.size > 0 then throw "nonempty corpus needs a positive decision horizon"
  let state ← OnlineController.bounded (model.n + 1) (toJson horizon)
  return ⟨input.n, input.m, input.table,
    HmaQualification.start (OnlineHma.instanceOf input.table) (OnlineHma.finRange_nodup input.m),
    OnlinePolicy.start model weights horizon state aspiration, horizon⟩

def step (old : Option Packed) (request : Json) : Except String (Packed × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "start" then
    OnlinePareto.optionalKeys request ["op", "instance", "horizon"] ["weights", "preference"]
    if old.isSome then throw "qualification session already started"
    let input ← OnlineHma.decode (← request.getObjVal? "instance")
    let horizon ← (← request.getObjVal? "horizon").getNat?
    let model ← OnlineController.decode (scheduleModel input.table.rows.size horizon)
    let (weights, aspiration) ← OnlinePolicy.decodeInitial model request
    let next ← startWithModel input model horizon weights aspiration
    return (next, observe next (OnlinePolicy.observeWork next.policy true))
  else
    let some old := old | throw "qualification session not started"
    let seq ← (← request.getObjVal? "seq").getNat?
    let epoch ← (← request.getObjVal? "epoch").getNat?
    if seq != old.policy.nextSeq || epoch != old.policy.epoch then throw "stale qualification sequence or epoch"
    if op = "tick" then
      OnlineHma.keys request ["op", "seq", "epoch"]
      let receipt ← execute old
      let next := applyReceipt old receipt
      return (next, observe next (OnlinePolicy.observeIdle next.policy)
        receipt.execution.2[0]! (receiptJson old receipt))
    else if op = "parameters" then
      OnlineHma.keys request ["op", "seq", "epoch", "weights"]
      let weights ← OnlineController.costList old.policy.table.raw.dimensions (← request.getObjVal? "weights")
      let policy := {old.policy with weights := weights, aspiration := none, nextSeq := old.policy.nextSeq + 1}
      let next := {old with policy := policy}
      return (next, observe next (OnlinePolicy.observeIdle next.policy))
    else if op = "preference" then
      OnlineHma.keys request ["op", "seq", "epoch", "preference"]
      let preference ← OnlinePareto.decodePreference old.policy.table.raw.dimensions (← request.getObjVal? "preference")
      let policy := OnlinePolicy.withPreference {old.policy with nextSeq := old.policy.nextSeq + 1} preference
      let next := {old with policy := policy}
      return (next, observe next (OnlinePolicy.observeIdle next.policy))
    else if op = "inspect" then
      OnlineHma.keys request ["op", "seq", "epoch"]
      return (old, observe old (OnlinePolicy.observeIdle old.policy))
    else throw "unknown qualification operation"

theorem receipt_cost_exact (old : Packed) (receipt : Receipt old) :
    receipt.execution.2 =
      scheduledCosts old.execution.state.val.rows.length receipt.action.val := by
  rw [receipt.executed, HmaQualification.perform_cost_bounded old.execution receipt.action.val receipt.bounded]
  simp only [scheduledCosts, HmaReplay.insertWork_closed]

theorem receipt_model_agreement (old : Packed) (receipt : Receipt old) :
    predicted old receipt.action = scheduledCosts old.execution.state.val.rows.length receipt.action.val := by
  rw [← receipt.measuredAgrees, receipt_cost_exact]

theorem receipt_original_output (old : Packed) (receipt : Receipt old) :
    (HmaQualification.output (applyReceipt old receipt).execution HmaCertified.finLexPrefer).value =
      HmaCertified.render
        (HmaIncremental.withContract (OnlineHma.instanceOf old.table)
          (applyReceipt old receipt).execution.state.val.rows)
        (Hma.livelist (HmaIncremental.withContract (OnlineHma.instanceOf old.table)
          (applyReceipt old receipt).execution.state.val.rows)) HmaCertified.finLexPrefer :=
  HmaQualification.output_original _ _

theorem receipt_terminal_complete (old : Packed) (receipt : Receipt old)
    (terminal : receipt.nextPolicy.horizon = 0) :
    (HmaQualification.output (applyReceipt old receipt).execution HmaCertified.finLexPrefer).value =
      (HmaReplay.solve (OnlineHma.instanceOf old.table)
        (applyReceipt old receipt).execution.state.property.1 HmaCertified.finLexPrefer).value :=
  HmaQualification.completed_output_original _ (receipt.completed terminal) _

theorem receipt_cumulative_pairs (old : Packed) (receipt : Receipt old) :
    2 * (applyReceipt old receipt).execution.cumulative =
      (applyReceipt old receipt).execution.state.val.rows.length *
        ((applyReceipt old receipt).execution.state.val.rows.length - 1) :=
  HmaQualification.cumulative_pair_work _

theorem receipt_no_policy_evaluations (old : Packed) (receipt : Receipt old) :
    receipt.nextPolicy.cumulativeProfiles = old.policy.cumulativeProfiles ∧
      receipt.nextPolicy.cumulativeComparisons = old.policy.cumulativeComparisons := by
  have h := OnlinePolicy.outcome_no_evaluations old.policy 0 receipt.nextPolicy receipt.accepted
  exact ⟨h.1, h.2.1⟩

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut state : Option Packed := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do
      let request ← Json.parse line
      step state request
    match result with
    | .error message =>
      output.putStrLn (Json.compress (Json.mkObj [("ok", toJson false), ("error", toJson message)]))
    | .ok (next, observation) =>
      state := some next
      output.putStrLn (Json.compress (Json.mkObj [("ok", toJson true), ("observation", observation)]))
    output.flush

end OnlineQualification
