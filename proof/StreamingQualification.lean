import OnlineQualification

namespace StreamingQualification

open Lean

/- The witness engine retains its actual state across arrivals.  The small
   batch witness is the information needed to reconstruct history-dependent
   batch/tariff charges and the current commitment; no derived cache or claimed
   work total is accepted in a checkpoint. -/
structure History where
  priorBatches : List Nat
  epochBatches : List Nat
  horizon : Nat
  initialWeights : List Nat
  initialAspiration : Option ParetoAspiration.Parameters

structure Packed where
  core : OnlineQualification.Packed
  history : History

def allBatches (history : History) : List Nat :=
  history.priorBatches ++ history.epochBatches

def historyConsistent (packed : Packed) : Bool :=
  let batches := allBatches packed.history
  decide (batches.sum = packed.core.execution.state.val.rows.length ∧
    (batches.filter (fun k => k != 0)).length = packed.core.execution.batches ∧
    (batches.map (fun k => k ^ 2)).sum = packed.core.execution.tariff ∧
    packed.history.epochBatches.length + packed.core.policy.horizon = packed.history.horizon)

def initialHistory (core : OnlineQualification.Packed) : History :=
  ⟨[], [], core.slots, core.policy.weights, core.policy.aspiration⟩

def tableJson {n m : Nat} (table : OnlineHma.Table n m) : Json :=
  Json.mkObj [("axes", toJson n), ("components", toJson m),
    ("scope", toJson table.scope), ("domains", toJson table.domains),
    ("rows", toJson (table.rows.map (fun r => Json.arr #[toJson r.1, toJson r.2]))),
    ("edges", toJson (table.edges.map (fun e => Json.arr #[
      toJson (e.1.map Fin.val), toJson (if 2 ≤ e.1.length then e.2 + 1 else e.2)])))]

def preference (weights : List Nat) (aspiration : Option ParetoAspiration.Parameters) :
    ParetoAspiration.Preference :=
  match aspiration with
  | none => .linear weights
  | some parameters => .aspiration parameters

def checkpoint (packed : Packed) : Json :=
  Json.mkObj [("schema", toJson (1 : Nat)),
    ("instance", tableJson packed.core.table),
    ("prior_batches", toJson packed.history.priorBatches),
    ("epoch_batches", toJson packed.history.epochBatches),
    ("horizon", toJson packed.history.horizon),
    ("initial_weights", toJson packed.history.initialWeights),
    ("initial_preference", OnlinePareto.preferenceJson
      (preference packed.history.initialWeights packed.history.initialAspiration)),
    ("weights", toJson packed.core.policy.weights),
    ("preference", OnlinePareto.preferenceJson (OnlinePolicy.preferenceOf packed.core.policy)),
    ("next_seq", toJson packed.core.policy.nextSeq), ("epoch", toJson packed.core.policy.epoch)]

def startAt (input : OnlineHma.Input)
    (execution : HmaQualification.Session (OnlineHma.instanceOf input.table))
    (horizon : Nat) (weights : List Nat) (aspiration : Option ParetoAspiration.Parameters) :
    Except String OnlineQualification.Packed := do
  if horizon = 0 ∧ 0 < execution.remaining.length then
    throw "remaining evidence needs a positive decision horizon"
  let model ← OnlineController.decode (OnlineQualification.scheduleModel input.table.rows.size horizon)
  let position := execution.state.val.rows.length * (horizon + 1) + horizon
  let state ← OnlineController.bounded (model.n + 1) (toJson position)
  return ⟨input.n, input.m, input.table, execution,
    OnlinePolicy.start model weights horizon state aspiration, horizon⟩

def appendEpoch (old : Packed) (input : OnlineHma.Input) (horizon : Nat)
    (weights : List Nat) (aspiration : Option ParetoAspiration.Parameters) : Except String Packed := do
  if old.core.table.scope != input.table.scope then throw "arrival changed schema scope"
  if old.core.table.domains != input.table.domains then throw "arrival changed declared domains"
  if hn : input.n = old.core.n then
    if hm : input.m = old.core.m then
      let table : OnlineHma.Table old.core.n old.core.m := hn ▸ hm ▸ input.table
      if table.edges != old.core.table.edges then throw "arrival changed interaction edges"
      if prefixRows : table.rows.toList.take old.core.table.rows.size = old.core.table.rows.toList then
        let I := OnlineHma.instanceOf old.core.table
        let J := OnlineHma.instanceOf table
        let extra := (table.rows.toList.drop old.core.table.rows.size).map
          (fun r a => (r.1[a.val]?).getD "")
        have extended : J.contract = I.contract ++ extra := by
          change table.rows.toList.map _ = old.core.table.rows.toList.map _ ++
            (table.rows.toList.drop old.core.table.rows.size).map _
          rw [← prefixRows, ← List.map_append, List.take_append_drop]
        if compatible : HmaExecutable.Compatible I J old.core.execution.state.val.rows then
          let execution := HmaQualification.extend old.core.execution extra compatible extended
          let next ← startAt ⟨old.core.n, old.core.m, table⟩ execution horizon weights aspiration
          let core := {next with policy := {next.policy with
            nextSeq := old.core.policy.nextSeq + 1, epoch := old.core.policy.epoch + 1}}
          return ⟨core, ⟨(allBatches old.history).filter (fun k => k != 0), [],
            horizon, weights, aspiration⟩⟩
        else throw "arrival changed processed observations"
      else throw "arrival must preserve the complete old row prefix"
    else throw "arrival changed component dimensions"
  else throw "arrival changed axis dimensions"

def decodeChoice (weightsJson preferenceJson : Json) :
    Except String (List Nat × Option ParetoAspiration.Parameters) := do
  let weights ← OnlineController.costList 3 weightsJson
  match ← OnlinePareto.decodePreference 3 preferenceJson with
  | .linear declared =>
    if declared != weights then throw "checkpoint linear preference disagrees with weights"
    return (weights, none)
  | .aspiration parameters => return (weights, some parameters)

def decodeBatches (value : Json) : Except String (List Nat) :=
  value.getArr? >>= fun values => values.toList.mapM Json.getNat?

/- Replay records only the branch actually executed, not every past preference.
   Every original selected branch has a current frontier witness.  Selecting
   such a witness by its constructive aspiration parameters restores exactly
   the same immediate cost, successor and residual commitment. -/
def replayBatch (old : OnlineQualification.Packed) (batch : Nat) :
    Except String OnlineQualification.Packed := do
  let point? := (ParametricPareto.frontier old.policy.pareto.val).find? (fun point =>
    old.policy.records.val.any (fun record =>
      record.id == point.id &&
        match OnlinePolicy.rootAction record.policy with
        | none => false
        | some action => action.val == batch))
  let some point := point? | throw "checkpoint batch has no feasible frontier witness"
  let parameters := ParetoAspiration.coverageParameters old.policy.table.raw.dimensions point
  let selected := {old with policy := OnlinePolicy.withPreference old.policy (.aspiration parameters)}
  let receipt ← OnlineQualification.execute selected
  if receipt.action.val != batch then throw "checkpoint branch selection disagrees with witness"
  return OnlineQualification.applyReceipt selected receipt

def replayEpoch (old : OnlineQualification.Packed) : List Nat → Except String OnlineQualification.Packed
  | [] => .ok old
  | batch :: batches => do replayEpoch (← replayBatch old batch) batches

def restoreChecked (value : Json) : Except String {packed : Packed // historyConsistent packed = true} := do
  OnlineHma.keys value ["schema", "instance", "prior_batches", "epoch_batches", "horizon",
    "initial_weights", "initial_preference", "weights", "preference", "next_seq", "epoch"]
  if (← (← value.getObjVal? "schema").getNat?) != 1 then throw "unsupported qualification checkpoint schema"
  let input ← OnlineHma.decode (← value.getObjVal? "instance")
  let prior ← decodeBatches (← value.getObjVal? "prior_batches")
  let batches ← decodeBatches (← value.getObjVal? "epoch_batches")
  if (prior ++ batches).sum > input.table.rows.size then throw "checkpoint batches exceed the corpus"
  let horizon ← (← value.getObjVal? "horizon").getNat?
  if batches.length > horizon then throw "checkpoint batches exceed the decision horizon"
  let (initialWeights, initialAspiration) ← decodeChoice
    (← value.getObjVal? "initial_weights") (← value.getObjVal? "initial_preference")
  let (weights, aspiration) ← decodeChoice (← value.getObjVal? "weights") (← value.getObjVal? "preference")
  let nextSeq ← (← value.getObjVal? "next_seq").getNat?
  let epoch ← (← value.getObjVal? "epoch").getNat?
  if epoch = 0 ∧ !prior.isEmpty then throw "initial epoch cannot have earlier batch receipts"
  if nextSeq ≤ epoch + prior.length + batches.length then
    throw "checkpoint clock precedes its arrivals and executed batches"
  let execution := HmaQualification.replay
    (HmaQualification.start (OnlineHma.instanceOf input.table) (OnlineHma.finRange_nodup input.m)) prior
  let initial ← startAt input execution horizon initialWeights initialAspiration
  let restored ← replayEpoch initial batches
  let core := {restored with policy := {restored.policy with
    weights := weights, aspiration := aspiration, nextSeq := nextSeq, epoch := epoch}}
  let result : Packed := ⟨core, ⟨prior, batches, horizon, initialWeights, initialAspiration⟩⟩
  if consistent : historyConsistent result = true then return ⟨result, consistent⟩
  else throw "checkpoint replay summary mismatch"

def restore (value : Json) : Except String Packed :=
  match restoreChecked value with
  | .error message => .error message
  | .ok packed => .ok packed.val

def applyReceipt (old : Packed) (receipt : OnlineQualification.Receipt old.core) : Packed :=
  ⟨OnlineQualification.applyReceipt old.core receipt,
    {old.history with epochBatches := old.history.epochBatches ++ [receipt.action.val]}⟩

def forward (old : Packed) (request : Json) : Except String (Packed × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "tick" then
    OnlineHma.keys request ["op", "seq", "epoch"]
    let receipt ← OnlineQualification.execute old.core
    let next := applyReceipt old receipt
    return (next, OnlineQualification.observe next.core (OnlinePolicy.observeIdle next.core.policy)
      receipt.execution.2[0]! (OnlineQualification.receiptJson old.core receipt))
  else
    let (core, observation) ← OnlineQualification.step (some old.core) request
    return (⟨core, old.history⟩, observation)

def step (old : Option Packed) (request : Json) : Except String (Packed × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "start" then
    if old.isSome then throw "qualification session already started"
    let (core, observation) ← OnlineQualification.step none request
    return (⟨core, initialHistory core⟩, observation)
  else if op = "restore" then
    OnlineHma.keys request ["op", "checkpoint"]
    if old.isSome then throw "restore needs a fresh qualification process"
    let next ← restore (← request.getObjVal? "checkpoint")
    let observation := OnlineQualification.observe next.core (OnlinePolicy.observeIdle next.core.policy)
    return (next, observation.setObjVal! "restoration"
      (Json.mkObj [("pairs", toJson next.core.execution.cumulative),
        ("policy_profiles", toJson next.core.policy.coldProfiles),
        ("policy_comparisons", toJson next.core.policy.coldComparisons)]))
  else
    let some old := old | throw "qualification session not started"
    let seq ← (← request.getObjVal? "seq").getNat?
    let epoch ← (← request.getObjVal? "epoch").getNat?
    if seq != old.core.policy.nextSeq || epoch != old.core.policy.epoch then
      throw "stale qualification sequence or epoch"
    if op = "append" then
      OnlinePareto.optionalKeys request ["op", "seq", "epoch", "instance", "horizon"] ["weights", "preference"]
      if !(historyConsistent old) then throw "carried qualification replay witness disagrees"
      let input ← OnlineHma.decode (← request.getObjVal? "instance")
      let horizon ← (← request.getObjVal? "horizon").getNat?
      let weights := (← OnlinePareto.initialWeights 3 request).toList
      let (weights, aspiration) ← match request.getObjVal? "preference" with
        | .error _ => pure (weights, none)
        | .ok value => match ← OnlinePareto.decodePreference 3 value with
          | .linear replacement => pure (replacement, none)
          | .aspiration parameters => pure (weights, some parameters)
      let next ← appendEpoch old input horizon weights aspiration
      let observation := OnlineQualification.observe next.core (OnlinePolicy.observeWork next.core.policy true)
      return (next, observation.setObjVal! "arrival"
        (Json.mkObj [("new_rows", toJson (input.table.rows.size - old.core.table.rows.size)),
          ("retained_rows", toJson old.core.execution.state.val.rows.length),
          ("pair_evaluations", toJson (0 : Nat)), ("new_commitment", toJson true)]))
    else if op = "checkpoint" then
      OnlineHma.keys request ["op", "seq", "epoch"]
      if !(historyConsistent old) then throw "carried qualification replay witness disagrees"
      let observation := OnlineQualification.observe old.core (OnlinePolicy.observeIdle old.core.policy)
      return (old, observation.setObjVal! "checkpoint" (checkpoint old))
    else forward old request

theorem historyConsistent_exact (packed : Packed) : historyConsistent packed = true ↔
    (allBatches packed.history).sum = packed.core.execution.state.val.rows.length ∧
    ((allBatches packed.history).filter (fun k => k != 0)).length = packed.core.execution.batches ∧
    ((allBatches packed.history).map (fun k => k ^ 2)).sum = packed.core.execution.tariff ∧
    packed.history.epochBatches.length + packed.core.policy.horizon = packed.history.horizon := by
  simp only [historyConsistent, decide_eq_true_eq]

theorem restore_consistent (value : Json) (packed : Packed)
    (accepted : restore value = .ok packed) : historyConsistent packed = true := by
  unfold restore at accepted
  cases result : restoreChecked value with
  | error message => simp [result] at accepted
  | ok checked =>
    simp only [result, Except.ok.injEq] at accepted
    cases accepted
    exact checked.property

theorem restore_recomputed_summaries (value : Json) (packed : Packed)
    (accepted : restore value = .ok packed) :
    packed.core.execution.cumulative = HmaIncremental.cumulativePairs (allBatches packed.history).sum ∧
    packed.core.execution.batches = ((allBatches packed.history).filter (fun k => k != 0)).length ∧
    packed.core.execution.tariff = ((allBatches packed.history).map (fun k => k ^ 2)).sum ∧
    packed.core.policy.horizon + packed.history.epochBatches.length = packed.history.horizon := by
  obtain ⟨rows, batches, tariff, horizon⟩ :=
    (historyConsistent_exact packed).mp (restore_consistent value packed accepted)
  refine ⟨?_, batches.symm, tariff.symm, ?_⟩
  · rw [packed.core.execution.cumulative_exact, ← rows]
  · omega

theorem natSum_append (left right : List Nat) :
    (left ++ right).sum = left.sum + right.sum := by
  induction left with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem applyReceipt_history_consistent (old : Packed)
    (consistent : historyConsistent old = true) (receipt : OnlineQualification.Receipt old.core) :
    historyConsistent (applyReceipt old receipt) = true := by
  obtain ⟨rows, batches, tariff, horizon⟩ := (historyConsistent_exact old).mp consistent
  have nextRows : receipt.execution.1.state.val.rows.length =
      old.core.execution.state.val.rows.length + receipt.action.val := by
    rw [receipt.executed, HmaQualification.perform_rows, List.length_append,
      List.length_reverse, List.length_take, Nat.min_eq_left receipt.bounded]
    omega
  have nextBatches : receipt.execution.1.batches = old.core.execution.batches +
      (if receipt.action.val = 0 then 0 else 1) := by
    rw [receipt.executed, HmaQualification.perform_batches,
      HmaQualification.perform_cost_bounded _ _ receipt.bounded]
    rfl
  have nextTariff : receipt.execution.1.tariff =
      old.core.execution.tariff + receipt.action.val ^ 2 := by
    rw [receipt.executed, HmaQualification.perform_tariff,
      HmaQualification.perform_cost_bounded _ _ receipt.bounded]
    rfl
  have nextHorizon := receipt.horizonDecreased
  apply (historyConsistent_exact _).mpr
  have joined : allBatches (applyReceipt old receipt).history =
      allBatches old.history ++ [receipt.action.val] := (List.append_assoc ..).symm
  simp only [joined]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (allBatches old.history ++ [receipt.action.val]).sum = receipt.execution.1.state.val.rows.length
    simp [natSum_append, rows, nextRows]
  · change ((allBatches old.history ++ [receipt.action.val]).filter (fun k => k != 0)).length =
      receipt.execution.1.batches
    by_cases zero : receipt.action.val = 0
    · simp [List.filter_append, zero, nextBatches, batches]
    · simp [List.filter_append, zero, nextBatches, batches]
  · change ((allBatches old.history ++ [receipt.action.val]).map (fun k => k ^ 2)).sum =
      receipt.execution.1.tariff
    simp [List.map_append, natSum_append, tariff, nextTariff]
  · change (old.history.epochBatches ++ [receipt.action.val]).length +
      receipt.nextPolicy.horizon = old.history.horizon
    simp only [List.length_append, List.length_singleton]
    omega

theorem current_original_output (packed : Packed) :
    (HmaQualification.output packed.core.execution HmaCertified.finLexPrefer).value =
      HmaCertified.render
        (HmaIncremental.withContract (OnlineHma.instanceOf packed.core.table)
          packed.core.execution.state.val.rows)
        (Hma.livelist (HmaIncremental.withContract (OnlineHma.instanceOf packed.core.table)
          packed.core.execution.state.val.rows)) HmaCertified.finLexPrefer :=
  HmaQualification.output_original _ _

theorem current_cumulative_pairs (packed : Packed) :
    2 * packed.core.execution.cumulative = packed.core.execution.state.val.rows.length *
      (packed.core.execution.state.val.rows.length - 1) :=
  HmaQualification.cumulative_pair_work _

theorem current_committed_ledger (packed : Packed) :
    OnlinePolicy.Ledger packed.core.policy.table.raw.dimensions
      packed.core.policy.spent packed.core.policy.budget packed.core.policy.initialBound :=
  packed.core.policy.ledger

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

end StreamingQualification
