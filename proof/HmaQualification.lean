import ReconcileTotality

namespace HmaQualification

open Hma HmaIncremental HmaExecutable HmaCertified

variable {A V B W : Type} [DecidableEq A] [DecidableEq B]
  [DecidableEq V] [DecidableEq W]
  [BEq A] [LawfulBEq A] [Hashable A] [BEq B] [LawfulBEq B] [Hashable B]

structure Session (I : Inst A V B W) where
  state : HmaReplay.Certified I
  remaining : List (A → V)
  partition : state.val.rows.reverse ++ remaining = I.contract
  cumulative : Nat
  cumulative_exact : cumulative = cumulativePairs state.val.rows.length
  batches : Nat
  tariff : Nat

def start (I : Inst A V B W) (hn : I.comps.Nodup) : Session I :=
  { state := ⟨HmaExecutable.empty, empty_valid I hn⟩
    remaining := I.contract
    partition := rfl
    cumulative := 0
    cumulative_exact := rfl
    batches := 0
    tariff := 0 }

def perform {I : Inst A V B W} (s : Session I) (k : Nat) : Session I × List Nat :=
  let taken := s.remaining.take k
  let result := HmaReplay.insertRows I s.state taken
  let batch := if taken.length = 0 then 0 else 1
  let tariff := taken.length ^ 2
  let next : Session I :=
    { state := result.1
      remaining := s.remaining.drop k
      partition := by
        rw [HmaReconcile.insertRows_rows]
        simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
        rw [List.take_append_drop]
        exact s.partition
      cumulative := s.cumulative + result.2
      cumulative_exact := by
        have hc := HmaReplay.insertRows_cumulative_pairs I s.state taken
        rw [pairs_length, pairs_length] at hc
        simpa only [s.cumulative_exact, Nat.add_comm] using hc
      batches := s.batches + batch
      tariff := s.tariff + tariff }
  (next, [result.2, batch, tariff])

def output {I : Inst A V B W} (s : Session I) (prefer : List A → List A → Bool) :
    HmaReplay.Output (withContract I s.state.val.rows) :=
  ⟨renderState I s.state.val prefer, renderState_correct I s.state.val s.state.property prefer⟩

def replay {I : Inst A V B W} (s : Session I) : List Nat → Session I
  | [] => s
  | k :: ks => replay (perform s k).1 ks

def costs {I : Inst A V B W} (s : Session I) : List Nat → List (List Nat)
  | [] => []
  | k :: ks => (perform s k).2 :: costs (perform s k).1 ks

omit [LawfulBEq A] in
theorem start_summary (I : Inst A V B W) (hn : I.comps.Nodup) :
    (start I hn).state.val.rows = [] ∧ (start I hn).remaining = I.contract ∧
      (start I hn).cumulative = 0 ∧ (start I hn).batches = 0 ∧ (start I hn).tariff = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem perform_zero {I : Inst A V B W} (s : Session I) :
    perform s 0 = (s, [0, 0, 0]) := by
  rfl

omit [LawfulBEq A] in
theorem conservation {I : Inst A V B W} (s : Session I) :
    s.state.val.rows.length + s.remaining.length = I.contract.length := by
  have h := congrArg List.length s.partition
  simpa only [List.length_append, List.length_reverse] using h

omit [LawfulBEq A] in
theorem processed_prefix {I : Inst A V B W} (s : Session I) :
    s.state.val.rows.reverse = I.contract.take s.state.val.rows.length := by
  rw [← s.partition]
  simp

omit [LawfulBEq A] in
theorem remaining_suffix {I : Inst A V B W} (s : Session I) :
    s.remaining = I.contract.drop s.state.val.rows.length := by
  rw [← s.partition]
  simp

omit [LawfulBEq A] in
theorem cumulative_pair_work {I : Inst A V B W} (s : Session I) :
    2 * s.cumulative = s.state.val.rows.length * (s.state.val.rows.length - 1) := by
  rw [s.cumulative_exact]
  exact cumulativePairs_twice _

theorem perform_state {I : Inst A V B W} (s : Session I) (k : Nat) :
    (perform s k).1.state = (HmaReplay.insertRows I s.state (s.remaining.take k)).1 := rfl

theorem perform_rows {I : Inst A V B W} (s : Session I) (k : Nat) :
    (perform s k).1.state.val.rows = (s.remaining.take k).reverse ++ s.state.val.rows :=
  HmaReconcile.insertRows_rows I s.state (s.remaining.take k)

theorem perform_remaining {I : Inst A V B W} (s : Session I) (k : Nat) :
    (perform s k).1.remaining = s.remaining.drop k := rfl

theorem perform_cost {I : Inst A V B W} (s : Session I) (k : Nat) :
    (perform s k).2 =
      [s.state.val.rows.length * (s.remaining.take k).length + cumulativePairs (s.remaining.take k).length,
       if (s.remaining.take k).length = 0 then 0 else 1, (s.remaining.take k).length ^ 2] := by
  change [(HmaReplay.insertRows I s.state (s.remaining.take k)).2, _, _] = _
  rw [HmaReplay.insertRows_work, HmaReplay.insertWork_closed]

theorem perform_cost_bounded {I : Inst A V B W} (s : Session I) (k : Nat)
    (bounded : k ≤ s.remaining.length) :
    (perform s k).2 =
      [s.state.val.rows.length * k + cumulativePairs k, if k = 0 then 0 else 1, k ^ 2] := by
  simpa only [List.length_take, Nat.min_eq_left bounded] using perform_cost s k

theorem perform_cumulative {I : Inst A V B W} (s : Session I) (k : Nat) :
    (perform s k).1.cumulative = s.cumulative + (perform s k).2[0]! := by
  rfl

theorem perform_batches {I : Inst A V B W} (s : Session I) (k : Nat) :
    (perform s k).1.batches = s.batches + (perform s k).2[1]! := by
  rfl

theorem perform_tariff {I : Inst A V B W} (s : Session I) (k : Nat) :
    (perform s k).1.tariff = s.tariff + (perform s k).2[2]! := by
  rfl

theorem perform_receipt_length {I : Inst A V B W} (s : Session I) (k : Nat) :
    (perform s k).2.length = 3 := rfl

omit [LawfulBEq A] in
theorem output_original {I : Inst A V B W} (s : Session I)
    (prefer : List A → List A → Bool) :
    (output s prefer).value =
      render (withContract I s.state.val.rows) (Hma.livelist (withContract I s.state.val.rows)) prefer := by
  change render (withContract I s.state.val.rows) (liveList I s.state.val) prefer = _
  rw [funext (liveList_exact I s.state.val s.state.property)]

omit [LawfulBEq A] in
theorem completed_rows_match {I : Inst A V B W} (s : Session I)
    (complete : s.remaining = []) : HmaReplay.RowsMatch I s.state.val.rows := by
  have hp : s.state.val.rows.reverse = I.contract := by simpa [complete] using s.partition
  refine ⟨?_, ?_⟩
  · intro x hx
    apply (HmaReplay.present_iff I I.contract x).mpr
    rw [← hp]
    exact List.mem_reverse.mpr hx
  · intro x hx
    apply (HmaReplay.present_iff I s.state.val.rows x).mpr
    rw [← hp] at hx
    exact List.mem_reverse.mp hx

theorem completed_output_original {I : Inst A V B W} (s : Session I)
    (complete : s.remaining = []) (prefer : List A → List A → Bool) :
    (output s prefer).value = (HmaReplay.solve I s.state.property.1 prefer).value := by
  change render (withContract I s.state.val.rows) (liveList I s.state.val) prefer = _
  rw [funext (HmaReplay.matched_liveness I s.state (completed_rows_match s complete)),
    HmaReconcile.solve_original_value]
  rfl

omit [LawfulBEq A] in
theorem completed_cumulative {I : Inst A V B W} (s : Session I)
    (complete : s.remaining = []) : s.cumulative = cumulativePairs I.contract.length := by
  have hc := conservation s
  simp only [complete, List.length_nil, Nat.add_zero] at hc
  rw [s.cumulative_exact, hc]

theorem replay_remaining {I : Inst A V B W} (s : Session I) (schedule : List Nat) :
    (replay s schedule).remaining = s.remaining.drop schedule.sum := by
  induction schedule generalizing s with
  | nil => simp [replay]
  | cons k ks ih =>
    rw [replay, ih, perform_remaining, List.drop_drop]
    simp only [List.sum_cons, Nat.add_comm]

theorem replay_processed {I : Inst A V B W} (s : Session I) (schedule : List Nat) :
    (replay s schedule).state.val.rows.length =
      s.state.val.rows.length + min schedule.sum s.remaining.length := by
  have before := conservation s
  have after := conservation (replay s schedule)
  rw [replay_remaining, List.length_drop] at after
  omega

theorem replay_cumulative {I : Inst A V B W} (s : Session I) (schedule : List Nat) :
    (replay s schedule).cumulative =
      cumulativePairs (s.state.val.rows.length + min schedule.sum s.remaining.length) := by
  rw [(replay s schedule).cumulative_exact, replay_processed]

theorem replay_cost_summaries {I : Inst A V B W} (s : Session I) (schedule : List Nat) :
    (replay s schedule).cumulative = s.cumulative + ((costs s schedule).map (fun r => r[0]!)).sum ∧
      (replay s schedule).batches = s.batches + ((costs s schedule).map (fun r => r[1]!)).sum ∧
      (replay s schedule).tariff = s.tariff + ((costs s schedule).map (fun r => r[2]!)).sum := by
  induction schedule generalizing s with
  | nil => simp [replay, costs]
  | cons k ks ih =>
    obtain ⟨hc, hb, ht⟩ := ih (perform s k).1
    simp only [replay, costs, List.map_cons, List.sum_cons]
    rw [hc, hb, ht, perform_cumulative, perform_batches, perform_tariff]
    exact ⟨Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..⟩

theorem replay_same_prefix {I : Inst A V B W} (s : Session I) (left right : List Nat)
    (same : left.sum = right.sum) :
    (replay s left).state.val.rows = (replay s right).state.val.rows := by
  have hp : (replay s left).state.val.rows.reverse = (replay s right).state.val.rows.reverse := by
    rw [processed_prefix, processed_prefix, replay_processed, replay_processed, same]
  simpa only [List.reverse_reverse] using congrArg List.reverse hp

theorem replay_output_schedule_independent {I : Inst A V B W} (s : Session I)
    (left right : List Nat) (same : left.sum = right.sum) (prefer : List A → List A → Bool) :
    (output (replay s left) prefer).value = (output (replay s right) prefer).value := by
  rw [output_original, output_original, replay_same_prefix s left right same]

theorem replay_complete {I : Inst A V B W} (s : Session I) (schedule : List Nat)
    (covers : s.remaining.length ≤ schedule.sum) : (replay s schedule).remaining = [] := by
  rw [replay_remaining]
  exact List.drop_eq_nil_of_le covers

theorem replay_output_original {I : Inst A V B W} (s : Session I) (schedule : List Nat)
    (covers : s.remaining.length ≤ schedule.sum) (prefer : List A → List A → Bool) :
    (output (replay s schedule) prefer).value = (HmaReplay.solve I s.state.property.1 prefer).value :=
  completed_output_original (replay s schedule) (replay_complete s schedule covers) prefer

theorem replay_cumulative_complete {I : Inst A V B W} (s : Session I) (schedule : List Nat)
    (covers : s.remaining.length ≤ schedule.sum) :
    (replay s schedule).cumulative = cumulativePairs I.contract.length :=
  completed_cumulative (replay s schedule) (replay_complete s schedule covers)

theorem perform_all_complete {I : Inst A V B W} (s : Session I) :
    (perform s s.remaining.length).1.remaining = [] := by
  rw [perform_remaining]
  exact List.drop_length

theorem perform_all_output_original {I : Inst A V B W} (s : Session I)
    (prefer : List A → List A → Bool) :
    (output (perform s s.remaining.length).1 prefer).value =
      (HmaReplay.solve I s.state.property.1 prefer).value :=
  completed_output_original _ (perform_all_complete s) prefer

end HmaQualification
