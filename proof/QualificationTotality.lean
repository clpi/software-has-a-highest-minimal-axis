import OnlineQualification

namespace QualificationTotality

open OnlineQualification OptimalController

theorem allowed_bounded (total processed slots batch : Nat)
    (allowed : batch ∈ allowedBatches total processed slots) : batch ≤ total - processed := by
  by_cases first : total - processed = 0 ∨ slots = 0
  · simp only [allowedBatches, if_pos first] at allowed
    have zero := List.mem_singleton.mp allowed
    omega
  · simp only [allowedBatches, if_neg first] at allowed
    by_cases last : slots = 1
    · simp only [if_pos last] at allowed
      exact Nat.le_of_eq (List.mem_singleton.mp allowed)
    · simp only [if_neg last] at allowed
      obtain ⟨i, hi, hbatch⟩ := List.mem_map.mp allowed
      have bound := List.mem_range.mp hi
      omega

theorem allowed_positive (total processed slots batch : Nat)
    (unfinished : processed < total) (positive : 0 < slots)
    (allowed : batch ∈ allowedBatches total processed slots) : 0 < batch := by
  have remPositive : 0 < total - processed := by omega
  have first : ¬ (total - processed = 0 ∨ slots = 0) := by omega
  simp only [allowedBatches, if_neg first] at allowed
  split at allowed
  next => have hb := List.mem_singleton.mp allowed; omega
  next =>
    obtain ⟨i, _, hbatch⟩ := List.mem_map.mp allowed
    omega

theorem allowed_last (total processed batch : Nat)
    (allowed : batch ∈ allowedBatches total processed 1) : batch = total - processed := by
  by_cases empty : total - processed = 0
  · simpa [allowedBatches, empty] using allowed
  · simpa [allowedBatches, empty] using allowed

def Follows (total processed : Nat) : Nat → List Nat → Prop
  | 0, [] => True
  | horizon + 1, batch :: rest =>
      batch ∈ allowedBatches total processed (horizon + 1) ∧
        Follows total (processed + batch) horizon rest
  | _, _ => False

instance followsDecidable (total processed horizon : Nat) (schedule : List Nat) :
    Decidable (Follows total processed horizon schedule) := by
  induction horizon generalizing processed schedule with
  | zero => cases schedule <;> dsimp only [Follows] <;> infer_instance
  | succ h ih =>
    cases schedule with
    | nil => dsimp only [Follows]; infer_instance
    | cons k ks =>
      dsimp only [Follows]
      let _ := ih (processed + k) ks
      infer_instance

theorem follows_length (total processed horizon : Nat) (schedule : List Nat)
    (follows : Follows total processed horizon schedule) : schedule.length = horizon := by
  induction horizon generalizing processed schedule with
  | zero => cases schedule <;> simp_all [Follows]
  | succ h ih =>
    cases schedule with
    | nil => cases follows
    | cons k ks =>
      have tail := ih (processed + k) ks follows.2
      simp only [List.length_cons]
      omega

theorem follows_complete (total processed horizon : Nat) (schedule : List Nat)
    (bounded : processed ≤ total) (positive : 0 < horizon)
    (follows : Follows total processed horizon schedule) : processed + schedule.sum = total := by
  induction horizon generalizing processed schedule with
  | zero => omega
  | succ h ih =>
    cases schedule with
    | nil => cases follows
    | cons k ks =>
      obtain ⟨allowed, tail⟩ := follows
      have hk := allowed_bounded total processed (h + 1) k allowed
      cases h with
      | zero =>
        have terminal := follows_length total (processed + k) 0 ks tail
        have nil : ks = [] := List.length_eq_zero_iff.mp terminal
        have last := allowed_last total processed k allowed
        simp only [nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
      | succ h =>
        have rest := ih (processed + k) ks (by omega) (by omega) tail
        simp only [List.sum_cons]
        omega

theorem root_action_admissible {S : Type} {a o h : Nat}
    (M : Model Nat S (Fin a) (Fin o)) (state : S) (policy : Policy (Fin a) (Fin o) h)
    (action : Fin a) (found : OnlinePolicy.rootAction policy = some action)
    (valid : Admissible M state policy) : action ∈ M.actions state := by
  cases h with
  | zero => cases policy; cases found
  | succ h =>
    cases policy with
    | step chosen after =>
      have heq : chosen = action := Option.some.inj found
      exact heq ▸ valid.1

def BranchAgreement (old : Packed) : Prop :=
  old.policy.table.raw.dimensions = 3 ∧
  old.policy.state.val = old.execution.state.val.rows.length * (old.slots + 1) + old.policy.horizon ∧
  ∀ action ∈ (OnlineController.componentModel old.policy.table).actions old.policy.state,
    action.val ∈ allowedBatches (OnlineHma.instanceOf old.table).contract.length
      old.execution.state.val.rows.length old.policy.horizon ∧
    (0 : Fin (old.policy.o + 1)) ∈
      (OnlineController.componentModel old.policy.table).outcomes old.policy.state action ∧
    predicted old action = scheduledCosts old.execution.state.val.rows.length action.val ∧
    ((OnlineController.componentModel old.policy.table).next old.policy.state action 0).val =
      (old.execution.state.val.rows.length + action.val) * (old.slots + 1) + (old.policy.horizon - 1)

instance (old : Packed) : Decidable (BranchAgreement old) := by
  unfold BranchAgreement
  infer_instance

theorem restore_shape (old : OnlinePolicy.Packed) (horizon : Nat)
    (atlas : PolicyAtlas.Atlas (OnlineController.componentModel old.table) old.table.raw.dimensions horizon)
    (state : Fin (old.n + 1)) (budget spent : List Nat) (advanceClock cold : Bool)
    (next : OnlinePolicy.Packed)
    (accepted : OnlinePolicy.restore old horizon atlas state budget spent advanceClock cold = .ok next) :
    next.horizon = horizon ∧ next.state.val = state.val := by
  unfold OnlinePolicy.restore at accepted
  dsimp only at accepted
  split at accepted
  next feasible =>
    split at accepted
    next ledger => cases accepted; exact ⟨rfl, rfl⟩
    next denied => cases accepted
  next denied => cases accepted

theorem outcome_shape (old : OnlinePolicy.Packed)
    (record : ParetoPolicy.Record (Fin (old.n + 1)) (old.a + 1) (old.o + 1) old.horizon)
    (recordFound : OnlinePolicy.selectedRecord old = some record) (action : Fin (old.a + 1))
    (actionFound : OnlinePolicy.rootAction record.policy = some action) (out : Fin (old.o + 1))
    (supported : out ∈ (OnlineController.componentModel old.table).outcomes old.state action)
    (next : OnlinePolicy.Packed) (accepted : OnlinePolicy.acceptOutcome old out = .ok next) :
    next.horizon = old.horizon - 1 ∧
      next.state.val = ((OnlineController.componentModel old.table).next old.state action out).val := by
  simp only [OnlinePolicy.acceptOutcome, recordFound, actionFound, supported,
    not_true_eq_false, if_false] at accepted
  exact restore_shape old _ _ _ _ _ _ _ next accepted

theorem execute_total (old : Packed) (positive : 0 < old.policy.horizon)
    (agrees : BranchAgreement old) : ∃ receipt, execute old = .ok receipt := by
  obtain ⟨record, action, hr, ha, accepts⟩ := OnlinePolicy.positive_session_total old.policy positive
  have valid := (OnlinePolicy.selectedRecord_corresponds old.policy record hr).1.1
  have admissible := root_action_admissible (OnlineController.componentModel old.policy.table)
    old.policy.state record.policy action ha valid
  obtain ⟨allowed, supported, cost, successor⟩ := agrees.2.2 action admissible
  have conservation := HmaQualification.conservation old.execution
  have remain : (OnlineHma.instanceOf old.table).contract.length -
      old.execution.state.val.rows.length = old.execution.remaining.length := by omega
  have bounded : action.val ≤ old.execution.remaining.length := by
    rw [← remain]
    exact allowed_bounded _ _ _ _ allowed
  let actual := HmaQualification.perform old.execution action.val
  have measured : actual.2 = predicted old action := by
    rw [cost, HmaQualification.perform_cost_bounded old.execution action.val bounded]
    simp only [scheduledCosts, HmaReplay.insertWork_closed]
  obtain ⟨next, accepted⟩ := accepts 0 supported
  obtain ⟨horizon, state⟩ := outcome_shape old.policy record hr action ha 0 supported next accepted
  have length : actual.1.state.val.rows.length = old.execution.state.val.rows.length + action.val := by
    rw [HmaQualification.perform_state, HmaReplay.insertRows_length, List.length_take, Nat.min_eq_left bounded]
  have aligned : next.state.val = actual.1.state.val.rows.length * (old.slots + 1) + next.horizon := by
    rw [state, successor, length, horizon]
  have decreases : next.horizon + 1 = old.policy.horizon := by omega
  have complete : next.horizon = 0 → actual.1.remaining.length = 0 := by
    intro terminal
    have last : old.policy.horizon = 1 := by omega
    have hb : action.val = old.execution.remaining.length := by
      rw [last] at allowed
      exact (allowed_last _ _ _ allowed).trans remain
    rw [HmaQualification.perform_remaining, hb, List.drop_length]
    rfl
  let receipt : Receipt old := ⟨record, hr, action, ha, bounded, actual, rfl, measured, next,
    accepted, aligned, decreases, fun terminal => List.length_eq_zero_iff.mp (complete terminal)⟩
  refine ⟨receipt, ?_⟩
  dsimp only [actual] at measured aligned complete
  simp only [execute, agrees.1, agrees.2.1, bne_self_eq_false,
    Bool.false_eq_true, if_false, pure_bind]
  split
  next missing => rw [missing] at hr; cases hr
  next selected hs =>
    have heq : selected = record := Option.some.inj (hs.symm.trans hr)
    subst selected
    split
    next missing => rw [missing] at ha; cases ha
    next selected hs =>
      have heq : selected = action := Option.some.inj (hs.symm.trans ha)
      subst selected
      simp only [dif_pos bounded, dif_pos measured]
      split
      next message denied => rw [denied] at accepted; cases accepted
      next returned hs =>
        have heq : returned = next := Except.ok.inj (hs.symm.trans accepted)
        subst returned
        simp only [dif_pos aligned, dif_pos decreases, dif_pos complete]
        rfl

theorem admitted_schedule_completes
    {A V B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V] [DecidableEq W]
    [BEq A] [LawfulBEq A] [Hashable A] [BEq B] [LawfulBEq B] [Hashable B]
    {I : Hma.Inst A V B W} (s : HmaQualification.Session I) (horizon : Nat) (schedule : List Nat)
    (positive : 0 < horizon)
    (follows : Follows I.contract.length s.state.val.rows.length horizon schedule)
    (prefer : List A → List A → Bool) :
    (HmaQualification.replay s schedule).remaining = [] ∧
      (HmaQualification.replay s schedule).cumulative = HmaIncremental.cumulativePairs I.contract.length ∧
      (HmaQualification.output (HmaQualification.replay s schedule) prefer).value =
        (HmaReplay.solve I s.state.property.1 prefer).value := by
  have conservation := HmaQualification.conservation s
  have full := follows_complete I.contract.length s.state.val.rows.length horizon schedule
    (by omega) positive follows
  have covers : s.remaining.length ≤ schedule.sum := by omega
  exact ⟨HmaQualification.replay_complete s schedule covers,
    HmaQualification.replay_cumulative_complete s schedule covers,
    HmaQualification.replay_output_original s schedule covers prefer⟩

namespace Controls

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def raw : OnlineController.Raw 8 2 0 :=
  ⟨3, #[
    ⟨[0,0,0], [⟨0,[⟨0,0,[0,0,0]⟩]⟩]⟩,
    ⟨[0,0,0], [⟨2,[⟨0,6,[1,1,4]⟩]⟩]⟩,
    ⟨[0,0,0], [⟨1,[⟨0,4,[0,1,1]⟩]⟩,⟨2,[⟨0,7,[1,1,4]⟩]⟩]⟩,
    ⟨[0,0,0], [⟨0,[⟨0,3,[0,0,0]⟩]⟩]⟩,
    ⟨[0,0,0], [⟨1,[⟨0,6,[1,1,1]⟩]⟩]⟩,
    ⟨[0,0,0], [⟨1,[⟨0,7,[1,1,1]⟩]⟩]⟩,
    ⟨[0,0,0], [⟨0,[⟨0,6,[0,0,0]⟩]⟩]⟩,
    ⟨[0,0,0], [⟨0,[⟨0,6,[0,0,0]⟩]⟩]⟩,
    ⟨[0,0,0], [⟨0,[⟨0,7,[0,0,0]⟩]⟩]⟩]⟩

def model : OnlineController.Input := ⟨8,2,0,⟨raw, by decide⟩⟩

def table : OnlineHma.Table 1 1 :=
  ⟨"qualification-totality", #[#["0","1"]], #[(#["0"],#["0"]),(#["1"],#["1"])], []⟩

def session (weights : List Nat) (preference : Option ParetoAspiration.Parameters := none) : Packed :=
  ⟨1,1,table,HmaQualification.start (OnlineHma.instanceOf table) (OnlineHma.finRange_nodup 1),
    OnlinePolicy.start model weights 2 2 preference,2⟩

theorem branch_agreement (weights : List Nat) (preference : Option ParetoAspiration.Parameters) :
    BranchAgreement (session weights preference) := by
  change BranchAgreement (session [] none)
  decide

theorem native_execute_total (weights : List Nat) (preference : Option ParetoAspiration.Parameters) :
    ∃ receipt, execute (session weights preference) = .ok receipt :=
  execute_total _ (by change 0 < 2; decide) (branch_agreement weights preference)

theorem balanced_measured_cost :
    (execute (session [0,0,1])).toOption.map (fun r => r.execution.2) = some [0,1,1] := by decide

theorem single_measured_cost :
    (execute (session [0,1,0])).toOption.map (fun r => r.execution.2) = some [1,1,4] := by decide

theorem follows_split : Follows 2 0 2 [1,1] := by decide

theorem follows_single : Follows 2 0 2 [2,0] := by decide

theorem unfinished_last_refused : ¬ Follows 2 0 2 [1,0] := by decide

theorem excessive_batch_refused : ¬ Follows 2 0 2 [3,0] := by decide

def wrongCosts : OnlineController.Raw 8 2 0 :=
  {raw with rows := raw.rows.set! 2 (
    ⟨[0,0,0], [⟨1,[⟨0,4,[9,1,1]⟩]⟩,⟨2,[⟨0,7,[1,1,4]⟩]⟩]⟩)}

def wrongSuccessor : OnlineController.Raw 8 2 0 :=
  {raw with rows := raw.rows.set! 2 (
    ⟨[0,0,0], [⟨1,[⟨0,0,[0,1,1]⟩]⟩,⟨2,[⟨0,7,[1,1,4]⟩]⟩]⟩)}

def wrongDimensions : OnlineController.Raw 8 2 0 := {raw with dimensions := 2}

def badSession (source : OnlineController.Raw 8 2 0) (admitted : OnlineController.Admitted source) : Packed :=
  {session [0,0,1] with policy := OnlinePolicy.start ⟨8,2,0,⟨source, admitted⟩⟩ [0,0,1] 2 2}

theorem wrong_costs_incompatible : ¬ BranchAgreement (badSession wrongCosts (by decide)) := by decide

theorem wrong_successor_incompatible : ¬ BranchAgreement (badSession wrongSuccessor (by decide)) := by decide

theorem wrong_dimensions_incompatible : ¬ BranchAgreement (badSession wrongDimensions (by decide)) := by decide

theorem wrong_costs_execute_refused :
    (execute (badSession wrongCosts (by decide))).toOption.isNone = true := by decide

theorem wrong_successor_execute_refused :
    (execute (badSession wrongSuccessor (by decide))).toOption.isNone = true := by decide

theorem wrong_dimensions_execute_refused :
    (execute (badSession wrongDimensions (by decide))).toOption.isNone = true := by decide

end Controls

end QualificationTotality
