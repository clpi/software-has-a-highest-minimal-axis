import ReconcileTotality
import OnlineHma

namespace OnlineHmaTotality

open OnlineHma HmaReplay Lean

def Matched (packed : Packed) : Prop :=
  RowsMatch (instanceOf packed.table) packed.session.state.val.rows

def batchValue (packed : Packed) : HmaCertified.Rendered (Fin packed.n) (Fin packed.m) :=
  (solve (instanceOf packed.table) (finRange_nodup packed.m) HmaCertified.finLexPrefer).value

def inputBatchJson (input : Input) : Json :=
  resultJson (solve (instanceOf input.table) (finRange_nodup input.m)
    HmaCertified.finLexPrefer).value

theorem start_matched (input : Input) : Matched (OnlineHma.start input) :=
  start_rowsMatch (instanceOf input.table) (finRange_nodup input.m)

theorem checkpoint_matched (old : Packed) : Matched (checkpoint old) :=
  start_rowsMatch (instanceOf old.table) (finRange_nodup old.m)

theorem finish_matches_batch (packed : Packed) (matched : Matched packed) :
    ∃ output,
      finish (instanceOf packed.table) packed.session.state HmaCertified.finLexPrefer = some output ∧
      output.value = batchValue packed :=
  HmaReconcile.finish_total (instanceOf packed.table) packed.session.state matched
    HmaCertified.finLexPrefer

theorem advance_same_dimensions_total (old : Packed) (table : Table old.n old.m)
    (scope : old.table.scope = table.scope) (domains : old.table.domains = table.domains)
    (seq epoch : Nat) (hseq : seq = old.session.nextSeq) (hepoch : epoch = old.session.epoch) :
    ∃ next additions removals,
      OnlineHma.advance old ⟨old.n, old.m, table⟩ seq epoch = .ok (next, additions, removals) ∧
      Matched next ∧
      resultJson (batchValue next) = inputBatchJson ⟨old.n, old.m, table⟩ ∧
      next.session.nextSeq = old.session.nextSeq + 1 ∧ next.session.epoch = old.session.epoch := by
  obtain ⟨session, additions, removals, output, ha, hm, _, _, hs, he⟩ :=
    HmaReconcile.advance_total (instanceOf old.table) (instanceOf table) old.session rfl rfl
      seq epoch hseq hepoch HmaCertified.finLexPrefer
  refine ⟨⟨old.n, old.m, table, session⟩, additions, removals, ?_, hm, rfl, hs, he⟩
  simp [OnlineHma.advance, scope, domains, ha]
  rfl

theorem advance_total (old : Packed) (input : Input)
    (hn : input.n = old.n) (hm : input.m = old.m)
    (scope : old.table.scope = input.table.scope)
    (domains : old.table.domains = input.table.domains)
    (seq epoch : Nat) (hseq : seq = old.session.nextSeq) (hepoch : epoch = old.session.epoch) :
    ∃ next additions removals,
      OnlineHma.advance old input seq epoch = .ok (next, additions, removals) ∧
      Matched next ∧
      resultJson (batchValue next) = inputBatchJson input ∧
      next.session.nextSeq = old.session.nextSeq + 1 ∧ next.session.epoch = old.session.epoch := by
  cases old with
  | mk n m table session =>
    cases input with
    | mk ni mi nextTable =>
      dsimp at hn hm scope domains hseq hepoch ⊢
      subst ni
      subst mi
      exact advance_same_dimensions_total ⟨n, m, table, session⟩ nextTable scope domains
        seq epoch hseq hepoch

theorem rebase_total (old : Packed) (input : Input) (seq epoch : Nat)
    (hseq : seq = old.session.nextSeq) (hepoch : epoch = old.session.epoch) :
    ∃ next, OnlineHma.rebase old input seq epoch = .ok next ∧ Matched next ∧
      resultJson (batchValue next) = inputBatchJson input ∧
      next.session.nextSeq = old.session.nextSeq + 1 ∧ next.session.epoch = old.session.epoch + 1 := by
  obtain ⟨session, output, ha, hm, _, _, hs, he⟩ :=
    HmaReconcile.rebase_total (instanceOf old.table) (instanceOf input.table)
      (finRange_nodup input.m) old.session seq epoch hseq hepoch HmaCertified.finLexPrefer
  refine ⟨⟨input.n, input.m, input.table, session⟩, ?_, hm, rfl, hs, he⟩
  simp [OnlineHma.rebase, ha]
  rfl

theorem pure_ite_yield {α : Type} (p : Prop) [Decidable p] (yes no : α) :
    (if p then (pure (ForInStep.yield yes) : Except String (ForInStep α))
      else pure (ForInStep.yield no)) = pure (ForInStep.yield (if p then yes else no)) := by
  split <;> rfl

theorem observe_total (packed : Packed) (additions removals : Nat) (matched : Matched packed) :
    ∃ observation, OnlineHma.observe packed additions removals = .ok observation ∧
      observation.getObjVal? "result" = .ok (resultJson (batchValue packed)) := by
  obtain ⟨output, hf, heq⟩ := finish_matches_batch packed matched
  simp only [OnlineHma.observe, hf, pure_bind, pure_ite_yield, List.forIn_pure_yield_eq_foldl]
  refine ⟨_, rfl, ?_⟩
  rw [← heq]
  rfl

theorem advance_observe_total (old : Packed) (input : Input)
    (hn : input.n = old.n) (hm : input.m = old.m)
    (scope : old.table.scope = input.table.scope)
    (domains : old.table.domains = input.table.domains)
    (seq epoch : Nat) (hseq : seq = old.session.nextSeq) (hepoch : epoch = old.session.epoch) :
    ∃ next additions removals observation,
      OnlineHma.advance old input seq epoch = .ok (next, additions, removals) ∧
      OnlineHma.observe next additions removals = .ok observation ∧
      observation.getObjVal? "result" = .ok (inputBatchJson input) ∧
      next.session.nextSeq = old.session.nextSeq + 1 ∧ next.session.epoch = old.session.epoch := by
  obtain ⟨next, additions, removals, ha, matched, hb, hs, he⟩ :=
    advance_total old input hn hm scope domains seq epoch hseq hepoch
  obtain ⟨observation, ho, hv⟩ := observe_total next additions removals matched
  exact ⟨next, additions, removals, observation, ha, ho, by rw [hv, hb], hs, he⟩

theorem rebase_observe_total (old : Packed) (input : Input) (seq epoch : Nat)
    (hseq : seq = old.session.nextSeq) (hepoch : epoch = old.session.epoch) :
    ∃ next observation, OnlineHma.rebase old input seq epoch = .ok next ∧
      OnlineHma.observe next (input.table.rows.size * (input.table.rows.size - 1) / 2) 0 =
        .ok observation ∧
      observation.getObjVal? "result" = .ok (inputBatchJson input) ∧
      next.session.nextSeq = old.session.nextSeq + 1 ∧ next.session.epoch = old.session.epoch + 1 := by
  obtain ⟨next, ha, matched, hb, hs, he⟩ := rebase_total old input seq epoch hseq hepoch
  obtain ⟨observation, ho, hv⟩ := observe_total next
    (input.table.rows.size * (input.table.rows.size - 1) / 2) 0 matched
  exact ⟨next, observation, ha, ho, by rw [hv, hb], hs, he⟩

theorem start_observe_total (input : Input) :
    ∃ observation,
      OnlineHma.observe (OnlineHma.start input)
        (input.table.rows.size * (input.table.rows.size - 1) / 2) 0 = .ok observation ∧
      observation.getObjVal? "result" = .ok (inputBatchJson input) :=
  observe_total (OnlineHma.start input) _ _ (start_matched input)

theorem checkpoint_observe_total (old : Packed) :
    ∃ observation,
      OnlineHma.observe (checkpoint old)
        (old.table.rows.size * (old.table.rows.size - 1) / 2) 0 = .ok observation ∧
      observation.getObjVal? "result" = .ok (resultJson (batchValue old)) :=
  observe_total (checkpoint old) _ _ (checkpoint_matched old)

end OnlineHmaTotality
