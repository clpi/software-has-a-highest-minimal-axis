import CertifiedReplay

/- Success and complete batch equivalence for the executed reconciliation.
   Retained configurations are derived from the current rows and new input. -/

namespace HmaReconcile

open Hma HmaIncremental HmaExecutable HmaCertified HmaReplay

variable {A V B W : Type} [DecidableEq A] [DecidableEq B]
  [DecidableEq V] [DecidableEq W]

theorem removeConfig_after_prefix (I : Inst A V B W) (x : A → V)
    (before after : List (A → V))
    (hne : ∀ y ∈ before, x ≠ y) :
    removeConfig I x (before ++ x :: after) = some (before ++ after) := by
  induction before with
  | nil => simp [removeConfig, (configEq_true_iff I x x).mpr rfl]
  | cons y ys ih =>
    have hxy : ¬ configEq I x y = true :=
      fun h => hne y (by simp) ((configEq_true_iff I x y).mp h)
    have ht : ∀ z ∈ ys, x ≠ z := fun z hz => hne z (by simp [hz])
    simp only [List.cons_append, removeConfig, if_neg hxy, ih ht, Option.map_some]
    rfl

variable [BEq A] [LawfulBEq A] [Hashable A]
  [BEq B] [LawfulBEq B] [Hashable B]

theorem eraseRows_filter_tail (I : Inst A V B W) (predicate : (A → V) → Bool)
    (tail : List (A → V)) (state : Certified I) (before : List (A → V))
    (hrows : state.val.rows = before ++ tail)
    (hbefore : ∀ x ∈ before, predicate x = true) :
    ∃ next work, eraseRows I state (tail.filter (fun x => !predicate x)) = some (next, work) ∧
      next.val.rows = before ++ tail.filter predicate := by
  induction tail generalizing state before with
  | nil => exact ⟨state, 0, rfl, by simpa using hrows⟩
  | cons x xs ih =>
    cases hx : predicate x with
    | true =>
      have hr : state.val.rows = (before ++ [x]) ++ xs := by
        simpa only [List.append_assoc, List.singleton_append] using hrows
      have hp : ∀ y ∈ before ++ [x], predicate y = true := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hbefore y hy
        · simpa only [List.mem_singleton.mp hy] using hx
      obtain ⟨next, work, hnext, hresult⟩ := ih state (before ++ [x]) hr hp
      refine ⟨next, work, ?_, ?_⟩
      · simpa [hx] using hnext
      · simpa [hx, List.append_assoc] using hresult
    | false =>
      have hne : ∀ y ∈ before, x ≠ y := by
        intro y hy heq
        have hp := hbefore y hy
        rw [← heq, hx] at hp
        contradiction
      let rows := before ++ xs
      let raw : State A V B := ⟨rows, removeKeys state.val.hist (rowKeys I x rows)⟩
      have hremove : HmaExecutable.remove I state.val x = some raw := by
        simp only [HmaExecutable.remove, hrows, removeConfig_after_prefix I x before xs hne,
          Option.map_some]
        rfl
      let carried : Certified I := ⟨raw, remove_valid I state.val raw state.property x hremove⟩
      obtain ⟨next, work, hnext, hresult⟩ := ih carried before rfl hbefore
      refine ⟨next, raw.rows.length + work, ?_, ?_⟩
      · simp only [List.filter_cons, hx, Bool.not_false, if_true, eraseRows]
        split
        next hs => rw [hs] at hremove; cases hremove
        next mid hs =>
          have heq : mid = raw := Option.some.inj (hs.symm.trans hremove)
          subst mid
          change (eraseRows I carried (xs.filter (fun x => !predicate x))).map
            (fun result => (result.1, raw.rows.length + result.2)) = _
          rw [hnext]
          rfl
      · simpa [hx] using hresult

theorem eraseRows_filter (I : Inst A V B W) (state : Certified I)
    (predicate : (A → V) → Bool) :
    ∃ next work,
      eraseRows I state (state.val.rows.filter (fun x => !predicate x)) = some (next, work) ∧
      next.val.rows = state.val.rows.filter predicate := by
  simpa only [List.nil_append] using
    eraseRows_filter_tail I predicate state.val.rows state [] rfl (by simp)

theorem insertRows_rows (I : Inst A V B W) (state : Certified I) (xs : List (A → V)) :
    (insertRows I state xs).1.val.rows = xs.reverse ++ state.val.rows := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih =>
    let next : Certified I := ⟨HmaExecutable.append I state.val x,
      append_valid I state.val state.property x⟩
    change (insertRows I next xs).1.val.rows = (x :: xs).reverse ++ state.val.rows
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

def retainedRows (old new : Inst A V B W) (rows : List (A → V)) : List (A → V) :=
  rows.filter (keep old new)

def addedRows (old new : Inst A V B W) (rows : List (A → V)) : List (A → V) :=
  new.contract.filter (fun x => !(present new (retainedRows old new rows) x))

theorem reconcile_total (old new : Inst A V B W) (state : Certified old)
    (haxes : old.axes = new.axes) (hcomps : old.comps = new.comps) :
    ∃ next insertions removals,
      reconcile old new state = some (next, insertions, removals) ∧
      next.val.rows = (addedRows old new state.val.rows).reverse ++
        retainedRows old new state.val.rows ∧
      RowsMatch new next.val.rows := by
  obtain ⟨retained, removals, herase, hrows⟩ := eraseRows_filter old state (keep old new)
  have hc : Compatible old new retained.val.rows := by
    refine ⟨haxes, hcomps, ?_⟩
    intro x hx b hb
    rw [hrows] at hx
    have hkeep := (List.mem_filter.mp hx).2
    have hbeh := (Bool.and_eq_true_iff.mp hkeep).2
    exact of_decide_eq_true hbeh b hb
  let transferred : Certified new :=
    ⟨retained.val, compatible_valid old new retained.val retained.property hc⟩
  have hmove : move old new retained = some transferred := by
    simp only [move, dif_pos hc]
    rfl
  let added := new.contract.filter (fun x => !(present new transferred.val.rows x))
  let result := insertRows new transferred added
  have hresultRows : result.1.val.rows = added.reverse ++ transferred.val.rows :=
    insertRows_rows new transferred added
  have hmembership : ∀ x, x ∈ result.1.val.rows ↔ x ∈ new.contract := by
    intro x
    rw [hresultRows, List.mem_append]
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact (List.mem_filter.mp (List.mem_reverse.mp hx)).1
      · change x ∈ retained.val.rows at hx
        rw [hrows] at hx
        have hkeep := (List.mem_filter.mp hx).2
        exact (present_iff new new.contract x).mp (Bool.and_eq_true_iff.mp hkeep).1
    · intro hx
      by_cases hp : present new transferred.val.rows x = true
      · exact Or.inr ((present_iff new transferred.val.rows x).mp hp)
      · apply Or.inl
        apply List.mem_reverse.mpr
        exact List.mem_filter.mpr ⟨hx, by simp [Bool.eq_false_iff.mpr hp]⟩
  refine ⟨result.1, result.2, removals, ?_, ?_, ?_⟩
  · simp [reconcile, herase, hmove, result, added]
  · simpa only [addedRows, retainedRows, added, transferred, hrows] using hresultRows
  · exact ⟨fun x hx => (present_iff new new.contract x).mpr ((hmembership x).mp hx),
      fun x hx => (present_iff new result.1.val.rows x).mpr ((hmembership x).mpr hx)⟩

theorem reconcile_some_iff_schema (old new : Inst A V B W) (state : Certified old) :
    (∃ result, reconcile old new state = some result) ↔
      old.axes = new.axes ∧ old.comps = new.comps := by
  constructor
  · rintro ⟨result, accepted⟩
    cases he : eraseRows old state (state.val.rows.filter (fun x => !(keep old new x))) with
    | none => simp [reconcile, he] at accepted
    | some erased =>
      obtain ⟨retained, removals⟩ := erased
      cases hm : move old new retained with
      | none => simp [reconcile, he, hm] at accepted
      | some transferred =>
        unfold move at hm
        split at hm
        next hc => exact ⟨hc.1, hc.2.1⟩
        next => contradiction
  · rintro ⟨haxes, hcomps⟩
    obtain ⟨next, insertions, removals, accepted, _, _⟩ :=
      reconcile_total old new state haxes hcomps
    exact ⟨(next, insertions, removals), accepted⟩

theorem finish_total (I : Inst A V B W) (state : Certified I)
    (matched : RowsMatch I state.val.rows) (prefer : List A → List A → Bool) :
    ∃ output, finish I state prefer = some output ∧
      output.value = (solve I state.property.1 prefer).value := by
  let output : Output I := ⟨render I (liveList I state.val) prefer,
    render_correct I _ (matched_liveness I state matched) prefer⟩
  refine ⟨output, ?_, ?_⟩
  · simp only [finish, dif_pos matched]
    rfl
  · change render I (liveList I state.val) prefer =
      render I (liveList I (start I state.property.1).val) prefer
    have hl : liveList I state.val = liveList I (start I state.property.1).val := by
      funext S
      rw [matched_liveness I state matched S,
        matched_liveness I (start I state.property.1) (start_rowsMatch I state.property.1) S]
    rw [hl]

theorem solve_original_value (I : Inst A V B W) (hn : I.comps.Nodup)
    (prefer : List A → List A → Bool) :
    (solve I hn prefer).value = render I (Hma.livelist I) prefer := by
  change render I (liveList I (start I hn).val) prefer = _
  have hl : liveList I (start I hn).val = Hma.livelist I :=
    funext (matched_liveness I (start I hn) (start_rowsMatch I hn))
  rw [hl]

theorem reconcile_matches_batch (old new : Inst A V B W) (state : Certified old)
    (haxes : old.axes = new.axes) (hcomps : old.comps = new.comps)
    (prefer : List A → List A → Bool) :
    ∃ next insertions removals output,
      reconcile old new state = some (next, insertions, removals) ∧
      finish new next prefer = some output ∧
      output.value = (solve new next.property.1 prefer).value ∧
      ∃ selected, output.value.chosen = some selected ∧
        Hma.highest new (HmaCheck.axisSet selected) := by
  obtain ⟨next, insertions, removals, hr, _, hm⟩ := reconcile_total old new state haxes hcomps
  obtain ⟨output, hf, heq⟩ := finish_total new next hm prefer
  exact ⟨next, insertions, removals, output, hr, hf, heq, output.correct.chosen⟩

theorem reconcile_nodup (old new : Inst A V B W) (state : Certified old)
    (haxes : old.axes = new.axes) (hcomps : old.comps = new.comps)
    (hold : state.val.rows.Nodup) (hnew : new.contract.Nodup)
    (next : Certified new) (insertions removals : Nat)
    (accepted : reconcile old new state = some (next, insertions, removals)) :
    next.val.rows.Nodup := by
  obtain ⟨actual, ai, ar, ha, hrows, _⟩ := reconcile_total old new state haxes hcomps
  have heq : actual = next := congrArg Prod.fst (Option.some.inj (ha.symm.trans accepted))
  rw [← heq, hrows]
  have hr : (retainedRows old new state.val.rows).Nodup :=
    List.Sublist.nodup List.filter_sublist hold
  have had : (addedRows old new state.val.rows).Nodup :=
    List.Sublist.nodup List.filter_sublist hnew
  change List.Pairwise (fun x y : A → V => x ≠ y) _
  apply List.pairwise_append.mpr
  refine ⟨?_, hr, ?_⟩
  · apply List.pairwise_reverse.mpr
    exact had.imp (fun h => Ne.symm h)
  · intro x hx y hy heq
    have hm := (List.mem_filter.mp (List.mem_reverse.mp hx)).2
    have hp := (present_iff new (retainedRows old new state.val.rows) y).mpr hy
    rw [heq, hp] at hm
    contradiction

theorem advance_total (old new : Inst A V B W) (session : Session old)
    (haxes : old.axes = new.axes) (hcomps : old.comps = new.comps)
    (seq epoch : Nat) (hseq : seq = session.nextSeq) (hepoch : epoch = session.epoch)
    (prefer : List A → List A → Bool) :
    ∃ next insertions removals output,
      advance old new session seq epoch = some (next, insertions, removals) ∧
      RowsMatch new next.state.val.rows ∧
      finish new next.state prefer = some output ∧
      output.value = (solve new next.state.property.1 prefer).value ∧
      next.nextSeq = session.nextSeq + 1 ∧ next.epoch = session.epoch := by
  obtain ⟨state, insertions, removals, hr, _, hm⟩ :=
    reconcile_total old new session.state haxes hcomps
  obtain ⟨output, hf, heq⟩ := finish_total new state hm prefer
  let next : Session new := ⟨state, session.nextSeq + 1, session.epoch⟩
  refine ⟨next, insertions, removals, output, ?_, hm, hf, heq, rfl, rfl⟩
  simp [advance, hseq, hepoch, hr, next]

theorem advance_pair_balance (old new : Inst A V B W) (session : Session old)
    (haxes : old.axes = new.axes) (hcomps : old.comps = new.comps)
    (seq epoch : Nat) (hseq : seq = session.nextSeq) (hepoch : epoch = session.epoch) :
    ∃ next insertions removals,
      advance old new session seq epoch = some (next, insertions, removals) ∧
      (pairs next.state.val.rows).length + removals =
        (pairs session.state.val.rows).length + insertions := by
  obtain ⟨state, insertions, removals, hr, _, _⟩ :=
    reconcile_total old new session.state haxes hcomps
  let next : Session new := ⟨state, session.nextSeq + 1, session.epoch⟩
  refine ⟨next, insertions, removals, ?_, ?_⟩
  · simp [advance, hseq, hepoch, hr, next]
  · exact reconcile_pair_balance old new session.state state insertions removals hr

theorem advance_some_iff_schema_clock (old new : Inst A V B W) (session : Session old)
    (seq epoch : Nat) :
    (∃ result, advance old new session seq epoch = some result) ↔
      seq = session.nextSeq ∧ epoch = session.epoch ∧
        old.axes = new.axes ∧ old.comps = new.comps := by
  constructor
  · rintro ⟨result, accepted⟩
    unfold advance at accepted
    split at accepted
    next hc =>
      cases hr : reconcile old new session.state with
      | none => simp [hr] at accepted
      | some carried =>
        exact ⟨hc.1, hc.2, (reconcile_some_iff_schema old new session.state).mp ⟨carried, hr⟩⟩
    next => contradiction
  · rintro ⟨hseq, hepoch, haxes, hcomps⟩
    obtain ⟨next, insertions, removals, accepted, _⟩ :=
      advance_pair_balance old new session haxes hcomps seq epoch hseq hepoch
    exact ⟨(next, insertions, removals), accepted⟩

omit [LawfulBEq A] in
theorem rebase_total {A' V' B' W' : Type} [DecidableEq A'] [DecidableEq B']
    [DecidableEq V'] [DecidableEq W']
    [BEq A'] [LawfulBEq A'] [Hashable A'] [BEq B'] [LawfulBEq B'] [Hashable B']
    (old : Inst A V B W) (new : Inst A' V' B' W') (hn : new.comps.Nodup)
    (session : Session old) (seq epoch : Nat)
    (hseq : seq = session.nextSeq) (hepoch : epoch = session.epoch)
    (prefer : List A' → List A' → Bool) :
    ∃ next output,
      rebase old new hn session seq epoch = some next ∧
      RowsMatch new next.state.val.rows ∧
      finish new next.state prefer = some output ∧
      output.value = (solve new hn prefer).value ∧
      next.nextSeq = session.nextSeq + 1 ∧ next.epoch = session.epoch + 1 := by
  let next : Session new := ⟨start new hn, session.nextSeq + 1, session.epoch + 1⟩
  refine ⟨next, solve new hn prefer, ?_, start_rowsMatch new hn,
    finish_start new hn prefer, rfl, rfl, rfl⟩
  simp [rebase, hseq, hepoch, next]

end HmaReconcile
