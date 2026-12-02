import ParetoPolicy

namespace PolicyAtlas

open OptimalController ParetoPolicy

variable {states actions outcomes horizon dimensions : Nat}
variable {M : Model Nat (Fin states) (Fin actions) (Fin outcomes)}

def samePolicy {actions outcomes : Nat} : {horizon : Nat} →
    Policy (Fin actions) (Fin outcomes) horizon →
    Policy (Fin actions) (Fin outcomes) horizon → Bool
  | 0, .stop, .stop => true
  | _ + 1, .step a after, .step b next =>
      decide (a = b) && (List.finRange outcomes).all (fun o => samePolicy (after o) (next o))

theorem samePolicy_exact {actions outcomes horizon : Nat}
    (p q : Policy (Fin actions) (Fin outcomes) horizon) : samePolicy p q = true ↔ p = q := by
  induction horizon with
  | zero => cases p; cases q; simp [samePolicy]
  | succ n ih =>
    cases p with
    | step a after =>
      cases q with
      | step b next =>
        simp only [samePolicy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        constructor
        · rintro ⟨rfl, h⟩
          have he : after = next := funext (fun o => (ih (after o) (next o)).mp (h o (by simp [List.finRange])))
          rw [he]
        · intro h
          cases h
          exact ⟨rfl, fun o _ => (ih (after o) (after o)).mpr rfl⟩

structure Summary (states actions : Nat) where
  admitted : Bool
  profile : List Int
  dependencies : List (Source (Fin states) (Fin actions))

def summary {states actions outcomes horizon : Nat}
    (r : Record (Fin states) actions outcomes horizon) : Summary states actions :=
  ⟨r.admitted, r.profile, r.dependencies⟩

def findSummary {states actions outcomes horizon : Nat}
    (records : List (Record (Fin states) actions outcomes horizon))
    (policy : Policy (Fin actions) (Fin outcomes) horizon) : Summary states actions :=
  match records.find? (fun r => samePolicy r.policy policy) with
  | some r => summary r
  | none => ⟨false, [], []⟩

theorem cache_has_policy (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions horizon : Nat) (s : Fin states) (p : Policy (Fin actions) (Fin outcomes) horizon) :
    ∃ r ∈ cache M dimensions horizon s, r.policy = p := by
  have hp := policies_complete actions outcomes horizon p
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  refine ⟨materialize M dimensions i.val s p, ?_, rfl⟩
  apply List.mem_map.mpr
  exact ⟨i, by simp [List.finRange], by rw [hi]⟩

theorem findSummary_exact (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions horizon : Nat) (s : Fin states) (p : Policy (Fin actions) (Fin outcomes) horizon) :
    findSummary (cache M dimensions horizon s) p = summary (materialize M dimensions 0 s p) := by
  have existsRecord := cache_has_policy M dimensions horizon s p
  have found : ((cache M dimensions horizon s).find? (fun r => samePolicy r.policy p)).isSome := by
    apply List.find?_isSome.mpr
    obtain ⟨r, hr, he⟩ := existsRecord
    exact ⟨r, hr, (samePolicy_exact r.policy p).mpr he⟩
  cases hf : (cache M dimensions horizon s).find? (fun r => samePolicy r.policy p) with
  | none => simp [hf] at found
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    have test : samePolicy r.policy p = true := List.find?_some (p := fun r : Record (Fin states) actions outcomes horizon => samePolicy r.policy p) hf
    have hp := (samePolicy_exact r.policy p).mp test
    have hv := (cache_record_lookup M dimensions horizon s r hr).2
    simp only [findSummary, hf]
    cases r
    simp only [summary, materialize] at *
    simp_all [RecordValid, point]

def summaryCost (s : Summary states actions) (i : Nat) : Nat := ((s.profile[i]?).getD 0).toNat

theorem summaryCost_exact (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions id : Nat) {horizon : Nat} (s : Fin states)
    (p : Policy (Fin actions) (Fin outcomes) horizon) (i : Nat) (hi : i < dimensions) :
    summaryCost (summary (materialize M dimensions id s p)) i = worst M i s p := by
  have h := point_cost M dimensions id s p i hi
  change ((ParametricPareto.cost (point M dimensions id s p) i)).toNat = _
  rw [h]
  simp

theorem maximum_map {A B : Type} (xs : List A) (f : A → B) (g : B → Nat) :
    maximum (xs.map f) g = maximum xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [maximum, ih]

def combine (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions id : Nat) (s : Fin states)
    (lower : Vector (List (Record (Fin states) actions outcomes horizon)) states)
    (p : Policy (Fin actions) (Fin outcomes) (horizon + 1)) :
    Record (Fin states) actions outcomes (horizon + 1) :=
  match p with
  | .step a after =>
    let children := (M.outcomes s a).map (fun out =>
      (out, findSummary (lower.get (M.next s a out)) (after out)))
    ⟨id, p, (M.actions s).contains a && children.all (fun child => child.2.admitted),
      List.ofFn (fun i : Fin dimensions =>
        (maximum children (fun child => M.cost i.val s a child.1 + summaryCost child.2 i.val) : Int)),
      .branch s a :: children.flatMap (fun child => child.2.dependencies)⟩

theorem combine_exact (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions id : Nat) (s : Fin states)
    (lower : Vector (List (Record (Fin states) actions outcomes horizon)) states)
    (valid : ∀ t, lower.get t = cache M dimensions horizon t)
    (p : Policy (Fin actions) (Fin outcomes) (horizon + 1)) :
    combine M dimensions id s lower p = materialize M dimensions id s p := by
  cases p with
  | step a after =>
    have hc (out : Fin outcomes) : findSummary (lower.get (M.next s a out)) (after out) =
        summary (materialize M dimensions 0 (M.next s a out) (after out)) := by
      rw [valid, findSummary_exact]
    simp only [combine, materialize, List.all_map, hc, summary, admissible,
      List.flatMap_map, sources]
    congr 1
    unfold point
    apply congrArg List.ofFn
    funext i
    simp [maximum_map, hc, summaryCost, point, worst, i.isLt]

theorem vector_get_ofFn {X : Type} (f : Fin n → X) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by simp [Vector.get, Vector.ofFn]

structure Work where
  profileIds : List Nat
  profilesReused : Nat
  comparisons : Nat
  comparisonsReused : Nat

structure Layer (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions horizon : Nat) where
  records : Vector (List (Record (Fin states) actions outcomes horizon)) states
  paretos : Vector ParametricPareto.Certified states
  work : Vector Work states
  recordsExact : ∀ s, records.get s = cache M dimensions horizon s
  axesExact : ∀ s, (paretos.get s).val.axes = List.range dimensions
  catalogueExact : ∀ s, (paretos.get s).val.catalogue = cacheCatalogue (records.get s)
  matrixSize : ∀ s, (paretos.get s).val.comparisons.length = (cacheCatalogue (records.get s)).length ^ 2

def makeLayer (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions horizon : Nat)
    (records : Vector (List (Record (Fin states) actions outcomes horizon)) states)
    (exactRecords : ∀ s, records.get s = cache M dimensions horizon s) : Layer M dimensions horizon :=
  let paretos := Vector.ofFn (fun s => ParametricPareto.start (List.range dimensions)
    (cacheCatalogue (records.get s)))
  let work := Vector.ofFn (fun s => Work.mk ((records.get s).map (fun r => r.id)) 0
    ((cacheCatalogue (records.get s)).length ^ 2) 0)
  ⟨records, paretos, work, exactRecords,
    fun s => by simp [paretos, vector_get_ofFn, ParametricPareto.start, ParametricPareto.build],
    fun s => by simp [paretos, vector_get_ofFn, ParametricPareto.start, ParametricPareto.build],
    fun s => by simp [paretos, vector_get_ofFn, ParametricPareto.start, ParametricPareto.build_storage, Nat.pow_succ]⟩

def zeroLayer (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) : Layer M dimensions 0 :=
  makeLayer M dimensions 0 (Vector.ofFn (fun s => cache M dimensions 0 s))
    (fun s => vector_get_ofFn _ s)

def nextLayer (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (lower : Layer M dimensions horizon) : Layer M dimensions (horizon + 1) :=
  let templates := (policies actions outcomes (horizon + 1)).toArray
  let indices := List.finRange templates.size
  let records := Vector.ofFn (fun s =>
    indices.map (fun i => combine M dimensions i.val s lower.records templates[i.val]))
  makeLayer M dimensions (horizon + 1) records (fun s => by
    rw [vector_get_ofFn]
    dsimp only [indices, templates]
    unfold cache
    apply List.map_congr_left
    intro i _
    simpa only [List.get_eq_getElem, List.getElem_toArray] using
      combine_exact M dimensions i.val s lower.records lower.recordsExact
        ((policies actions outcomes (horizon + 1)).get i))

inductive Atlas (M : Model Nat (Fin states) (Fin actions) (Fin outcomes)) (dimensions : Nat) : Nat → Type where
  | zero (top : Layer M dimensions 0) : Atlas M dimensions 0
  | succ {horizon : Nat} (top : Layer M dimensions (horizon + 1))
      (lower : Atlas M dimensions horizon) : Atlas M dimensions (horizon + 1)

def top : Atlas M dimensions horizon → Layer M dimensions horizon
  | .zero layer => layer
  | .succ layer _ => layer

def build (M : Model Nat (Fin states) (Fin actions) (Fin outcomes)) (dimensions : Nat) :
    (horizon : Nat) → Atlas M dimensions horizon
  | 0 => .zero (zeroLayer M dimensions)
  | h + 1 => let lower := build M dimensions h; .succ (nextLayer M dimensions (top lower)) lower

def previous : {horizon : Nat} → Atlas M dimensions horizon → Atlas M dimensions (horizon - 1)
  | 0, .zero layer => .zero layer
  | _ + 1, .succ _ lower => lower

def trim : {horizon : Nat} → (a : Atlas M dimensions horizon) → (remaining : Nat) →
    remaining ≤ horizon → Atlas M dimensions remaining
  | 0, .zero layer, 0, _ => .zero layer
  | 0, .zero _, _ + 1, h => False.elim (by omega)
  | _ + 1, .succ layer lower, remaining, h =>
    if he : remaining = _ + 1 then he ▸ .succ layer lower
    else trim lower remaining (by omega)

def refreshWith (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (_s : Fin states) (make : Nat → Policy (Fin actions) (Fin outcomes) horizon →
      Record (Fin states) actions outcomes horizon)
    (r : Record (Fin states) actions outcomes horizon) : Record (Fin states) actions outcomes horizon :=
  if r.dependencies.all (sameSource M N dimensions) then r else make r.id r.policy

theorem refreshWith_exact (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (s : Fin states) (make : Nat → Policy (Fin actions) (Fin outcomes) horizon →
      Record (Fin states) actions outcomes horizon)
    (hm : ∀ id p, make id p = materialize N dimensions id s p)
    (r : Record (Fin states) actions outcomes horizon) :
    refreshWith M N dimensions s make r = refresh M N dimensions s r := by
  simp [refreshWith, refresh, hm]

def refreshLayer (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (old : Layer M dimensions horizon)
    (make : (s : Fin states) → Nat → Policy (Fin actions) (Fin outcomes) horizon →
      Record (Fin states) actions outcomes horizon)
    (hm : ∀ s id p, make s id p = materialize N dimensions id s p) : Layer N dimensions horizon :=
  let records := Vector.ofFn (fun s => (old.records.get s).map (refreshWith M N dimensions s (make s)))
  have recordsExact : ∀ s, records.get s = cache N dimensions horizon s := by
    intro s
    rw [vector_get_ofFn]
    change (old.records.get s).map (refreshWith M N dimensions s (make s)) = _
    have he : refreshWith M N dimensions s (make s) = refresh M N dimensions s :=
      funext (refreshWith_exact M N dimensions s (make s) (hm s))
    rw [he]
    change refreshCache M N dimensions s (old.records.get s) = _
    rw [old.recordsExact, refresh_cache_exact]
  let paretos := Vector.ofFn (fun s => ParametricPareto.advance (old.paretos.get s) (List.range dimensions)
    (cacheCatalogue (records.get s)))
  let work := Vector.ofFn (fun s => Work.mk
    (((old.records.get s).filter (fun r => !(r.dependencies.all (sameSource M N dimensions)))).map (fun r => r.id))
    (profilesReused M N dimensions (old.records.get s))
    (ParametricPareto.comparisonsNeeded (old.paretos.get s).val (List.range dimensions) (cacheCatalogue (records.get s)))
    (ParametricPareto.comparisonsReused (old.paretos.get s).val (List.range dimensions) (cacheCatalogue (records.get s))))
  ⟨records, paretos, work, recordsExact,
    fun s => by simp [paretos, vector_get_ofFn, ParametricPareto.advance, ParametricPareto.reconcile],
    fun s => by simp [paretos, vector_get_ofFn, ParametricPareto.advance, ParametricPareto.reconcile],
    fun s => by simp [paretos, vector_get_ofFn, ParametricPareto.advance, ParametricPareto.reconcile_storage, Nat.pow_succ]⟩

def revise (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes)) (dimensions : Nat) :
    {horizon : Nat} → Atlas M dimensions horizon → Atlas N dimensions horizon
  | 0, .zero old => .zero (refreshLayer M N dimensions old (fun s id p => materialize N dimensions id s p)
      (fun _ _ _ => rfl))
  | _ + 1, .succ old lower =>
      let lower := revise M N dimensions lower
      .succ (refreshLayer M N dimensions old
        (fun s id p => combine N dimensions id s (top lower).records p)
        (fun s id p => combine_exact N dimensions id s (top lower).records (top lower).recordsExact p)) lower

def project (layer : Layer M dimensions horizon) (s : Fin states) (budget : Nat → Nat) :
    ParametricPareto.Certified :=
  ParametricPareto.advance (layer.paretos.get s) (List.range dimensions)
    ((cacheCatalogue (layer.records.get s)).filter (within dimensions budget))

theorem project_catalogue (layer : Layer M dimensions horizon) (s : Fin states) (budget : Nat → Nat) :
    (project layer s budget).val.catalogue = boundedCatalogue M dimensions horizon s budget := by
  change (cacheCatalogue (layer.records.get s)).filter _ = _
  rw [layer.recordsExact, cache_catalogue_exact]
  rfl

theorem project_zero_comparisons (layer : Layer M dimensions horizon) (s : Fin states)
    (budget : Nat → Nat) :
    ParametricPareto.comparisonsNeeded (layer.paretos.get s).val (List.range dimensions)
      ((cacheCatalogue (layer.records.get s)).filter (within dimensions budget)) = 0 := by
  rw [← layer.axesExact s]
  apply ParametricPareto.retraction_no_comparisons
  intro p hp
  rw [layer.catalogueExact s]
  exact (List.mem_filter.mp hp).1

def layerSum (layer : Layer M dimensions horizon) (value : Work → Nat) : Nat :=
  ((List.finRange states).map (fun s => value (layer.work.get s))).sum

def total (value : Work → Nat) : {horizon : Nat} → Atlas M dimensions horizon → Nat
  | 0, .zero layer => layerSum layer value
  | _ + 1, .succ layer lower => layerSum layer value + total value lower

def profileWork (atlas : Atlas M dimensions horizon) : Nat := total (fun w => w.profileIds.length) atlas
def comparisonWork (atlas : Atlas M dimensions horizon) : Nat := total (fun w => w.comparisons) atlas
def profileReuse (atlas : Atlas M dimensions horizon) : Nat := total (fun w => w.profilesReused) atlas
def comparisonReuse (atlas : Atlas M dimensions horizon) : Nat := total (fun w => w.comparisonsReused) atlas

def layerRecords (layer : Layer M dimensions horizon) : Nat :=
  ((List.finRange states).map (fun s => (layer.records.get s).length)).sum

def recordCount : {horizon : Nat} → Atlas M dimensions horizon → Nat
  | 0, .zero layer => layerRecords layer
  | _ + 1, .succ layer lower => layerRecords layer + recordCount lower

def matrixCount : {horizon : Nat} → Atlas M dimensions horizon → Nat
  | 0, .zero layer => ((List.finRange states).map (fun s => (layer.paretos.get s).val.comparisons.length)).sum
  | _ + 1, .succ layer lower =>
      ((List.finRange states).map (fun s => (layer.paretos.get s).val.comparisons.length)).sum + matrixCount lower

def policyVolume (actions outcomes : Nat) : Nat → Nat
  | 0 => (policies actions outcomes 0).length
  | h + 1 => (policies actions outcomes (h + 1)).length + policyVolume actions outcomes h

theorem sum_constant {X : Type} (xs : List X) (n : Nat) : (xs.map (fun _ => n)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem layer_record_count (layer : Layer M dimensions horizon) :
    layerRecords layer = states * (policies actions outcomes horizon).length := by
  simp only [layerRecords, layer.recordsExact, cache_length]
  rw [sum_constant]
  simp [List.finRange]

theorem stored_record_count (atlas : Atlas M dimensions horizon) :
    recordCount atlas = states * policyVolume actions outcomes horizon := by
  induction atlas with
  | zero layer => exact layer_record_count layer
  | succ layer lower ih =>
      simp only [recordCount, layer_record_count, ih, policyVolume, Nat.mul_add]

theorem build_profile_count (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions horizon : Nat) : profileWork (build M dimensions horizon) =
      states * policyVolume actions outcomes horizon := by
  have make_count {h : Nat} (records : Vector (List (Record (Fin states) actions outcomes h)) states)
      (valid : ∀ s, records.get s = cache M dimensions h s) :
      layerSum (makeLayer M dimensions h records valid) (fun w => w.profileIds.length) =
        states * (policies actions outcomes h).length := by
    simp only [layerSum, makeLayer, vector_get_ofFn, List.length_map, valid, cache_length]
    rw [sum_constant]
    simp [List.finRange]
  induction horizon with
  | zero => exact make_count _ _
  | succ h ih =>
    change layerSum (nextLayer M dimensions (top (build M dimensions h))) _ + profileWork (build M dimensions h) = _
    rw [ih]
    unfold nextLayer
    rw [make_count]
    simp [policyVolume, Nat.mul_add]

theorem complete_at_every_remaining (atlas : Atlas M dimensions horizon)
    (remaining : Nat) (bounded : remaining ≤ horizon) (s : Fin states)
    (p : Policy (Fin actions) (Fin outcomes) remaining) :
    ∃ r ∈ (top (trim atlas remaining bounded)).records.get s, r.policy = p ∧ RecordValid M dimensions s r := by
  obtain ⟨r, hr, hp⟩ := cache_has_policy M dimensions remaining s p
  refine ⟨r, ?_, hp, (cache_record_lookup M dimensions remaining s r hr).2⟩
  rw [(top (trim atlas remaining bounded)).recordsExact]
  exact hr

def matrixVolume (M : Model Nat (Fin states) (Fin actions) (Fin outcomes)) (dimensions : Nat) : Nat → Nat
  | 0 => ((List.finRange states).map (fun s => (catalogue M dimensions 0 s).length ^ 2)).sum
  | h + 1 => ((List.finRange states).map (fun s => (catalogue M dimensions (h + 1) s).length ^ 2)).sum +
      matrixVolume M dimensions h

theorem stored_matrix_count (atlas : Atlas M dimensions horizon) :
    matrixCount atlas = matrixVolume M dimensions horizon := by
  induction atlas with
  | zero layer => simp [matrixCount, matrixVolume, layer.matrixSize, layer.recordsExact, cache_catalogue_exact]
  | succ layer lower ih => simp [matrixCount, matrixVolume, layer.matrixSize, layer.recordsExact, cache_catalogue_exact, ih]

theorem build_comparison_count (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions horizon : Nat) : comparisonWork (build M dimensions horizon) = matrixVolume M dimensions horizon := by
  have make_count {h : Nat} (records : Vector (List (Record (Fin states) actions outcomes h)) states)
      (valid : ∀ s, records.get s = cache M dimensions h s) :
      layerSum (makeLayer M dimensions h records valid) (fun w => w.comparisons) =
        ((List.finRange states).map (fun s => (catalogue M dimensions h s).length ^ 2)).sum := by
    simp [layerSum, makeLayer, vector_get_ofFn, valid, cache_catalogue_exact]
  induction horizon with
  | zero => exact make_count _ _
  | succ h ih =>
    change layerSum (nextLayer M dimensions (top (build M dimensions h))) _ + comparisonWork (build M dimensions h) = _
    rw [ih]
    unfold nextLayer
    rw [make_count]
    rfl

theorem refreshed_profiles_exact (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (old : Layer M dimensions horizon)
    (make : (s : Fin states) → Nat → Policy (Fin actions) (Fin outcomes) horizon → Record (Fin states) actions outcomes horizon)
    (hm : ∀ s id p, make s id p = materialize N dimensions id s p) (s : Fin states) :
    ((refreshLayer M N dimensions old make hm).work.get s).profileIds.length =
      profilesNeeded M N dimensions (old.records.get s) := by
  simp [refreshLayer, vector_get_ofFn, profilesNeeded]

theorem refreshed_comparisons_exact (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (old : Layer M dimensions horizon)
    (make : (s : Fin states) → Nat → Policy (Fin actions) (Fin outcomes) horizon → Record (Fin states) actions outcomes horizon)
    (hm : ∀ s id p, make s id p = materialize N dimensions id s p) (s : Fin states) :
    ((refreshLayer M N dimensions old make hm).work.get s).comparisons =
      ParametricPareto.comparisonsNeeded (old.paretos.get s).val (List.range dimensions)
        (catalogue N dimensions horizon s) := by
  have he : ((refreshLayer M N dimensions old make hm).work.get s).comparisons =
      ParametricPareto.comparisonsNeeded (old.paretos.get s).val (List.range dimensions)
        (cacheCatalogue ((refreshLayer M N dimensions old make hm).records.get s)) := by
    simp only [refreshLayer, vector_get_ofFn]
  rw [he, (refreshLayer M N dimensions old make hm).recordsExact, cache_catalogue_exact]

def revisionProfiles (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes)) (dimensions : Nat) :
    {horizon : Nat} → Atlas M dimensions horizon → Nat
  | 0, .zero layer => ((List.finRange states).map (fun s => profilesNeeded M N dimensions (layer.records.get s))).sum
  | _ + 1, .succ layer lower =>
      ((List.finRange states).map (fun s => profilesNeeded M N dimensions (layer.records.get s))).sum +
        revisionProfiles M N dimensions lower

def revisionComparisons (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes)) (dimensions : Nat) :
    {horizon : Nat} → Atlas M dimensions horizon → Nat
  | 0, .zero layer => ((List.finRange states).map (fun s =>
      ParametricPareto.comparisonsNeeded (layer.paretos.get s).val (List.range dimensions) (catalogue N dimensions 0 s))).sum
  | h + 1, .succ layer lower => ((List.finRange states).map (fun s =>
      ParametricPareto.comparisonsNeeded (layer.paretos.get s).val (List.range dimensions) (catalogue N dimensions (h + 1) s))).sum +
        revisionComparisons M N dimensions lower

theorem revision_profile_work (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (atlas : Atlas M dimensions horizon) :
    profileWork (revise M N dimensions atlas) = revisionProfiles M N dimensions atlas := by
  induction atlas with
  | zero layer => simp only [profileWork, revise, total, layerSum, revisionProfiles, refreshed_profiles_exact]
  | succ layer lower ih =>
      change layerSum _ _ + profileWork (revise M N dimensions lower) = _
      rw [ih]
      simp only [layerSum, revisionProfiles, refreshed_profiles_exact]

theorem revision_comparison_work (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (atlas : Atlas M dimensions horizon) :
    comparisonWork (revise M N dimensions atlas) = revisionComparisons M N dimensions atlas := by
  induction atlas with
  | zero layer => simp only [comparisonWork, revise, total, layerSum, revisionComparisons, refreshed_comparisons_exact]
  | succ layer lower ih =>
      change layerSum _ _ + comparisonWork (revise M N dimensions lower) = _
      rw [ih]
      simp only [layerSum, revisionComparisons, refreshed_comparisons_exact]

theorem unchanged_profiles_zero (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (atlas : Atlas M dimensions horizon) : profileWork (revise M M dimensions atlas) = 0 := by
  rw [revision_profile_work]
  induction atlas with
  | zero layer => simp [revisionProfiles, unchanged_no_profiles, sum_constant]
  | succ layer lower ih => simp [revisionProfiles, unchanged_no_profiles, sum_constant, ih]

theorem unchanged_comparisons_zero (M : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (atlas : Atlas M dimensions horizon) : comparisonWork (revise M M dimensions atlas) = 0 := by
  have hc {h : Nat} (layer : Layer M dimensions h) (s : Fin states) :
      ParametricPareto.comparisonsNeeded (layer.paretos.get s).val (List.range dimensions) (catalogue M dimensions h s) = 0 := by
    rw [← cache_catalogue_exact, ← layer.recordsExact, ← layer.catalogueExact, ← layer.axesExact]
    exact ParametricPareto.unchanged_no_comparisons _
  rw [revision_comparison_work]
  induction atlas with
  | zero layer => simp [revisionComparisons, hc, sum_constant]
  | succ layer lower ih => simp [revisionComparisons, hc, sum_constant, ih]

theorem sum_map_add {X : Type} (xs : List X) (f g : X → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem refresh_profiles_partition (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (atlas : Atlas M dimensions horizon) :
    profileReuse (revise M N dimensions atlas) + profileWork (revise M N dimensions atlas) = recordCount atlas := by
  have hl {h : Nat} (old : Layer M dimensions h)
      (make : (s : Fin states) → Nat → Policy (Fin actions) (Fin outcomes) h → Record (Fin states) actions outcomes h)
      (hm : ∀ s id p, make s id p = materialize N dimensions id s p) :
      layerSum (refreshLayer M N dimensions old make hm) (fun w => w.profilesReused) +
      layerSum (refreshLayer M N dimensions old make hm) (fun w => w.profileIds.length) = layerRecords old := by
    simp only [layerSum, refreshLayer, vector_get_ofFn, List.length_map]
    rw [← sum_map_add]
    exact congrArg List.sum (List.map_congr_left (fun s _ => profiles_partition M N dimensions (old.records.get s)))
  induction atlas with
  | zero layer => exact hl layer _ _
  | succ layer lower ih =>
    change (layerSum _ _ + profileReuse (revise M N dimensions lower)) +
      (layerSum _ _ + profileWork (revise M N dimensions lower)) = layerRecords layer + recordCount lower
    rw [show ∀a b c d : Nat, (a+b)+(c+d) = (a+c)+(b+d) from fun _ _ _ _ => by omega]
    rw [hl, ih]

theorem refresh_comparisons_partition (M N : Model Nat (Fin states) (Fin actions) (Fin outcomes))
    (dimensions : Nat) (atlas : Atlas M dimensions horizon) :
    comparisonReuse (revise M N dimensions atlas) + comparisonWork (revise M N dimensions atlas) =
      matrixCount (revise M N dimensions atlas) := by
  have hl {h : Nat} (old : Layer M dimensions h)
      (make : (s : Fin states) → Nat → Policy (Fin actions) (Fin outcomes) h → Record (Fin states) actions outcomes h)
      (hm : ∀ s id p, make s id p = materialize N dimensions id s p) :
      layerSum (refreshLayer M N dimensions old make hm) (fun w => w.comparisonsReused) +
      layerSum (refreshLayer M N dimensions old make hm) (fun w => w.comparisons) =
      ((List.finRange states).map (fun s => ((refreshLayer M N dimensions old make hm).paretos.get s).val.comparisons.length)).sum := by
    simp only [(refreshLayer M N dimensions old make hm).matrixSize]
    simp only [layerSum, refreshLayer, vector_get_ofFn]
    rw [← sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simpa [Nat.pow_succ] using ParametricPareto.comparison_partition
      (old.paretos.get s).val (List.range dimensions) _
  induction atlas with
  | zero layer => exact hl layer _ _
  | succ layer lower ih =>
    change (layerSum _ _ + comparisonReuse (revise M N dimensions lower)) +
      (layerSum _ _ + comparisonWork (revise M N dimensions lower)) = _
    rw [show ∀a b c d : Nat, (a+b)+(c+d) = (a+c)+(b+d) from fun _ _ _ _ => by omega]
    rw [hl, ih]
    rfl

def policyExponent (outcomes : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => 1 + outcomes * policyExponent outcomes h

theorem policies_exact_power (actions outcomes horizon : Nat) :
    (policies actions outcomes horizon).length = actions ^ policyExponent outcomes horizon := by
  induction horizon with
  | zero => simp [policies, policyExponent]
  | succ h ih =>
    rw [policies_count_step, ih, ← Nat.pow_mul]
    simp only [policyExponent]
    rw [Nat.mul_comm (policyExponent outcomes h) outcomes, Nat.pow_add]
    simp

theorem binary_exponent_exact (horizon : Nat) : policyExponent 2 horizon + 1 = 2 ^ horizon := by
  induction horizon with
  | zero => rfl
  | succ h ih =>
    simp only [policyExponent, Nat.pow_succ]
    omega

theorem binary_policy_count (actions horizon : Nat) :
    (policies actions 2 horizon).length = actions ^ (2 ^ horizon - 1) := by
  rw [policies_exact_power]
  have h := binary_exponent_exact horizon
  congr 1
  omega

end PolicyAtlas
