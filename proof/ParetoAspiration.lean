import ParametricPareto

namespace ParetoAspiration

open ParametricPareto

def maximum : List Int → Int
  | [] => 0
  | x :: xs => if x ≤ maximum xs then maximum xs else x

theorem maximum_nonnegative (xs : List Int) : 0 ≤ maximum xs := by
  induction xs with
  | nil => simp [maximum]
  | cons x xs ih => simp only [maximum]; split <;> omega

theorem member_le_maximum (xs : List Int) (x : Int) (hx : x ∈ xs) :
    x ≤ maximum xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [maximum]
    rcases List.mem_cons.mp hx with rfl | hx
    · split <;> omega
    · have hh := ih hx; split <;> omega

theorem maximum_le (xs : List Int) (t : Int) (zero : 0 ≤ t)
    (bound : ∀ x ∈ xs, x ≤ t) : maximum xs ≤ t := by
  induction xs with
  | nil => exact zero
  | cons a xs ih =>
    have ha := bound a (by simp)
    have hs := ih (fun x hx => bound x (by simp [hx]))
    simp only [maximum]
    split <;> omega

theorem maximum_le_iff (xs : List Int) (t : Int) :
    maximum xs ≤ t ↔ 0 ≤ t ∧ ∀ x ∈ xs, x ≤ t := by
  constructor
  · intro h
    exact ⟨Int.le_trans (maximum_nonnegative xs) h,
      fun x hx => Int.le_trans (member_le_maximum xs x hx) h⟩
  · rintro ⟨hzero,h⟩
    exact maximum_le xs t hzero h

theorem maximum_map_monotone (axes : List Nat) (f g : Nat → Int)
    (h : ∀ i ∈ axes, f i ≤ g i) :
    maximum (axes.map f) ≤ maximum (axes.map g) := by
  apply maximum_le _ _ (maximum_nonnegative _)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact Int.le_trans (h i hi)
    (member_le_maximum _ _ (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem maximum_zeros (axes : List Nat) : maximum (axes.map (fun _ => 0)) = 0 := by
  induction axes with
  | nil => rfl
  | cons _ axes ih => simp [maximum, ih]

def score (axes : List Nat) (target : Nat → Int) (scales : Nat → Nat)
    (p : Point) : Int :=
  maximum (axes.map (fun i => (scales i : Int) * (cost p i - target i)))

theorem score_nonnegative (axes : List Nat) (target : Nat → Int)
    (scales : Nat → Nat) (p : Point) : 0 ≤ score axes target scales p :=
  maximum_nonnegative _

theorem threshold_exact (axes : List Nat) (target : Nat → Int)
    (scales : Nat → Nat) (p : Point) (threshold : Int) :
    score axes target scales p ≤ threshold ↔
      0 ≤ threshold ∧ ∀ i ∈ axes,
        (scales i : Int) * (cost p i - target i) ≤ threshold := by
  simp [score, maximum_le_iff]

theorem score_monotone (axes : List Nat) (target : Nat → Int)
    (scales : Nat → Nat) (p q : Point) (h : weaklyLE axes p q = true) :
    score axes target scales p ≤ score axes target scales q := by
  apply maximum_map_monotone
  intro i hi
  exact Int.mul_le_mul_of_nonneg_left
    (Int.sub_le_sub_right ((weaklyLE_exact axes p q).mp h i hi) (target i))
    (Int.ofNat_zero_le (scales i))

theorem score_congr (axes : List Nat) (target target' : Nat → Int)
    (scales scales' : Nat → Nat) (p : Point)
    (ht : ∀ i ∈ axes, target i = target' i)
    (hs : ∀ i ∈ axes, scales i = scales' i) :
    score axes target scales p = score axes target' scales' p := by
  unfold score
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [ht i hi, hs i hi]

theorem own_target_zero (axes : List Nat) (scales : Nat → Nat) (p : Point) :
    score axes (cost p) scales p = 0 := by
  simpa [score] using maximum_zeros axes

theorem unit_zero_exact (axes : List Nat) (p q : Point) :
    score axes (cost p) (fun _ => 1) q = 0 ↔ weaklyLE axes q p = true := by
  constructor
  · intro h
    have bound : score axes (cost p) (fun _ => 1) q ≤ 0 := by omega
    have hs := (threshold_exact axes (cost p) (fun _ => 1) q 0).mp bound
    apply (weaklyLE_exact axes q p).mpr
    intro i hi
    have hh := hs.2 i hi
    simp only [Int.ofNat_one, Int.one_mul] at hh
    omega
  · intro h
    have hs := score_monotone axes (cost p) (fun _ => 1) q p h
    rw [own_target_zero] at hs
    have hn := score_nonnegative axes (cost p) (fun _ => 1) q
    omega

def preferredRank (preferred : Nat) (p : Point) : Nat :=
  if p.id = preferred then 0 else p.id + 1

def ranking (axes : List Nat) (target : Nat → Int) (scales : Nat → Nat)
    (preferred : Nat) (p : Point) : Key :=
  (score axes target scales p, total axes p, preferredRank preferred p)

def select (s : State) (target : Nat → Int) (scales : Nat → Nat)
    (preferred : Nat) : Option Point :=
  choose (ranking s.axes target scales preferred) (frontier s)

theorem selected_global (s : State) (valid : Valid s) (target : Nat → Int)
    (scales : Nat → Nat) (preferred : Nat) (p : Point)
    (h : select s target scales preferred = some p) :
    p ∈ frontier s ∧ ∀ q ∈ s.catalogue,
      score s.axes target scales p ≤ score s.axes target scales q := by
  have hp := choose_correct (ranking s.axes target scales preferred) (frontier s) p h
  refine ⟨hp.1, ?_⟩
  intro q hq
  obtain ⟨r,hr,hle⟩ := frontier_coverage s valid q hq
  have hpr := keyLE_primary _ _ (hp.2 r hr)
  exact Int.le_trans hpr (score_monotone s.axes target scales r q hle)

theorem selected_nondominated (s : State) (valid : Valid s) (target : Nat → Int)
    (scales : Nat → Nat) (preferred : Nat) (p : Point)
    (h : select s target scales preferred = some p) :
    p ∈ s.catalogue ∧ ∀ q ∈ s.catalogue, dominates s.axes q p = false :=
  (frontier_exact s valid p).mp (selected_global s valid target scales preferred p h).1

theorem selects_nonempty (s : State) (valid : Valid s) (target : Nat → Int)
    (scales : Nat → Nat) (preferred : Nat) (nonempty : s.catalogue ≠ []) :
    ∃ p, select s target scales preferred = some p := by
  cases hs : select s target scales preferred with
  | none =>
    exact False.elim ((frontier_nonempty s valid nonempty) ((choose_none _ _).mp hs))
  | some p => exact ⟨p,rfl⟩

def UniqueIds (s : State) : Prop := (s.catalogue.map Point.id).Nodup

theorem unique_id_identifies (xs : List Point) (unique : (xs.map Point.id).Nodup)
    (p q : Point) (hp : p ∈ xs) (hq : q ∈ xs) (same : p.id = q.id) : p = q := by
  induction xs with
  | nil => simp at hp
  | cons a xs ih =>
    have hu : a.id ∉ xs.map Point.id ∧ (xs.map Point.id).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using unique
    rcases List.mem_cons.mp hp with hpHead | hpTail
    · rcases List.mem_cons.mp hq with hqHead | hqTail
      · exact hpHead.trans hqHead.symm
      · exact False.elim (hu.1 (List.mem_map.mpr
          ⟨q,hqTail,same.symm.trans (congrArg Point.id hpHead)⟩))
    · rcases List.mem_cons.mp hq with hqHead | hqTail
      · exact False.elim (hu.1 (List.mem_map.mpr
          ⟨p,hpTail,same.trans (congrArg Point.id hqHead)⟩))
      · exact ih hu.2 hpTail hqTail

theorem frontier_weak_equality (s : State) (valid : Valid s) (p q : Point)
    (hp : p ∈ frontier s) (hq : q ∈ s.catalogue)
    (weak : weaklyLE s.axes q p = true) :
    ∀ i ∈ s.axes, cost q i = cost p i := by
  have nondominated := ((frontier_exact s valid p).mp hp).2 q hq
  have le := (weaklyLE_exact s.axes q p).mp weak
  intro i hi
  have hle := le i hi
  by_cases equal : cost q i = cost p i
  · exact equal
  · have strict : cost q i < cost p i := by omega
    have dom := (FiniteFrontier.pareto_exact s.axes cost q p).mpr ⟨le,⟨i,hi,strict⟩⟩
    change dominates s.axes q p = true at dom
    rw [nondominated] at dom
    contradiction

theorem every_frontier_identity_reachable (s : State) (valid : Valid s)
    (unique : UniqueIds s) (p : Point) (hp : p ∈ frontier s) :
    select s (cost p) (fun _ => 1) p.id = some p := by
  have hpc := ((frontier_exact s valid p).mp hp).1
  have nonempty : s.catalogue ≠ [] := by intro he; rw [he] at hpc; simp at hpc
  obtain ⟨q,hq⟩ := selects_nonempty s valid (cost p) (fun _ => 1) p.id nonempty
  have selected := selected_global s valid (cost p) (fun _ => 1) p.id q hq
  have hqc := ((frontier_exact s valid q).mp selected.1).1
  have hscore := selected.2 p hpc
  rw [own_target_zero] at hscore
  have hn := score_nonnegative s.axes (cost p) (fun _ => 1) q
  have hz : score s.axes (cost p) (fun _ => 1) q = 0 := by omega
  have weak := (unit_zero_exact s.axes p q).mp hz
  have equalCosts := frontier_weak_equality s valid p q hp hqc weak
  have equalTotal : total s.axes q = total s.axes p := by
    unfold total
    congr 1
    exact List.map_congr_left equalCosts
  have order := (choose_correct (ranking s.axes (cost p) (fun _ => 1) p.id)
    (frontier s) q hq).2 p hp
  have same : q.id = p.id := by
    by_cases different : q.id = p.id
    · exact different
    · simp [ranking, hz, own_target_zero, equalTotal, preferredRank,
        different, keyLE] at order
  have eq := unique_id_identifies s.catalogue unique q p hqc hpc same
  simpa [eq] using hq

theorem selectable_iff_frontier (s : State) (valid : Valid s) (unique : UniqueIds s)
    (p : Point) :
    (∃ target scales preferred, select s target scales preferred = some p) ↔
      p ∈ frontier s := by
  constructor
  · rintro ⟨target,scales,preferred,h⟩
    exact (selected_global s valid target scales preferred p h).1
  · intro hp
    exact ⟨cost p, (fun _ => 1), p.id, every_frontier_identity_reachable s valid unique p hp⟩

theorem preferredRank_injective (preferred : Nat) (p q : Point)
    (equal : preferredRank preferred p = preferredRank preferred q) : p.id = q.id := by
  unfold preferredRank at equal
  split at equal <;> split at equal <;> omega

theorem selected_identity_exact (s : State) (valid : Valid s) (unique : UniqueIds s)
    (target : Nat → Int) (scales : Nat → Nat) (preferred : Nat) (p : Point) :
    select s target scales preferred = some p ↔
      p ∈ frontier s ∧ ∀ q ∈ frontier s,
        keyLE (ranking s.axes target scales preferred p)
          (ranking s.axes target scales preferred q) := by
  constructor
  · exact choose_correct (ranking s.axes target scales preferred) (frontier s) p
  · rintro ⟨hp,minimum⟩
    have hpc := ((frontier_exact s valid p).mp hp).1
    have nonempty : s.catalogue ≠ [] := by intro he; rw [he] at hpc; simp at hpc
    obtain ⟨q,hq⟩ := selects_nonempty s valid target scales preferred nonempty
    have correct := choose_correct (ranking s.axes target scales preferred) (frontier s) q hq
    have forward := minimum q correct.1
    have backward := correct.2 p hp
    have rankEqual : preferredRank preferred q = preferredRank preferred p := by
      simp only [ranking, keyLE] at forward backward
      omega
    have identity := preferredRank_injective preferred q p rankEqual
    have same := unique_id_identifies s.catalogue unique q p
      ((frontier_exact s valid q).mp correct.1).1 hpc identity
    simpa [same] using hq

theorem selected_ranking_global (s : State) (valid : Valid s) (target : Nat → Int)
    (scales : Nat → Nat) (preferred : Nat) (p : Point)
    (selected : select s target scales preferred = some p) :
    ∀ q ∈ s.catalogue, keyLE (ranking s.axes target scales preferred p)
      (ranking s.axes target scales preferred q) := by
  have correct := choose_correct (ranking s.axes target scales preferred) (frontier s) p selected
  intro q hq
  obtain ⟨r,hr,weak⟩ := frontier_coverage s valid q hq
  by_cases strict : dominates s.axes r q = true
  · have primary := score_monotone s.axes target scales r q weak
    have secondary := dominates_total s.axes r q strict
    have order : keyLE (ranking s.axes target scales preferred r)
        (ranking s.axes target scales preferred q) := by
      simp only [ranking, keyLE]
      omega
    exact keyLE_trans _ _ _ (correct.2 r hr) order
  · have same : ∀ i ∈ s.axes, cost r i = cost q i := by
      intro i hi
      have le := (weaklyLE_exact s.axes r q).mp weak i hi
      by_cases equal : cost r i = cost q i
      · exact equal
      · have lt : cost r i < cost q i := by omega
        exact False.elim (strict ((FiniteFrontier.pareto_exact s.axes cost r q).mpr
          ⟨(weaklyLE_exact s.axes r q).mp weak,⟨i,hi,lt⟩⟩))
    exact correct.2 q (frontier_retains_equal_identities s valid r q hr hq same)

theorem selected_catalogue_exact (s : State) (valid : Valid s) (unique : UniqueIds s)
    (target : Nat → Int) (scales : Nat → Nat) (preferred : Nat) (p : Point) :
    select s target scales preferred = some p ↔
      p ∈ s.catalogue ∧ ∀ q ∈ s.catalogue,
        keyLE (ranking s.axes target scales preferred p)
          (ranking s.axes target scales preferred q) := by
  constructor
  · intro selected
    exact ⟨(selected_nondominated s valid target scales preferred p selected).1,
      selected_ranking_global s valid target scales preferred p selected⟩
  · rintro ⟨hp,minimum⟩
    have nonempty : s.catalogue ≠ [] := by intro he; rw [he] at hp; simp at hp
    obtain ⟨q,hq⟩ := selects_nonempty s valid target scales preferred nonempty
    have hqc := (selected_nondominated s valid target scales preferred q hq).1
    have forward := minimum q hqc
    have backward := selected_ranking_global s valid target scales preferred q hq p hp
    have rankEqual : preferredRank preferred q = preferredRank preferred p := by
      simp only [ranking, keyLE] at forward backward
      omega
    have same := unique_id_identifies s.catalogue unique q p hqc hp
      (preferredRank_injective preferred q p rankEqual)
    simpa [same] using hq

def acceptsParameters (axes : List Nat) (target : Nat → Int) (scales : Nat → Nat)
    (region : Region) : Bool :=
  region.inequalities.all (fun inequality =>
    decide (score axes target scales region.point ≤ score axes target scales inequality.against))

theorem region_exact (s : State) (target : Nat → Int) (scales : Nat → Nat)
    (p : Point) :
    acceptsParameters s.axes target scales (ParametricPareto.region s p) = true ↔
      ∀ q ∈ s.catalogue, score s.axes target scales p ≤ score s.axes target scales q := by
  simp [acceptsParameters, ParametricPareto.region, List.all_eq_true]

theorem cached_region_exact (s : State) (region : Region)
    (member : region ∈ regions s) (target : Nat → Int) (scales : Nat → Nat) :
    region.point ∈ frontier s ∧
      (acceptsParameters s.axes target scales region = true ↔
        ∀ q ∈ s.catalogue,
          score s.axes target scales region.point ≤ score s.axes target scales q) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
  exact ⟨hp, region_exact s target scales p⟩

def acceptsIdentityParameters (axes : List Nat) (target : Nat → Int) (scales : Nat → Nat)
    (preferred : Nat) (region : Region) : Bool :=
  region.inequalities.all (fun row => decide
    (keyLE (ranking axes target scales preferred region.point)
      (ranking axes target scales preferred row.against)))

theorem identity_region_exact (s : State) (valid : Valid s) (unique : UniqueIds s)
    (target : Nat → Int) (scales : Nat → Nat) (preferred : Nat) (p : Point)
    (hp : p ∈ s.catalogue) :
    acceptsIdentityParameters s.axes target scales preferred (ParametricPareto.region s p) = true ↔
      select s target scales preferred = some p := by
  rw [selected_catalogue_exact s valid unique target scales preferred p]
  simp [acceptsIdentityParameters, ParametricPareto.region, List.all_eq_true, hp]

theorem cached_identity_region_exact (s : State) (valid : Valid s) (unique : UniqueIds s)
    (region : Region) (member : region ∈ regions s) (target : Nat → Int)
    (scales : Nat → Nat) (preferred : Nat) :
    acceptsIdentityParameters s.axes target scales preferred region = true ↔
      select s target scales preferred = some region.point := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
  exact identity_region_exact s valid unique target scales preferred p
    ((frontier_exact s valid p).mp hp).1

theorem all_parameters_covered (s : State) (valid : Valid s) (nonempty : s.catalogue ≠ [])
    (target : Nat → Int) (scales : Nat → Nat) (preferred : Nat) :
    ∃ region ∈ regions s, acceptsParameters s.axes target scales region = true := by
  obtain ⟨p,hp⟩ := selects_nonempty s valid target scales preferred nonempty
  have selected := selected_global s valid target scales preferred p hp
  exact ⟨ParametricPareto.region s p, List.mem_map.mpr ⟨p,selected.1,rfl⟩,
    (region_exact s target scales p).mpr selected.2⟩

theorem selected_region_accepts (s : State) (valid : Valid s)
    (target : Nat → Int) (scales : Nat → Nat) (preferred : Nat) (p : Point)
    (selected : select s target scales preferred = some p) :
    ParametricPareto.region s p ∈ regions s ∧
      acceptsParameters s.axes target scales (ParametricPareto.region s p) = true := by
  have hp := selected_global s valid target scales preferred p selected
  exact ⟨List.mem_map.mpr ⟨p,hp.1,rfl⟩,(region_exact s target scales p).mpr hp.2⟩

theorem every_prefix_exact (s : State) (valid : Valid s)
    (events : List (List Nat × List Point)) (n : Nat) (target : Nat → Int)
    (scales : Nat → Nat) (preferred : Nat) (p : Point)
    (selected : select (replay s (events.take n)) target scales preferred = some p) :
    p ∈ frontier (replay s (events.take n)) ∧
      ∀ q ∈ (replay s (events.take n)).catalogue,
        score (replay s (events.take n)).axes target scales p ≤
          score (replay s (events.take n)).axes target scales q :=
  selected_global _ (replay_valid s valid _) target scales preferred p selected

theorem every_prefix_complete (s : State) (valid : Valid s)
    (events : List (List Nat × List Point)) (n : Nat)
    (unique : UniqueIds (replay s (events.take n))) (p : Point) :
    (∃ target scales preferred,
      select (replay s (events.take n)) target scales preferred = some p) ↔
        p ∈ frontier (replay s (events.take n)) :=
  selectable_iff_frontier _ (replay_valid s valid _) unique p

structure Parameters where
  target : List Int
  scales : List Nat
  preferred : Nat
  deriving DecidableEq, Repr

def Parameters.targetOf (parameters : Parameters) (i : Nat) : Int :=
  (parameters.target[i]?).getD 0

def Parameters.scalesOf (parameters : Parameters) (i : Nat) : Nat :=
  (parameters.scales[i]?).getD 0

def coverageParameters (dimensions : Nat) (p : Point) : Parameters :=
  ⟨p.profile, List.replicate dimensions 1, p.id⟩

theorem coverage_parameters_select (s : State) (valid : Valid s) (unique : UniqueIds s)
    (dimensions : Nat) (axes : s.axes = List.range dimensions) (p : Point)
    (hp : p ∈ frontier s) :
    select s (coverageParameters dimensions p).targetOf
      (coverageParameters dimensions p).scalesOf (coverageParameters dimensions p).preferred = some p := by
  have rankEqual : ranking s.axes (coverageParameters dimensions p).targetOf
      (coverageParameters dimensions p).scalesOf (coverageParameters dimensions p).preferred =
      ranking s.axes (cost p) (fun _ => 1) p.id := by
    funext q
    unfold ranking
    have scoreEqual := score_congr s.axes (coverageParameters dimensions p).targetOf (cost p)
      (coverageParameters dimensions p).scalesOf (fun _ => 1) q
      (fun _ _ => rfl) (by
        intro i hi
        have bound : i < dimensions := List.mem_range.mp (axes ▸ hi)
        simp [coverageParameters, Parameters.scalesOf, bound])
    rw [scoreEqual]
    rfl
  unfold select
  rw [rankEqual]
  exact every_frontier_identity_reachable s valid unique p hp

inductive Preference where
  | linear (weights : List Nat)
  | aspiration (parameters : Parameters)
  deriving DecidableEq, Repr

def Preference.weightsOf (weights : List Nat) (i : Nat) : Nat :=
  (weights[i]?).getD 0

def Preference.objective (axes : List Nat) (preference : Preference) (p : Point) : Int :=
  match preference with
  | .linear weights => weighted axes (weightsOf weights) p
  | .aspiration parameters => score axes parameters.targetOf parameters.scalesOf p

def Preference.ranking (axes : List Nat) (preference : Preference) (p : Point) : Key :=
  match preference with
  | .linear weights => key axes (weightsOf weights) p
  | .aspiration parameters =>
    ParetoAspiration.ranking axes parameters.targetOf parameters.scalesOf parameters.preferred p

def Preference.select (s : State) (preference : Preference) : Option Point :=
  match preference with
  | .linear weights => selectFrontier s (weightsOf weights)
  | .aspiration parameters =>
    ParetoAspiration.select s parameters.targetOf parameters.scalesOf parameters.preferred

theorem Preference.select_eq_choose (s : State) (preference : Preference) :
    preference.select s = choose (preference.ranking s.axes) (frontier s) := by
  cases preference <;> rfl

theorem Preference.selected_global (s : State) (valid : Valid s) (preference : Preference)
    (p : Point) (selected : preference.select s = some p) :
    p ∈ frontier s ∧ ∀ q ∈ s.catalogue,
      preference.objective s.axes p ≤ preference.objective s.axes q := by
  cases preference with
  | linear weights => exact frontier_selected_optimal s valid (weightsOf weights) p selected
  | aspiration parameters =>
    exact ParetoAspiration.selected_global s valid parameters.targetOf parameters.scalesOf
      parameters.preferred p selected

theorem Preference.selected_nondominated (s : State) (valid : Valid s) (preference : Preference)
    (p : Point) (selected : preference.select s = some p) :
    p ∈ s.catalogue ∧ ∀ q ∈ s.catalogue, dominates s.axes q p = false :=
  (frontier_exact s valid p).mp (preference.selected_global s valid p selected).1

theorem Preference.selects_nonempty (s : State) (valid : Valid s) (preference : Preference)
    (nonempty : s.catalogue ≠ []) : ∃ p, preference.select s = some p := by
  cases preference with
  | linear weights => exact nonempty_frontier_selects s valid (weightsOf weights) nonempty
  | aspiration parameters =>
    exact ParetoAspiration.selects_nonempty s valid parameters.targetOf parameters.scalesOf
      parameters.preferred nonempty

theorem Preference.every_frontier_identity_reachable (s : State) (valid : Valid s)
    (unique : UniqueIds s) (dimensions : Nat) (axes : s.axes = List.range dimensions)
    (p : Point) (hp : p ∈ frontier s) :
    (Preference.aspiration (coverageParameters dimensions p)).select s = some p :=
  coverage_parameters_select s valid unique dimensions axes p hp

theorem Preference.selectable_iff_frontier (s : State) (valid : Valid s)
    (unique : UniqueIds s) (dimensions : Nat) (axes : s.axes = List.range dimensions) (p : Point) :
    (∃ preference : Preference, preference.select s = some p) ↔ p ∈ frontier s := by
  constructor
  · rintro ⟨preference,selected⟩
    exact (preference.selected_global s valid p selected).1
  · intro hp
    exact ⟨.aspiration (coverageParameters dimensions p),
      every_frontier_identity_reachable s valid unique dimensions axes p hp⟩

namespace Controls

def points : List Point :=
  [⟨0,[0,3]⟩,⟨1,[2,2]⟩,⟨2,[3,0]⟩,⟨3,[2,2]⟩,⟨4,[4,4]⟩]

def state : Certified := ParametricPareto.start [0,1] points

theorem full_frontier : (frontier state.val).map Point.id = [0,1,2,3] := by decide

theorem unsupported_identity_selected :
    select state.val (cost ⟨1,[2,2]⟩) (fun _ => 1) 1 = some ⟨1,[2,2]⟩ := by decide

theorem equal_profile_identity_selected :
    select state.val (cost ⟨3,[2,2]⟩) (fun _ => 1) 3 = some ⟨3,[2,2]⟩ := by decide

theorem dominated_preference_cannot_win :
    select state.val (fun _ => 4) (fun _ => 1) 4 = some ⟨0,[0,3]⟩ := by decide

theorem zero_scale_nondominated :
    select state.val (fun _ => -100) (fun _ => 0) 4 = some ⟨0,[0,3]⟩ := by decide

theorem empty_axes_identity_selected :
    select (ParametricPareto.start [] [⟨2,[]⟩,⟨9,[]⟩]).val
      (fun _ => 0) (fun _ => 0) 9 = some ⟨9,[]⟩ := by decide

theorem no_linear_weights_select_middle (weights : Nat → Nat) :
    selectFrontier state.val weights ≠ some ⟨1,[2,2]⟩ := by
  intro selected
  have correct := choose_correct (key state.val.axes weights) (frontier state.val)
    ⟨1,[2,2]⟩ selected
  have left := correct.2 ⟨0,[0,3]⟩ (by decide)
  have right := correct.2 ⟨2,[3,0]⟩ (by decide)
  have h0 := Int.ofNat_zero_le (weights 0)
  have h1 := Int.ofNat_zero_le (weights 1)
  simp [state, ParametricPareto.start, build, key, weighted, total, cost, keyLE] at left right
  omega

end Controls

end ParetoAspiration
