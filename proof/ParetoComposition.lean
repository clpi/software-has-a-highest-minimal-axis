import ParametricPareto

namespace ParetoComposition

/- A basis retains every nondominated identity. A discarded identity has a
   retained strict dominator, with the same observable boundary. -/

def Replaces {A : Type} (d : A → A → Bool) (y x : A) : Prop :=
  y = x ∨ d y x = true

def Basis {A : Type} (d : A → A → Bool) (full kept : List A) : Prop :=
  (∀ x, x ∈ kept → x ∈ full) ∧
  ∀ x, x ∈ full → ∃ y, y ∈ kept ∧ Replaces d y x

theorem basis_refl {A : Type} (d : A → A → Bool) (xs : List A) : Basis d xs xs :=
  ⟨fun _ h => h, fun x h => ⟨x, h, Or.inl rfl⟩⟩

theorem basis_empty_iff {A : Type} (d : A → A → Bool) {full kept : List A}
    (basis : Basis d full kept) : kept = [] ↔ full = [] := by
  constructor
  · intro empty
    cases h : full with
    | nil => rfl
    | cons a rest =>
      have member : a ∈ full := by rw [h]; exact List.mem_cons_self
      obtain ⟨y, hy, _⟩ := basis.2 a member
      rw [empty] at hy
      exact False.elim (List.not_mem_nil hy)
  · intro empty
    cases h : kept with
    | nil => rfl
    | cons a rest =>
      have member : a ∈ kept := by rw [h]; exact List.mem_cons_self
      have impossible := basis.1 a member
      rw [empty] at impossible
      exact False.elim (List.not_mem_nil impossible)

theorem false_of_not_true (b : Bool) (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

theorem lift_frontier {A : Type} (d : A → A → Bool) (xs : List A) (a x : A)
    (hx : x ∈ FiniteFrontier.frontier xs d) (ha : d a x = false) :
    x ∈ FiniteFrontier.frontier (a :: xs) d := by
  obtain ⟨mem, free⟩ := (FiniteFrontier.frontier_exact xs d x).mp hx
  apply (FiniteFrontier.frontier_exact _ _ _).mpr
  refine ⟨List.mem_cons_of_mem _ mem, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ha
  · exact free y hy

theorem frontier_basis {A : Type} (d : A → A → Bool)
    (irrefl : ∀ x, d x x = false)
    (trans : ∀ x y z, d x y = true → d y z = true → d x z = true)
    (xs : List A) : Basis d xs (FiniteFrontier.frontier xs d) := by
  constructor
  · intro x hx
    exact ((FiniteFrontier.frontier_exact xs d x).mp hx).1
  · induction xs with
    | nil => simp [FiniteFrontier.frontier]
    | cons a xs ih =>
      intro x hx
      rcases List.mem_cons.mp hx with heq | hx
      · subst x
        by_cases bad : ∃ y, y ∈ xs ∧ d y a = true
        · obtain ⟨y, hy, hya⟩ := bad
          obtain ⟨z, hz, hzy⟩ := ih y hy
          have hza : d z a = true := by
            rcases hzy with rfl | hzy
            · exact hya
            · exact trans z y a hzy hya
          have haz : d a z = false := by
            apply false_of_not_true
            intro haz
            have impossible := trans z a z hza haz
            rw [irrefl] at impossible
            contradiction
          exact ⟨z, lift_frontier d xs a z hz haz, Or.inr hza⟩
        · refine ⟨a, ?_, Or.inl rfl⟩
          apply (FiniteFrontier.frontier_exact _ _ _).mpr
          refine ⟨List.mem_cons_self, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with heq | hy
          · subst y
            exact irrefl a
          · exact false_of_not_true _ (fun h => bad ⟨y, hy, h⟩)
      · obtain ⟨y, hy, hyx⟩ := ih x hx
        by_cases hay : d a y = true
        · have ha : a ∈ FiniteFrontier.frontier (a :: xs) d := by
            apply (FiniteFrontier.frontier_exact _ _ _).mpr
            refine ⟨List.mem_cons_self, ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with heq | hz
            · subst z
              exact irrefl a
            · apply false_of_not_true
              intro hza
              have hzy := trans z a y hza hay
              have no := ((FiniteFrontier.frontier_exact xs d y).mp hy).2 z hz
              rw [no] at hzy
              contradiction
          refine ⟨a, ha, Or.inr ?_⟩
          rcases hyx with rfl | hyx
          · exact hay
          · exact trans a y x hay hyx
        · exact ⟨y, lift_frontier d xs a y hy (false_of_not_true _ hay), hyx⟩

theorem basis_frontier_exact {A : Type} (d : A → A → Bool)
    (trans : ∀ x y z, d x y = true → d y z = true → d x z = true)
    (full kept : List A) (basis : Basis d full kept) (x : A) :
    x ∈ FiniteFrontier.frontier kept d ↔ x ∈ FiniteFrontier.frontier full d := by
  constructor
  · intro hx
    obtain ⟨mem, free⟩ := (FiniteFrontier.frontier_exact kept d x).mp hx
    apply (FiniteFrontier.frontier_exact full d x).mpr
    refine ⟨basis.1 x mem, ?_⟩
    intro y hy
    apply false_of_not_true
    intro hyx
    obtain ⟨z, hz, hzy⟩ := basis.2 y hy
    have hzx : d z x = true := by
      rcases hzy with rfl | hzy
      · exact hyx
      · exact trans z y x hzy hyx
    rw [free z hz] at hzx
    contradiction
  · intro hx
    obtain ⟨mem, free⟩ := (FiniteFrontier.frontier_exact full d x).mp hx
    obtain ⟨y, hy, hyx⟩ := basis.2 x mem
    have hmem : x ∈ kept := by
      rcases hyx with rfl | hyx
      · exact hy
      · rw [free y (basis.1 y hy)] at hyx
        contradiction
    exact (FiniteFrontier.frontier_exact kept d x).mpr
      ⟨hmem, fun y hy => free y (basis.1 y hy)⟩

theorem basis_trans {A : Type} (d : A → A → Bool)
    (trans : ∀ x y z, d x y = true → d y z = true → d x z = true)
    {xs ys zs : List A} (first : Basis d xs ys) (second : Basis d ys zs) :
    Basis d xs zs := by
  constructor
  · exact fun x hx => first.1 x (second.1 x hx)
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := first.2 x hx
    obtain ⟨z, hz, hzy⟩ := second.2 y hy
    refine ⟨z, hz, ?_⟩
    rcases hzy with rfl | hzy
    · exact hyx
    · rcases hyx with rfl | hyx
      · exact Or.inr hzy
      · exact Or.inr (trans z y x hzy hyx)

theorem basis_append {A : Type} (d : A → A → Bool)
    {xs xs' ys ys' : List A} (left : Basis d xs xs') (right : Basis d ys ys') :
    Basis d (xs ++ ys) (xs' ++ ys') := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (left.1 x hx)
    · exact List.mem_append_right _ (right.1 x hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, hyx⟩ := left.2 x hx
      exact ⟨y, List.mem_append_left _ hy, hyx⟩
    · obtain ⟨y, hy, hyx⟩ := right.2 x hx
      exact ⟨y, List.mem_append_right _ hy, hyx⟩

theorem basis_map {A B : Type} (da : A → A → Bool) (db : B → B → Bool)
    (f : A → B) (preserves : ∀ y x, da y x = true → db (f y) (f x) = true)
    {full kept : List A} (basis : Basis da full kept) :
    Basis db (full.map f) (kept.map f) := by
  constructor
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨a, basis.1 a ha, rfl⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, hba⟩ := basis.2 a ha
    refine ⟨f b, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    rcases hba with rfl | hba
    · exact Or.inl rfl
    · exact Or.inr (preserves b a hba)

theorem basis_filter {A : Type} (d : A → A → Bool) (allowed : A → Bool)
    (preserves : ∀ y x, d y x = true → allowed y = allowed x)
    {full kept : List A} (basis : Basis d full kept) :
    Basis d (full.filter allowed) (kept.filter allowed) := by
  constructor
  · intro x hx
    obtain ⟨mem, ok⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨basis.1 x mem, ok⟩
  · intro x hx
    obtain ⟨mem, ok⟩ := List.mem_filter.mp hx
    obtain ⟨y, hy, hyx⟩ := basis.2 x mem
    refine ⟨y, List.mem_filter.mpr ⟨hy, ?_⟩, hyx⟩
    rcases hyx with rfl | hyx
    · exact ok
    · rw [preserves y x hyx]
      exact ok

def product {A B C : Type} (compatible : A → B → Bool) (combine : A → B → C)
    (left : List A) (right : List B) : List C :=
  left.flatMap (fun a => (right.filter (compatible a)).map (combine a))

theorem mem_product {A B C : Type} (compatible : A → B → Bool) (combine : A → B → C)
    (left : List A) (right : List B) (c : C) :
    c ∈ product compatible combine left right ↔
      ∃ a, a ∈ left ∧ ∃ b, b ∈ right ∧ compatible a b = true ∧ combine a b = c := by
  simp [product, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc]

theorem basis_product {A B C : Type}
    (da : A → A → Bool) (db : B → B → Bool) (dc : C → C → Bool)
    (trans : ∀ x y z, dc x y = true → dc y z = true → dc x z = true)
    (compatible : A → B → Bool) (combine : A → B → C)
    (compatLeft : ∀ a' a b, da a' a = true → compatible a' b = compatible a b)
    (compatRight : ∀ a b' b, db b' b = true → compatible a b' = compatible a b)
    (leftStrict : ∀ a' a b, da a' a = true → dc (combine a' b) (combine a b) = true)
    (rightStrict : ∀ a b' b, db b' b = true → dc (combine a b') (combine a b) = true)
    {left left' : List A} {right right' : List B}
    (bl : Basis da left left') (br : Basis db right right') :
    Basis dc (product compatible combine left right) (product compatible combine left' right') := by
  constructor
  · intro c hc
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := (mem_product _ _ _ _ _).mp hc
    exact (mem_product _ _ _ _ _).mpr ⟨a, bl.1 a ha, b, br.1 b hb, hab, rfl⟩
  · intro c hc
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := (mem_product _ _ _ _ _).mp hc
    obtain ⟨a', ha', haa⟩ := bl.2 a ha
    obtain ⟨b', hb', hbb⟩ := br.2 b hb
    have hcompat : compatible a' b' = true := by
      rcases haa with heq | haa
      · subst a'
        rcases hbb with heq | hbb
        · subst b'
          exact hab
        · rw [compatRight a b' b hbb]
          exact hab
      · rw [compatLeft a' a b' haa]
        rcases hbb with heq | hbb
        · subst b'
          exact hab
        · rw [compatRight a b' b hbb]
          exact hab
    refine ⟨combine a' b', (mem_product _ _ _ _ _).mpr ⟨a', ha', b', hb', hcompat, rfl⟩, ?_⟩
    rcases haa with heq | haa
    · subst a'
      rcases hbb with heq | hbb
      · subst b'
        exact Or.inl rfl
      · exact Or.inr (rightStrict a b' b hbb)
    · rcases hbb with heq | hbb
      · subst b'
        exact Or.inr (leftStrict a' a b haa)
      · exact Or.inr (trans (combine a' b') (combine a b') (combine a b)
          (leftStrict a' a b' haa) (rightStrict a b' b hbb))

abbrev Boundary := List (Nat × Nat)

structure Entry where
  id : Nat
  boundary : Boundary
  profile : List Int
  deriving DecidableEq, Repr

def point (e : Entry) : ParametricPareto.Point := ⟨e.id, e.profile⟩

def cost (e : Entry) (i : Nat) : Int := ParametricPareto.cost (point e) i

def dominates (dimensions : Nat) (y x : Entry) : Bool :=
  decide (y.boundary = x.boundary) &&
    FiniteFrontier.strictPareto (List.range dimensions) cost y x

def normalize (dimensions : Nat) (entries : List Entry) : List Entry :=
  FiniteFrontier.frontier entries (dominates dimensions)

def scanMeasured {A : Type} (d : A → A → Bool) (x : A) : List A → Bool × Nat
  | [] => (false, 0)
  | y :: ys =>
    let tested := d y x
    if tested then (true, 1)
    else
      let rest := scanMeasured d x ys
      (rest.1, rest.2 + 1)

def filterMeasured {A : Type} (d : A → A → Bool) (full : List A) : List A → List A × Nat
  | [] => ([], 0)
  | x :: xs =>
    let checked := scanMeasured d x full
    let rest := filterMeasured d full xs
    (if checked.1 then rest.1 else x :: rest.1, checked.2 + rest.2)

def normalizeMeasured (dimensions : Nat) (entries : List Entry) : List Entry × Nat :=
  filterMeasured (dominates dimensions) entries entries

theorem scanMeasured_value {A : Type} (d : A → A → Bool) (x : A) (xs : List A) :
    (scanMeasured d x xs).1 = xs.any (fun y => d y x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases h : d y x <;> simp [scanMeasured, h, ih]

theorem scanMeasured_count_le {A : Type} (d : A → A → Bool) (x : A) (xs : List A) :
    (scanMeasured d x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scanMeasured]
  | cons y ys ih =>
    cases h : d y x <;> simp [scanMeasured, h]
    exact ih

theorem scanMeasured_false_count {A : Type} (d : A → A → Bool) (x : A) (xs : List A)
    (no : xs.any (fun y => d y x) = false) : (scanMeasured d x xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : d y x = false := by
      cases h : d y x <;> simp_all
    have hys : ys.any (fun z => d z x) = false := by simpa [hy] using no
    simp [scanMeasured, hy, ih hys]

theorem filterMeasured_value {A : Type} (d : A → A → Bool) (full xs : List A) :
    (filterMeasured d full xs).1 = xs.filter (fun x => !(full.any (fun y => d y x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : full.any (fun y => d y x) <;>
      simp [filterMeasured, scanMeasured_value, h, ih]

theorem filterMeasured_count_le {A : Type} (d : A → A → Bool) (full xs : List A) :
    (filterMeasured d full xs).2 ≤ full.length * xs.length := by
  induction xs with
  | nil => simp [filterMeasured]
  | cons x xs ih =>
    change (scanMeasured d x full).2 + (filterMeasured d full xs).2 ≤
      full.length * (xs.length + 1)
    calc
      _ ≤ full.length + full.length * xs.length :=
        Nat.add_le_add (scanMeasured_count_le d x full) ih
      _ = _ := by simp [Nat.mul_add, Nat.add_comm]

theorem filterMeasured_full_scan {A : Type} (d : A → A → Bool) (full xs : List A)
    (no : ∀ x, x ∈ xs → full.any (fun y => d y x) = false) :
    (filterMeasured d full xs).2 = full.length * xs.length := by
  induction xs with
  | nil => simp [filterMeasured]
  | cons x xs ih =>
    change (scanMeasured d x full).2 + (filterMeasured d full xs).2 =
      full.length * (xs.length + 1)
    rw [scanMeasured_false_count d x full (no x List.mem_cons_self),
      ih (fun y hy => no y (List.mem_cons_of_mem x hy))]
    simp [Nat.mul_add, Nat.add_comm]

theorem normalizeMeasured_value (dimensions : Nat) (entries : List Entry) :
    (normalizeMeasured dimensions entries).1 = normalize dimensions entries :=
  filterMeasured_value (dominates dimensions) entries entries

theorem normalizeMeasured_count_le (dimensions : Nat) (entries : List Entry) :
    (normalizeMeasured dimensions entries).2 ≤ entries.length * entries.length :=
  filterMeasured_count_le (dominates dimensions) entries entries

theorem normalizeMeasured_full_scan (dimensions : Nat) (entries : List Entry)
    (no : ∀ x, x ∈ entries → ∀ y, y ∈ entries → dominates dimensions y x = false) :
    (normalizeMeasured dimensions entries).2 = entries.length * entries.length := by
  apply filterMeasured_full_scan
  intro x hx
  apply false_of_not_true
  intro any
  obtain ⟨y, hy, dom⟩ := List.any_eq_true.mp any
  rw [no x hx y hy] at dom
  contradiction

def compatible (left right : Boundary) : Bool :=
  left.all (fun a => right.all (fun b => a.1 != b.1 || a.2 == b.2))

/- Structural boundary sorting keeps captured concrete joins reducible in the
   kernel. It sorts only separator bindings, not the combinatorial catalogue. -/
def insertBinding (binding : Nat × Nat) : Boundary → Boundary
  | [] => [binding]
  | first :: rest =>
    if binding.1 ≤ first.1 then binding :: first :: rest
    else first :: insertBinding binding rest

def sortBoundary : Boundary → Boundary
  | [] => []
  | binding :: rest => insertBinding binding (sortBoundary rest)

def mergeBoundary (left right : Boundary) : Boundary :=
  sortBoundary (left ++ right.filter (fun b => !(left.any (fun a => a.1 == b.1))))

def shift (offset : Nat) (e : Entry) : Entry := { e with id := offset + e.id }

def unionRaw (leftCapacity : Nat) (left right : List Entry) : List Entry :=
  left ++ right.map (shift leftCapacity)

def union (dimensions leftCapacity : Nat) (left right : List Entry) : List Entry :=
  normalize dimensions (unionRaw leftCapacity left right)

def joinEntry (dimensions rightCapacity : Nat) (left right : Entry) : Entry :=
  ⟨left.id * rightCapacity + right.id, mergeBoundary left.boundary right.boundary,
    (List.range dimensions).map (fun i => cost left i + cost right i)⟩

def joinRaw (dimensions rightCapacity : Nat) (left right : List Entry) : List Entry :=
  product (fun a b => compatible a.boundary b.boundary)
    (joinEntry dimensions rightCapacity) left right

def join (dimensions rightCapacity : Nat) (left right : List Entry) : List Entry :=
  normalize dimensions (joinRaw dimensions rightCapacity left right)

def projectEntry (keep : List Nat) (e : Entry) : Entry :=
  { e with boundary := e.boundary.filter (fun b => keep.contains b.1) }

def projectRaw (keep : List Nat) (entries : List Entry) : List Entry :=
  entries.map (projectEntry keep)

def project (dimensions : Nat) (keep : List Nat) (entries : List Entry) : List Entry :=
  normalize dimensions (projectRaw keep entries)

def restrictRaw (allowed : Boundary → Bool) (entries : List Entry) : List Entry :=
  entries.filter (fun e => allowed e.boundary)

def restrict (dimensions : Nat) (allowed : Boundary → Bool) (entries : List Entry) : List Entry :=
  normalize dimensions (restrictRaw allowed entries)

theorem dominates_exact (dimensions : Nat) (y x : Entry) :
    dominates dimensions y x = true ↔
      y.boundary = x.boundary ∧
      (∀ i, i < dimensions → cost y i ≤ cost x i) ∧
      ∃ i, i < dimensions ∧ cost y i < cost x i := by
  simp only [dominates, Bool.and_eq_true, decide_eq_true_eq,
    FiniteFrontier.pareto_exact, List.mem_range]

theorem dominates_irrefl (dimensions : Nat) (x : Entry) :
    dominates dimensions x x = false := by
  apply false_of_not_true
  intro h
  obtain ⟨_, _, i, _, hi⟩ := (dominates_exact dimensions x x).mp h
  exact (Int.lt_irrefl _) hi

theorem dominates_trans (dimensions : Nat) (x y z : Entry)
    (hxy : dominates dimensions x y = true) (hyz : dominates dimensions y z = true) :
    dominates dimensions x z = true := by
  obtain ⟨kxy, lexy, i, hi, lti⟩ := (dominates_exact dimensions x y).mp hxy
  obtain ⟨kyz, leyz, _⟩ := (dominates_exact dimensions y z).mp hyz
  exact (dominates_exact dimensions x z).mpr
    ⟨kxy.trans kyz, fun j hj => Int.le_trans (lexy j hj) (leyz j hj),
      i, hi, Int.lt_of_lt_of_le lti (leyz i hi)⟩

theorem normalize_basis (dimensions : Nat) (entries : List Entry) :
    Basis (dominates dimensions) entries (normalize dimensions entries) :=
  frontier_basis (dominates dimensions) (dominates_irrefl dimensions)
    (dominates_trans dimensions) entries

theorem normalize_exact (dimensions : Nat) (entries : List Entry) (x : Entry) :
    x ∈ normalize dimensions entries ↔
      x ∈ entries ∧ ∀ y, y ∈ entries → dominates dimensions y x = false :=
  FiniteFrontier.frontier_exact entries (dominates dimensions) x

theorem normalize_omitted (dimensions : Nat) (entries : List Entry) (x : Entry)
    (hx : x ∈ entries) (omitted : x ∉ normalize dimensions entries) :
    ∃ y, y ∈ normalize dimensions entries ∧ dominates dimensions y x = true := by
  obtain ⟨y, hy, hyx⟩ := (normalize_basis dimensions entries).2 x hx
  rcases hyx with rfl | hyx
  · exact False.elim (omitted hy)
  · exact ⟨y, hy, hyx⟩

theorem normalize_basis_trans (dimensions : Nat) {full kept : List Entry}
    (basis : Basis (dominates dimensions) full kept) :
    Basis (dominates dimensions) full (normalize dimensions kept) :=
  basis_trans _ (dominates_trans dimensions) basis (normalize_basis dimensions kept)

theorem normalize_basis_exact (dimensions : Nat) {full kept : List Entry}
    (basis : Basis (dominates dimensions) full kept) (x : Entry) :
    x ∈ normalize dimensions kept ↔ x ∈ normalize dimensions full :=
  basis_frontier_exact _ (dominates_trans dimensions) full kept basis x

theorem shift_dominates (dimensions offset : Nat) (y x : Entry) :
    dominates dimensions (shift offset y) (shift offset x) = dominates dimensions y x := rfl

theorem project_dominates (dimensions : Nat) (keep : List Nat) (y x : Entry)
    (h : dominates dimensions y x = true) :
    dominates dimensions (projectEntry keep y) (projectEntry keep x) = true := by
  obtain ⟨key, le, lt⟩ := (dominates_exact dimensions y x).mp h
  apply (dominates_exact dimensions _ _).mpr
  refine ⟨?_, le, lt⟩
  simp only [projectEntry, key]

theorem join_cost (dimensions rightCapacity : Nat) (left right : Entry)
    (i : Nat) (hi : i < dimensions) :
    cost (joinEntry dimensions rightCapacity left right) i = cost left i + cost right i := by
  simp [cost, point, ParametricPareto.cost, joinEntry,
    List.getElem?_map, List.getElem?_range hi]

theorem join_strict_left (dimensions rightCapacity : Nat) (a' a b : Entry)
    (h : dominates dimensions a' a = true) :
    dominates dimensions (joinEntry dimensions rightCapacity a' b)
      (joinEntry dimensions rightCapacity a b) = true := by
  obtain ⟨key, le, i, hi, lt⟩ := (dominates_exact dimensions a' a).mp h
  apply (dominates_exact dimensions _ _).mpr
  refine ⟨?_, ?_, i, hi, ?_⟩
  · simp only [joinEntry, key]
  · intro j hj
    rw [join_cost _ _ _ _ _ hj, join_cost _ _ _ _ _ hj]
    have := le j hj
    omega
  · rw [join_cost _ _ _ _ _ hi, join_cost _ _ _ _ _ hi]
    omega

theorem join_strict_right (dimensions rightCapacity : Nat) (a b' b : Entry)
    (h : dominates dimensions b' b = true) :
    dominates dimensions (joinEntry dimensions rightCapacity a b')
      (joinEntry dimensions rightCapacity a b) = true := by
  obtain ⟨key, le, i, hi, lt⟩ := (dominates_exact dimensions b' b).mp h
  apply (dominates_exact dimensions _ _).mpr
  refine ⟨?_, ?_, i, hi, ?_⟩
  · simp only [joinEntry, key]
  · intro j hj
    rw [join_cost _ _ _ _ _ hj, join_cost _ _ _ _ _ hj]
    have := le j hj
    omega
  · rw [join_cost _ _ _ _ _ hi, join_cost _ _ _ _ _ hi]
    omega

theorem union_raw_basis (dimensions leftCapacity : Nat)
    {left left' right right' : List Entry}
    (bl : Basis (dominates dimensions) left left')
    (br : Basis (dominates dimensions) right right') :
    Basis (dominates dimensions) (unionRaw leftCapacity left right)
      (unionRaw leftCapacity left' right') :=
  basis_append _ bl (basis_map _ _ (shift leftCapacity)
    (fun y x h => (shift_dominates dimensions leftCapacity y x).trans h) br)

theorem union_basis (dimensions leftCapacity : Nat)
    {left left' right right' : List Entry}
    (bl : Basis (dominates dimensions) left left')
    (br : Basis (dominates dimensions) right right') :
    Basis (dominates dimensions) (unionRaw leftCapacity left right)
      (union dimensions leftCapacity left' right') :=
  normalize_basis_trans dimensions (union_raw_basis dimensions leftCapacity bl br)

theorem union_exact (dimensions leftCapacity : Nat) (left right : List Entry) (x : Entry) :
    x ∈ union dimensions leftCapacity (normalize dimensions left) (normalize dimensions right) ↔
      x ∈ normalize dimensions (unionRaw leftCapacity left right) :=
  normalize_basis_exact dimensions
    (union_raw_basis dimensions leftCapacity (normalize_basis dimensions left)
      (normalize_basis dimensions right)) x

theorem join_raw_basis (dimensions rightCapacity : Nat)
    {left left' right right' : List Entry}
    (bl : Basis (dominates dimensions) left left')
    (br : Basis (dominates dimensions) right right') :
    Basis (dominates dimensions) (joinRaw dimensions rightCapacity left right)
      (joinRaw dimensions rightCapacity left' right') := by
  apply basis_product (dominates dimensions) (dominates dimensions) (dominates dimensions)
    (dominates_trans dimensions) (fun a b => compatible a.boundary b.boundary)
    (joinEntry dimensions rightCapacity) ?_ ?_ (join_strict_left dimensions rightCapacity)
    (join_strict_right dimensions rightCapacity) bl br
  · intro a' a b h
    change compatible a'.boundary b.boundary = compatible a.boundary b.boundary
    rw [((dominates_exact dimensions a' a).mp h).1]
  · intro a b' b h
    change compatible a.boundary b'.boundary = compatible a.boundary b.boundary
    rw [((dominates_exact dimensions b' b).mp h).1]

theorem join_basis (dimensions rightCapacity : Nat)
    {left left' right right' : List Entry}
    (bl : Basis (dominates dimensions) left left')
    (br : Basis (dominates dimensions) right right') :
    Basis (dominates dimensions) (joinRaw dimensions rightCapacity left right)
      (join dimensions rightCapacity left' right') :=
  normalize_basis_trans dimensions (join_raw_basis dimensions rightCapacity bl br)

theorem join_exact (dimensions rightCapacity : Nat) (left right : List Entry) (x : Entry) :
    x ∈ join dimensions rightCapacity (normalize dimensions left) (normalize dimensions right) ↔
      x ∈ normalize dimensions (joinRaw dimensions rightCapacity left right) :=
  normalize_basis_exact dimensions
    (join_raw_basis dimensions rightCapacity (normalize_basis dimensions left)
      (normalize_basis dimensions right)) x

theorem project_raw_basis (dimensions : Nat) (keep : List Nat) {full kept : List Entry}
    (basis : Basis (dominates dimensions) full kept) :
    Basis (dominates dimensions) (projectRaw keep full) (projectRaw keep kept) :=
  basis_map _ _ (projectEntry keep) (project_dominates dimensions keep) basis

theorem project_basis (dimensions : Nat) (keep : List Nat) {full kept : List Entry}
    (basis : Basis (dominates dimensions) full kept) :
    Basis (dominates dimensions) (projectRaw keep full) (project dimensions keep kept) :=
  normalize_basis_trans dimensions (project_raw_basis dimensions keep basis)

theorem project_exact (dimensions : Nat) (keep : List Nat) (entries : List Entry) (x : Entry) :
    x ∈ project dimensions keep (normalize dimensions entries) ↔
      x ∈ normalize dimensions (projectRaw keep entries) :=
  normalize_basis_exact dimensions
    (project_raw_basis dimensions keep (normalize_basis dimensions entries)) x

theorem restrict_raw_basis (dimensions : Nat) (allowed : Boundary → Bool)
    {full kept : List Entry} (basis : Basis (dominates dimensions) full kept) :
    Basis (dominates dimensions) (restrictRaw allowed full) (restrictRaw allowed kept) := by
  apply basis_filter (dominates dimensions) (fun e => allowed e.boundary) ?_ basis
  intro y x h
  change allowed y.boundary = allowed x.boundary
  rw [((dominates_exact dimensions y x).mp h).1]

theorem restrict_basis (dimensions : Nat) (allowed : Boundary → Bool)
    {full kept : List Entry} (basis : Basis (dominates dimensions) full kept) :
    Basis (dominates dimensions) (restrictRaw allowed full) (restrict dimensions allowed kept) :=
  normalize_basis_trans dimensions (restrict_raw_basis dimensions allowed basis)

theorem restrict_exact (dimensions : Nat) (allowed : Boundary → Bool)
    (entries : List Entry) (x : Entry) :
    x ∈ restrict dimensions allowed (normalize dimensions entries) ↔
      x ∈ normalize dimensions (restrictRaw allowed entries) :=
  normalize_basis_exact dimensions
    (restrict_raw_basis dimensions allowed (normalize_basis dimensions entries)) x

theorem equal_profile_identity (dimensions : Nat) (entries : List Entry) (x y : Entry)
    (hx : x ∈ normalize dimensions entries) (hy : y ∈ entries)
    (boundary : x.boundary = y.boundary) (profile : x.profile = y.profile) :
    y ∈ normalize dimensions entries := by
  apply (normalize_exact dimensions entries y).mpr
  refine ⟨hy, ?_⟩
  intro z hz
  have free := ((normalize_exact dimensions entries x).mp hx).2 z hz
  simpa only [dominates, FiniteFrontier.strictPareto, cost, point,
    ParametricPareto.cost, boundary, profile] using free

def Bounded (capacity : Nat) (entries : List Entry) : Prop :=
  ∀ x, x ∈ entries → x.id < capacity

theorem normalize_bounded (dimensions capacity : Nat) (entries : List Entry)
    (bounded : Bounded capacity entries) : Bounded capacity (normalize dimensions entries) :=
  fun x hx => bounded x ((normalize_basis dimensions entries).1 x hx)

theorem union_raw_bounded (leftCapacity rightCapacity : Nat) (left right : List Entry)
    (bl : Bounded leftCapacity left) (br : Bounded rightCapacity right) :
    Bounded (leftCapacity + rightCapacity) (unionRaw leftCapacity left right) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · have := bl x hx
    omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := br y hy
    change leftCapacity + y.id < leftCapacity + rightCapacity
    omega

theorem radix_lt (a b capacity : Nat) (hb : b < capacity) :
    a * capacity + b < (a + 1) * capacity := by
  simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_lt_add_left hb (a * capacity)

theorem join_raw_bounded (dimensions leftCapacity rightCapacity : Nat) (left right : List Entry)
    (bl : Bounded leftCapacity left) (br : Bounded rightCapacity right) :
    Bounded (leftCapacity * rightCapacity) (joinRaw dimensions rightCapacity left right) := by
  intro x hx
  obtain ⟨a, ha, b, hb, _, rfl⟩ := (mem_product _ _ _ _ _).mp hx
  have ha := bl a ha
  have hb := br b hb
  change a.id * rightCapacity + b.id < leftCapacity * rightCapacity
  exact Nat.lt_of_lt_of_le (radix_lt a.id b.id rightCapacity hb)
    (Nat.mul_le_mul_right rightCapacity (Nat.succ_le_of_lt ha))

theorem project_raw_bounded (keep : List Nat) (capacity : Nat) (entries : List Entry)
    (bounded : Bounded capacity entries) : Bounded capacity (projectRaw keep entries) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact bounded y hy

theorem radix_injective (a b c d capacity : Nat) (hb : b < capacity) (hd : d < capacity)
    (same : a * capacity + b = c * capacity + d) : a = c ∧ b = d := by
  have ac : a = c := by
    by_cases h : a < c
    · have first := radix_lt a b capacity hb
      have second : (a + 1) * capacity ≤ c * capacity :=
        Nat.mul_le_mul_right capacity (Nat.succ_le_of_lt h)
      omega
    · by_cases h' : c < a
      · have first := radix_lt c d capacity hd
        have second : (c + 1) * capacity ≤ a * capacity :=
          Nat.mul_le_mul_right capacity (Nat.succ_le_of_lt h')
        omega
      · omega
  refine ⟨ac, ?_⟩
  rw [ac] at same
  exact Nat.add_left_cancel same

def IdsUnique (entries : List Entry) : Prop := (entries.map Entry.id).Nodup

theorem filter_ids_unique (predicate : Entry → Bool) (entries : List Entry)
    (unique : IdsUnique entries) : IdsUnique (entries.filter predicate) :=
  (List.filter_sublist.map Entry.id).nodup unique

theorem normalize_unique (dimensions : Nat) (entries : List Entry)
    (unique : IdsUnique entries) : IdsUnique (normalize dimensions entries) :=
  filter_ids_unique _ entries unique

theorem map_ids_unique (f : Entry → Entry) (entries : List Entry)
    (unique : IdsUnique entries)
    (injective : ∀ x, x ∈ entries → ∀ y, y ∈ entries →
      (f x).id = (f y).id → x.id = y.id) : IdsUnique (entries.map f) := by
  have h : entries.Pairwise (fun x y => x.id ≠ y.id) := by
    simpa only [IdsUnique, List.Nodup, List.pairwise_map] using unique
  have mapped : entries.Pairwise (fun x y => (f x).id ≠ (f y).id) := by
    apply List.Pairwise.imp_of_mem ?_ h
    intro x y hx hy distinct same
    exact distinct (injective x hx y hy same)
  simpa only [IdsUnique, List.map_map, List.Nodup, List.pairwise_map] using mapped

theorem nodup_append_of {A : Type} (left right : List A)
    (hl : left.Nodup) (hr : right.Nodup)
    (separate : ∀ x, x ∈ left → ∀ y, y ∈ right → x ≠ y) : (left ++ right).Nodup :=
  List.pairwise_append.mpr ⟨hl, hr, separate⟩

theorem union_raw_unique (leftCapacity : Nat) (left right : List Entry)
    (ul : IdsUnique left) (ur : IdsUnique right) (bl : Bounded leftCapacity left) :
    IdsUnique (unionRaw leftCapacity left right) := by
  have shifted : IdsUnique (right.map (shift leftCapacity)) :=
    map_ids_unique _ right ur (fun _ _ _ _ same => Nat.add_left_cancel same)
  change ((left ++ right.map (shift leftCapacity)).map Entry.id).Nodup
  rw [List.map_append]
  apply nodup_append_of _ _ ul shifted
  intro i hi j hj same
  obtain ⟨x, hx, hxi⟩ := List.mem_map.mp hi
  obtain ⟨y, hy, hyj⟩ := List.mem_map.mp hj
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  have bound := bl x hx
  change leftCapacity + z.id = j at hyj
  omega

theorem join_raw_unique (dimensions rightCapacity : Nat) (left right : List Entry)
    (ul : IdsUnique left) (ur : IdsUnique right) (br : Bounded rightCapacity right) :
    IdsUnique (joinRaw dimensions rightCapacity left right) := by
  revert ul
  induction left with
  | nil => intro _; exact List.nodup_nil
  | cons a left ih =>
    intro ul
    have parts : a.id ∉ left.map Entry.id ∧ IdsUnique left := List.nodup_cons.mp ul
    have headUnique : IdsUnique
        ((right.filter (fun b => compatible a.boundary b.boundary)).map
          (joinEntry dimensions rightCapacity a)) := by
      apply map_ids_unique _ _ (filter_ids_unique _ right ur)
      intro x _ y _ same
      exact Nat.add_left_cancel same
    have tailUnique := ih parts.2
    change (((right.filter (fun b => compatible a.boundary b.boundary)).map
      (joinEntry dimensions rightCapacity a) ++ joinRaw dimensions rightCapacity left right).map Entry.id).Nodup
    rw [List.map_append]
    apply nodup_append_of _ _ headUnique tailUnique
    intro i hi j hj same
    obtain ⟨x, hx, hxi⟩ := List.mem_map.mp hi
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, hy, hyj⟩ := List.mem_map.mp hj
    obtain ⟨a', ha', q', hq', _, rfl⟩ := (mem_product _ _ _ _ _).mp hy
    have eqids : a.id * rightCapacity + q.id = a'.id * rightCapacity + q'.id :=
      hxi.trans (same.trans hyj.symm)
    have ids := radix_injective a.id q.id a'.id q'.id rightCapacity
      (br q (List.mem_filter.mp hq).1) (br q' hq') eqids
    exact parts.1 (List.mem_map.mpr ⟨a', ha', ids.1.symm⟩)

theorem project_raw_unique (keep : List Nat) (entries : List Entry)
    (unique : IdsUnique entries) : IdsUnique (projectRaw keep entries) :=
  map_ids_unique _ entries unique (fun _ _ _ _ same => same)

theorem restrict_raw_unique (allowed : Boundary → Bool) (entries : List Entry)
    (unique : IdsUnique entries) : IdsUnique (restrictRaw allowed entries) :=
  filter_ids_unique _ entries unique

theorem union_unique (dimensions leftCapacity : Nat) (left right : List Entry)
    (ul : IdsUnique left) (ur : IdsUnique right) (bl : Bounded leftCapacity left) :
    IdsUnique (union dimensions leftCapacity left right) :=
  normalize_unique _ _ (union_raw_unique leftCapacity left right ul ur bl)

theorem join_unique (dimensions rightCapacity : Nat) (left right : List Entry)
    (ul : IdsUnique left) (ur : IdsUnique right) (br : Bounded rightCapacity right) :
    IdsUnique (join dimensions rightCapacity left right) :=
  normalize_unique _ _ (join_raw_unique dimensions rightCapacity left right ul ur br)

theorem project_unique (dimensions : Nat) (keep : List Nat) (entries : List Entry)
    (unique : IdsUnique entries) : IdsUnique (project dimensions keep entries) :=
  normalize_unique _ _ (project_raw_unique keep entries unique)

theorem restrict_unique (dimensions : Nat) (allowed : Boundary → Bool) (entries : List Entry)
    (unique : IdsUnique entries) : IdsUnique (restrict dimensions allowed entries) :=
  normalize_unique _ _ (restrict_raw_unique allowed entries unique)

namespace Controls

def zero : Entry := ⟨0, [], [0]⟩
def one : Entry := ⟨1, [], [1]⟩
def duplicateProfile : Entry := ⟨2, [], [0]⟩
def boundaryZero : Entry := ⟨0, [(0,0)], [0]⟩
def boundaryOne : Entry := ⟨1, [(0,1)], [1]⟩
def requireOne : Entry := ⟨0, [(0,1)], [0]⟩

theorem all_equal_profile_identities_retained :
    normalize 1 [zero, one, duplicateProfile] = [zero, duplicateProfile] := by decide

theorem boundary_prevents_unsound_pruning :
    normalize 1 [boundaryZero, boundaryOne] = [boundaryZero, boundaryOne] := by decide

theorem boundary_blind_pruning_loses_solution :
    joinRaw 1 1 [boundaryZero, boundaryOne] [requireOne] ≠ [] ∧
    joinRaw 1 1
      (FiniteFrontier.frontier [boundaryZero, boundaryOne]
        (FiniteFrontier.strictPareto [0] cost)) [requireOne] = [] := by decide

theorem individually_nonempty_can_be_incompatible :
    normalize 1 [boundaryZero] ≠ [] ∧ normalize 1 [requireOne] ≠ [] ∧
      join 1 1 [boundaryZero] [requireOne] = [] := by decide

def maxSuffix (e : Entry) : Entry := {e with profile := [max (cost e 0) 2]}

theorem max_context_can_resurrect_dominated_identity :
    (normalize 1 ([zero, one].map maxSuffix)).map Entry.id = [0,1] ∧
    (normalize 1 ((normalize 1 [zero, one]).map maxSuffix)).map Entry.id = [0] := by decide

theorem forgetting_required_boundary_changes_contract :
    (join 1 1 [boundaryZero, boundaryOne] [requireOne]).map Entry.profile = [[1]] ∧
    (join 1 1 (project 1 [] [boundaryZero, boundaryOne]) [requireOne]).map Entry.profile = [[0]] := by
  constructor <;> rfl

end Controls

end ParetoComposition
