import Std

namespace EvidenceArchive

variable {K V : Type} [DecidableEq K]

/- An archive contains reusable semantic evidence, not a request history.
   Evaluation work belongs to a linear request receipt. Merging archives does
   not add the histories or work counters of their producers. -/
structure State (K V : Type) where
  entries : List (K × V)
  deriving Repr

def keys (state : State K V) : List K := state.entries.map Prod.fst

def lookupEntries : List (K × V) → K → Option V
  | [], _ => none
  | entry :: entries, key =>
      if key = entry.1 then some entry.2 else lookupEntries entries key

def lookup (state : State K V) (key : K) : Option V :=
  lookupEntries state.entries key

def Valid (evaluate : K → V) (state : State K V) : Prop :=
  (keys state).Nodup ∧ ∀ entry ∈ state.entries, entry.2 = evaluate entry.1

def empty : State K V := ⟨[]⟩

def Certified (evaluate : K → V) := {state : State K V // Valid evaluate state}

omit [DecidableEq K] in
theorem empty_valid (evaluate : K → V) : Valid evaluate empty := by
  simp [Valid, empty, keys]

theorem lookupEntries_none (entries : List (K × V)) (key : K) :
    lookupEntries entries key = none ↔ key ∉ entries.map Prod.fst := by
  induction entries with
  | nil => simp [lookupEntries]
  | cons entry entries ih =>
      simp only [lookupEntries, List.map_cons, List.mem_cons, not_or]
      split
      next same => simp [same]
      next different => simp [different, ih]

theorem lookup_none (state : State K V) (key : K) :
    lookup state key = none ↔ key ∉ keys state :=
  lookupEntries_none state.entries key

theorem lookup_some_mem (state : State K V) (key : K) (value : V)
    (found : lookup state key = some value) : key ∈ keys state := by
  by_cases present : key ∈ keys state
  · exact present
  · have missing := (lookup_none state key).mpr present
    rw [found] at missing
    contradiction

theorem lookupEntries_sound (evaluate : K → V) (entries : List (K × V))
    (correct : ∀ entry ∈ entries, entry.2 = evaluate entry.1)
    (key : K) (value : V) (found : lookupEntries entries key = some value) :
    value = evaluate key := by
  induction entries with
  | nil => simp [lookupEntries] at found
  | cons entry entries ih =>
      simp only [lookupEntries] at found
      split at found
      next same =>
        have value_eq : entry.2 = value := Option.some.inj found
        rw [← value_eq, same]
        exact correct entry (by simp)
      next _ =>
        exact ih (fun e he => correct e (List.mem_cons_of_mem entry he)) found

theorem lookup_sound (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (key : K) (value : V)
    (found : lookup state key = some value) : value = evaluate key :=
  lookupEntries_sound evaluate state.entries valid.2 key value found

theorem lookup_exact (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (key : K) :
    lookup state key = if key ∈ keys state then some (evaluate key) else none := by
  cases found : lookup state key with
  | none => simp [(lookup_none state key).mp found]
  | some value =>
      have present := lookup_some_mem state key value found
      simp [present, lookup_sound evaluate state valid key value found]

structure Answer (K V : Type) where
  state : State K V
  value : V
  work : Nat
  deriving Repr

def request (evaluate : K → V) (state : State K V) (key : K) : Answer K V :=
  match lookup state key with
  | some value => ⟨state, value, 0⟩
  | none =>
      let value := evaluate key
      ⟨⟨(key, value) :: state.entries⟩, value, 1⟩

theorem request_value (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (key : K) :
    (request evaluate state key).value = evaluate key := by
  unfold request
  split
  next value found => exact lookup_sound evaluate state valid key value found
  next _ => rfl

theorem request_valid (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (key : K) :
    Valid evaluate (request evaluate state key).state := by
  unfold request
  split
  next _ _ => exact valid
  next missing =>
    refine ⟨?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨(lookup_none state key).mp missing, valid.1⟩
    · intro entry present
      rcases List.mem_cons.mp present with same | previous
      · subst entry
        rfl
      · exact valid.2 entry previous

theorem request_keys (evaluate : K → V) (state : State K V) (key query : K) :
    query ∈ keys (request evaluate state key).state ↔ query = key ∨ query ∈ keys state := by
  unfold request
  split
  next value found =>
    have present := lookup_some_mem state key value found
    constructor
    · exact Or.inr
    · intro h
      rcases h with rfl | h
      · exact present
      · exact h
  next _ => simp [keys]

theorem request_work (evaluate : K → V) (state : State K V) (key : K) :
    (request evaluate state key).work = if key ∈ keys state then 0 else 1 := by
  unfold request
  split
  next value found =>
    have present := lookup_some_mem state key value found
    simp [present]
  next missing => simp [(lookup_none state key).mp missing]

theorem request_hit (evaluate : K → V) (state : State K V) (key : K)
    (present : key ∈ keys state) :
    (request evaluate state key).state = state ∧ (request evaluate state key).work = 0 := by
  unfold request
  split
  next _ _ => exact ⟨rfl,rfl⟩
  next missing => exact False.elim ((lookup_none state key).mp missing present)

theorem request_length (evaluate : K → V) (state : State K V) (key : K) :
    (request evaluate state key).state.entries.length =
      state.entries.length + (request evaluate state key).work := by
  unfold request
  split <;> simp

def demand (evaluate : K → V) (state : Certified evaluate) (key : K) :
    Certified evaluate × V × Nat :=
  let answer := request evaluate state.val key
  (⟨answer.state, request_valid evaluate state.val state.property key⟩,
    answer.value, answer.work)

theorem demand_value (evaluate : K → V) (state : Certified evaluate) (key : K) :
    (demand evaluate state key).2.1 = evaluate key :=
  request_value evaluate state.val state.property key

theorem demand_work (evaluate : K → V) (state : Certified evaluate) (key : K) :
    (demand evaluate state key).2.2 = if key ∈ keys state.val then 0 else 1 :=
  request_work evaluate state.val key

structure Batch (K V : Type) where
  state : State K V
  values : List V
  work : Nat
  deriving Repr

def replay (evaluate : K → V) (state : State K V) : List K → Batch K V
  | [] => ⟨state, [], 0⟩
  | key :: remaining =>
      let answer := request evaluate state key
      let tail := replay evaluate answer.state remaining
      ⟨tail.state, answer.value :: tail.values, answer.work + tail.work⟩

theorem replay_valid (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (requests : List K) :
    Valid evaluate (replay evaluate state requests).state := by
  induction requests generalizing state with
  | nil => exact valid
  | cons key remaining ih =>
      exact ih (request evaluate state key).state (request_valid evaluate state valid key)

theorem replay_values (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (requests : List K) :
    (replay evaluate state requests).values = requests.map evaluate := by
  induction requests generalizing state with
  | nil => rfl
  | cons key remaining ih =>
      simp only [replay, List.map_cons]
      rw [request_value evaluate state valid key,
        ih _ (request_valid evaluate state valid key)]

theorem replay_keys (evaluate : K → V) (state : State K V) (requests : List K) (query : K) :
    query ∈ keys (replay evaluate state requests).state ↔
      query ∈ keys state ∨ query ∈ requests := by
  induction requests generalizing state with
  | nil => simp [replay]
  | cons key remaining ih =>
      change query ∈ keys (replay evaluate (request evaluate state key).state remaining).state ↔ _
      rw [ih, request_keys]
      simp only [List.mem_cons]
      simp only [or_assoc, or_left_comm]

theorem replay_length (evaluate : K → V) (state : State K V) (requests : List K) :
    (replay evaluate state requests).state.entries.length =
      state.entries.length + (replay evaluate state requests).work := by
  induction requests generalizing state with
  | nil => simp [replay]
  | cons key remaining ih =>
      change (replay evaluate (request evaluate state key).state remaining).state.entries.length = _
      rw [ih, request_length]
      simp only [replay]
      omega

def distinct : List K → List K
  | [] => []
  | key :: remaining =>
      if key ∈ remaining then distinct remaining else key :: distinct remaining

theorem distinct_members (xs : List K) (key : K) : key ∈ distinct xs ↔ key ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
      simp only [distinct]
      split
      next present =>
        rw [ih]
        simp only [List.mem_cons]
        constructor
        · exact Or.inr
        · intro h
          rcases h with rfl | h
          · exact present
          · exact h
      next _ => simp [ih]

theorem distinct_nodup (xs : List K) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
      simp only [distinct]
      split
      next _ => exact ih
      next absent =>
        exact List.nodup_cons.mpr ⟨fun h => absent ((distinct_members xs x).mp h), ih⟩

def missingKeys (state : State K V) (requests : List K) : List K :=
  (distinct requests).filter (fun key => decide (key ∉ keys state))

theorem missingKeys_members (state : State K V) (requests : List K) (key : K) :
    key ∈ missingKeys state requests ↔ key ∈ requests ∧ key ∉ keys state := by
  simp [missingKeys, distinct_members]

theorem missingKeys_nodup (state : State K V) (requests : List K) :
    (missingKeys state requests).Nodup :=
  (distinct_nodup requests).filter _

theorem nodup_subset_length (left right : List K) (unique : left.Nodup)
    (subset : ∀ key ∈ left, key ∈ right) : left.length ≤ right.length := by
  induction left generalizing right with
  | nil => exact Nat.zero_le _
  | cons key remaining ih =>
      obtain ⟨absent, uniqueTail⟩ := List.nodup_cons.mp unique
      have present : key ∈ right := subset key (by simp)
      have tailSubset : ∀ query ∈ remaining, query ∈ right.erase key := by
        intro query hquery
        have different : query ≠ key := by
          intro same
          subst query
          exact absent hquery
        exact (List.mem_erase_of_ne different).mpr (subset query (List.mem_cons_of_mem key hquery))
      have bound := ih (right.erase key) uniqueTail tailSubset
      rw [List.length_erase_of_mem present] at bound
      have positive := List.length_pos_of_mem present
      simp only [List.length_cons]
      omega

theorem nodup_same_members_length (left right : List K) (leftUnique : left.Nodup)
    (rightUnique : right.Nodup) (same : ∀ key, key ∈ left ↔ key ∈ right) :
    left.length = right.length := by
  exact Nat.le_antisymm
    (nodup_subset_length left right leftUnique (fun key present => (same key).mp present))
    (nodup_subset_length right left rightUnique (fun key present => (same key).mpr present))

theorem old_missing_nodup (state : State K V) (unique : (keys state).Nodup)
    (requests : List K) : (keys state ++ missingKeys state requests).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨unique, missingKeys_nodup state requests, ?_⟩
  intro left hleft right hright same
  have absent := ((missingKeys_members state requests right).mp hright).2
  exact absent (same ▸ hleft)

theorem replay_work_exact (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (requests : List K) :
    (replay evaluate state requests).work = (missingKeys state requests).length := by
  have unique := (replay_valid evaluate state valid requests).1
  have lengths := nodup_same_members_length
    (keys (replay evaluate state requests).state)
    (keys state ++ missingKeys state requests) unique (old_missing_nodup state valid.1 requests) ?_
  · simp only [keys, List.length_map, List.length_append] at lengths
    rw [replay_length] at lengths
    omega
  · intro key
    rw [replay_keys, List.mem_append, missingKeys_members]
    by_cases present : key ∈ keys state <;> simp [present]

theorem replay_empty_work (evaluate : K → V) (requests : List K) :
    (replay evaluate empty requests).work = (distinct requests).length := by
  rw [replay_work_exact evaluate empty (empty_valid evaluate)]
  simp [missingKeys, keys, empty]

theorem replay_known_zero (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (requests : List K)
    (known : ∀ key ∈ requests, key ∈ keys state) :
    (replay evaluate state requests).work = 0 := by
  rw [replay_work_exact evaluate state valid]
  have noMissing : missingKeys state requests = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro key present
    have h := (missingKeys_members state requests key).mp present
    exact h.2 (known key h.1)
  simp [noMissing]

theorem replay_again_zero (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (requests : List K) :
    (replay evaluate (replay evaluate state requests).state requests).work = 0 := by
  apply replay_known_zero evaluate _ (replay_valid evaluate state valid requests)
  intro key present
  exact (replay_keys evaluate state requests key).mpr (Or.inr present)

theorem interleaved_revisit_zero (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (first intervening : List K) :
    (replay evaluate
      (replay evaluate (replay evaluate state first).state intervening).state first).work = 0 := by
  apply replay_known_zero evaluate _
    (replay_valid evaluate _ (replay_valid evaluate state valid first) intervening)
  intro key present
  apply (replay_keys evaluate _ intervening key).mpr
  exact Or.inl ((replay_keys evaluate state first key).mpr (Or.inr present))

theorem replay_append (evaluate : K → V) (state : State K V) (first second : List K) :
    replay evaluate state (first ++ second) =
      let left := replay evaluate state first
      let right := replay evaluate left.state second
      ⟨right.state, left.values ++ right.values, left.work + right.work⟩ := by
  induction first generalizing state with
  | nil => simp [replay]
  | cons key remaining ih => simp [replay, ih, Nat.add_assoc]

theorem replay_order_independent_work (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (first second : List K)
    (same : ∀ key, key ∈ first ↔ key ∈ second) :
    (replay evaluate state first).work = (replay evaluate state second).work := by
  rw [replay_work_exact evaluate state valid first, replay_work_exact evaluate state valid second]
  apply nodup_same_members_length _ _ (missingKeys_nodup state first) (missingKeys_nodup state second)
  intro key
  simp only [missingKeys_members, same key]

/- Adoption copies an already-certified value. Its definition has no semantic
   evaluator argument. Only a missing key increases the retained evidence. -/
def adopt (state : State K V) (entry : K × V) : State K V :=
  (request (fun _ => entry.2) state entry.1).state

theorem adopt_keys (state : State K V) (entry : K × V) (key : K) :
    key ∈ keys (adopt state entry) ↔ key = entry.1 ∨ key ∈ keys state :=
  request_keys (fun _ => entry.2) state entry.1 key

theorem adopt_valid (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (entry : K × V) (correct : entry.2 = evaluate entry.1) :
    Valid evaluate (adopt state entry) := by
  unfold adopt request
  split
  next _ _ => exact valid
  next missing =>
    refine ⟨List.nodup_cons.mpr ⟨(lookup_none state entry.1).mp missing, valid.1⟩, ?_⟩
    intro other present
    rcases List.mem_cons.mp present with same | previous
    · subst other
      exact correct
    · exact valid.2 other previous

def absorb (state : State K V) : List (K × V) → State K V
  | [] => state
  | entry :: remaining => absorb (adopt state entry) remaining

theorem absorb_valid (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (entries : List (K × V))
    (correct : ∀ entry ∈ entries, entry.2 = evaluate entry.1) :
    Valid evaluate (absorb state entries) := by
  induction entries generalizing state with
  | nil => exact valid
  | cons entry remaining ih =>
    exact ih (adopt state entry)
      (adopt_valid evaluate state valid entry (correct entry (by simp)))
      (fun other present => correct other (List.mem_cons_of_mem entry present))

theorem absorb_keys (state : State K V) (entries : List (K × V)) (key : K) :
    key ∈ keys (absorb state entries) ↔ key ∈ keys state ∨ key ∈ entries.map Prod.fst := by
  induction entries generalizing state with
  | nil => simp [absorb]
  | cons entry remaining ih =>
    change key ∈ keys (absorb (adopt state entry) remaining) ↔ _
    rw [ih, adopt_keys]
    simp only [List.map_cons, List.mem_cons, or_assoc, or_left_comm]

def merge (left right : State K V) : State K V := absorb left right.entries

theorem merge_valid (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right) :
    Valid evaluate (merge left right) :=
  absorb_valid evaluate left leftValid right.entries rightValid.2

theorem merge_keys (left right : State K V) (key : K) :
    key ∈ keys (merge left right) ↔ key ∈ keys left ∨ key ∈ keys right :=
  absorb_keys left right.entries key

def mergeCertified (evaluate : K → V) (left right : Certified evaluate) : Certified evaluate :=
  ⟨merge left.val right.val, merge_valid evaluate left.val right.val left.property right.property⟩

def Equivalent (left right : State K V) : Prop := ∀ key, lookup left key = lookup right key

def Extends (older newer : State K V) : Prop :=
  ∀ key value, lookup older key = some value → lookup newer key = some value

theorem extends_reflexive (state : State K V) : Extends state state := by
  intro _ _ found
  exact found

theorem extends_transitive (first second third : State K V)
    (left : Extends first second) (right : Extends second third) : Extends first third := by
  intro key value found
  exact right key value (left key value found)

theorem extends_iff_keys (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right) :
    Extends left right ↔ ∀ key ∈ keys left, key ∈ keys right := by
  constructor
  · intro extension key present
    have found : lookup left key = some (evaluate key) := by
      simp [lookup_exact evaluate left leftValid, present]
    exact lookup_some_mem right key (evaluate key) (extension key (evaluate key) found)
  · intro subset key value found
    have present := subset key (lookup_some_mem left key value found)
    simp [lookup_exact evaluate right rightValid, present,
      lookup_sound evaluate left leftValid key value found]

theorem equivalent_iff_keys (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right) :
    Equivalent left right ↔ ∀ key, key ∈ keys left ↔ key ∈ keys right := by
  constructor
  · intro equivalent key
    have same := equivalent key
    rw [lookup_exact evaluate left leftValid, lookup_exact evaluate right rightValid] at same
    by_cases inLeft : key ∈ keys left <;> by_cases inRight : key ∈ keys right <;>
      simp [inLeft, inRight] at same ⊢
  · intro same key
    simp only [lookup_exact evaluate left leftValid, lookup_exact evaluate right rightValid, same key]

theorem merge_lookup (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right) (key : K) :
    lookup (merge left right) key =
      (lookup left key).orElse (fun _ => lookup right key) := by
  simp only [lookup_exact evaluate _ (merge_valid evaluate left right leftValid rightValid), merge_keys,
    lookup_exact evaluate left leftValid, lookup_exact evaluate right rightValid]
  by_cases inLeft : key ∈ keys left <;> by_cases inRight : key ∈ keys right <;>
    simp [inLeft, inRight, Option.orElse]

theorem merge_commutative (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right) :
    Equivalent (merge left right) (merge right left) := by
  apply (equivalent_iff_keys evaluate _ _
    (merge_valid evaluate left right leftValid rightValid)
    (merge_valid evaluate right left rightValid leftValid)).mpr
  intro key
  simp only [merge_keys, or_comm]

theorem merge_associative (evaluate : K → V) (first second third : State K V)
    (firstValid : Valid evaluate first) (secondValid : Valid evaluate second)
    (thirdValid : Valid evaluate third) :
    Equivalent (merge (merge first second) third) (merge first (merge second third)) := by
  apply (equivalent_iff_keys evaluate _ _
    (merge_valid evaluate _ third (merge_valid evaluate first second firstValid secondValid) thirdValid)
    (merge_valid evaluate first _ firstValid (merge_valid evaluate second third secondValid thirdValid))).mpr
  intro key
  simp only [merge_keys, or_assoc]

theorem merge_idempotent (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) : Equivalent (merge state state) state := by
  apply (equivalent_iff_keys evaluate _ _ (merge_valid evaluate state state valid valid) valid).mpr
  intro key
  simp only [merge_keys, or_self]

theorem merge_no_conflict (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right)
    (key : K) (leftValue rightValue : V)
    (leftFound : lookup left key = some leftValue) (rightFound : lookup right key = some rightValue) :
    leftValue = rightValue :=
  (lookup_sound evaluate left leftValid key leftValue leftFound).trans
    (lookup_sound evaluate right rightValid key rightValue rightFound).symm

theorem merge_least_upper_bound (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right) :
    Extends left (merge left right) ∧ Extends right (merge left right) ∧
      ∀ upper, Valid evaluate upper → Extends left upper → Extends right upper →
        Extends (merge left right) upper := by
  have mergedValid := merge_valid evaluate left right leftValid rightValid
  refine ⟨?_, ?_, ?_⟩
  · apply (extends_iff_keys evaluate left _ leftValid mergedValid).mpr
    intro key present
    exact (merge_keys left right key).mpr (Or.inl present)
  · apply (extends_iff_keys evaluate right _ rightValid mergedValid).mpr
    intro key present
    exact (merge_keys left right key).mpr (Or.inr present)
  · intro upper upperValid extendsLeft extendsRight
    apply (extends_iff_keys evaluate _ upper mergedValid upperValid).mpr
    intro key present
    rcases (merge_keys left right key).mp present with inLeft | inRight
    · exact (extends_iff_keys evaluate left upper leftValid upperValid).mp extendsLeft key inLeft
    · exact (extends_iff_keys evaluate right upper rightValid upperValid).mp extendsRight key inRight

theorem replay_extends (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (requests : List K) :
    Extends state (replay evaluate state requests).state := by
  apply (extends_iff_keys evaluate state _ valid (replay_valid evaluate state valid requests)).mpr
  intro key present
  exact (replay_keys evaluate state requests key).mpr (Or.inl present)

theorem merge_size (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right) :
    (merge left right).entries.length =
      left.entries.length + (missingKeys left (keys right)).length := by
  have lengths := nodup_same_members_length (keys (merge left right))
    (keys left ++ missingKeys left (keys right))
    (merge_valid evaluate left right leftValid rightValid).1
    (old_missing_nodup left leftValid.1 (keys right)) ?_
  · simpa only [keys, List.length_map, List.length_append] using lengths
  · intro key
    rw [merge_keys, List.mem_append, missingKeys_members]
    by_cases present : key ∈ keys left <;> simp [present]

theorem merge_reuses_sibling (evaluate : K → V) (left right : State K V)
    (leftValid : Valid evaluate left) (rightValid : Valid evaluate right) :
    (replay evaluate (merge left right) (keys right)).work = 0 := by
  apply replay_known_zero evaluate _ (merge_valid evaluate left right leftValid rightValid)
  intro key present
  exact (merge_keys left right key).mpr (Or.inr present)

theorem replay_order_independent_lookup (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (first second : List K)
    (same : ∀ key, key ∈ first ↔ key ∈ second) :
    Equivalent (replay evaluate state first).state (replay evaluate state second).state := by
  apply (equivalent_iff_keys evaluate _ _
    (replay_valid evaluate state valid first) (replay_valid evaluate state valid second)).mpr
  intro key
  simp only [replay_keys, same key]

/- Snapshot validation is a separate workload. It checks every claimed value
   against its semantic key and rejects duplicate keys. It does not certify
   a claimed historical evaluation counter. -/
def inspectEntries [DecidableEq V] (evaluate : K → V) : List (K × V) → Bool × Nat
  | [] => (true, 0)
  | entry :: remaining =>
      let actual := evaluate entry.1
      let tail := inspectEntries evaluate remaining
      (decide (entry.2 = actual) && tail.1, tail.2 + 1)

omit [DecidableEq K] in
theorem inspectEntries_exact [DecidableEq V] (evaluate : K → V) (entries : List (K × V)) :
    (inspectEntries evaluate entries).1 = true ↔
      ∀ entry ∈ entries, entry.2 = evaluate entry.1 := by
  induction entries with
  | nil => simp [inspectEntries]
  | cons entry remaining ih => simp [inspectEntries, ih]

omit [DecidableEq K] in
theorem inspectEntries_work [DecidableEq V] (evaluate : K → V) (entries : List (K × V)) :
    (inspectEntries evaluate entries).2 = entries.length := by
  induction entries with
  | nil => rfl
  | cons entry remaining ih => simp [inspectEntries, ih]

def inspectSnapshot [DecidableEq V] (evaluate : K → V) (entries : List (K × V)) : Bool × Nat :=
  let inspected := inspectEntries evaluate entries
  (decide ((entries.map Prod.fst).Nodup) && inspected.1, inspected.2)

theorem inspectSnapshot_exact [DecidableEq V] (evaluate : K → V) (entries : List (K × V)) :
    (inspectSnapshot evaluate entries).1 = true ↔ Valid evaluate ⟨entries⟩ := by
  simp [inspectSnapshot, Valid, keys, inspectEntries_exact]

theorem inspectSnapshot_work [DecidableEq V] (evaluate : K → V) (entries : List (K × V)) :
    (inspectSnapshot evaluate entries).2 = entries.length :=
  inspectEntries_work evaluate entries

def restore [DecidableEq V] (evaluate : K → V) (entries : List (K × V)) :
    Option (Certified evaluate × Nat) :=
  let inspected := inspectSnapshot evaluate entries
  if accepted : inspected.1 = true then
    some (⟨⟨entries⟩, (inspectSnapshot_exact evaluate entries).mp accepted⟩, inspected.2)
  else none

theorem restore_accepts_iff [DecidableEq V] (evaluate : K → V) (entries : List (K × V)) :
    (∃ state work, restore evaluate entries = some (state, work)) ↔ Valid evaluate ⟨entries⟩ := by
  unfold restore
  dsimp only
  split
  next accepted => simp [(inspectSnapshot_exact evaluate entries).mp accepted]
  next rejected =>
    have invalid : ¬ Valid evaluate ⟨entries⟩ :=
      fun valid => rejected ((inspectSnapshot_exact evaluate entries).mpr valid)
    simp [invalid]

theorem restore_none_iff [DecidableEq V] (evaluate : K → V) (entries : List (K × V)) :
    restore evaluate entries = none ↔ ¬ Valid evaluate ⟨entries⟩ := by
  constructor
  · intro missing valid
    obtain ⟨state, work, accepted⟩ := (restore_accepts_iff evaluate entries).mpr valid
    rw [missing] at accepted
    contradiction
  · intro invalid
    cases found : restore evaluate entries with
    | none => rfl
    | some result =>
      exact False.elim (invalid ((restore_accepts_iff evaluate entries).mp
        ⟨result.1, result.2, found⟩))

theorem restore_receipt_exact [DecidableEq V] (evaluate : K → V) (entries : List (K × V))
    (state : Certified evaluate) (work : Nat) (accepted : restore evaluate entries = some (state, work)) :
    state.val.entries = entries ∧ work = entries.length := by
  unfold restore at accepted
  dsimp only at accepted
  split at accepted
  next checked =>
    have same := Option.some.inj accepted
    have stateEq := congrArg (fun result : Certified evaluate × Nat => result.1.val.entries) same
    have workEq := congrArg (fun result : Certified evaluate × Nat => result.2) same
    exact ⟨stateEq.symm, workEq.symm.trans (inspectSnapshot_work evaluate entries)⟩
  next _ => contradiction

theorem restore_rejects_wrong_value [DecidableEq V] (evaluate : K → V)
    (entries : List (K × V)) (entry : K × V) (present : entry ∈ entries)
    (wrong : entry.2 ≠ evaluate entry.1) : restore evaluate entries = none := by
  apply (restore_none_iff evaluate entries).mpr
  intro valid
  exact wrong (valid.2 entry present)

theorem restore_rejects_duplicate_keys [DecidableEq V] (evaluate : K → V)
    (entries : List (K × V)) (duplicate : ¬ (entries.map Prod.fst).Nodup) :
    restore evaluate entries = none := by
  apply (restore_none_iff evaluate entries).mpr
  intro valid
  exact duplicate valid.1

def compact (state : State K V) (keep : K → Bool) : State K V :=
  ⟨state.entries.filter (fun entry => keep entry.1)⟩

omit [DecidableEq K] in
theorem compact_keys (state : State K V) (keep : K → Bool) :
    keys (compact state keep) = (keys state).filter keep := by
  cases state with
  | mk entries =>
    induction entries with
    | nil => rfl
    | cons entry remaining ih =>
      simp only [keys, compact, List.filter_cons, List.map_cons] at *
      split <;> simp_all

omit [DecidableEq K] in
theorem compact_valid (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (keep : K → Bool) : Valid evaluate (compact state keep) := by
  refine ⟨?_, ?_⟩
  · rw [compact_keys]
    exact valid.1.filter keep
  · intro entry present
    exact valid.2 entry (List.mem_filter.mp present).1

theorem compact_lookup (evaluate : K → V) (state : State K V)
    (valid : Valid evaluate state) (keep : K → Bool) (key : K) :
    lookup (compact state keep) key = if keep key then lookup state key else none := by
  rw [lookup_exact evaluate _ (compact_valid evaluate state valid keep), compact_keys,
    lookup_exact evaluate state valid]
  by_cases present : key ∈ keys state <;> cases kept : keep key <;> simp [present, kept]

def compactCertified (evaluate : K → V) (state : Certified evaluate) (keep : K → Bool) :
    Certified evaluate :=
  ⟨compact state.val keep, compact_valid evaluate state.val state.property keep⟩

namespace Controls

def evaluate (key : Nat) : Nat := key * key + 1
def first : State Nat Nat := (replay evaluate empty [1,2,1]).state
def second : State Nat Nat := (replay evaluate empty [2,3]).state

theorem exact_results :
    (replay evaluate empty [1,2,1,3,2]).values = [2,5,2,10,5] := by decide

theorem distinct_evaluation_count :
    (replay evaluate empty [1,2,1,3,2]).work = 3 := by decide

theorem nonconsecutive_reuse :
    (replay evaluate (replay evaluate first [8,9]).state [1,2,1]).work = 0 := by decide

theorem sibling_merge_reuse :
    (replay evaluate (merge first second) [1,2,3]).work = 0 := by decide

theorem evidence_size_is_not_branch_work :
    (merge first second).entries.length = 3 ∧
      (replay evaluate empty [1,2,1]).work + (replay evaluate empty [2,3]).work = 4 := by decide

theorem snapshot_validation_work : inspectSnapshot evaluate first.entries = (true,2) := by decide

theorem corrupted_snapshot_refused :
    (restore evaluate [(1,2),(2,999)]).isNone = true := by decide

theorem duplicate_snapshot_refused :
    (restore evaluate [(1,2),(1,2)]).isNone = true := by decide

theorem reconstructed_snapshot_work :
    ((restore evaluate first.entries).map Prod.snd) = some 2 := by decide

theorem deliberate_forgetting_recomputes :
    (replay evaluate (compact first (fun key => decide (key ≠ 2))) [2,1]).work = 1 := by decide

theorem different_keys_same_value :
    (replay (fun (_ : Nat) => 0) (empty : State Nat Nat) [1,2,1]).work = 2 := by decide

end Controls

end EvidenceArchive
