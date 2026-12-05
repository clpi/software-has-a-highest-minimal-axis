import FiniteFrontier
import EvidenceArchive

namespace QualifiedEvidence

structure State (K : Type) where
  positive : List K
  negative : List K
  deriving DecidableEq, Repr

variable {K : Type} [DecidableEq K]

def empty : State K := ⟨[], []⟩

def includeKey (keys : List K) (key : K) : List K :=
  if key ∈ keys then keys else key :: keys

def addPositive (state : State K) (key : K) : State K :=
  {state with positive := includeKey state.positive key}

def addNegative (state : State K) (key : K) : State K :=
  {state with negative := includeKey state.negative key}

def append (state : State K) (positive : Bool) (key : K) : State K :=
  if positive then addPositive state key else addNegative state key

def merge (left right : State K) : State K :=
  let positives := right.positive.foldl addPositive left
  right.negative.foldl addNegative positives

def color (state : State K) (key : K) : FiniteFrontier.Color :=
  FiniteFrontier.color (decide (key ∈ state.positive)) (decide (key ∈ state.negative))

def lawful (state : State K) (key : K) : Bool :=
  decide (key ∈ state.positive ∧ key ∉ state.negative)

def Equivalent (left right : State K) : Prop :=
  (∀ key, key ∈ left.positive ↔ key ∈ right.positive) ∧
    (∀ key, key ∈ left.negative ↔ key ∈ right.negative)

def Extends (older newer : State K) : Prop :=
  (∀ key ∈ older.positive, key ∈ newer.positive) ∧
    (∀ key ∈ older.negative, key ∈ newer.negative)

abbrev Boundary := List (Nat × Nat)

def insertSlot (slot : Nat) : List Nat → List Nat
  | [] => [slot]
  | head :: tail => if slot ≤ head then slot :: head :: tail else head :: insertSlot slot tail

def sortSlots : List Nat → List Nat
  | [] => []
  | slot :: remaining => insertSlot slot (sortSlots remaining)

def orderedScope (scope : List Nat) : List Nat := sortSlots (EvidenceArchive.distinct scope)

def read (boundary : Boundary) (slot : Nat) : Option Nat :=
  EvidenceArchive.lookupEntries boundary slot

def gather : List Nat → Boundary → Option Boundary
  | [], _ => some []
  | slot :: remaining, boundary => do
      let value ← read boundary slot
      let tail ← gather remaining boundary
      pure ((slot,value) :: tail)

def project (scope : List Nat) (boundary : Boundary) : Option Boundary :=
  gather (orderedScope scope) boundary

def allowed (state : State Boundary) (scope : List Nat) (boundary : Boundary) : Bool :=
  match project scope boundary with
  | none => false
  | some projected => lawful state projected

theorem includeKey_members (keys : List K) (key query : K) :
    query ∈ includeKey keys key ↔ query = key ∨ query ∈ keys := by
  unfold includeKey
  split
  next present =>
    constructor
    · exact Or.inr
    · intro h
      rcases h with rfl | h
      · exact present
      · exact h
  next _ => simp

theorem includeKey_idempotent (keys : List K) (key : K) :
    includeKey (includeKey keys key) key = includeKey keys key := by
  have present : key ∈ includeKey keys key := (includeKey_members keys key key).mpr (Or.inl rfl)
  exact if_pos present

theorem addPositive_members (state : State K) (key query : K) :
    query ∈ (addPositive state key).positive ↔ query = key ∨ query ∈ state.positive :=
  includeKey_members state.positive key query

theorem addNegative_members (state : State K) (key query : K) :
    query ∈ (addNegative state key).negative ↔ query = key ∨ query ∈ state.negative :=
  includeKey_members state.negative key query

theorem addPositive_idempotent (state : State K) (key : K) :
    addPositive (addPositive state key) key = addPositive state key := by
  simp [addPositive, includeKey_idempotent]

theorem addNegative_idempotent (state : State K) (key : K) :
    addNegative (addNegative state key) key = addNegative state key := by
  simp [addNegative, includeKey_idempotent]

theorem append_idempotent (state : State K) (positive : Bool) (key : K) :
    append (append state positive key) positive key = append state positive key := by
  cases positive <;> simp [append, addPositive_idempotent, addNegative_idempotent]

theorem append_extends (state : State K) (positive : Bool) (key : K) :
    Extends state (append state positive key) := by
  cases positive
  · refine ⟨?_, ?_⟩
    · intro query present
      exact present
    · intro query present
      exact (addNegative_members state key query).mpr (Or.inr present)
  · refine ⟨?_, ?_⟩
    · intro query present
      exact (addPositive_members state key query).mpr (Or.inr present)
    · intro query present
      exact present

theorem positive_fold_members (state : State K) (keys : List K) (query : K) :
    query ∈ (keys.foldl addPositive state).positive ↔ query ∈ state.positive ∨ query ∈ keys := by
  induction keys generalizing state with
  | nil => simp
  | cons key remaining ih =>
    simp only [List.foldl_cons, ih, addPositive_members, List.mem_cons, or_assoc, or_left_comm]

theorem negative_fold_members (state : State K) (keys : List K) (query : K) :
    query ∈ (keys.foldl addNegative state).negative ↔ query ∈ state.negative ∨ query ∈ keys := by
  induction keys generalizing state with
  | nil => simp
  | cons key remaining ih =>
    simp only [List.foldl_cons, ih, addNegative_members, List.mem_cons, or_assoc, or_left_comm]

theorem positive_fold_negative (state : State K) (keys : List K) :
    (keys.foldl addPositive state).negative = state.negative := by
  induction keys generalizing state with
  | nil => rfl
  | cons key remaining ih => simp [List.foldl_cons, ih, addPositive]

theorem negative_fold_positive (state : State K) (keys : List K) :
    (keys.foldl addNegative state).positive = state.positive := by
  induction keys generalizing state with
  | nil => rfl
  | cons key remaining ih => simp [List.foldl_cons, ih, addNegative]

theorem merge_positive (left right : State K) (key : K) :
    key ∈ (merge left right).positive ↔ key ∈ left.positive ∨ key ∈ right.positive := by
  simp only [merge, negative_fold_positive, positive_fold_members]

theorem merge_negative (left right : State K) (key : K) :
    key ∈ (merge left right).negative ↔ key ∈ left.negative ∨ key ∈ right.negative := by
  simp only [merge, negative_fold_members, positive_fold_negative]

theorem merge_commutative (left right : State K) : Equivalent (merge left right) (merge right left) := by
  constructor <;> intro key <;> simp only [merge_positive, merge_negative, or_comm]

theorem merge_associative (first second third : State K) :
    Equivalent (merge (merge first second) third) (merge first (merge second third)) := by
  constructor <;> intro key <;> simp only [merge_positive, merge_negative, or_assoc]

theorem merge_idempotent (state : State K) : Equivalent (merge state state) state := by
  constructor <;> intro key <;> simp only [merge_positive, merge_negative, or_self]

theorem merge_least_upper_bound (left right : State K) :
    Extends left (merge left right) ∧ Extends right (merge left right) ∧
      ∀ upper, Extends left upper → Extends right upper → Extends (merge left right) upper := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro key present
    exact (merge_positive left right key).mpr (Or.inl present)
  · intro key present
    exact (merge_negative left right key).mpr (Or.inl present)
  · intro key present
    exact (merge_positive left right key).mpr (Or.inr present)
  · intro key present
    exact (merge_negative left right key).mpr (Or.inr present)
  · intro upper leftIncluded rightIncluded
    constructor
    · intro key present
      rcases (merge_positive left right key).mp present with present | present
      · exact leftIncluded.1 key present
      · exact rightIncluded.1 key present
    · intro key present
      rcases (merge_negative left right key).mp present with present | present
      · exact leftIncluded.2 key present
      · exact rightIncluded.2 key present

theorem lawful_exact (state : State K) (key : K) :
    lawful state key = true ↔ key ∈ state.positive ∧ key ∉ state.negative := by
  simp [lawful]

theorem color_lawful (state : State K) (key : K) :
    color state key = .lawful ↔ key ∈ state.positive ∧ key ∉ state.negative := by
  by_cases positive : key ∈ state.positive <;> by_cases negative : key ∈ state.negative <;>
    simp [color, FiniteFrontier.color, positive, negative]

theorem color_unknown (state : State K) (key : K) :
    color state key = .unknown ↔ key ∉ state.positive ∧ key ∉ state.negative := by
  by_cases positive : key ∈ state.positive <;> by_cases negative : key ∈ state.negative <;>
    simp [color, FiniteFrontier.color, positive, negative]

theorem color_conflict (state : State K) (key : K) :
    color state key = .conflict ↔ key ∈ state.positive ∧ key ∈ state.negative := by
  by_cases positive : key ∈ state.positive <;> by_cases negative : key ∈ state.negative <;>
    simp [color, FiniteFrontier.color, positive, negative]

theorem color_unlawful (state : State K) (key : K) :
    color state key = .unlawful ↔ key ∉ state.positive ∧ key ∈ state.negative := by
  by_cases positive : key ∈ state.positive <;> by_cases negative : key ∈ state.negative <;>
    simp [color, FiniteFrontier.color, positive, negative]

theorem lawful_iff_color (state : State K) (key : K) :
    lawful state key = true ↔ color state key = .lawful := by
  rw [lawful_exact, color_lawful]

theorem unknown_refused (state : State K) (key : K) (unknown : color state key = .unknown) :
    lawful state key = false := by
  have absent := ((color_unknown state key).mp unknown).1
  simp [lawful, absent]

theorem conflict_refused (state : State K) (key : K) (conflict : color state key = .conflict) :
    lawful state key = false := by
  have negative := ((color_conflict state key).mp conflict).2
  simp [lawful, negative]

theorem negative_extension_conflicts (state : State K) (key : K)
    (positive : key ∈ state.positive) : color (addNegative state key) key = .conflict := by
  apply (color_conflict _ key).mpr
  exact ⟨positive, (addNegative_members state key key).mpr (Or.inl rfl)⟩

theorem merge_opposing_evidence_conflicts (left right : State K) (key : K)
    (positive : key ∈ left.positive) (negative : key ∈ right.negative) :
    color (merge left right) key = .conflict := by
  apply (color_conflict _ key).mpr
  exact ⟨(merge_positive left right key).mpr (Or.inl positive),
    (merge_negative left right key).mpr (Or.inr negative)⟩

theorem merge_lawful_preserved (left right : State K) (key : K)
    (leftLawful : lawful left key = true) (rightLawful : lawful right key = true) :
    lawful (merge left right) key = true := by
  obtain ⟨leftPositive, leftNegative⟩ := (lawful_exact left key).mp leftLawful
  obtain ⟨_, rightNegative⟩ := (lawful_exact right key).mp rightLawful
  apply (lawful_exact _ key).mpr
  refine ⟨(merge_positive left right key).mpr (Or.inl leftPositive), ?_⟩
  intro present
  rcases (merge_negative left right key).mp present with present | present
  · exact leftNegative present
  · exact rightNegative present

theorem equivalent_color (left right : State K) (same : Equivalent left right) (key : K) :
    color left key = color right key := by
  simp only [color, same.1 key, same.2 key]

theorem equivalent_lawful (left right : State K) (same : Equivalent left right) (key : K) :
    lawful left key = lawful right key := by
  simp only [lawful, same.1 key, same.2 key]

theorem insertSlot_members (slot query : Nat) (slots : List Nat) :
    query ∈ insertSlot slot slots ↔ query = slot ∨ query ∈ slots := by
  induction slots with
  | nil => simp [insertSlot]
  | cons head tail ih =>
    simp only [insertSlot]
    split
    next _ => simp
    next _ => simp [ih, or_left_comm]

theorem sortSlots_members (slots : List Nat) (query : Nat) :
    query ∈ sortSlots slots ↔ query ∈ slots := by
  induction slots with
  | nil => simp [sortSlots]
  | cons head tail ih => simp [sortSlots, insertSlot_members, ih]

theorem insertSlot_nodup (slot : Nat) (slots : List Nat)
    (unique : slots.Nodup) (fresh : slot ∉ slots) : (insertSlot slot slots).Nodup := by
  induction slots with
  | nil => simp [insertSlot]
  | cons head tail ih =>
    obtain ⟨headAbsent, tailUnique⟩ := List.nodup_cons.mp unique
    have headDifferent : slot ≠ head := fun same => fresh (by simp [same])
    have tailAbsent : slot ∉ tail := fun present => fresh (List.mem_cons_of_mem head present)
    simp only [insertSlot]
    split
    next _ => exact List.nodup_cons.mpr ⟨fresh, List.nodup_cons.mpr ⟨headAbsent,tailUnique⟩⟩
    next _ =>
      refine List.nodup_cons.mpr ⟨?_, ih tailUnique tailAbsent⟩
      intro present
      rcases (insertSlot_members slot head tail).mp present with same | inTail
      · exact headDifferent same.symm
      · exact headAbsent inTail

theorem sortSlots_nodup (slots : List Nat) (unique : slots.Nodup) : (sortSlots slots).Nodup := by
  induction slots with
  | nil => simp [sortSlots]
  | cons head tail ih =>
    obtain ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
    exact insertSlot_nodup head (sortSlots tail) (ih tailUnique)
      (fun present => absent ((sortSlots_members tail head).mp present))

theorem insertSlot_sorted (slot : Nat) (slots : List Nat)
    (sorted : slots.Pairwise (· ≤ ·)) : (insertSlot slot slots).Pairwise (· ≤ ·) := by
  induction slots with
  | nil => simp [insertSlot]
  | cons head tail ih =>
    obtain ⟨headLeast, tailSorted⟩ := List.pairwise_cons.mp sorted
    simp only [insertSlot]
    split
    next before =>
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨headLeast,tailSorted⟩⟩
      intro query present
      rcases List.mem_cons.mp present with rfl | inTail
      · exact before
      · exact Nat.le_trans before (headLeast query inTail)
    next after =>
      refine List.pairwise_cons.mpr ⟨?_, ih tailSorted⟩
      intro query present
      rcases (insertSlot_members slot query tail).mp present with rfl | inTail
      · omega
      · exact headLeast query inTail

theorem sortSlots_sorted (slots : List Nat) : (sortSlots slots).Pairwise (· ≤ ·) := by
  induction slots with
  | nil => simp [sortSlots]
  | cons head tail ih => exact insertSlot_sorted head (sortSlots tail) ih

theorem orderedScope_members (scope : List Nat) (slot : Nat) :
    slot ∈ orderedScope scope ↔ slot ∈ scope := by
  simp [orderedScope, sortSlots_members, EvidenceArchive.distinct_members]

theorem orderedScope_nodup (scope : List Nat) : (orderedScope scope).Nodup :=
  sortSlots_nodup (EvidenceArchive.distinct scope) (EvidenceArchive.distinct_nodup scope)

theorem orderedScope_sorted (scope : List Nat) : (orderedScope scope).Pairwise (· ≤ ·) :=
  sortSlots_sorted (EvidenceArchive.distinct scope)

theorem read_none (boundary : Boundary) (slot : Nat) :
    read boundary slot = none ↔ slot ∉ boundary.map Prod.fst :=
  EvidenceArchive.lookupEntries_none boundary slot

theorem read_present (boundary : Boundary) (slot : Nat) :
    (∃ value, read boundary slot = some value) ↔ slot ∈ boundary.map Prod.fst := by
  cases found : read boundary slot with
  | none => simp [(read_none boundary slot).mp found]
  | some value =>
    have present : slot ∈ boundary.map Prod.fst := by
      by_cases present : slot ∈ boundary.map Prod.fst
      · exact present
      · have missing := (read_none boundary slot).mpr present
        rw [found] at missing
        contradiction
    simp [present]

theorem gather_exists (scope : List Nat) (boundary : Boundary) :
    (∃ projected, gather scope boundary = some projected) ↔
      ∀ slot ∈ scope, slot ∈ boundary.map Prod.fst := by
  induction scope with
  | nil => simp [gather]
  | cons slot remaining ih =>
    cases found : read boundary slot with
    | none =>
      have missing := (read_none boundary slot).mp found
      constructor
      · intro ⟨projected,accepted⟩
        simp [gather, found] at accepted
      · intro complete
        exact False.elim (missing (complete slot (by simp)))
    | some value =>
      have present := (read_present boundary slot).mp ⟨value,found⟩
      cases tail : gather remaining boundary with
      | none =>
        have incomplete : ¬ ∀ slot ∈ remaining, slot ∈ boundary.map Prod.fst := by
          intro complete
          obtain ⟨projected, accepted⟩ := ih.mpr complete
          rw [tail] at accepted
          contradiction
        constructor
        · intro ⟨projected,accepted⟩
          simp [gather, found, tail] at accepted
        · intro complete
          exact False.elim (incomplete (fun query member => complete query (List.mem_cons_of_mem slot member)))
      | some projected =>
        have complete := ih.mp ⟨projected,tail⟩
        constructor
        · intro _ query member
          rcases List.mem_cons.mp member with rfl | inTail
          · exact present
          · exact complete query inTail
        · intro _
          exact ⟨(slot,value) :: projected, by simp [gather, found, tail]⟩

theorem project_exists (scope : List Nat) (boundary : Boundary) :
    (∃ projected, project scope boundary = some projected) ↔
      ∀ slot ∈ scope, slot ∈ boundary.map Prod.fst := by
  simp only [project, gather_exists, orderedScope_members]

theorem gather_keys (scope : List Nat) (boundary projected : Boundary)
    (accepted : gather scope boundary = some projected) : projected.map Prod.fst = scope := by
  induction scope generalizing projected with
  | nil =>
    have same : [] = projected := Option.some.inj accepted
    simp [← same]
  | cons slot remaining ih =>
    cases found : read boundary slot with
    | none => simp [gather, found] at accepted
    | some value =>
      cases tail : gather remaining boundary with
      | none => simp [gather, found, tail] at accepted
      | some rest =>
        have same : (slot,value) :: rest = projected := by
          simpa [gather, found, tail] using accepted
        rw [← same]
        simp [ih rest tail]

theorem project_keys (scope : List Nat) (boundary projected : Boundary)
    (accepted : project scope boundary = some projected) :
    projected.map Prod.fst = orderedScope scope :=
  gather_keys (orderedScope scope) boundary projected accepted

theorem project_unique_keys (scope : List Nat) (boundary projected : Boundary)
    (accepted : project scope boundary = some projected) : (projected.map Prod.fst).Nodup := by
  rw [project_keys scope boundary projected accepted]
  exact orderedScope_nodup scope

theorem gather_congr (scope : List Nat) (left right : Boundary)
    (same : ∀ slot ∈ scope, read left slot = read right slot) :
    gather scope left = gather scope right := by
  induction scope with
  | nil => rfl
  | cons slot remaining ih =>
    simp only [gather, same slot (by simp),
      ih (fun query present => same query (List.mem_cons_of_mem slot present))]

theorem project_congr (scope : List Nat) (left right : Boundary)
    (same : ∀ slot ∈ scope, read left slot = read right slot) :
    project scope left = project scope right := by
  apply gather_congr
  intro slot present
  exact same slot ((orderedScope_members scope slot).mp present)

theorem allowed_exact (state : State Boundary) (scope : List Nat) (boundary : Boundary) :
    allowed state scope boundary = true ↔
      ∃ projected, project scope boundary = some projected ∧
        projected ∈ state.positive ∧ projected ∉ state.negative := by
  cases found : project scope boundary with
  | none => simp [allowed, found]
  | some projected => simp [allowed, found, lawful_exact]

theorem allowed_missing_scope (state : State Boundary) (scope : List Nat) (boundary : Boundary)
    (slot : Nat) (required : slot ∈ scope) (missing : slot ∉ boundary.map Prod.fst) :
    allowed state scope boundary = false := by
  cases found : project scope boundary with
  | none => simp [allowed, found]
  | some projected =>
    exact False.elim (missing ((project_exists scope boundary).mp ⟨projected,found⟩ slot required))

theorem allowed_conflict_refused (state : State Boundary) (scope : List Nat)
    (boundary projected : Boundary) (projection : project scope boundary = some projected)
    (conflict : color state projected = .conflict) : allowed state scope boundary = false := by
  simp [allowed, projection, conflict_refused state projected conflict]

theorem allowed_unknown_refused (state : State Boundary) (scope : List Nat)
    (boundary projected : Boundary) (projection : project scope boundary = some projected)
    (unknown : color state projected = .unknown) : allowed state scope boundary = false := by
  simp [allowed, projection, unknown_refused state projected unknown]

theorem allowed_scope_local (state : State Boundary) (scope : List Nat) (left right : Boundary)
    (same : ∀ slot ∈ scope, read left slot = read right slot) :
    allowed state scope left = allowed state scope right := by
  simp only [allowed, project_congr scope left right same]

theorem allowed_equivalent_evidence (left right : State Boundary) (same : Equivalent left right)
    (scope : List Nat) (boundary : Boundary) : allowed left scope boundary = allowed right scope boundary := by
  cases projection : project scope boundary with
  | none => simp [allowed, projection]
  | some projected => simp [allowed, projection, equivalent_lawful left right same projected]

namespace Controls

def positive : State Boundary := addPositive empty [(0,7)]
def negative : State Boundary := addNegative empty [(0,7)]

theorem qualified_projection : allowed positive [0] [(0,7),(1,99)] = true := by decide

theorem unknown_projection_refused : allowed positive [0] [(0,8),(1,99)] = false := by decide

theorem absent_scope_refused : allowed positive [0,2] [(0,7),(1,99)] = false := by decide

theorem duplicate_scope_canonical :
    project [2,0,2] [(0,7),(2,9)] = some [(0,7),(2,9)] := by decide

theorem hidden_binding_ignored :
    allowed positive [0] [(0,7),(1,99)] = allowed positive [0] [(0,7),(1,0),(3,5)] := by decide

theorem knowledge_growth_can_revoke_admission :
    allowed positive [0] [(0,7)] = true ∧
      allowed (addNegative positive [(0,7)]) [0] [(0,7)] = false := by decide

theorem opposing_branch_evidence_conflicts :
    color (merge positive negative) [(0,7)] = .conflict ∧
      allowed (merge positive negative) [0] [(0,7)] = false := by decide

theorem repeated_witness_retains_one :
    (addPositive positive [(0,7)]).positive.length = 1 := by decide

end Controls

end QualifiedEvidence
