import SystemRefutation
import EvidenceArchive

namespace RefutationExtraction
open FiniteSystem SystemRefutation

structure Result where
  known : List Pair := []
  rows : List WitnessRow := []
  rowTests : Nat := 0
  deriving DecidableEq, Repr

def candidates (B : List Pair) (R : List (List Pair × Pair)) : List WitnessRow :=
  B.map (fun p => ⟨p,[],true⟩) ++ R.map (fun r => ⟨r.2,r.1,false⟩)

def ready (known : List Pair) (row : WitnessRow) : Bool :=
  row.premises.all (fun p => known.contains p)

def visit (state : Result) (row : WitnessRow) : Result :=
  if state.known.contains row.head || !ready state.known row then
    {state with rowTests := state.rowTests + 1}
  else
    ⟨state.known ++ [row.head],state.rows ++ [row],state.rowTests + 1⟩

def scan : Result → List WitnessRow → Result
  | state, [] => state
  | state, row :: rest => scan (visit state row) rest

def loop (rows : List WitnessRow) : Nat → Result → Result
  | 0, state => state
  | fuel + 1, state =>
      let next := scan state rows
      if next.known.length = state.known.length then next
      else loop rows fuel next

def saturate (U B : List Pair) (R : List (List Pair × Pair)) : Result :=
  loop (candidates B R) (U.length + 1) {}

def Derived (B : List Pair) (R : List (List Pair × Pair)) (p : Pair) : Prop :=
  Qualification.Derives (fun q => q ∈ B) (fun ps q => (ps,q) ∈ R) p

def Sound (B : List Pair) (R : List (List Pair × Pair)) (state : Result) : Prop :=
  ∀ p, p ∈ state.known → Derived B R p

def Bounded (U : List Pair) (state : Result) : Prop :=
  state.known.Nodup ∧ ∀ p, p ∈ state.known → p ∈ U

theorem ready_exact (known : List Pair) (row : WitnessRow) :
    ready known row = true ↔ ∀ p, p ∈ row.premises → p ∈ known := by
  simp [ready,List.all_eq_true]

theorem candidates_exact (B : List Pair) (R : List (List Pair × Pair)) (row : WitnessRow) :
    row ∈ candidates B R ↔
      (row.fromRoot = true ∧ row.premises = [] ∧ row.head ∈ B) ∨
      (row.fromRoot = false ∧ (row.premises,row.head) ∈ R) := by
  constructor
  · intro listed
    rcases List.mem_append.mp listed with root | rule
    · obtain ⟨head,member,rfl⟩ := List.mem_map.mp root
      exact Or.inl ⟨rfl,rfl,member⟩
    · obtain ⟨rule,member,rfl⟩ := List.mem_map.mp rule
      exact Or.inr ⟨rfl,member⟩
  · intro listed
    rcases listed with ⟨root,empty,member⟩ | ⟨notRoot,member⟩
    · apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨row.head,member,?_⟩
      cases row
      simp_all
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨(row.premises,row.head),member,?_⟩
      cases row
      simp_all

theorem visit_extends (state : Result) (row : WitnessRow) :
    ∀ p, p ∈ state.known → p ∈ (visit state row).known := by
  intro p hp
  unfold visit
  split <;> simp_all

theorem visit_closed_row (state : Result) (row : WitnessRow)
    (enabled : ∀ p, p ∈ row.premises → p ∈ state.known) :
    row.head ∈ (visit state row).known := by
  have hr := (ready_exact state.known row).mpr enabled
  unfold visit
  by_cases hh : row.head ∈ state.known <;> simp [hh,hr]

theorem visit_length (state : Result) (row : WitnessRow) :
    state.known.length ≤ (visit state row).known.length := by
  unfold visit
  split <;> simp

theorem visit_tests (state : Result) (row : WitnessRow) :
    (visit state row).rowTests = state.rowTests + 1 := by
  unfold visit
  split <;> rfl

theorem visit_bounded (U : List Pair) (state : Result) (row : WitnessRow)
    (bounded : Bounded U state) (head : row.head ∈ U) : Bounded U (visit state row) := by
  unfold visit
  split
  · exact bounded
  · rename_i hn
    have missing : row.head ∉ state.known := by
      intro present
      simp [present] at hn
    constructor
    · simpa using List.pairwise_append.mpr ⟨bounded.1,by simp,by
        intro a ha b hb same
        have equal : a = row.head := same.trans (List.mem_singleton.mp hb)
        exact missing (equal ▸ ha)⟩
    · intro p hp
      rcases List.mem_append.mp hp with old | fresh
      · exact bounded.2 p old
      · exact List.mem_singleton.mp fresh ▸ head

theorem visit_sound (B : List Pair) (R : List (List Pair × Pair)) (state : Result)
    (row : WitnessRow) (sound : Sound B R state) (listed : row ∈ candidates B R) :
    Sound B R (visit state row) := by
  intro p hp
  unfold visit at hp
  split at hp
  · exact sound p hp
  · rename_i hn
    rcases List.mem_append.mp hp with old | fresh
    · exact sound p old
    · have same : p = row.head := List.mem_singleton.mp fresh
      subst p
      have enabled : ready state.known row = true := by
        cases hr : ready state.known row <;> simp_all
      rcases (candidates_exact B R row).mp listed with root | rule
      · exact Qualification.Derives.root root.2.2
      · exact Qualification.Derives.step rule.2
          (fun q hq => sound q ((ready_exact state.known row).mp enabled q hq))

theorem scan_extends (state : Result) (rows : List WitnessRow) :
    ∀ p, p ∈ state.known → p ∈ (scan state rows).known := by
  induction rows generalizing state with
  | nil => exact fun _ h => h
  | cons row rest ih =>
    exact fun p hp => ih (visit state row) p (visit_extends state row p hp)

theorem scan_length (state : Result) (rows : List WitnessRow) :
    state.known.length ≤ (scan state rows).known.length := by
  induction rows generalizing state with
  | nil => exact Nat.le_refl _
  | cons row rest ih => exact Nat.le_trans (visit_length state row) (ih _)

theorem scan_tests (state : Result) (rows : List WitnessRow) :
    (scan state rows).rowTests = state.rowTests + rows.length := by
  induction rows generalizing state with
  | nil => simp [scan]
  | cons row rest ih => simp [scan,ih,visit_tests,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem scan_bounded (U : List Pair) (state : Result) (rows : List WitnessRow)
    (bounded : Bounded U state) (heads : ∀ row, row ∈ rows → row.head ∈ U) :
    Bounded U (scan state rows) := by
  induction rows generalizing state with
  | nil => exact bounded
  | cons row rest ih =>
    exact ih (visit state row) (visit_bounded U state row bounded (heads row (by simp)))
      (fun r hr => heads r (by simp [hr]))

theorem scan_sound (B : List Pair) (R : List (List Pair × Pair)) (state : Result)
    (rows : List WitnessRow) (sound : Sound B R state)
    (listed : ∀ row, row ∈ rows → row ∈ candidates B R) : Sound B R (scan state rows) := by
  induction rows generalizing state with
  | nil => exact sound
  | cons row rest ih =>
    exact ih (visit state row) (visit_sound B R state row sound (listed row (by simp)))
      (fun r hr => listed r (by simp [hr]))

theorem scan_closed_row (state : Result) (rows : List WitnessRow) (row : WitnessRow)
    (listed : row ∈ rows) (enabled : ∀ p, p ∈ row.premises → p ∈ state.known) :
    row.head ∈ (scan state rows).known := by
  induction rows generalizing state with
  | nil => simp at listed
  | cons first rest ih =>
    rcases List.mem_cons.mp listed with rfl | tail
    · exact scan_extends (visit state row) rest row.head (visit_closed_row state row enabled)
    · exact ih (visit state first) tail
        (fun p hp => visit_extends state first p (enabled p hp))


theorem visit_sublist (state : Result) (row : WitnessRow) :
    List.Sublist state.known (visit state row).known := by
  unfold visit
  split <;> simp

theorem scan_sublist (state : Result) (rows : List WitnessRow) :
    List.Sublist state.known (scan state rows).known := by
  induction rows generalizing state with
  | nil => exact List.Sublist.refl _
  | cons row rest ih => exact (visit_sublist state row).trans (ih _)

theorem scan_same (state : Result) (rows : List WitnessRow)
    (same : (scan state rows).known.length = state.known.length) :
    (scan state rows).known = state.known :=
  ((scan_sublist state rows).eq_of_length same.symm).symm

theorem candidates_bounded (U B : List Pair) (R : List (List Pair × Pair))
    (hb : ∀ p, p ∈ B → p ∈ U) (hr : ∀ ps p, (ps,p) ∈ R → p ∈ U) :
    ∀ row, row ∈ candidates B R → row.head ∈ U := by
  intro row member
  rcases (candidates_exact B R row).mp member with root | rule
  · exact hb row.head root.2.2
  · exact hr row.premises row.head rule.2

def Closed (B : List Pair) (R : List (List Pair × Pair)) (state : Result) : Prop :=
  (∀ p, p ∈ B → p ∈ state.known) ∧
  Qualification.Closed (fun ps p => (ps,p) ∈ R) (fun p => p ∈ state.known)

theorem scan_stable_closed (B : List Pair) (R : List (List Pair × Pair)) (state : Result)
    (same : (scan state (candidates B R)).known.length = state.known.length) :
    Closed B R (scan state (candidates B R)) := by
  have equal := scan_same state (candidates B R) same
  constructor
  · intro p hp
    exact scan_closed_row state _ ⟨p,[],true⟩
      ((candidates_exact B R _).mpr (Or.inl ⟨rfl,rfl,hp⟩)) (by simp)
  · intro ps p rule all
    apply scan_closed_row state _ ⟨p,ps,false⟩
      ((candidates_exact B R _).mpr (Or.inr ⟨rfl,rule⟩))
    intro q hq
    simpa only [equal] using all q hq

theorem loop_bounded (U : List Pair) (rows : List WitnessRow) (fuel : Nat) (state : Result)
    (bounded : Bounded U state) (heads : ∀ row, row ∈ rows → row.head ∈ U) :
    Bounded U (loop rows fuel state) := by
  induction fuel generalizing state with
  | zero => exact bounded
  | succ fuel ih =>
    simp only [loop]
    split
    · exact scan_bounded U state rows bounded heads
    · exact ih _ (scan_bounded U state rows bounded heads)

theorem loop_sound (B : List Pair) (R : List (List Pair × Pair)) (fuel : Nat) (state : Result)
    (sound : Sound B R state) : Sound B R (loop (candidates B R) fuel state) := by
  induction fuel generalizing state with
  | zero => exact sound
  | succ fuel ih =>
    simp only [loop]
    split
    · exact scan_sound B R state _ sound (fun _ h => h)
    · exact ih _ (scan_sound B R state _ sound (fun _ h => h))

theorem loop_closed (U B : List Pair) (R : List (List Pair × Pair))
    (hb : ∀ p, p ∈ B → p ∈ U) (hr : ∀ ps p, (ps,p) ∈ R → p ∈ U)
    (fuel : Nat) (state : Result) (bounded : Bounded U state)
    (room : U.length < state.known.length + fuel) :
    Closed B R (loop (candidates B R) fuel state) := by
  induction fuel generalizing state with
  | zero =>
    have size := EvidenceArchive.nodup_subset_length state.known U bounded.1 bounded.2
    simp at room
    omega
  | succ fuel ih =>
    simp only [loop]
    split
    · rename_i same
      exact scan_stable_closed B R state same
    · rename_i different
      have grows := scan_length state (candidates B R)
      apply ih _ (scan_bounded U state _ bounded (candidates_bounded U B R hb hr))
      omega

theorem saturate_bounded (U B : List Pair) (R : List (List Pair × Pair))
    (hb : ∀ p, p ∈ B → p ∈ U) (hr : ∀ ps p, (ps,p) ∈ R → p ∈ U) :
    Bounded U (saturate U B R) :=
  loop_bounded U _ _ {} ⟨by simp,by simp⟩ (candidates_bounded U B R hb hr)

theorem saturate_sound (U B : List Pair) (R : List (List Pair × Pair)) :
    Sound B R (saturate U B R) :=
  loop_sound B R _ {} (by simp [Sound])

theorem saturate_closed (U B : List Pair) (R : List (List Pair × Pair))
    (hb : ∀ p, p ∈ B → p ∈ U) (hr : ∀ ps p, (ps,p) ∈ R → p ∈ U) :
    Closed B R (saturate U B R) :=
  loop_closed U B R hb hr _ {} ⟨by simp,by simp⟩ (by simp)

theorem saturate_exact (U B : List Pair) (R : List (List Pair × Pair))
    (hb : ∀ p, p ∈ B → p ∈ U) (hr : ∀ ps p, (ps,p) ∈ R → p ∈ U) (p : Pair) :
    p ∈ (saturate U B R).known ↔
      Qualification.Derives (fun q => q ∈ B) (fun ps q => (ps,q) ∈ R) p := by
  constructor
  · exact saturate_sound U B R p
  · exact Qualification.least (saturate_closed U B R hb hr).1
      (saturate_closed U B R hb hr).2 p


def extract (costMode : Bool) (old new : Model) : Result :=
  saturate (FiniteSystem.universe old new) (SystemRefutation.roots old new)
    (SystemRefutation.rules costMode old new)

theorem extract_exact (costMode : Bool) (old new : Model) (pair : Pair) :
    pair ∈ (extract costMode old new).known ↔ SystemRefutation.Derivable costMode old new pair :=
  saturate_exact _ _ _ (SystemRefutation.roots_bounded old new)
    (SystemRefutation.heads_bounded costMode old new) pair

theorem extract_complement (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair) :
    pair ∈ (extract costMode old new).known ↔
      pair ∈ FiniteSystem.universe old new ∧ pair ∉ FiniteSystem.solve costMode old new := by
  rw [extract_exact]
  exact SystemRefutation.derivable_iff_not_solved costMode old new oldValid newValid pair

theorem extract_nodup (costMode : Bool) (old new : Model) :
    (extract costMode old new).known.Nodup :=
  (saturate_bounded _ _ _ (SystemRefutation.roots_bounded old new)
    (SystemRefutation.heads_bounded costMode old new)).1

theorem extract_bounded (costMode : Bool) (old new : Model) :
    (extract costMode old new).known.length ≤ (FiniteSystem.universe old new).length :=
  EvidenceArchive.nodup_subset_length _ _ (extract_nodup costMode old new)
    (saturate_bounded _ _ _ (SystemRefutation.roots_bounded old new)
      (SystemRefutation.heads_bounded costMode old new)).2


def replayRowOK (B : List Pair) (R : List (List Pair × Pair))
    (known : List Pair) (row : WitnessRow) : Bool :=
  if row.fromRoot then row.premises.isEmpty && B.contains row.head
  else R.contains (row.premises,row.head) && ready known row

def replayRows (B : List Pair) (R : List (List Pair × Pair)) :
    List Pair → List WitnessRow → Option (List Pair)
  | known, [] => some known
  | known, row :: rest =>
      if replayRowOK B R known row then replayRows B R (known ++ [row.head]) rest else none

def Recorded (B : List Pair) (R : List (List Pair × Pair)) (state : Result) : Prop :=
  replayRows B R [] state.rows = some state.known

theorem replayRows_append (B : List Pair) (R : List (List Pair × Pair))
    (known : List Pair) (first second : List WitnessRow) :
    replayRows B R known (first ++ second) =
      (replayRows B R known first).bind (fun middle => replayRows B R middle second) := by
  induction first generalizing known with
  | nil => rfl
  | cons row first ih =>
    simp only [List.cons_append,replayRows]
    split
    · exact ih _
    · rfl

theorem candidate_ready_replays (B : List Pair) (R : List (List Pair × Pair))
    (known : List Pair) (row : WitnessRow) (listed : row ∈ candidates B R)
    (enabled : ready known row = true) : replayRowOK B R known row = true := by
  rcases (candidates_exact B R row).mp listed with root | rule
  · simp [replayRowOK,root.1,root.2.1,root.2.2]
  · simp [replayRowOK,rule.1,rule.2,enabled]

theorem visit_recorded (B : List Pair) (R : List (List Pair × Pair)) (state : Result)
    (row : WitnessRow) (recorded : Recorded B R state) (listed : row ∈ candidates B R) :
    Recorded B R (visit state row) := by
  unfold visit
  split
  · exact recorded
  · rename_i hn
    have enabled : ready state.known row = true := by
      cases h : ready state.known row <;> simp_all
    have accepted := candidate_ready_replays B R state.known row listed enabled
    change replayRows B R [] (state.rows ++ [row]) = some (state.known ++ [row.head])
    rw [replayRows_append,recorded]
    simp [replayRows,accepted]

theorem scan_recorded (B : List Pair) (R : List (List Pair × Pair)) (state : Result)
    (rows : List WitnessRow) (recorded : Recorded B R state)
    (listed : ∀ row, row ∈ rows → row ∈ candidates B R) : Recorded B R (scan state rows) := by
  induction rows generalizing state with
  | nil => exact recorded
  | cons row rows ih =>
    exact ih _ (visit_recorded B R state row recorded (listed row (by simp)))
      (fun r hr => listed r (by simp [hr]))

theorem loop_recorded (B : List Pair) (R : List (List Pair × Pair))
    (fuel : Nat) (state : Result) (recorded : Recorded B R state) :
    Recorded B R (loop (candidates B R) fuel state) := by
  induction fuel generalizing state with
  | zero => exact recorded
  | succ fuel ih =>
    simp only [loop]
    split
    · exact scan_recorded B R state _ recorded (fun _ h => h)
    · exact ih _ (scan_recorded B R state _ recorded (fun _ h => h))

theorem saturate_recorded (U B : List Pair) (R : List (List Pair × Pair)) :
    Recorded B R (saturate U B R) := loop_recorded B R _ {} rfl

def Aligned (state : Result) : Prop := state.rows.map WitnessRow.head = state.known

theorem visit_aligned (state : Result) (row : WitnessRow) (aligned : Aligned state) :
    Aligned (visit state row) := by
  unfold visit
  split
  · exact aligned
  · change (state.rows ++ [row]).map WitnessRow.head = state.known ++ [row.head]
    simp [List.map_append,show state.rows.map WitnessRow.head = state.known from aligned]

theorem scan_aligned (state : Result) (rows : List WitnessRow) (aligned : Aligned state) :
    Aligned (scan state rows) := by
  induction rows generalizing state with
  | nil => exact aligned
  | cons row rest ih => exact ih _ (visit_aligned state row aligned)

theorem loop_aligned (rows : List WitnessRow) (fuel : Nat) (state : Result) (aligned : Aligned state) :
    Aligned (loop rows fuel state) := by
  induction fuel generalizing state with
  | zero => exact aligned
  | succ fuel ih =>
    simp only [loop]
    split
    · exact scan_aligned state rows aligned
    · exact ih _ (scan_aligned state rows aligned)

theorem saturate_aligned (U B : List Pair) (R : List (List Pair × Pair)) :
    Aligned (saturate U B R) := loop_aligned _ _ {} rfl

theorem loop_tests_le (rows : List WitnessRow) (fuel : Nat) (state : Result) :
    (loop rows fuel state).rowTests ≤ state.rowTests + fuel * rows.length := by
  induction fuel generalizing state with
  | zero => simp [loop]
  | succ fuel ih =>
    simp only [loop]
    split
    · rw [scan_tests,Nat.succ_mul]
      omega
    · have bound := ih (scan state rows)
      rw [scan_tests] at bound
      rw [Nat.succ_mul]
      omega

theorem saturate_tests_le (U B : List Pair) (R : List (List Pair × Pair)) :
    (saturate U B R).rowTests ≤ (U.length + 1) * (B.length + R.length) := by
  simpa [saturate,candidates] using loop_tests_le (candidates B R) (U.length+1) {}

theorem replay_specializes (costMode : Bool) (old new : Model)
    (known : List Pair) (rows : List WitnessRow) :
    replayRows (SystemRefutation.roots old new) (SystemRefutation.rules costMode old new) known rows =
      SystemRefutation.replay costMode old new known rows := by
  induction rows generalizing known with
  | nil => rfl
  | cons row rest ih =>
    simp only [replayRows,SystemRefutation.replay]
    rw [show replayRowOK (SystemRefutation.roots old new) (SystemRefutation.rules costMode old new)
      known row = SystemRefutation.rowOK costMode old new known row from rfl]
    split
    · exact ih _
    · rfl

theorem extract_replays (costMode : Bool) (old new : Model) :
    SystemRefutation.replay costMode old new [] (extract costMode old new).rows =
      some (extract costMode old new).known := by
  rw [← replay_specializes]
  exact saturate_recorded _ _ _

theorem extract_verified (costMode : Bool) (old new : Model) (pair : Pair) :
    SystemRefutation.verify costMode old new (extract costMode old new).rows pair = true ↔
      pair ∈ (extract costMode old new).known := by
  simp [SystemRefutation.verify,extract_replays]

theorem rejection_has_generated_explanation (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair) :
    SystemRefutation.verify costMode old new (extract costMode old new).rows pair = true ↔
      pair ∈ FiniteSystem.universe old new ∧ pair ∉ FiniteSystem.solve costMode old new := by
  rw [extract_verified,extract_complement costMode old new oldValid newValid]

theorem extract_rows_once (costMode : Bool) (old new : Model) :
    ((extract costMode old new).rows.map WitnessRow.head).Nodup := by
  rw [show (extract costMode old new).rows.map WitnessRow.head =
      (extract costMode old new).known from saturate_aligned _ _ _]
  exact extract_nodup costMode old new

theorem extract_rows_bound (costMode : Bool) (old new : Model) :
    (extract costMode old new).rows.length ≤ (FiniteSystem.universe old new).length := by
  have aligned := congrArg List.length (show (extract costMode old new).rows.map WitnessRow.head =
    (extract costMode old new).known from saturate_aligned _ _ _)
  simp only [List.length_map] at aligned
  rw [aligned]
  exact extract_bounded costMode old new

theorem extract_tests_bound (costMode : Bool) (old new : Model) :
    (extract costMode old new).rowTests ≤
      ((FiniteSystem.universe old new).length + 1) *
        ((SystemRefutation.roots old new).length + (SystemRefutation.rules costMode old new).length) :=
  saturate_tests_le _ _ _

namespace Controls
def p : Pair := (0,0)
def q : Pair := (1,1)
def r : Pair := (2,2)
theorem forward_chain : (saturate [p,q,r] [p] [([p],q),([q],r)]).known = [p,q,r] := by decide
theorem backward_chain : (saturate [p,q,r] [p] [([q],r),([p],q)]).known = [p,q,r] := by decide
theorem rootless_cycle : (saturate [p,q] [] [([p],q),([q],p)]).known = [] := by decide
theorem all_premises : (saturate [p,q,r] [p] [([p,q],r)]).known = [p] := by decide
theorem empty_premise : (saturate [p] [] [([],p)]).known = [p] := by decide
theorem duplicate_emission_prevented : (saturate [p] [p,p] [([],p)]).rows.length = 1 := by decide
theorem earlier_premises : replayRows [p] [([p],q)] [] [⟨q,[p],false⟩,⟨p,[],true⟩] = none := by decide
theorem replay_generated : replayRows [p] [([p],q)] [] (saturate [p,q] [p] [([p],q)]).rows = some [p,q] := by decide
end Controls

end RefutationExtraction
