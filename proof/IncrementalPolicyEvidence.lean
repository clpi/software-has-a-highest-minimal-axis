import IncrementalPolicy
import HypergraphIncremental

namespace IncrementalPolicyEvidence
open IncrementalPolicy

def graph {S A O : Type} (archive : Archive S A O) : HypergraphIncremental.Hypergraph Nat :=
  ⟨fun _ => False,fun premises index =>
    ∃ entry, archive.entries[index]? = some entry ∧ premises = dependencies entry.signature⟩

theorem rule_certificate {S A O : Type} (archive : Archive S A O)
    (premises : List Nat) (index : Nat) (rule : (graph archive).edges premises index) :
    ∃ entry, archive.entries[index]? = some entry ∧
      (∀ child ∈ premises, child < index) ∧
      entry.values = evaluate entry.signature (valuesAt archive.entries) := by
  obtain ⟨entry,found,rfl⟩ := rule
  exact ⟨entry,found,archive.certified index entry found⟩

theorem stored_supported {S A O : Type} (archive : Archive S A O)
    (index : Nat) (bounded : index < archive.size) :
    HypergraphIncremental.derives (graph archive) index := by
  have support : ∀ limit index, index < limit → index < archive.size →
      HypergraphIncremental.derives (graph archive) index := by
    intro limit
    induction limit with
    | zero => intro index impossible; omega
    | succ limit ih =>
        intro index smaller bounded
        let entry := archive.entries[index]
        have found : archive.entries[index]? = some entry :=
          List.getElem?_eq_getElem bounded
        apply Qualification.Derives.step (ps := dependencies entry.signature)
          (show (graph archive).edges (dependencies entry.signature) index from ⟨entry,found,rfl⟩)
        intro child member
        have below := (archive.certified index entry found).1 child member
        exact ih child (by omega) (Nat.lt_trans below bounded)
  exact support (index+1) index (by omega) bounded

theorem support_exact {S A O : Type} (archive : Archive S A O) (index : Nat) :
    HypergraphIncremental.derives (graph archive) index ↔ index < archive.size := by
  constructor
  · intro supported
    apply Qualification.least (X := fun index => index < archive.size) _ _ index supported
    · intro _ impossible
      exact False.elim impossible
    · intro _ head rule _
      obtain ⟨entry,found,_⟩ := rule
      exact (List.getElem?_eq_some_iff.mp found).1
  · exact stored_supported archive index

theorem edge_extension {S A O : Type} {before after : Archive S A O}
    (extension : Extends before after) (premises : List Nat) (index : Nat)
    (rule : (graph before).edges premises index) : (graph after).edges premises index := by
  obtain ⟨added,same⟩ := extension
  obtain ⟨entry,found,signature⟩ := rule
  refine ⟨entry,?_,signature⟩
  rw [same,List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
  exact found

theorem support_extension {S A O : Type} {before after : Archive S A O}
    (extension : Extends before after) (index : Nat) :
    HypergraphIncremental.derives (graph before) index →
      HypergraphIncremental.derives (graph after) index :=
  Qualification.monotone (fun _ impossible => False.elim impossible)
    (edge_extension extension) index

theorem payload_extension {S A O : Type} {before after : Archive S A O}
    (extension : Extends before after) (index : Nat)
    (supported : HypergraphIncremental.derives (graph before) index) :
    valuesAt after.entries index = valuesAt before.entries index :=
  valuesAt_extension extension index ((support_exact before index).mp supported)

theorem incremental_exact {S A O : Type} (before after : Archive S A O) (index : Nat) :
    HypergraphIncremental.incremental (graph before) (graph after) index ↔
      index < after.size :=
  (HypergraphIncremental.incremental_exact _ _ index).trans (support_exact after index)

theorem repair_supported {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    HypergraphIncremental.derives
      (graph (repair M goal dimensions horizon state archive).archive)
      (repair M goal dimensions horizon state archive).version :=
  stored_supported _ _ (repair_version M goal dimensions horizon state archive)

theorem repair_cumulative {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) (oldVersion : Nat)
    (supported : HypergraphIncremental.derives (graph archive) oldVersion) :
    HypergraphIncremental.derives
        (graph (repair M goal dimensions horizon state archive).archive) oldVersion ∧
      valuesAt (repair M goal dimensions horizon state archive).archive.entries oldVersion =
        valuesAt archive.entries oldVersion :=
  ⟨support_extension (repair_extension M goal dimensions horizon state archive) oldVersion supported,
    payload_extension (repair_extension M goal dimensions horizon state archive) oldVersion supported⟩

theorem repair_supported_and_exact {S A O : Type}
    [DecidableEq S] [DecidableEq A] [DecidableEq O] [Inhabited A]
    (M : OptimalController.Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    HypergraphIncremental.incremental (graph archive)
        (graph (repair M goal dimensions horizon state archive).archive)
        (repair M goal dimensions horizon state archive).version ∧
      (repair M goal dimensions horizon state archive).catalogue =
        GoalFrontier.catalogue M goal dimensions horizon state :=
  ⟨(incremental_exact _ _ _).mpr (repair_version M goal dimensions horizon state archive),
    repair_catalogue M goal dimensions horizon state archive⟩

end IncrementalPolicyEvidence
