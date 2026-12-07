import IncrementalPolicyReuse

namespace IncrementalPolicy
open OptimalController AdaptiveFrontier

def repairBy {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive K A O) : Result K A O :=
  let result := repairCoreBy keyOf M goal dimensions horizon state archive
  ⟨result.archive,result.ref.index,result.ref.values,result.work⟩

theorem repairBy_identity {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    repairBy id M goal dimensions horizon state archive = repair M goal dimensions horizon state archive := rfl

theorem repairBy_values {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive K A O) :
    (repairCoreBy keyOf M goal dimensions horizon state archive).ref.values =
      fresh M goal dimensions horizon state := by
  induction horizon generalizing state archive with
  | zero => exact record_values _ _ _ _
  | succ horizon ih =>
      simp only [repairCoreBy]
      rw [record_values,evaluate_stepSignature,
        visitBranches_values _ (fresh M goal dimensions horizon) ih]
      simp [requests,List.flatMap_map,List.map_map,Function.comp_def,fresh]

theorem repairBy_exact {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    [Inhabited A] (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool)
    (dimensions horizon : Nat) (state : S) (archive : Archive K A O) :
    (repairBy keyOf M goal dimensions horizon state archive).values =
      (enumerate M horizon state).map (annotate M goal dimensions horizon state) := by
  change (repairCoreBy keyOf M goal dimensions horizon state archive).ref.values = _
  rw [repairBy_values,fresh_exact]

theorem repairBy_trees {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive K A O) :
    (repairBy keyOf M goal dimensions horizon state archive).trees = enumerate M horizon state := by
  change ((repairCoreBy keyOf M goal dimensions horizon state archive).ref.values).map Sample.tree = _
  rw [repairBy_values,fresh_trees]

theorem repairBy_encoded {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    [Inhabited A] (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool)
    (dimensions horizon : Nat) (state : S) (archive : Archive K A O) :
    encodeSamples 0 (repairBy keyOf M goal dimensions horizon state archive).values =
      AdaptiveFrontier.catalogue M dimensions horizon state := by
  rw [repairBy_exact,encode_annotate]
  rfl

theorem repairBy_catalogue {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    [Inhabited A] (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool)
    (dimensions horizon : Nat) (state : S) (archive : Archive K A O) :
    (repairBy keyOf M goal dimensions horizon state archive).catalogue =
      GoalFrontier.catalogue M goal dimensions horizon state := by
  unfold Result.catalogue
  rw [repairBy_exact,encode_annotate]
  unfold GoalFrontier.catalogue GoalFrontier.catalogueFrom
  apply congrArg (List.filter · (encode M dimensions horizon state 0 (enumerate M horizon state)))
  funext entry
  exact allowed_annotate M goal dimensions horizon state (enumerate M horizon state) entry

theorem repairBy_annotations {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    [Inhabited A] (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool)
    (dimensions horizon : Nat) (state : S) (archive : Archive K A O) (sample : Sample A O)
    (member : sample ∈ (repairBy keyOf M goal dimensions horizon state archive).values) :
    Annotated M goal dimensions horizon state sample := by
  change sample ∈ (repairCoreBy keyOf M goal dimensions horizon state archive).ref.values at member
  rw [repairBy_values] at member
  exact fresh_annotated M goal dimensions horizon state sample member

theorem repairBy_version {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive K A O) :
    (repairBy keyOf M goal dimensions horizon state archive).version <
      (repairBy keyOf M goal dimensions horizon state archive).archive.size :=
  (repairCoreBy keyOf M goal dimensions horizon state archive).ref.bounded

theorem repairBy_extension {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive K A O) :
    Extends archive (repairBy keyOf M goal dimensions horizon state archive).archive :=
  (repairCoreBy keyOf M goal dimensions horizon state archive).extension

theorem repairBy_stored {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive K A O) :
    (repairBy keyOf M goal dimensions horizon state archive).values =
      valuesAt (repairBy keyOf M goal dimensions horizon state archive).archive.entries
        (repairBy keyOf M goal dimensions horizon state archive).version := rfl

theorem repairCoreBy_stable {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat) :
    Stable (repairCoreBy keyOf M goal dimensions horizon) := by
  induction horizon with
  | zero =>
      intro state archive later extension
      exact record_stable _ _ _ _ later extension _
  | succ horizon ih =>
      intro state archive later extension
      let oldChildren := visitBranches (repairCoreBy keyOf M goal dimensions horizon) (requests M state) archive
      have pathExtension : Extends oldChildren.archive later :=
        extends_trans (record oldChildren.archive ⟨horizon+1,keyOf state⟩
          (stepSignature dimensions oldChildren.refs) (stepSignature_bounded _ _)).extension extension
      obtain ⟨same,indices,recomputed,produced⟩ :=
        visitBranches_stable _ ih (requests M state) archive later pathExtension
      have signature : stepSignature dimensions
          (visitBranches (repairCoreBy keyOf M goal dimensions horizon) (requests M state) later).refs =
          stepSignature dimensions oldChildren.refs := congrArg (Signature.step dimensions) indices
      have hit := record_stable oldChildren.archive ⟨horizon+1,keyOf state⟩
        (stepSignature dimensions oldChildren.refs) (stepSignature_bounded _ _) later extension
        (fun child member => Nat.lt_of_lt_of_le (stepSignature_bounded _ _ child member)
          (extends_length pathExtension))
      have observations := record_observation_congr
        (visitBranches (repairCoreBy keyOf M goal dimensions horizon) (requests M state) later).archive later
        ⟨horizon+1,keyOf state⟩ _ _ (stepSignature_bounded _ _)
        (fun child member => Nat.lt_of_lt_of_le (stepSignature_bounded _ _ child member)
          (extends_length pathExtension)) same signature
      have archiveSame := congrArg Prod.fst observations
      have indexSame := congrArg (fun value => value.2.1) observations
      have workSame := congrArg (fun value => value.2.2) observations
      dsimp only at archiveSame indexSame workSame
      refine ⟨archiveSame.trans hit.1,indexSame.trans hit.2.1,?_,?_⟩
      · change (visitBranches (repairCoreBy keyOf M goal dimensions horizon) (requests M state) later).work.recomputed + _ = 0
        rw [recomputed,workSame,hit.2.2.1]
      · change (visitBranches (repairCoreBy keyOf M goal dimensions horizon) (requests M state) later).work.producedPolicies + _ = 0
        rw [produced,workSame,hit.2.2.2]

theorem repairBy_warm {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive K A O) :
    let first := repairBy keyOf M goal dimensions horizon state archive
    let second := repairBy keyOf M goal dimensions horizon state first.archive
    second.archive = first.archive ∧ second.version = first.version ∧
      second.work.recomputed = 0 ∧ second.work.producedPolicies = 0 := by
  exact repairCoreBy_stable keyOf M goal dimensions horizon state archive
    (repairCoreBy keyOf M goal dimensions horizon state archive).archive (extends_refl _)

theorem repairBy_accounted {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive K A O) :
    Accounted archive (repairBy keyOf M goal dimensions horizon state archive).archive
      (repairBy keyOf M goal dimensions horizon state archive).work := by
  change Accounted archive (repairCoreBy keyOf M goal dimensions horizon state archive).archive
    (repairCoreBy keyOf M goal dimensions horizon state archive).work
  induction horizon generalizing state archive with
  | zero => exact record_accounted _ _ _ _
  | succ horizon ih =>
      exact accounted_trans (visitBranches_accounted _ ih (requests M state) archive)
        (record_accounted _ _ _ _)

/- This is exact for arbitrary revisions, even adversarial constant keys.  No
   output-correctness premise or assumption about what a revision changes is
   needed: every local signature is reconstructed against the current model. -/
theorem repairBy_revision_exact {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    [Inhabited A] (keyOf : S → K) (M N : Model Nat S A O) (goal otherGoal : S → Bool)
    (dimensions horizon : Nat) (state revised : S) (archive : Archive K A O) :
    let old := repairBy keyOf M goal dimensions horizon state archive
    (repairBy keyOf N otherGoal dimensions horizon revised old.archive).values =
      (enumerate N horizon revised).map (annotate N otherGoal dimensions horizon revised) := by
  exact repairBy_exact keyOf N otherGoal dimensions horizon revised _

namespace KeyedControls

def collide (_ : Nat) : Unit := ()
def accepted (_ : Nat) : Bool := true
def basic : Model Nat Nat Nat Nat where
  actions := fun _ => [0]
  actionsNonempty := by intro state; simp
  outcomes := fun _ _ => [0]
  outcomesNonempty := by intro state action _; simp
  next := fun _ _ _ => 4
  cost := fun _ _ _ _ => 0
  terminal := fun _ state => state

def cold := repairBy collide basic accepted 1 1 0 Archive.empty
def edited : Model Nat Nat Nat Nat := {basic with next := fun _ _ _ => 9}
def changed := repairBy collide edited accepted 1 1 0 cold.archive
def restored := repairBy collide basic accepted 1 1 0 changed.archive

theorem colliding_states_remain_exact :
    cold.catalogue = [⟨0,[4]⟩] ∧ changed.catalogue = [⟨0,[9]⟩] := by decide

theorem collision_edit_rebuilds_dependents : changed.work.recomputed = 2 := by decide

theorem collision_rollback_reuses :
    restored.version = cold.version ∧ restored.work.recomputed = 0 ∧
      restored.work.producedPolicies = 0 := by decide

def rejected := repairBy collide basic (fun _ => false) 1 1 0 cold.archive
def goalRestored := repairBy collide basic accepted 1 1 0 rejected.archive

theorem goal_signature_is_authoritative :
    rejected.catalogue = [] ∧ rejected.work.recomputed = 2 ∧
      goalRestored.version = cold.version ∧ goalRestored.work.recomputed = 0 := by decide

end KeyedControls
end IncrementalPolicy
