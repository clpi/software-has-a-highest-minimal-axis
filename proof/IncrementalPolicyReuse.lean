import IncrementalPolicy

namespace IncrementalPolicy
set_option linter.unusedSectionVars false
open OptimalController AdaptiveFrontier

theorem search_extension {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (key : Key S) (signature : Signature A O) (entries added : List (Entry S A O))
    (index : Nat) (hit : (search key signature entries).1 = some index) :
    search key signature (entries ++ added) = search key signature entries := by
  induction entries generalizing index with
  | nil => simp [search] at hit
  | cons entry rest ih =>
      simp only [search] at hit ⊢
      split at hit
      · rename_i same
        simp [List.cons_append,search,same]
      · rename_i different
        simp only [List.cons_append,search,if_neg different]
        cases found : (search key signature rest).1 with
        | none => simp [found] at hit
        | some child =>
          rw [ih child found]
          simp [found]

theorem search_missing_append {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (key : Key S) (signature : Signature A O) (entries : List (Entry S A O))
    (values : List (Sample A O)) (missing : (search key signature entries).1 = none) :
    search key signature (entries ++ [⟨key,signature,values⟩]) =
      (some entries.length,entries.length+1) := by
  induction entries with
  | nil => simp [search]
  | cons entry rest ih =>
      simp only [search] at missing
      split at missing
      · simp at missing
      · rename_i different
        have absent : (search key signature rest).1 = none := by
          cases found : (search key signature rest).1 <;> simp_all
        simp [search,different,ih absent]

theorem record_search {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (archive : Archive S A O) (key : Key S) (signature : Signature A O)
    (bounded : ∀ child, child ∈ dependencies signature → child < archive.size) :
    (search key signature (record archive key signature bounded).archive.entries).1 =
      some (record archive key signature bounded).ref.index := by
  unfold record
  dsimp only
  split
  · rename_i index found
    exact found
  · rename_i missing
    exact congrArg Prod.fst
      (search_missing_append key signature archive.entries _ missing)

theorem record_stable {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (archive : Archive S A O) (key : Key S) (signature : Signature A O)
    (bounded : ∀ child, child ∈ dependencies signature → child < archive.size)
    (later : Archive S A O)
    (extension : Extends (record archive key signature bounded).archive later)
    (laterBounded : ∀ child, child ∈ dependencies signature → child < later.size) :
    (record later key signature laterBounded).archive = later ∧
    (record later key signature laterBounded).ref.index =
      (record archive key signature bounded).ref.index ∧
    (record later key signature laterBounded).work.recomputed = 0 ∧
    (record later key signature laterBounded).work.producedPolicies = 0 := by
  obtain ⟨added,equal⟩ := extension
  have oldHit := record_search archive key signature bounded
  have hit : (search key signature later.entries).1 =
      some (record archive key signature bounded).ref.index := by
    rw [equal,search_extension key signature _ added _ oldHit]
    exact oldHit
  generalize oldIndex : (record archive key signature bounded).ref.index = index at hit ⊢
  unfold record
  dsimp only
  split
  · rename_i foundIndex found
    have same := Option.some.inj (found.symm.trans hit)
    exact ⟨rfl,same,rfl,rfl⟩
  · rename_i missing
    rw [missing] at hit
    cases hit

def Stable {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive) : Prop :=
  ∀ state archive later, Extends (callback state archive).archive later →
    (callback state later).archive = later ∧
    (callback state later).ref.index = (callback state archive).ref.index ∧
    (callback state later).work.recomputed = 0 ∧
    (callback state later).work.producedPolicies = 0

def childIndices {S A O : Type} {archive : Archive S A O}
    (refs : List (O × Ref archive)) : List (O × Nat) :=
  refs.map (fun item => (item.1,item.2.index))

def branchIndices {S A O : Type} {archive : Archive S A O}
    (refs : List (A × List (O × Ref archive))) : List (A × List (O × Nat)) :=
  refs.map (fun item => (item.1,childIndices item.2))

theorem visitChildren_stable {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive)
    (stable : Stable callback) (children : List (O × S)) (archive later : Archive K A O)
    (extension : Extends (visitChildren callback children archive).archive later) :
    (visitChildren callback children later).archive = later ∧
    childIndices (visitChildren callback children later).refs =
      childIndices (visitChildren callback children archive).refs ∧
    (visitChildren callback children later).work.recomputed = 0 ∧
    (visitChildren callback children later).work.producedPolicies = 0 := by
  induction children generalizing archive later with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons child rest ih =>
      rcases child with ⟨outcome,state⟩
      have pathExtension := extends_trans
        (visitChildren callback rest (callback state archive).archive).extension extension
      obtain ⟨same,index,recomputed,produced⟩ := stable state archive later pathExtension
      obtain ⟨tailSame,tailIndices,tailRecomputed,tailProduced⟩ :=
        ih (callback state archive).archive later extension
      refine ⟨?_,?_,?_,?_⟩
      · change (visitChildren callback rest (callback state later).archive).archive = later
        rw [same]
        exact tailSame
      · simp only [visitChildren,childIndices,List.map_cons,Ref.weaken] at tailIndices ⊢
        rw [index]
        rw [same,tailIndices]
      · change (callback state later).work.recomputed +
          (visitChildren callback rest (callback state later).archive).work.recomputed = 0
        rw [same,recomputed,tailRecomputed]
      · change (callback state later).work.producedPolicies +
          (visitChildren callback rest (callback state later).archive).work.producedPolicies = 0
        rw [same,produced,tailProduced]

theorem visitBranches_stable {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive)
    (stable : Stable callback) (branches : List (A × List (O × S))) (archive later : Archive K A O)
    (extension : Extends (visitBranches callback branches archive).archive later) :
    (visitBranches callback branches later).archive = later ∧
    branchIndices (visitBranches callback branches later).refs =
      branchIndices (visitBranches callback branches archive).refs ∧
    (visitBranches callback branches later).work.recomputed = 0 ∧
    (visitBranches callback branches later).work.producedPolicies = 0 := by
  induction branches generalizing archive later with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons branch rest ih =>
      rcases branch with ⟨action,children⟩
      have pathExtension := extends_trans
        (visitBranches callback rest (visitChildren callback children archive).archive).extension extension
      obtain ⟨same,indices,recomputed,produced⟩ :=
        visitChildren_stable callback stable children archive later pathExtension
      obtain ⟨tailSame,tailIndices,tailRecomputed,tailProduced⟩ :=
        ih (visitChildren callback children archive).archive later extension
      refine ⟨?_,?_,?_,?_⟩
      · change (visitBranches callback rest (visitChildren callback children later).archive).archive = later
        rw [same]
        exact tailSame
      · simp only [visitBranches,branchIndices,childIndices,List.map_cons,List.map_map,
          Function.comp_def,Ref.weaken] at indices tailIndices ⊢
        rw [indices]
        rw [same,tailIndices]
      · change (visitChildren callback children later).work.recomputed +
          (visitBranches callback rest (visitChildren callback children later).archive).work.recomputed = 0
        rw [same,recomputed,tailRecomputed]
      · change (visitChildren callback children later).work.producedPolicies +
          (visitBranches callback rest (visitChildren callback children later).archive).work.producedPolicies = 0
        rw [same,produced,tailProduced]

theorem record_observation_congr {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (a b : Archive S A O) (key : Key S) (left right : Signature A O)
    (leftBound : ∀ child, child ∈ dependencies left → child < a.size)
    (rightBound : ∀ child, child ∈ dependencies right → child < b.size)
    (same : a = b) (signature : left = right) :
    ((record a key left leftBound).archive,(record a key left leftBound).ref.index,
      (record a key left leftBound).work) =
    ((record b key right rightBound).archive,(record b key right rightBound).ref.index,
      (record b key right rightBound).work) := by
  cases same
  cases signature
  rfl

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


theorem repairCore_stable {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat) :
    Stable (repairCore M goal dimensions horizon) :=
  repairCoreBy_stable id M goal dimensions horizon

theorem repair_warm {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    let first := repair M goal dimensions horizon state archive
    let second := repair M goal dimensions horizon state first.archive
    second.archive = first.archive ∧ second.version = first.version ∧
      second.work.recomputed = 0 ∧ second.work.producedPolicies = 0 := by
  exact repairCore_stable M goal dimensions horizon state archive
    (repairCore M goal dimensions horizon state archive).archive (extends_refl _)

def Footprint {S A O : Type} [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool)
    (N : Model Nat S A O) (otherGoal : S → Bool) (dimensions : Nat) :
    Nat → S → Prop
  | 0,state =>
      (List.range dimensions).map (M.terminal · state) =
        (List.range dimensions).map (N.terminal · state) ∧ goal state = otherGoal state
  | horizon+1,state =>
      requests M state = requests N state ∧
      ∀ branch ∈ requests M state, ∀ child ∈ branch.2,
        Footprint M goal N otherGoal dimensions horizon child.2

def assembleChildren {S A O : Type} {archive : Archive S A O} (outcome : O)
    (first : Response archive) (later : Children first.archive) : Children archive :=
  ⟨later.archive,(outcome,first.ref.weaken later.extension) :: later.refs,
    extends_trans first.extension later.extension,first.work.add later.work⟩

def assembleBranches {S A O : Type} {archive : Archive S A O} (action : A)
    (first : Children archive) (later : Branches first.archive) : Branches archive :=
  ⟨later.archive,
    (action,first.refs.map (fun child => (child.1,child.2.weaken later.extension))) :: later.refs,
    extends_trans first.extension later.extension,first.work.add later.work⟩

def finishLayer {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    {archive : Archive S A O} (dimensions horizon : Nat) (state : S)
    (children : Branches archive) : Response archive :=
  let result := record children.archive ⟨horizon+1,state⟩
    (stepSignature dimensions children.refs) (stepSignature_bounded dimensions children.refs)
  ⟨result.archive,result.ref,extends_trans children.extension result.extension,
    children.work.add result.work⟩


theorem visitChildren_congr {K S A O : Type}
    (left right : (state : S) → (archive : Archive K A O) → Response archive)
    (children : List (O × S)) (archive : Archive K A O)
    (agreement : ∀ child ∈ children, ∀ input, left child.2 input = right child.2 input) :
    visitChildren left children archive = visitChildren right children archive := by
  induction children generalizing archive with
  | nil => rfl
  | cons child rest ih =>
      rcases child with ⟨outcome,state⟩
      have head := agreement (outcome,state) (by simp) archive
      have tail := ih (right state archive).archive
        (fun item member input => agreement item (by simp [member]) input)
      change assembleChildren outcome (left state archive)
        (visitChildren left rest (left state archive).archive) =
        assembleChildren outcome (right state archive) (visitChildren right rest (right state archive).archive)
      rw [head,tail]

theorem visitBranches_congr {K S A O : Type}
    (left right : (state : S) → (archive : Archive K A O) → Response archive)
    (branches : List (A × List (O × S))) (archive : Archive K A O)
    (agreement : ∀ branch ∈ branches, ∀ child ∈ branch.2, ∀ input,
      left child.2 input = right child.2 input) :
    visitBranches left branches archive = visitBranches right branches archive := by
  induction branches generalizing archive with
  | nil => rfl
  | cons branch rest ih =>
      rcases branch with ⟨action,children⟩
      have head := visitChildren_congr left right children archive
        (agreement (action,children) (by simp))
      have tail := ih (visitChildren right children archive).archive
        (fun item member child listed input => agreement item (by simp [member]) child listed input)
      change assembleBranches action (visitChildren left children archive)
        (visitBranches left rest (visitChildren left children archive).archive) =
        assembleBranches action (visitChildren right children archive)
          (visitBranches right rest (visitChildren right children archive).archive)
      rw [head,tail]

theorem repairCore_footprint {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool)
    (N : Model Nat S A O) (otherGoal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O)
    (agreement : Footprint M goal N otherGoal dimensions horizon state) :
    repairCore M goal dimensions horizon state archive =
      repairCore N otherGoal dimensions horizon state archive := by
  induction horizon generalizing state archive with
  | zero =>
      simp only [Footprint] at agreement
      simp only [repairCore,repairCoreBy,agreement.1,agreement.2]
  | succ horizon ih =>
      have children : visitBranches (repairCore M goal dimensions horizon) (requests M state) archive =
          visitBranches (repairCore N otherGoal dimensions horizon) (requests N state) archive := by
        rw [← agreement.1]
        apply visitBranches_congr
        intro branch listed child present input
        exact ih child.2 input (agreement.2 branch listed child present)
      exact congrArg (finishLayer dimensions horizon state) children

theorem repair_footprint {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool)
    (N : Model Nat S A O) (otherGoal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O)
    (agreement : Footprint M goal N otherGoal dimensions horizon state) :
    repair M goal dimensions horizon state archive = repair N otherGoal dimensions horizon state archive := by
  unfold repair
  rw [repairCore_footprint M goal N otherGoal dimensions horizon state archive agreement]

theorem unchanged_region_reuses {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool)
    (N : Model Nat S A O) (otherGoal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O)
    (agreement : Footprint M goal N otherGoal dimensions horizon state) :
    let first := repair M goal dimensions horizon state archive
    let repaired := repair N otherGoal dimensions horizon state first.archive
    repaired.archive = first.archive ∧ repaired.version = first.version ∧
      repaired.work.recomputed = 0 ∧ repaired.work.producedPolicies = 0 := by
  dsimp only
  rw [← repair_footprint M goal N otherGoal dimensions horizon state _ agreement]
  exact repair_warm M goal dimensions horizon state archive

def Work.Balanced (work : Work) : Prop := work.localChecks = work.reused + work.recomputed

theorem Work.add_balanced (left right : Work) (first : left.Balanced) (second : right.Balanced) :
    (left.add right).Balanced := by
  simp only [Work.Balanced,Work.add] at first second ⊢
  omega

def payloadRows {S A O : Type} (entries : List (Entry S A O)) : Nat :=
  (entries.map (fun entry => entry.values.length)).sum

def Accounted {S A O : Type} (before after : Archive S A O) (work : Work) : Prop :=
  after.size = before.size + work.recomputed ∧
    payloadRows after.entries = payloadRows before.entries + work.producedPolicies ∧
    work.Balanced

theorem accounted_refl {S A O : Type} (archive : Archive S A O) : Accounted archive archive {} := by
  exact ⟨rfl,rfl,rfl⟩

theorem accounted_trans {S A O : Type} {first middle last : Archive S A O} {left right : Work}
    (a : Accounted first middle left) (b : Accounted middle last right) :
    Accounted first last (left.add right) := by
  have firstSize := a.1
  have secondSize := b.1
  have firstRows := a.2.1
  have secondRows := b.2.1
  refine ⟨?_,?_,left.add_balanced right a.2.2 b.2.2⟩
  · simp only [Work.add]
    omega
  · simp only [Work.add]
    omega

theorem sum_append_nat (left right : List Nat) : (left ++ right).sum = left.sum + right.sum := by
  induction left with
  | nil => simp
  | cons first rest ih => simp [ih,Nat.add_assoc]

theorem record_accounted {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (archive : Archive S A O) (key : Key S) (signature : Signature A O)
    (bounded : ∀ child, child ∈ dependencies signature → child < archive.size) :
    Accounted archive (record archive key signature bounded).archive
      (record archive key signature bounded).work := by
  unfold record
  dsimp only
  split
  · exact ⟨rfl,rfl,rfl⟩
  · simp [Accounted,Archive.push,Archive.size,payloadRows,valuesAt,
      List.getElem?_append_right,sum_append_nat,Work.Balanced]

theorem visitChildren_accounted {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive)
    (accounted : ∀ state archive, Accounted archive (callback state archive).archive
      (callback state archive).work)
    (children : List (O × S)) (archive : Archive K A O) :
    Accounted archive (visitChildren callback children archive).archive
      (visitChildren callback children archive).work := by
  induction children generalizing archive with
  | nil => exact accounted_refl archive
  | cons child rest ih =>
      exact accounted_trans (accounted child.2 archive) (ih (callback child.2 archive).archive)

theorem visitBranches_accounted {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive)
    (accounted : ∀ state archive, Accounted archive (callback state archive).archive
      (callback state archive).work)
    (branches : List (A × List (O × S))) (archive : Archive K A O) :
    Accounted archive (visitBranches callback branches archive).archive
      (visitBranches callback branches archive).work := by
  induction branches generalizing archive with
  | nil => exact accounted_refl archive
  | cons branch rest ih =>
      exact accounted_trans (visitChildren_accounted callback accounted branch.2 archive)
        (ih (visitChildren callback branch.2 archive).archive)

theorem repair_accounted {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    Accounted archive (repair M goal dimensions horizon state archive).archive
      (repair M goal dimensions horizon state archive).work := by
  change Accounted archive (repairCore M goal dimensions horizon state archive).archive
    (repairCore M goal dimensions horizon state archive).work
  induction horizon generalizing state archive with
  | zero => exact record_accounted _ _ _ _
  | succ horizon ih =>
      exact accounted_trans (visitBranches_accounted _ ih (requests M state) archive)
        (record_accounted _ _ _ _)

namespace Controls

def basic : Model Nat Nat Nat Nat where
  actions := fun _ => [0,1]
  actionsNonempty := by intro state; simp
  outcomes := fun _ _ => [0]
  outcomesNonempty := by intro state action available; simp
  next := fun state action outcome => state+action+outcome+1
  cost := fun _ _ _ _ => 0
  terminal := fun _ state => state

def reaches (state : Nat) : Bool := decide (0 < state)
def cold := repair basic reaches 1 1 0 Archive.empty
def warm := repair basic reaches 1 1 0 cold.archive

theorem cold_counts : cold.work = ⟨3,3,0,3,4⟩ := by decide
theorem warm_counts : warm.work = ⟨6,3,3,0,0⟩ := by decide
theorem warm_retains_versions : warm.archive.entries = cold.archive.entries ∧ warm.version = cold.version := by decide

def offpath : Model Nat Nat Nat Nat :=
  {basic with terminal := fun axis state => if state = 99 then 1000 else basic.terminal axis state}

theorem offpath_local_agreement : Footprint basic reaches offpath reaches 1 1 0 := by
  simp [Footprint,requests,basic,offpath,EvidenceArchive.distinct]
theorem offpath_reuses :
    let result := repair offpath reaches 1 1 0 cold.archive
    result.archive.entries = cold.archive.entries ∧ result.work = warm.work := by decide

def expensive : Model Nat Nat Nat Nat :=
  {basic with terminal := fun _ state => if state = 1 then 5 else state}
def changedCost := repair expensive reaches 1 1 0 cold.archive

theorem cost_edit_counts : changedCost.work = ⟨9,3,1,2,3⟩ := by decide
theorem cost_edit_profiles : changedCost.catalogue = [⟨0,[5]⟩,⟨1,[2]⟩] := by decide
theorem cost_edit_preserves_history :
    changedCost.archive.entries.take cold.archive.size = cold.archive.entries := by decide
theorem rollback_reuses_original :
    let result := repair basic reaches 1 1 0 changedCost.archive
    result.version = cold.version ∧ result.archive.entries = changedCost.archive.entries ∧
      result.work = ⟨6,3,3,0,0⟩ := by decide

def changedGoal := repair basic (fun state => decide (state = 2)) 1 1 0 cold.archive

theorem goal_edit_counts : changedGoal.work = ⟨9,3,1,2,3⟩ := by decide
theorem goal_edit_preserves_original_identity : changedGoal.catalogue = [⟨1,[2]⟩] := by decide

def oneAction : Model Nat Nat Nat Nat :=
  {basic with actions := fun _ => [1], actionsNonempty := by intro state; simp, outcomesNonempty := by intro state action available; simp [basic]}

theorem action_edit_counts :
    (repair oneAction reaches 1 1 0 cold.archive).work = ⟨5,2,1,1,1⟩ := by decide
theorem action_edit_renumbers_fresh_order :
    (repair oneAction reaches 1 1 0 cold.archive).catalogue = [⟨0,[2]⟩] := by decide

def twoOutcomes : Model Nat Nat Nat Nat :=
  {basic with outcomes := fun _ _ => [0,1], outcomesNonempty := by intro state action available; simp}

theorem outcome_edit_counts :
    (repair twoOutcomes reaches 1 1 0 cold.archive).work = ⟨12,5,3,2,3⟩ := by decide
theorem outcome_edit_profiles :
    (repair twoOutcomes reaches 1 1 0 cold.archive).catalogue = [⟨0,[2]⟩,⟨1,[3]⟩] := by decide

def changedSuccessor : Model Nat Nat Nat Nat :=
  {basic with next := fun state action _ => if action = 0 then state+3 else state+2}

theorem successor_edit_counts :
    (repair changedSuccessor reaches 1 1 0 cold.archive).work = ⟨9,3,1,2,3⟩ := by decide
theorem successor_edit_profiles :
    (repair changedSuccessor reaches 1 1 0 cold.archive).catalogue = [⟨0,[3]⟩,⟨1,[2]⟩] := by decide

def shared : Model Nat Nat Nat Nat :=
  {twoOutcomes with next := fun state _ _ => state+1}
def sharedResult := repair shared reaches 1 2 0 Archive.empty

theorem repeated_states_reuse : sharedResult.work = ⟨24,21,18,3,11⟩ := by decide
theorem repeated_states_full_policy_space :
    sharedResult.archive.size = 3 ∧ sharedResult.trees.length = 8 := by decide
theorem repeated_states_warm_checks :
    (repair shared reaches 1 2 0 sharedResult.archive).work = ⟨27,21,21,0,0⟩ := by decide

end Controls

end IncrementalPolicy
