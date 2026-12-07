import GoalFrontier
import PolicyData
namespace IncrementalPolicy
set_option linter.unusedSectionVars false
open OptimalController AdaptiveFrontier

structure Sample (A O : Type) where
  tree : Tree A O
  profile : List Nat
  feasible : Bool
  deriving DecidableEq

inductive Signature (A O : Type) where
  | leaf (profile : List Nat) (feasible : Bool)
  | step (dimensions : Nat) (branches : List (A × List (O × Nat)))
  deriving DecidableEq

def combinations {O V : Type} : List (O × List V) → List (List (O × V))
  | [] => [[]]
  | (outcome,choices) :: rest =>
      choices.flatMap (fun value => (combinations rest).map ((outcome,value) :: ·))

def compose {A O : Type} (dimensions : Nat) (action : A)
    (branches : List (O × Sample A O)) : Sample A O :=
  ⟨.step action (branches.map (fun item => (item.1,item.2.tree))),
    (List.range dimensions).map (fun axis =>
      maximum branches (fun item => item.2.profile[axis]?.getD 0)),
    branches.all (fun item => item.2.feasible)⟩

def evaluate {A O : Type} (signature : Signature A O)
    (values : Nat → List (Sample A O)) : List (Sample A O) :=
  match signature with
  | .leaf profile feasible => [⟨.stop,profile,feasible⟩]
  | .step dimensions branches =>
      branches.flatMap (fun branch =>
        (combinations (branch.2.map (fun item => (item.1,values item.2)))).map
          (compose dimensions branch.1))

def dependencies {A O : Type} : Signature A O → List Nat
  | .leaf _ _ => []
  | .step _ branches => branches.flatMap (fun branch => branch.2.map Prod.snd)

structure Key (S : Type) where
  horizon : Nat
  state : S
  deriving DecidableEq

structure Entry (S A O : Type) where
  key : Key S
  signature : Signature A O
  values : List (Sample A O)
  deriving DecidableEq

def valuesAt {S A O : Type} (entries : List (Entry S A O)) (index : Nat) : List (Sample A O) :=
  ((entries[index]?).map Entry.values).getD []

def Certified {S A O : Type} (entries : List (Entry S A O)) : Prop :=
  ∀ index entry, entries[index]? = some entry →
    (∀ child, child ∈ dependencies entry.signature → child < index) ∧
    entry.values = evaluate entry.signature (valuesAt entries)

structure Archive (S A O : Type) where
  entries : List (Entry S A O)
  certified : Certified entries

def Archive.empty {S A O : Type} : Archive S A O := ⟨[],by simp [Certified]⟩
def Archive.size {S A O : Type} (archive : Archive S A O) : Nat := archive.entries.length

structure Work where
  probes : Nat := 0
  localChecks : Nat := 0
  reused : Nat := 0
  recomputed : Nat := 0
  producedPolicies : Nat := 0
  deriving DecidableEq, Repr

def Work.add (left right : Work) : Work :=
  ⟨left.probes+right.probes,left.localChecks+right.localChecks,left.reused+right.reused,
    left.recomputed+right.recomputed,left.producedPolicies+right.producedPolicies⟩

def Extends {S A O : Type} (before after : Archive S A O) : Prop :=
  ∃ added, after.entries = before.entries ++ added

theorem extends_refl {S A O : Type} (archive : Archive S A O) : Extends archive archive :=
  ⟨[],by simp⟩

theorem extends_trans {S A O : Type} {a b c : Archive S A O}
    (first : Extends a b) (second : Extends b c) : Extends a c := by
  obtain ⟨xs,hx⟩ := first
  obtain ⟨ys,hy⟩ := second
  exact ⟨xs++ys,by simp [hy,hx,List.append_assoc]⟩

theorem extends_length {S A O : Type} {a b : Archive S A O}
    (extension : Extends a b) : a.size ≤ b.size := by
  obtain ⟨xs,hx⟩ := extension
  simp [Archive.size,hx]

structure Ref {S A O : Type} (archive : Archive S A O) where
  index : Nat
  bounded : index < archive.size

def Ref.values {S A O : Type} {archive : Archive S A O} (ref : Ref archive) : List (Sample A O) :=
  valuesAt archive.entries ref.index

def Ref.weaken {S A O : Type} {a b : Archive S A O} (ref : Ref a)
    (extension : Extends a b) : Ref b :=
  ⟨ref.index,Nat.lt_of_lt_of_le ref.bounded (extends_length extension)⟩

theorem valuesAt_extension {S A O : Type} {a b : Archive S A O}
    (extension : Extends a b) (index : Nat) (bounded : index < a.size) :
    valuesAt b.entries index = valuesAt a.entries index := by
  obtain ⟨xs,hx⟩ := extension
  simp [valuesAt,hx,List.getElem?_append_left,show index < a.entries.length from bounded]

theorem Ref.weaken_values {S A O : Type} {a b : Archive S A O} (ref : Ref a)
    (extension : Extends a b) : (ref.weaken extension).values = ref.values :=
  valuesAt_extension extension ref.index ref.bounded

theorem map_congr {X Y : Type} (xs : List X) (f g : X → Y)
    (agreement : ∀ x, x ∈ xs → f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [agreement x (by simp),ih (fun y hy => agreement y (by simp [hy]))]

theorem flatMap_congr {X Y : Type} (xs : List X) (f g : X → List Y)
    (agreement : ∀ x, x ∈ xs → f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [agreement x (by simp),ih (fun y hy => agreement y (by simp [hy]))]

theorem evaluate_congr {A O : Type} (signature : Signature A O)
    (left right : Nat → List (Sample A O))
    (agreement : ∀ child, child ∈ dependencies signature → left child = right child) :
    evaluate signature left = evaluate signature right := by
  cases signature with
  | leaf profile feasible => rfl
  | step dimensions branches =>
      apply flatMap_congr
      intro branch member
      apply congrArg (fun choices => (combinations choices).map (compose dimensions branch.1))
      apply map_congr
      intro item listed
      rw [agreement item.2 (List.mem_flatMap.mpr
        ⟨branch,member,List.mem_map.mpr ⟨item,listed,rfl⟩⟩)]

theorem certified_append {S A O : Type} (archive : Archive S A O)
    (key : Key S) (signature : Signature A O)
    (bounded : ∀ child, child ∈ dependencies signature → child < archive.size) :
    Certified (archive.entries ++ [⟨key,signature,evaluate signature (valuesAt archive.entries)⟩]) := by
  intro index entry found
  have indexBound := (List.getElem?_eq_some_iff.mp found).1
  by_cases earlier : index < archive.entries.length
  · rw [List.getElem?_append_left earlier] at found
    obtain ⟨childBound,computed⟩ := archive.certified index entry found
    refine ⟨childBound,computed.trans ?_⟩
    apply evaluate_congr
    intro child member
    simp [valuesAt,List.getElem?_append_left
      (Nat.lt_trans (childBound child member) earlier)]
  · have last : index = archive.entries.length := by
      simp only [List.length_append,List.length_singleton] at indexBound
      omega
    subst index
    simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      List.getElem?_cons_zero,Option.some.injEq] at found
    subst entry
    refine ⟨bounded,?_⟩
    apply evaluate_congr
    intro child member
    simp [valuesAt,List.getElem?_append_left (bounded child member)]

def Archive.push {S A O : Type} (archive : Archive S A O)
    (key : Key S) (signature : Signature A O)
    (bounded : ∀ child, child ∈ dependencies signature → child < archive.size) : Archive S A O :=
  ⟨archive.entries ++ [⟨key,signature,evaluate signature (valuesAt archive.entries)⟩],
    certified_append archive key signature bounded⟩

def search {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (key : Key S) (signature : Signature A O) : List (Entry S A O) → Option Nat × Nat
  | [] => (none,0)
  | entry :: rest =>
      if entry.key = key ∧ entry.signature = signature then (some 0,1)
      else let later := search key signature rest; (later.1.map Nat.succ,later.2+1)

theorem search_sound {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (key : Key S) (signature : Signature A O) (entries : List (Entry S A O))
    (index : Nat) (found : (search key signature entries).1 = some index) :
    ∃ entry, entries[index]? = some entry ∧ entry.key = key ∧ entry.signature = signature := by
  induction entries generalizing index with
  | nil => simp [search] at found
  | cons entry rest ih =>
      simp only [search] at found
      split at found
      · have equal : index = 0 := (Option.some.inj found).symm
        subst index
        exact ⟨entry,rfl,by assumption⟩
      · cases later : (search key signature rest).1 with
        | none => simp [later] at found
        | some j =>
          simp [later] at found
          subst index
          obtain ⟨other,foundAt,keyEq,sigEq⟩ := ih j later
          exact ⟨other,foundAt,keyEq,sigEq⟩

theorem search_probes {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (key : Key S) (signature : Signature A O) (entries : List (Entry S A O)) :
    (search key signature entries).2 ≤ entries.length := by
  induction entries with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
      simp only [search,List.length_cons]
      split <;> simp only
      · omega
      · omega

structure Response {S A O : Type} (before : Archive S A O) where
  archive : Archive S A O
  ref : Ref archive
  extension : Extends before archive
  work : Work

def record {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (archive : Archive S A O) (key : Key S) (signature : Signature A O)
    (bounded : ∀ child, child ∈ dependencies signature → child < archive.size) : Response archive :=
  let found := search key signature archive.entries
  match equation : found.1 with
  | some index =>
      have present := search_sound key signature archive.entries index equation
      have bound : index < archive.size :=
        (List.getElem?_eq_some_iff.mp present.choose_spec.1).1
      ⟨archive,⟨index,bound⟩,extends_refl archive,⟨found.2,1,1,0,0⟩⟩
  | none =>
      let next := archive.push key signature bounded
      have bound : archive.size < next.size := by simp [next,Archive.push,Archive.size]
      ⟨next,⟨archive.size,bound⟩,⟨[_],rfl⟩,
        ⟨found.2,1,0,1,(valuesAt next.entries archive.size).length⟩⟩

theorem record_values {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (archive : Archive S A O) (key : Key S) (signature : Signature A O)
    (bounded : ∀ child, child ∈ dependencies signature → child < archive.size) :
    (record archive key signature bounded).ref.values =
      evaluate signature (valuesAt archive.entries) := by
  unfold record
  dsimp only
  split
  · rename_i index found
    obtain ⟨entry,foundAt,_,same⟩ := search_sound key signature archive.entries index found
    have computed := (archive.certified index entry foundAt).2
    simpa [Ref.values,valuesAt,foundAt,same] using computed
  · simp [Ref.values,valuesAt,Archive.push,Archive.size,List.getElem?_append_right]

theorem record_checks {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (archive : Archive S A O) (key : Key S) (signature : Signature A O)
    (bounded : ∀ child, child ∈ dependencies signature → child < archive.size) :
    (record archive key signature bounded).work.localChecks = 1 ∧
    (record archive key signature bounded).work.reused +
      (record archive key signature bounded).work.recomputed = 1 := by
  unfold record
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

structure Children {S A O : Type} (before : Archive S A O) where
  archive : Archive S A O
  refs : List (O × Ref archive)
  extension : Extends before archive
  work : Work

def visitChildren {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive) :
    List (O × S) → (archive : Archive K A O) → Children archive
  | [],archive => ⟨archive,[],extends_refl archive,{}⟩
  | (outcome,state) :: rest,archive =>
      let first := callback state archive
      let later := visitChildren callback rest first.archive
      ⟨later.archive,(outcome,first.ref.weaken later.extension) :: later.refs,
        extends_trans first.extension later.extension,first.work.add later.work⟩

structure Branches {S A O : Type} (before : Archive S A O) where
  archive : Archive S A O
  refs : List (A × List (O × Ref archive))
  extension : Extends before archive
  work : Work

def visitBranches {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive) :
    List (A × List (O × S)) → (archive : Archive K A O) → Branches archive
  | [],archive => ⟨archive,[],extends_refl archive,{}⟩
  | (action,children) :: rest,archive =>
      let first := visitChildren callback children archive
      let later := visitBranches callback rest first.archive
      ⟨later.archive,
        (action,first.refs.map (fun child => (child.1,child.2.weaken later.extension))) :: later.refs,
        extends_trans first.extension later.extension,first.work.add later.work⟩

def stepSignature {S A O : Type} {archive : Archive S A O} (dimensions : Nat)
    (refs : List (A × List (O × Ref archive))) : Signature A O :=
  .step dimensions (refs.map (fun branch =>
    (branch.1,branch.2.map (fun child => (child.1,child.2.index)))))

theorem stepSignature_bounded {S A O : Type} {archive : Archive S A O}
    (dimensions : Nat) (refs : List (A × List (O × Ref archive))) :
    ∀ child, child ∈ dependencies (stepSignature dimensions refs) → child < archive.size := by
  intro child member
  obtain ⟨branch,listed,present⟩ := List.mem_flatMap.mp member
  obtain ⟨original,_,rfl⟩ := List.mem_map.mp listed
  obtain ⟨item,itemMember,rfl⟩ := List.mem_map.mp present
  obtain ⟨reference,_,rfl⟩ := List.mem_map.mp itemMember
  exact reference.2.bounded

def requests {S A O : Type} [DecidableEq O] (M : Model Nat S A O) (state : S) :
    List (A × List (O × S)) :=
  (M.actions state).map (fun action =>
    (action,(EvidenceArchive.distinct (M.outcomes state action)).map
      (fun outcome => (outcome,M.next state action outcome))))

/- A lookup key is only a search hint.  The stored signature, including every
   ordered action/outcome and child version, remains the authority for reuse.
   Consequently key projections need not be injective and the explored state
   space needs neither decidable equality nor a finite enumeration. -/
def repairCoreBy {K S A O : Type} [DecidableEq K] [DecidableEq A] [DecidableEq O]
    (keyOf : S → K) (M : Model Nat S A O) (goal : S → Bool) (dimensions : Nat) :
    (horizon : Nat) → (state : S) → (archive : Archive K A O) → Response archive
  | 0,state,archive =>
      record archive ⟨0,keyOf state⟩
        (.leaf ((List.range dimensions).map (M.terminal · state)) (goal state))
        (by intro child member; cases member)
  | horizon+1,state,archive =>
      let children := visitBranches (repairCoreBy keyOf M goal dimensions horizon) (requests M state) archive
      let result := record children.archive ⟨horizon+1,keyOf state⟩
        (stepSignature dimensions children.refs) (stepSignature_bounded dimensions children.refs)
      ⟨result.archive,result.ref,extends_trans children.extension result.extension,
        children.work.add result.work⟩


def repairCore {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions : Nat) :
    (horizon : Nat) → (state : S) → (archive : Archive S A O) → Response archive :=
  repairCoreBy id M goal dimensions

structure Result (S A O : Type) where
  archive : Archive S A O
  version : Nat
  values : List (Sample A O)
  work : Work

def repair {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) : Result S A O :=
  let result := repairCore M goal dimensions horizon state archive
  ⟨result.archive,result.ref.index,result.ref.values,result.work⟩

def Result.trees {S A O : Type} (result : Result S A O) : List (Tree A O) :=
  result.values.map Sample.tree

def encodeSamples {A O : Type} : Nat → List (Sample A O) → List ParametricPareto.Point
  | _,[] => []
  | index,sample :: rest =>
      ⟨index,sample.profile.map Int.ofNat⟩ :: encodeSamples (index+1) rest

def sampleAllowed {A O : Type} (samples : List (Sample A O)) (entry : ParametricPareto.Point) : Bool :=
  ((samples[entry.id]?).map Sample.feasible).getD false

def Result.catalogue {S A O : Type} (result : Result S A O) : List ParametricPareto.Point :=
  (encodeSamples 0 result.values).filter (sampleAllowed result.values)

theorem repair_version {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    (repair M goal dimensions horizon state archive).version <
      (repair M goal dimensions horizon state archive).archive.size :=
  (repairCore M goal dimensions horizon state archive).ref.bounded

theorem repair_extension {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    Extends archive (repair M goal dimensions horizon state archive).archive :=
  (repairCore M goal dimensions horizon state archive).extension

theorem repair_stored {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    (repair M goal dimensions horizon state archive).values =
      valuesAt (repair M goal dimensions horizon state archive).archive.entries
        (repair M goal dimensions horizon state archive).version := rfl

def fresh {S A O : Type} [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions : Nat) :
    Nat → S → List (Sample A O)
  | 0,state => [⟨.stop,(List.range dimensions).map (M.terminal · state),goal state⟩]
  | horizon+1,state =>
      (M.actions state).flatMap (fun action =>
        (combinations ((EvidenceArchive.distinct (M.outcomes state action)).map
          (fun outcome => (outcome,fresh M goal dimensions horizon (M.next state action outcome))))).map
            (compose dimensions action))

theorem visitChildren_values {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive)
    (semantic : S → List (Sample A O))
    (correct : ∀ state archive, (callback state archive).ref.values = semantic state)
    (children : List (O × S)) (archive : Archive K A O) :
    (visitChildren callback children archive).refs.map (fun child => (child.1,child.2.values)) =
      children.map (fun child => (child.1,semantic child.2)) := by
  induction children generalizing archive with
  | nil => rfl
  | cons child rest ih =>
      rcases child with ⟨outcome,state⟩
      simp only [visitChildren,List.map_cons,Ref.weaken_values,correct,ih]

theorem visitBranches_values {K S A O : Type}
    (callback : (state : S) → (archive : Archive K A O) → Response archive)
    (semantic : S → List (Sample A O))
    (correct : ∀ state archive, (callback state archive).ref.values = semantic state)
    (branches : List (A × List (O × S))) (archive : Archive K A O) :
    (visitBranches callback branches archive).refs.map
      (fun branch => (branch.1,branch.2.map (fun child => (child.1,child.2.values)))) =
      branches.map (fun branch => (branch.1,branch.2.map (fun child => (child.1,semantic child.2)))) := by
  induction branches generalizing archive with
  | nil => rfl
  | cons branch rest ih =>
      rcases branch with ⟨action,children⟩
      simp only [visitBranches,List.map_cons,List.map_map,Function.comp_def,Ref.weaken_values]
      rw [visitChildren_values callback semantic correct children archive,ih]

theorem evaluate_stepSignature {S A O : Type} {archive : Archive S A O}
    (dimensions : Nat) (refs : List (A × List (O × Ref archive))) :
    evaluate (stepSignature dimensions refs) (valuesAt archive.entries) =
      (refs.map (fun branch =>
        (branch.1,branch.2.map (fun child => (child.1,child.2.values))))).flatMap
        (fun branch => (combinations branch.2).map (compose dimensions branch.1)) := by
  simp [evaluate,stepSignature,List.flatMap_map,List.map_map,Function.comp_def,Ref.values]

theorem repair_values {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    (repairCore M goal dimensions horizon state archive).ref.values =
      fresh M goal dimensions horizon state := by
  induction horizon generalizing state archive with
  | zero => exact record_values _ _ _ _
  | succ horizon ih =>
      simp only [repairCore,repairCoreBy]
      rw [record_values,evaluate_stepSignature,
        visitBranches_values (repairCoreBy id M goal dimensions horizon) (fresh M goal dimensions horizon) ih]
      simp [requests,List.flatMap_map,List.map_map,Function.comp_def,fresh]

theorem combinations_map {O V W : Type} (choices : List (O × List V)) (f : V → W) :
    (combinations choices).map (fun branches => branches.map (fun item => (item.1,f item.2))) =
      combinations (choices.map (fun choice => (choice.1,choice.2.map f))) := by
  induction choices with
  | nil => rfl
  | cons choice rest ih =>
      rcases choice with ⟨outcome,values⟩
      simp only [combinations,List.map_cons,List.map_flatMap,List.flatMap_map,List.map_map,
        Function.comp_def]
      apply flatMap_congr
      intro value _
      rw [← ih]
      simp [List.map_map,Function.comp_def]

theorem combinations_sections {A O : Type} (outcomes : List O) (choices : O → List (Tree A O)) :
    combinations (outcomes.map (fun outcome => (outcome,choices outcome))) =
      sections choices outcomes := by
  induction outcomes with
  | nil => rfl
  | cons outcome rest ih => simp [combinations,sections,ih]

theorem fresh_trees {S A O : Type} [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat) (state : S) :
    (fresh M goal dimensions horizon state).map Sample.tree = enumerate M horizon state := by
  induction horizon generalizing state with
  | zero => rfl
  | succ horizon ih =>
      simp only [fresh,List.map_flatMap,List.map_map,Function.comp_def,enumerate]
      apply flatMap_congr
      intro action _
      change (combinations _).map (fun branches : List (O × Sample A O) =>
        Tree.step action (branches.map (fun item => (item.1,item.2.tree)))) = _
      change (combinations _).map ((Tree.step action) ∘
        (fun branches : List (O × Sample A O) => branches.map (fun item => (item.1,item.2.tree)))) = _
      rw [← List.map_map,combinations_map]
      simp only [List.map_map,Function.comp_def,ih,combinations_sections]

theorem combinations_keys {O V : Type} (choices : List (O × List V))
    (branches : List (O × V)) (member : branches ∈ combinations choices) :
    branches.map Prod.fst = choices.map Prod.fst := by
  induction choices generalizing branches with
  | nil => simpa [combinations] using member
  | cons choice rest ih =>
      rcases choice with ⟨outcome,values⟩
      obtain ⟨value,_,mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨tail,listed,rfl⟩ := List.mem_map.mp mapped
      simp [ih tail listed]

theorem combinations_member {O V : Type} (choices : List (O × List V))
    (branches : List (O × V)) (member : branches ∈ combinations choices)
    (outcome : O) (value : V) (present : (outcome,value) ∈ branches) :
    ∃ values, (outcome,values) ∈ choices ∧ value ∈ values := by
  induction choices generalizing branches with
  | nil =>
      have empty : branches = [] := by simpa [combinations] using member
      simp [empty] at present
  | cons choice rest ih =>
      rcases choice with ⟨first,values⟩
      obtain ⟨chosen,inValues,mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨tail,listed,rfl⟩ := List.mem_map.mp mapped
      rcases List.mem_cons.mp present with same | later
      · cases same
        exact ⟨values,by simp,inValues⟩
      · obtain ⟨vs,inRest,chosenIn⟩ := ih tail listed later
        exact ⟨vs,List.mem_cons_of_mem _ inRest,chosenIn⟩

theorem branch_mapped {A O V : Type} [DecidableEq O]
    (branches : List (O × V)) (tree : V → Tree A O)
    (unique : (branches.map Prod.fst).Nodup) (outcome : O) (value : V)
    (member : (outcome,value) ∈ branches) :
    branch (branches.map (fun item => (item.1,tree item.2))) outcome = some (tree value) := by
  induction branches with
  | nil => simp at member
  | cons first rest ih =>
      rcases first with ⟨key,head⟩
      obtain ⟨absent,tailUnique⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp member with same | later
      · cases same
        simp [branch]
      · have unequal : key ≠ outcome := by
          intro equal
          subst outcome
          exact absent (List.mem_map.mpr ⟨(key,value),later,rfl⟩)
        simpa [branch,unequal] using ih tailUnique later

theorem composed_leaves {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (horizon : Nat) (state : S) (action : A)
    (branches : List (O × Sample A O))
    (keys : branches.map Prod.fst = EvidenceArchive.distinct (M.outcomes state action))
    (final : S) :
    final ∈ leaves M (horizon+1) state (.step action (branches.map (fun item => (item.1,item.2.tree)))) ↔
      ∃ item ∈ branches, final ∈ leaves M horizon (M.next state action item.1) item.2.tree := by
  have unique : (branches.map Prod.fst).Nodup := by
    rw [keys]
    exact EvidenceArchive.distinct_nodup _
  change final ∈ (M.outcomes state action).flatMap (fun outcome =>
    leaves M horizon (M.next state action outcome)
      ((branch (branches.map (fun item => (item.1,item.2.tree))) outcome).getD .stop)) ↔ _
  constructor
  · intro member
    obtain ⟨outcome,available,leaf⟩ := List.mem_flatMap.mp member
    have present : outcome ∈ branches.map Prod.fst := by
      rw [keys]
      exact (EvidenceArchive.distinct_members _ _).mpr available
    obtain ⟨item,listed,same⟩ := List.mem_map.mp present
    have found := branch_mapped branches Sample.tree unique item.1 item.2 listed
    subst outcome
    rw [found] at leaf
    exact ⟨item,listed,leaf⟩
  · rintro ⟨item,listed,leaf⟩
    have present : item.1 ∈ EvidenceArchive.distinct (M.outcomes state action) := by
      rw [← keys]
      exact List.mem_map.mpr ⟨item,listed,rfl⟩
    have found := branch_mapped branches Sample.tree unique item.1 item.2 listed
    exact List.mem_flatMap.mpr ⟨item.1,
      (EvidenceArchive.distinct_members _ _).mp present,by simpa [found] using leaf⟩

theorem composed_cost {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (horizon : Nat) (state : S) (action : A)
    (branches : List (O × Sample A O))
    (keys : branches.map Prod.fst = EvidenceArchive.distinct (M.outcomes state action))
    (axis : Nat) :
    cost M (horizon+1) state (.step action (branches.map (fun item => (item.1,item.2.tree)))) axis =
      maximum branches (fun item => cost M horizon (M.next state action item.1) item.2.tree axis) := by
  apply Nat.le_antisymm
  · apply AdaptiveFrontier.maximum_le
    intro final leaf
    obtain ⟨item,listed,childLeaf⟩ := (composed_leaves M horizon state action branches keys final).mp leaf
    exact Nat.le_trans (AdaptiveFrontier.cost_upper _ _ _ _ final childLeaf axis)
      (maximum_upper branches (fun item => cost M horizon (M.next state action item.1) item.2.tree axis) item listed)
  · apply AdaptiveFrontier.maximum_le
    intro item listed
    apply AdaptiveFrontier.maximum_le
    intro final childLeaf
    exact AdaptiveFrontier.cost_upper _ _ _ _ final
      ((composed_leaves M horizon state action branches keys final).mpr ⟨item,listed,childLeaf⟩) axis

def Annotated {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (sample : Sample A O) : Prop :=
  sample.profile = (List.range dimensions).map (fun axis => cost M horizon state sample.tree axis) ∧
  sample.feasible = GoalFrontier.feasible M goal horizon state sample.tree

theorem annotated_coordinate {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (sample : Sample A O) (correct : Annotated M goal dimensions horizon state sample)
    (axis : Nat) (bounded : axis < dimensions) :
    sample.profile[axis]?.getD 0 = cost M horizon state sample.tree axis := by
  rw [correct.1]
  simp [List.getElem?_map,List.getElem?_range,bounded]

theorem compose_annotated {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (action : A) (branches : List (O × Sample A O))
    (keys : branches.map Prod.fst = EvidenceArchive.distinct (M.outcomes state action))
    (children : ∀ item, item ∈ branches →
      Annotated M goal dimensions horizon (M.next state action item.1) item.2) :
    Annotated M goal dimensions (horizon+1) state (compose dimensions action branches) := by
  constructor
  · apply map_congr
    intro axis bounded
    simp only [compose]
    rw [composed_cost M horizon state action branches keys axis]
    apply maximum_congr
    intro item member
    exact annotated_coordinate M goal dimensions horizon _ _ (children item member)
      axis (List.mem_range.mp bounded)
  · apply Bool.eq_iff_iff.mpr
    simp only [compose,GoalFrontier.feasible,List.all_eq_true]
    constructor
    · intro allChildren final leaf
      obtain ⟨item,listed,childLeaf⟩ := (composed_leaves M horizon state action branches keys final).mp leaf
      have good := allChildren item listed
      rw [(children item listed).2] at good
      exact List.all_eq_true.mp good final childLeaf
    · intro allLeaves item listed
      rw [(children item listed).2]
      apply List.all_eq_true.mpr
      intro final childLeaf
      exact allLeaves final
        ((composed_leaves M horizon state action branches keys final).mpr ⟨item,listed,childLeaf⟩)

theorem fresh_annotated {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (sample : Sample A O) (member : sample ∈ fresh M goal dimensions horizon state) :
    Annotated M goal dimensions horizon state sample := by
  induction horizon generalizing state sample with
  | zero =>
      have same := List.mem_singleton.mp member
      subst sample
      simp [Annotated,cost,leaves,policyLeaves,interpret,maximum,GoalFrontier.feasible]
  | succ horizon ih =>
      obtain ⟨action,_,mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨branches,listed,rfl⟩ := List.mem_map.mp mapped
      apply compose_annotated M goal dimensions horizon state action branches
      · simpa [List.map_map,Function.comp_def] using combinations_keys _ branches listed
      · intro item present
        obtain ⟨values,inChoices,chosen⟩ := combinations_member _ branches listed item.1 item.2 present
        obtain ⟨outcome,_,same⟩ := List.mem_map.mp inChoices
        have parts := Prod.mk.inj same
        rw [← parts.2,parts.1] at chosen
        exact ih _ _ chosen

def annotate {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (tree : Tree A O) : Sample A O :=
  ⟨tree,(List.range dimensions).map (cost M horizon state tree),
    GoalFrontier.feasible M goal horizon state tree⟩

theorem annotated_eq {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (sample : Sample A O) (correct : Annotated M goal dimensions horizon state sample) :
    sample = annotate M goal dimensions horizon state sample.tree := by
  cases sample
  simp only [Annotated] at correct
  simp [annotate,correct.1,correct.2]

theorem fresh_exact {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat) (state : S) :
    fresh M goal dimensions horizon state =
      (enumerate M horizon state).map (annotate M goal dimensions horizon state) := by
  rw [← fresh_trees M goal dimensions horizon state,List.map_map]
  calc
    fresh M goal dimensions horizon state = (fresh M goal dimensions horizon state).map id :=
      (List.map_id _).symm
    _ = _ := map_congr _ _ _ (fun sample member =>
      annotated_eq M goal dimensions horizon state sample
        (fresh_annotated M goal dimensions horizon state sample member))

theorem encode_annotate {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat) (state : S)
    (trees : List (Tree A O)) (first : Nat) :
    encodeSamples first (trees.map (annotate M goal dimensions horizon state)) =
      encode M dimensions horizon state first trees := by
  induction trees generalizing first with
  | nil => rfl
  | cons tree rest ih =>
      simp [encodeSamples,encode,annotate,point,profile,List.map_map,Function.comp_def,ih]

theorem allowed_annotate {S A O : Type} [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat) (state : S)
    (trees : List (Tree A O)) (entry : ParametricPareto.Point) :
    sampleAllowed (trees.map (annotate M goal dimensions horizon state)) entry =
      GoalFrontier.allowed M goal horizon state trees entry := by
  simp only [sampleAllowed,List.getElem?_map,GoalFrontier.allowed]
  cases found : trees[entry.id]? <;> rfl

theorem repair_trees {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    (repair M goal dimensions horizon state archive).trees = enumerate M horizon state := by
  change ((repairCore M goal dimensions horizon state archive).ref.values).map Sample.tree = _
  rw [repair_values,fresh_trees]

theorem repair_catalogue {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    (repair M goal dimensions horizon state archive).catalogue =
      GoalFrontier.catalogue M goal dimensions horizon state := by
  unfold Result.catalogue repair
  dsimp only
  rw [repair_values,fresh_exact,encode_annotate]
  unfold GoalFrontier.catalogue GoalFrontier.catalogueFrom
  apply congrArg (List.filter · (encode M dimensions horizon state 0 (enumerate M horizon state)))
  funext entry
  exact allowed_annotate M goal dimensions horizon state (enumerate M horizon state) entry

theorem repair_annotations {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) (sample : Sample A O)
    (member : sample ∈ (repair M goal dimensions horizon state archive).values) :
    Annotated M goal dimensions horizon state sample := by
  change sample ∈ (repairCore M goal dimensions horizon state archive).ref.values at member
  rw [repair_values] at member
  exact fresh_annotated M goal dimensions horizon state sample member

theorem repair_frontier {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) :
    ParametricPareto.frontier (ParametricPareto.build (List.range dimensions)
      (repair M goal dimensions horizon state archive).catalogue) =
      GoalFrontier.frontier M goal dimensions horizon state := by
  rw [repair_catalogue]
  rfl

theorem repair_select {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O] [Inhabited A]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions horizon : Nat)
    (state : S) (archive : Archive S A O) (preference : ParetoAspiration.Preference) :
    preference.select (ParametricPareto.build (List.range dimensions)
      (repair M goal dimensions horizon state archive).catalogue) =
      GoalFrontier.select M goal dimensions horizon state preference := by
  rw [repair_catalogue]
  rfl

end IncrementalPolicy
