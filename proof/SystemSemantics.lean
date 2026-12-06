import Std

namespace SystemSemantics

universe u v w x y z

/- Resource comparison is a preorder. Composition need not commute, so path
   order remains observable in the accumulated resource. -/
structure Resource (C : Type u) where
  zero : C
  compose : C → C → C
  le : C → C → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  compose_assoc : ∀ a b c, compose (compose a b) c = compose a (compose b c)
  zero_compose : ∀ a, compose zero a = a
  compose_zero : ∀ a, compose a zero = a
  compose_mono : ∀ a b c d, le a b → le c d → le (compose a c) (compose b d)

structure Machine (S : Type u) (L : Type v) (C : Type w) where
  step : S → L → C → S → Prop

/- Ownership, inputs, outputs and any other visible distinctions belong in
   labels. Trace correspondence alone makes no claim about probabilities or
   strategic choices among transitions with equal labels. -/
structure OwnedLabel (Owner : Type u) (Event : Type v) where
  owner : Owner
  event : Event
  deriving DecidableEq

inductive Path {S : Type u} {L : Type v} {C : Type w}
    (resource : Resource C) (machine : Machine S L C) : S → List L → C → S → Prop where
  | nil (state : S) : Path resource machine state [] resource.zero state
  | cons {source middle target label labels first rest}
      (edge : machine.step source label first middle)
      (tail : Path resource machine middle labels rest target) :
      Path resource machine source (label :: labels) (resource.compose first rest) target

structure Improves {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) : Prop where
  forth : ∀ a b, relate a b → ∀ label oldCost a', old.step a label oldCost a' →
    ∃ newCost b', new.step b label newCost b' ∧ relate a' b' ∧ resource.le newCost oldCost
  back : ∀ a b, relate a b → ∀ label newCost b', new.step b label newCost b' →
    ∃ oldCost a', old.step a label oldCost a' ∧ relate a' b' ∧ resource.le newCost oldCost

def Traces {S : Type u} {L : Type v} {C : Type w}
    (resource : Resource C) (machine : Machine S L C) (start : S) (labels : List L) : Prop :=
  ∃ cost final, Path resource machine start labels cost final

theorem path_forth {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) (certificate : Improves resource old new relate)
    {a a' : A} {labels : List L} {oldCost : C}
    (path : Path resource old a labels oldCost a') (b : B) (related : relate a b) :
    ∃ newCost b', Path resource new b labels newCost b' ∧ relate a' b' ∧
      resource.le newCost oldCost := by
  induction path generalizing b with
  | nil state => exact ⟨resource.zero,b,.nil b,related,resource.le_refl _⟩
  | @cons source middle target label labels first rest edge tail ih =>
    obtain ⟨newFirst,middle',newEdge,middleRelated,firstBound⟩ :=
      certificate.forth source b related label first middle edge
    obtain ⟨newRest,target',newTail,targetRelated,restBound⟩ := ih middle' middleRelated
    exact ⟨resource.compose newFirst newRest,target',.cons newEdge newTail,targetRelated,
      resource.compose_mono _ _ _ _ firstBound restBound⟩

theorem path_back {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) (certificate : Improves resource old new relate)
    {b b' : B} {labels : List L} {newCost : C}
    (path : Path resource new b labels newCost b') (a : A) (related : relate a b) :
    ∃ oldCost a', Path resource old a labels oldCost a' ∧ relate a' b' ∧
      resource.le newCost oldCost := by
  induction path generalizing a with
  | nil state => exact ⟨resource.zero,a,.nil a,related,resource.le_refl _⟩
  | @cons source middle target label labels first rest edge tail ih =>
    obtain ⟨oldFirst,middle',oldEdge,middleRelated,firstBound⟩ :=
      certificate.back a source related label first middle edge
    obtain ⟨oldRest,target',oldTail,targetRelated,restBound⟩ := ih middle' middleRelated
    exact ⟨resource.compose oldFirst oldRest,target',.cons oldEdge oldTail,targetRelated,
      resource.compose_mono _ _ _ _ firstBound restBound⟩

theorem path_forth_with_history {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) (certificate : Improves resource old new relate)
    {a a' : A} {labels : List L} {oldCost : C}
    (path : Path resource old a labels oldCost a') (b : B) (related : relate a b) (history : C) :
    ∃ newCost b', Path resource new b labels newCost b' ∧ relate a' b' ∧
      resource.le (resource.compose history newCost) (resource.compose history oldCost) := by
  obtain ⟨newCost,b',matched,related',bound⟩ := path_forth resource old new relate certificate path b related
  exact ⟨newCost,b',matched,related',resource.compose_mono _ _ _ _ (resource.le_refl history) bound⟩

theorem path_back_with_history {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) (certificate : Improves resource old new relate)
    {b b' : B} {labels : List L} {newCost : C}
    (path : Path resource new b labels newCost b') (a : A) (related : relate a b) (history : C) :
    ∃ oldCost a', Path resource old a labels oldCost a' ∧ relate a' b' ∧
      resource.le (resource.compose history newCost) (resource.compose history oldCost) := by
  obtain ⟨oldCost,a',matched,related',bound⟩ := path_back resource old new relate certificate path a related
  exact ⟨oldCost,a',matched,related',resource.compose_mono _ _ _ _ (resource.le_refl history) bound⟩

theorem traces_exact {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) (certificate : Improves resource old new relate)
    (a : A) (b : B) (related : relate a b) (labels : List L) :
    Traces resource old a labels ↔ Traces resource new b labels := by
  constructor
  · intro ⟨cost,final,path⟩
    obtain ⟨newCost,newFinal,newPath,_,_⟩ := path_forth resource old new relate certificate path b related
    exact ⟨newCost,newFinal,newPath⟩
  · intro ⟨cost,final,path⟩
    obtain ⟨oldCost,oldFinal,oldPath,_,_⟩ := path_back resource old new relate certificate path a related
    exact ⟨oldCost,oldFinal,oldPath⟩

theorem improves_refl {S : Type u} {L : Type v} {C : Type w}
    (resource : Resource C) (machine : Machine S L C) : Improves resource machine machine Eq := by
  constructor
  · intro a b related label cost target edge
    subst b
    exact ⟨cost,target,edge,rfl,resource.le_refl _⟩
  · intro a b related label cost target edge
    subst b
    exact ⟨cost,target,edge,rfl,resource.le_refl _⟩

def RelComp {A : Type u} {B : Type v} {D : Type w}
    (left : A → B → Prop) (right : B → D → Prop) : A → D → Prop :=
  fun a d => ∃ b, left a b ∧ right b d

theorem improves_trans {A : Type u} {B : Type v} {D : Type w} {L : Type x} {C : Type y}
    (resource : Resource C) (first : Machine A L C) (middle : Machine B L C) (last : Machine D L C)
    (left : A → B → Prop) (right : B → D → Prop)
    (one : Improves resource first middle left) (two : Improves resource middle last right) :
    Improves resource first last (RelComp left right) := by
  constructor
  · intro a d related label firstCost a' edge
    obtain ⟨b,ab,bd⟩ := related
    obtain ⟨middleCost,b',middleEdge,ab',oneBound⟩ := one.forth a b ab label firstCost a' edge
    obtain ⟨lastCost,d',lastEdge,bd',twoBound⟩ := two.forth b d bd label middleCost b' middleEdge
    exact ⟨lastCost,d',lastEdge,⟨b',ab',bd'⟩,resource.le_trans _ _ _ twoBound oneBound⟩
  · intro a d related label lastCost d' edge
    obtain ⟨b,ab,bd⟩ := related
    obtain ⟨middleCost,b',middleEdge,bd',twoBound⟩ := two.back b d bd label lastCost d' edge
    obtain ⟨firstCost,a',firstEdge,ab',oneBound⟩ := one.back a b ab label middleCost b' middleEdge
    exact ⟨firstCost,a',firstEdge,⟨b',ab',bd'⟩,resource.le_trans _ _ _ twoBound oneBound⟩

theorem path_append {S : Type u} {L : Type v} {C : Type w}
    (resource : Resource C) (machine : Machine S L C)
    {a b c : S} {firstLabels lastLabels : List L} {firstCost lastCost : C}
    (first : Path resource machine a firstLabels firstCost b)
    (last : Path resource machine b lastLabels lastCost c) :
    Path resource machine a (firstLabels ++ lastLabels) (resource.compose firstCost lastCost) c := by
  induction first with
  | nil state => simpa only [List.nil_append,resource.zero_compose] using last
  | @cons source middle target label labels first rest edge tail ih =>
    simpa only [List.cons_append,resource.compose_assoc] using Path.cons edge (ih last)

def Resource.ignoreCosts {C : Type u} (resource : Resource C) : Resource C where
  zero := resource.zero
  compose := resource.compose
  le := fun _ _ => True
  le_refl := fun _ => True.intro
  le_trans := fun _ _ _ _ _ => True.intro
  compose_assoc := resource.compose_assoc
  zero_compose := resource.zero_compose
  compose_zero := resource.compose_zero
  compose_mono := fun _ _ _ _ _ _ => True.intro

namespace ListCost

def read (cost : List Nat) (index : Nat) : Nat := cost[index]?.getD 0

def LE (left right : List Nat) : Prop := ∀ index, read left index ≤ read right index

def combine (operation : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | [] => fun right => right
  | a :: left => fun right => match right with
    | [] => a :: left
    | b :: rest => operation a b :: combine operation left rest

theorem combine_nil (operation : Nat → Nat → Nat) (left : List Nat) :
    combine operation left [] = left := by cases left <;> rfl

theorem combine_assoc (operation : Nat → Nat → Nat)
    (associative : ∀ a b c, operation (operation a b) c = operation a (operation b c))
    (a b c : List Nat) : combine operation (combine operation a b) c =
      combine operation a (combine operation b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      cases c with
      | nil => simp only [combine_nil]
      | cons c cs => simp only [combine,associative,ih]

theorem read_combine (operation : Nat → Nat → Nat)
    (leftZero : ∀ a, operation 0 a = a) (rightZero : ∀ a, operation a 0 = a)
    (left right : List Nat) (index : Nat) :
    read (combine operation left right) index = operation (read left index) (read right index) := by
  induction left generalizing right index with
  | nil => simp only [combine,read,List.getElem?_nil,Option.getD_none,leftZero]
  | cons a as ih =>
    cases right with
    | nil => simp only [combine_nil,read,List.getElem?_nil,Option.getD_none,rightZero]
    | cons b bs =>
      cases index with
      | zero => rfl
      | succ index =>
        simpa only [combine,read,List.getElem?_cons_succ] using ih bs index

theorem le_refl (cost : List Nat) : LE cost cost := fun _ => Nat.le_refl _

theorem le_trans (a b c : List Nat) (ab : LE a b) (bc : LE b c) : LE a c :=
  fun index => Nat.le_trans (ab index) (bc index)

theorem read_outside (cost : List Nat) (index : Nat) (outside : cost.length ≤ index) :
    read cost index = 0 := by
  simp only [read,List.getElem?_eq_none_iff.mpr outside,Option.getD_none]

def leB (left right : List Nat) : Bool :=
  (List.range (max left.length right.length)).all
    (fun index => decide (read left index ≤ read right index))

theorem leB_exact (left right : List Nat) : leB left right = true ↔ LE left right := by
  constructor
  · intro checked index
    by_cases inside : index < max left.length right.length
    · exact of_decide_eq_true (List.all_eq_true.mp checked index (List.mem_range.mpr inside))
    · have leftBound := Nat.le_max_left left.length right.length
      have rightBound := Nat.le_max_right left.length right.length
      rw [read_outside left index (by omega),read_outside right index (by omega)]
      exact Nat.le_refl 0
  · intro bound
    apply List.all_eq_true.mpr
    intro index _
    exact decide_eq_true (bound index)

def resource (operation : Nat → Nat → Nat)
    (associative : ∀ a b c, operation (operation a b) c = operation a (operation b c))
    (leftZero : ∀ a, operation 0 a = a) (rightZero : ∀ a, operation a 0 = a)
    (monotone : ∀ a b c d, a ≤ b → c ≤ d → operation a c ≤ operation b d) : Resource (List Nat) where
  zero := []
  compose := combine operation
  le := LE
  le_refl := le_refl
  le_trans := le_trans
  compose_assoc := combine_assoc operation associative
  zero_compose := fun _ => rfl
  compose_zero := combine_nil operation
  compose_mono := by
    intro a b c d ab cd index
    rw [read_combine operation leftZero rightZero,read_combine operation leftZero rightZero]
    exact monotone _ _ _ _ (ab index) (cd index)

end ListCost

def listAdditive : Resource (List Nat) :=
  ListCost.resource Nat.add Nat.add_assoc Nat.zero_add Nat.add_zero
    (fun _ _ _ _ ab cd => Nat.add_le_add ab cd)

def listPeak : Resource (List Nat) :=
  ListCost.resource Nat.max Nat.max_assoc (fun a => Nat.max_eq_right (Nat.zero_le a))
    (fun a => Nat.max_eq_left (Nat.zero_le a))
    (fun _ b _ d ab cd => Nat.max_le_of_le_of_le
      (Nat.le_trans ab (Nat.le_max_left b d)) (Nat.le_trans cd (Nat.le_max_right b d)))

inductive Accumulation where
  | additive
  | peak
  deriving DecidableEq, Repr

def Accumulation.operation : Accumulation → Nat → Nat → Nat
  | .additive => Nat.add
  | .peak => Nat.max

theorem Accumulation.associative (mode : Accumulation) (a b c : Nat) :
    mode.operation (mode.operation a b) c = mode.operation a (mode.operation b c) := by
  cases mode
  · exact Nat.add_assoc _ _ _
  · exact Nat.max_assoc _ _ _

theorem Accumulation.left_zero (mode : Accumulation) (a : Nat) : mode.operation 0 a = a := by
  cases mode
  · exact Nat.zero_add _
  · exact Nat.max_eq_right (Nat.zero_le _)

theorem Accumulation.right_zero (mode : Accumulation) (a : Nat) : mode.operation a 0 = a := by
  cases mode
  · exact Nat.add_zero _
  · exact Nat.max_eq_left (Nat.zero_le _)

theorem Accumulation.monotone (mode : Accumulation) (a b c d : Nat)
    (ab : a ≤ b) (cd : c ≤ d) : mode.operation a c ≤ mode.operation b d := by
  cases mode
  · exact Nat.add_le_add ab cd
  · exact Nat.max_le_of_le_of_le
      (Nat.le_trans ab (Nat.le_max_left b d)) (Nat.le_trans cd (Nat.le_max_right b d))

namespace ListCost

def indexed (operation : Nat → Nat → Nat → Nat) : Nat → List Nat → List Nat → List Nat
  | _, [] => fun right => right
  | index, a :: left => fun right => match right with
    | [] => a :: left
    | b :: rest => operation index a b :: indexed operation (index + 1) left rest

theorem indexed_nil (operation : Nat → Nat → Nat → Nat) (index : Nat) (left : List Nat) :
    indexed operation index left [] = left := by cases left <;> rfl

theorem indexed_assoc (operation : Nat → Nat → Nat → Nat)
    (associative : ∀ index a b c,
      operation index (operation index a b) c = operation index a (operation index b c))
    (index : Nat) (a b c : List Nat) :
    indexed operation index (indexed operation index a b) c =
      indexed operation index a (indexed operation index b c) := by
  induction a generalizing b c index with
  | nil => rfl
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      cases c with
      | nil => simp only [indexed_nil]
      | cons c cs => simp only [indexed,associative,ih]

theorem indexed_read (operation : Nat → Nat → Nat → Nat)
    (leftZero : ∀ index a, operation index 0 a = a)
    (rightZero : ∀ index a, operation index a 0 = a)
    (start : Nat) (left right : List Nat) (index : Nat) :
    read (indexed operation start left right) index =
      operation (start + index) (read left index) (read right index) := by
  induction left generalizing right start index with
  | nil => simp only [indexed,read,List.getElem?_nil,Option.getD_none,leftZero]
  | cons a as ih =>
    cases right with
    | nil => simp only [indexed_nil,read,List.getElem?_nil,Option.getD_none,rightZero]
    | cons b bs =>
      cases index with
      | zero => simp only [indexed,read,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero]
      | succ index =>
        simpa only [indexed,read,List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 index]
          using ih (start + 1) bs index

theorem indexed_length (operation : Nat → Nat → Nat → Nat)
    (start : Nat) (left right : List Nat) :
    (indexed operation start left right).length = max left.length right.length := by
  induction left generalizing right start with
  | nil => simp [indexed]
  | cons a as ih =>
    cases right with
    | nil => simp [indexed]
    | cons b bs => simp [indexed,ih]

def indexedResource (operation : Nat → Nat → Nat → Nat)
    (associative : ∀ index a b c,
      operation index (operation index a b) c = operation index a (operation index b c))
    (leftZero : ∀ index a, operation index 0 a = a)
    (rightZero : ∀ index a, operation index a 0 = a)
    (monotone : ∀ index a b c d, a ≤ b → c ≤ d → operation index a c ≤ operation index b d) :
    Resource (List Nat) where
  zero := []
  compose := indexed operation 0
  le := LE
  le_refl := le_refl
  le_trans := le_trans
  compose_assoc := indexed_assoc operation associative 0
  zero_compose := fun _ => rfl
  compose_zero := indexed_nil operation 0
  compose_mono := by
    intro a b c d ab cd index
    rw [indexed_read operation leftZero rightZero,indexed_read operation leftZero rightZero]
    exact monotone _ _ _ _ _ (ab index) (cd index)

end ListCost

def modeAt (modes : List Accumulation) (index : Nat) : Accumulation :=
  modes[index]?.getD .additive

def listMixed (modes : List Accumulation) : Resource (List Nat) :=
  ListCost.indexedResource (fun index => (modeAt modes index).operation)
    (fun index => (modeAt modes index).associative)
    (fun index => (modeAt modes index).left_zero)
    (fun index => (modeAt modes index).right_zero)
    (fun index => (modeAt modes index).monotone)

theorem mixed_coordinate (modes : List Accumulation) (left right : List Nat) (index : Nat) :
    ListCost.read ((listMixed modes).compose left right) index =
      (modeAt modes index).operation (ListCost.read left index) (ListCost.read right index) := by
  simpa only [Nat.zero_add] using ListCost.indexed_read _ (fun i => (modeAt modes i).left_zero)
    (fun i => (modeAt modes i).right_zero) 0 left right index

theorem mixed_width (modes : List Accumulation) (left right : List Nat) :
    ((listMixed modes).compose left right).length = max left.length right.length :=
  ListCost.indexed_length _ 0 left right

theorem mixed_grows (modes : List Accumulation) (before added : List Nat) :
    ListCost.LE before ((listMixed modes).compose before added) := by
  intro index
  rw [mixed_coordinate]
  cases modeAt modes index with
  | additive => exact Nat.le_add_right _ _
  | peak => exact Nat.le_max_left _ _

def Enabled {S : Type u} {L : Type v} {C : Type w}
    (machine : Machine S L C) (state : S) (label : L) : Prop :=
  ∃ cost target, machine.step state label cost target

theorem enabled_exact {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) (certificate : Improves resource old new relate)
    (a : A) (b : B) (related : relate a b) (label : L) : Enabled old a label ↔ Enabled new b label := by
  constructor
  · intro ⟨cost,target,edge⟩
    obtain ⟨cost',target',edge',_,_⟩ := certificate.forth a b related label cost target edge
    exact ⟨cost',target',edge'⟩
  · intro ⟨cost,target,edge⟩
    obtain ⟨cost',target',edge',_,_⟩ := certificate.back a b related label cost target edge
    exact ⟨cost',target',edge'⟩

def Safe {S : Type u} {L : Type v} {C : Type w}
    (resource : Resource C) (machine : Machine S L C) (start : S) (predicate : S → Prop) : Prop :=
  ∀ labels cost target, Path resource machine start labels cost target → predicate target

theorem safety_exact {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) (certificate : Improves resource old new relate)
    (oldSafe : A → Prop) (newSafe : B → Prop)
    (respects : ∀ a b, relate a b → (oldSafe a ↔ newSafe b))
    (a : A) (b : B) (related : relate a b) :
    Safe resource old a oldSafe ↔ Safe resource new b newSafe := by
  constructor
  · intro safe labels cost target path
    obtain ⟨oldCost,oldTarget,oldPath,finalRelated,_⟩ :=
      path_back resource old new relate certificate path a related
    exact (respects oldTarget target finalRelated).mp (safe labels oldCost oldTarget oldPath)
  · intro safe labels cost target path
    obtain ⟨newCost,newTarget,newPath,finalRelated,_⟩ :=
      path_forth resource old new relate certificate path b related
    exact (respects target newTarget finalRelated).mpr (safe labels newCost newTarget newPath)

theorem universal_budget_transfer {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (relate : A → B → Prop) (certificate : Improves resource old new relate)
    (a : A) (b : B) (related : relate a b) (labels : List L) (budget : C)
    (bounded : ∀ cost target, Path resource old a labels cost target → resource.le cost budget) :
    ∀ cost target, Path resource new b labels cost target → resource.le cost budget := by
  intro cost target path
  obtain ⟨oldCost,oldTarget,oldPath,_,improvement⟩ :=
    path_back resource old new relate certificate path a related
  exact resource.le_trans _ _ _ improvement (bounded oldCost oldTarget oldPath)

def deterministic {S : Type u} {L : Type v} {C : Type w}
    (next : S → L → Option (C × S)) : Machine S L C where
  step source label cost target := next source label = some (cost,target)

def OptionMatch {A : Type u} {B : Type v} {C : Type w}
    (resource : Resource C) (relate : A → B → Prop) : Option (C × A) → Option (C × B) → Prop
  | none, none => True
  | some (oldCost,a), some (newCost,b) => relate a b ∧ resource.le newCost oldCost
  | _, _ => False

theorem deterministic_improves {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (oldNext : A → L → Option (C × A))
    (newNext : B → L → Option (C × B)) (relate : A → B → Prop)
    (matching : ∀ a b, relate a b → ∀ label,
      OptionMatch resource relate (oldNext a label) (newNext b label)) :
    Improves resource (deterministic oldNext) (deterministic newNext) relate := by
  constructor
  · intro a b related label oldCost a' edge
    have localMatch := matching a b related label
    change oldNext a label = some (oldCost,a') at edge
    rw [edge] at localMatch
    cases generated : newNext b label with
    | none => simp only [generated,OptionMatch] at localMatch
    | some result =>
      obtain ⟨newCost,b'⟩ := result
      rw [generated] at localMatch
      exact ⟨newCost,b',generated,localMatch.1,localMatch.2⟩
  · intro a b related label newCost b' edge
    have localMatch := matching a b related label
    change newNext b label = some (newCost,b') at edge
    rw [edge] at localMatch
    cases generated : oldNext a label with
    | none => simp only [generated,OptionMatch] at localMatch
    | some result =>
      obtain ⟨oldCost,a'⟩ := result
      rw [generated] at localMatch
      exact ⟨oldCost,a',generated,localMatch.1,localMatch.2⟩

def mealy {S : Type u} {Input : Type v} {Output : Type w} {C : Type x}
    (next : S → Input → Output × C × S) : Machine S (Input × Output) C where
  step source label cost target := next source label.1 = (label.2,cost,target)

theorem triple_eta {A : Type u} {B : Type v} {C : Type w} (value : A × B × C) :
    value = (value.1,value.2.1,value.2.2) := by
  cases value with
  | mk a rest => cases rest; rfl

theorem mealy_improves {A : Type u} {B : Type v} {Input : Type w} {Output : Type x} {C : Type y}
    (resource : Resource C) (oldNext : A → Input → Output × C × A)
    (newNext : B → Input → Output × C × B) (relate : A → B → Prop)
    (matching : ∀ a b, relate a b → ∀ input,
      (oldNext a input).1 = (newNext b input).1 ∧
      relate (oldNext a input).2.2 (newNext b input).2.2 ∧
      resource.le (newNext b input).2.1 (oldNext a input).2.1) :
    Improves resource (mealy oldNext) (mealy newNext) relate := by
  constructor
  · intro a b related label oldCost a' edge
    have localMatch := matching a b related label.1
    change oldNext a label.1 = (label.2,oldCost,a') at edge
    rw [edge] at localMatch
    dsimp only at localMatch
    refine ⟨(newNext b label.1).2.1,(newNext b label.1).2.2,?_,localMatch.2.1,localMatch.2.2⟩
    change newNext b label.1 = (label.2,(newNext b label.1).2.1,(newNext b label.1).2.2)
    rw [localMatch.1]
  · intro a b related label newCost b' edge
    have localMatch := matching a b related label.1
    change newNext b label.1 = (label.2,newCost,b') at edge
    rw [edge] at localMatch
    dsimp only at localMatch
    refine ⟨(oldNext a label.1).2.1,(oldNext a label.1).2.2,?_,localMatch.2.1,localMatch.2.2⟩
    change oldNext a label.1 = (label.2,(oldNext a label.1).2.1,(oldNext a label.1).2.2)
    rw [← localMatch.1]

def nondeterministic {S : Type u} {L : Type v} {C : Type w}
    (resource : Resource C) (transition : S → L → S → Prop) : Machine S L C where
  step source label cost target := transition source label target ∧ cost = resource.zero

theorem nondeterministic_improves {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (oldStep : A → L → A → Prop) (newStep : B → L → B → Prop)
    (relate : A → B → Prop)
    (forth : ∀ a b, relate a b → ∀ label a', oldStep a label a' →
      ∃ b', newStep b label b' ∧ relate a' b')
    (back : ∀ a b, relate a b → ∀ label b', newStep b label b' →
      ∃ a', oldStep a label a' ∧ relate a' b') :
    Improves resource (nondeterministic resource oldStep) (nondeterministic resource newStep) relate := by
  constructor
  · intro a b related label oldCost a' edge
    obtain ⟨step,rfl⟩ := edge
    obtain ⟨b',step',related'⟩ := forth a b related label a' step
    exact ⟨resource.zero,b',⟨step',rfl⟩,related',resource.le_refl _⟩
  · intro a b related label newCost b' edge
    obtain ⟨step,rfl⟩ := edge
    obtain ⟨a',step',related'⟩ := back a b related label b' step
    exact ⟨resource.zero,a',⟨step',rfl⟩,related',resource.le_refl _⟩

namespace Controls

def oldCounter (state : Nat) (_ : Unit) : Option (List Nat × Nat) := some ([2],state + 1)
def newCounter (state : Nat × Nat) (_ : Unit) : Option (List Nat × (Nat × Nat)) :=
  some ([1],(state.1 + 1,state.2 + 1))

theorem infinite_counter_certificate (modes : List Accumulation) :
    Improves (listMixed modes) (deterministic oldCounter) (deterministic newCounter)
      (fun old new => old = new.1) := by
  apply deterministic_improves
  intro a b related label
  change a + 1 = b.1 + 1 ∧ ListCost.LE [1] [2]
  constructor
  · exact congrArg (fun n => n + 1) related
  · intro index
    cases index <;> simp [ListCost.read]

theorem infinite_counter_all_lengths (modes : List Accumulation) (labels : List Unit)
    (initial clock : Nat) :
    Traces (listMixed modes) (deterministic oldCounter) initial labels ↔
      Traces (listMixed modes) (deterministic newCounter) (initial,clock) labels :=
  traces_exact _ _ _ _ (infinite_counter_certificate modes) initial (initial,clock) rfl labels

theorem mixed_sum_peak : (listMixed [.additive,.peak]).compose [3,5] [4,2] = [7,5] := by decide

def stopped : Machine Unit Unit (List Nat) := ⟨fun _ _ _ _ => False⟩
def gained : Machine Unit Unit (List Nat) := ⟨fun _ _ _ _ => True⟩

theorem new_behavior_requires_back : ¬ Improves listAdditive stopped gained Eq := by
  intro certificate
  obtain ⟨cost,target,impossible,_,_⟩ := certificate.back () () rfl () [] () True.intro
  exact impossible

end Controls

end SystemSemantics
