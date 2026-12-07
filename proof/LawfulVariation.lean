import Hma

namespace LawfulVariation

open Hma
variable {A V B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V] [DecidableEq W]

abbrev Pair := Nat × Nat

def indexPairs (length : Nat) : List Pair :=
  (List.range length).flatMap (fun i => (List.range length).map (fun j => (i,j)))

def lawful (I : Inst A V B W) (S : A → Bool) (pair : Pair) : Bool :=
  match I.contract[pair.1]?, I.contract[pair.2]? with
  | some x, some y => decide (agreeoff I x y S)
  | _, _ => false

def enumerate (I : Inst A V B W) (S : A → Bool) : List Pair :=
  (indexPairs I.contract.length).filter (lawful I S)

def transform (I : Inst A V B W) (pair : Pair) : Option ((B → W) × (B → W)) :=
  match I.contract[pair.1]?, I.contract[pair.2]? with
  | some x, some y => some (Hma.trans I (x,y))
  | _, _ => none

def image (I : Inst A V B W) (S : A → Bool) (pair : Pair) : Option (List W × List W) :=
  if lawful I S pair then
    (transform I pair).map (fun endpoints => (I.comps.map endpoints.1,I.comps.map endpoints.2))
  else none

def compose (I : Inst A V B W) (S : A → Bool) (first second : Pair) : Option Pair :=
  if lawful I S first && lawful I S second && decide (first.2 = second.1)
  then some (first.1,second.2) else none

theorem indexPairs_exact (length : Nat) (pair : Pair) :
    pair ∈ indexPairs length ↔ pair.1 < length ∧ pair.2 < length := by
  rcases pair with ⟨i,j⟩
  simp [indexPairs]

theorem lawful_exact (I : Inst A V B W) (S : A → Bool) (pair : Pair) :
    lawful I S pair = true ↔ ∃ x y,
      I.contract[pair.1]? = some x ∧ I.contract[pair.2]? = some y ∧ variation I S x y := by
  unfold lawful
  cases hx : I.contract[pair.1]? with
  | none => simp
  | some x =>
    cases hy : I.contract[pair.2]? with
    | none => simp
    | some y =>
      have mx : x ∈ I.contract := List.mem_of_getElem? hx
      have my : y ∈ I.contract := List.mem_of_getElem? hy
      simp [variation,mx,my]

theorem lawful_bounds (I : Inst A V B W) (S : A → Bool) (pair : Pair)
    (valid : lawful I S pair = true) : pair.1 < I.contract.length ∧ pair.2 < I.contract.length := by
  obtain ⟨x,y,hx,hy,_⟩ := (lawful_exact I S pair).mp valid
  constructor
  · exact List.getElem?_eq_some_iff.mp hx |>.1
  · exact List.getElem?_eq_some_iff.mp hy |>.1

theorem enumerate_exact (I : Inst A V B W) (S : A → Bool) (pair : Pair) :
    pair ∈ enumerate I S ↔ lawful I S pair = true := by
  constructor
  · intro member
    exact (List.mem_filter.mp member).2
  · intro valid
    exact List.mem_filter.mpr ⟨(indexPairs_exact _ _).mpr (lawful_bounds I S pair valid),valid⟩

theorem enumerate_original (I : Inst A V B W) (S : A → Bool) (pair : Pair) :
    pair ∈ enumerate I S ↔ ∃ x y,
      I.contract[pair.1]? = some x ∧ I.contract[pair.2]? = some y ∧ variation I S x y := by
  rw [enumerate_exact,lawful_exact]

theorem transform_original (I : Inst A V B W) (pair : Pair) (x y : A → V)
    (hx : I.contract[pair.1]? = some x) (hy : I.contract[pair.2]? = some y) :
    transform I pair = some (Hma.trans I (x,y)) := by simp [transform,hx,hy]

theorem image_original (I : Inst A V B W) (S : A → Bool) (pair : Pair) (x y : A → V)
    (hx : I.contract[pair.1]? = some x) (hy : I.contract[pair.2]? = some y)
    (valid : variation I S x y) :
    image I S pair = some (I.comps.map (Hma.trans I (x,y)).1,I.comps.map (Hma.trans I (x,y)).2) := by
  have legal := (lawful_exact I S pair).mpr ⟨x,y,hx,hy,valid⟩
  simp [image,legal,transform_original I pair x y hx hy]

theorem identity_lawful (I : Inst A V B W) (S : A → Bool) (i : Nat) (x : A → V)
    (found : I.contract[i]? = some x) : lawful I S (i,i) = true :=
  (lawful_exact I S (i,i)).mpr ⟨x,x,found,found,variationrefl I (List.mem_of_getElem? found)⟩

theorem identity_image (I : Inst A V B W) (S : A → Bool) (i : Nat) (x : A → V)
    (found : I.contract[i]? = some x) :
    image I S (i,i) = some (I.comps.map (I.beh x),I.comps.map (I.beh x)) := by
  simpa [Hma.trans] using image_original I S (i,i) x x found found
    (variationrefl I (List.mem_of_getElem? found))

theorem compose_exact (I : Inst A V B W) (S : A → Bool) (first second result : Pair) :
    compose I S first second = some result ↔
      lawful I S first = true ∧ lawful I S second = true ∧
      first.2 = second.1 ∧ result = (first.1,second.2) := by
  simp [compose,Option.some.injEq,and_assoc]
  intro _ _ _
  exact eq_comm

theorem composition_lawful (I : Inst A V B W) (S : A → Bool) (first second result : Pair)
    (composed : compose I S first second = some result) : lawful I S result = true := by
  obtain ⟨one,two,joins,rfl⟩ := (compose_exact I S first second result).mp composed
  obtain ⟨x,y,hx,hy,firstValid⟩ := (lawful_exact I S first).mp one
  obtain ⟨y',z,hy',hz,secondValid⟩ := (lawful_exact I S second).mp two
  have same : y = y' := Option.some.inj (hy.symm.trans (joins ▸ hy'))
  subst y'
  exact (lawful_exact I S _).mpr ⟨x,z,hx,hz,variationcomp I firstValid secondValid⟩

theorem composition_enumerated (I : Inst A V B W) (S : A → Bool) (first second result : Pair)
    (composed : compose I S first second = some result) : result ∈ enumerate I S :=
  (enumerate_exact I S result).mpr (composition_lawful I S first second result composed)

theorem composition_image (I : Inst A V B W) (S : A → Bool) (first second result : Pair)
    (composed : compose I S first second = some result) : ∃ left middle right,
      image I S first = some (left,middle) ∧ image I S second = some (middle,right) ∧
      image I S result = some (left,right) := by
  obtain ⟨one,two,joins,rfl⟩ := (compose_exact I S first second result).mp composed
  obtain ⟨x,y,hx,hy,firstValid⟩ := (lawful_exact I S first).mp one
  obtain ⟨y',z,hy',hz,secondValid⟩ := (lawful_exact I S second).mp two
  have same : y = y' := Option.some.inj (hy.symm.trans (joins ▸ hy'))
  subst y'
  refine ⟨I.comps.map (I.beh x),I.comps.map (I.beh y),I.comps.map (I.beh z),?_,?_,?_⟩
  · exact image_original I S first x y hx hy firstValid
  · exact image_original I S second y z hy' hz secondValid
  · exact image_original I S (first.1,second.2) x z hx hz (variationcomp I firstValid secondValid)

theorem compose_identity_left (I : Inst A V B W) (S : A → Bool) (pair : Pair)
    (valid : lawful I S pair = true) : compose I S (pair.1,pair.1) pair = some pair := by
  obtain ⟨x,y,hx,_,_⟩ := (lawful_exact I S pair).mp valid
  apply (compose_exact I S _ _ _).mpr
  exact ⟨identity_lawful I S _ x hx,valid,rfl,(Prod.eta pair).symm⟩

theorem compose_identity_right (I : Inst A V B W) (S : A → Bool) (pair : Pair)
    (valid : lawful I S pair = true) : compose I S pair (pair.2,pair.2) = some pair := by
  obtain ⟨x,y,_,hy,_⟩ := (lawful_exact I S pair).mp valid
  apply (compose_exact I S _ _ _).mpr
  exact ⟨valid,identity_lawful I S _ y hy,rfl,(Prod.eta pair).symm⟩

end LawfulVariation
