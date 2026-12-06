import SystemSemantics

namespace SystemSemantics

universe u v w x y z q

def PairRelated {A : Type u} {B : Type v} {D : Type w} {E : Type x}
    (left : A → B → Prop) (right : D → E → Prop) : A × D → B × E → Prop :=
  fun old new => left old.1 new.1 ∧ right old.2 new.2

/- A synchronized event requires both component transitions. The explicit
   left-then-right resource composition does not require commutativity. -/
def synchronized {A : Type u} {B : Type v} {L : Type w} {C : Type x}
    (resource : Resource C) (left : Machine A L C) (right : Machine B L C) :
    Machine (A × B) L C where
  step source label cost target := ∃ leftCost rightCost,
    left.step source.1 label leftCost target.1 ∧
    right.step source.2 label rightCost target.2 ∧ cost = resource.compose leftCost rightCost

theorem synchronized_improves {A : Type u} {B : Type v} {D : Type w} {E : Type x}
    {L : Type y} {C : Type z} (resource : Resource C)
    (oldLeft : Machine A L C) (newLeft : Machine B L C)
    (oldRight : Machine D L C) (newRight : Machine E L C)
    (left : A → B → Prop) (right : D → E → Prop)
    (leftCertificate : Improves resource oldLeft newLeft left)
    (rightCertificate : Improves resource oldRight newRight right) :
    Improves resource (synchronized resource oldLeft oldRight)
      (synchronized resource newLeft newRight) (PairRelated left right) := by
  constructor
  · intro a b related label oldCost a' edge
    obtain ⟨oldL,oldR,leftEdge,rightEdge,rfl⟩ := edge
    obtain ⟨newL,bL,leftMatch,leftRelated,leftBound⟩ :=
      leftCertificate.forth a.1 b.1 related.1 label oldL a'.1 leftEdge
    obtain ⟨newR,bR,rightMatch,rightRelated,rightBound⟩ :=
      rightCertificate.forth a.2 b.2 related.2 label oldR a'.2 rightEdge
    exact ⟨resource.compose newL newR,(bL,bR),⟨newL,newR,leftMatch,rightMatch,rfl⟩,
      ⟨leftRelated,rightRelated⟩,resource.compose_mono _ _ _ _ leftBound rightBound⟩
  · intro a b related label newCost b' edge
    obtain ⟨newL,newR,leftEdge,rightEdge,rfl⟩ := edge
    obtain ⟨oldL,aL,leftMatch,leftRelated,leftBound⟩ :=
      leftCertificate.back a.1 b.1 related.1 label newL b'.1 leftEdge
    obtain ⟨oldR,aR,rightMatch,rightRelated,rightBound⟩ :=
      rightCertificate.back a.2 b.2 related.2 label newR b'.2 rightEdge
    exact ⟨resource.compose oldL oldR,(aL,aR),⟨oldL,oldR,leftMatch,rightMatch,rfl⟩,
      ⟨leftRelated,rightRelated⟩,resource.compose_mono _ _ _ _ leftBound rightBound⟩

inductive Event (Left : Type u) (Right : Type v) where
  | left (event : Left)
  | right (event : Right)
  deriving DecidableEq

/- Interleaving labels retain which component moved. A stationary component
   contributes no transition cost; accumulation follows the event order. -/
def asynchronous {A : Type u} {B : Type v} {L : Type w} {R : Type x} {C : Type y}
    (left : Machine A L C) (right : Machine B R C) : Machine (A × B) (Event L R) C where
  step source label cost target := match label with
    | .left event => left.step source.1 event cost target.1 ∧ target.2 = source.2
    | .right event => right.step source.2 event cost target.2 ∧ target.1 = source.1

theorem asynchronous_improves {A : Type u} {B : Type v} {D : Type w} {E : Type x}
    {L : Type y} {R : Type z} {C : Type q}
    (resource : Resource C) (oldLeft : Machine A L C) (newLeft : Machine B L C)
    (oldRight : Machine D R C) (newRight : Machine E R C)
    (left : A → B → Prop) (right : D → E → Prop)
    (leftCertificate : Improves resource oldLeft newLeft left)
    (rightCertificate : Improves resource oldRight newRight right) :
    Improves resource (asynchronous oldLeft oldRight) (asynchronous newLeft newRight)
      (PairRelated left right) := by
  constructor
  · intro a b related label oldCost a' edge
    cases label with
    | left event =>
      obtain ⟨childEdge,stationary⟩ := edge
      obtain ⟨newCost,b',newEdge,nextRelated,bound⟩ :=
        leftCertificate.forth a.1 b.1 related.1 event oldCost a'.1 childEdge
      exact ⟨newCost,(b',b.2),⟨newEdge,rfl⟩,
        ⟨nextRelated,stationary ▸ related.2⟩,bound⟩
    | right event =>
      obtain ⟨childEdge,stationary⟩ := edge
      obtain ⟨newCost,b',newEdge,nextRelated,bound⟩ :=
        rightCertificate.forth a.2 b.2 related.2 event oldCost a'.2 childEdge
      exact ⟨newCost,(b.1,b'),⟨newEdge,rfl⟩,
        ⟨stationary ▸ related.1,nextRelated⟩,bound⟩
  · intro a b related label newCost b' edge
    cases label with
    | left event =>
      obtain ⟨childEdge,stationary⟩ := edge
      obtain ⟨oldCost,a',oldEdge,nextRelated,bound⟩ :=
        leftCertificate.back a.1 b.1 related.1 event newCost b'.1 childEdge
      exact ⟨oldCost,(a',a.2),⟨oldEdge,rfl⟩,
        ⟨nextRelated,stationary ▸ related.2⟩,bound⟩
    | right event =>
      obtain ⟨childEdge,stationary⟩ := edge
      obtain ⟨oldCost,a',oldEdge,nextRelated,bound⟩ :=
        rightCertificate.back a.2 b.2 related.2 event newCost b'.2 childEdge
      exact ⟨oldCost,(a.1,a'),⟨oldEdge,rfl⟩,
        ⟨stationary ▸ related.1,nextRelated⟩,bound⟩

theorem synchronized_context {A : Type u} {B : Type v} {D : Type w} {L : Type x} {C : Type y}
    (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (context : Machine D L C) (relate : A → B → Prop)
    (certificate : Improves resource old new relate) :
    Improves resource (synchronized resource old context) (synchronized resource new context)
      (PairRelated relate Eq) :=
  synchronized_improves resource old new context context relate Eq certificate (improves_refl resource context)

theorem asynchronous_context {A : Type u} {B : Type v} {D : Type w} {L : Type x} {R : Type y}
    {C : Type z} (resource : Resource C) (old : Machine A L C) (new : Machine B L C)
    (context : Machine D R C) (relate : A → B → Prop)
    (certificate : Improves resource old new relate) :
    Improves resource (asynchronous old context) (asynchronous new context) (PairRelated relate Eq) :=
  asynchronous_improves resource old new context context relate Eq certificate (improves_refl resource context)

end SystemSemantics
