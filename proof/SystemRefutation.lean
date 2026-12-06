import FiniteSystem
import HypergraphIncremental

namespace SystemRefutation

open FiniteSystem

/- A failed simulation is a finite positive derivation. Every transition rule
   requires every eligible matching successor to have failed. Empty matching
   sets are empty-premise rules; cycles without a failure root cannot fire. -/
def edgeEligible (costMode : Bool) (oldEdge newEdge : Edge) : Bool :=
  decide (oldEdge.label = newEdge.label) && (!costMode || costLE newEdge.cost oldEdge.cost)

def forthPremises (costMode : Bool) (new : Model) (newState : Nat) (oldEdge : Edge) : List Pair :=
  ((outgoing new newState).filter (edgeEligible costMode oldEdge)).map
    (fun newEdge => (oldEdge.target,newEdge.target))

def backPremises (costMode : Bool) (old : Model) (oldState : Nat) (newEdge : Edge) : List Pair :=
  ((outgoing old oldState).filter (fun oldEdge => edgeEligible costMode oldEdge newEdge)).map
    (fun oldEdge => (oldEdge.target,newEdge.target))

def roots (old new : Model) : List Pair :=
  (FiniteSystem.universe old new).filter (fun pair => !(seed old new).contains pair)

def rulesAt (costMode : Bool) (old new : Model) (pair : Pair) : List (List Pair × Pair) :=
  ((outgoing old pair.1).map (fun edge => (forthPremises costMode new pair.2 edge,pair))) ++
  ((outgoing new pair.2).map (fun edge => (backPremises costMode old pair.1 edge,pair)))

def rules (costMode : Bool) (old new : Model) : List (List Pair × Pair) :=
  (FiniteSystem.universe old new).flatMap (rulesAt costMode old new)

def graph (costMode : Bool) (old new : Model) : HypergraphIncremental.Hypergraph Pair :=
  ⟨fun pair => pair ∈ roots old new,fun premises pair => (premises,pair) ∈ rules costMode old new⟩

abbrev Derivable (costMode : Bool) (old new : Model) (pair : Pair) : Prop :=
  HypergraphIncremental.derives (graph costMode old new) pair

/- This executable reference closure enumerates closed finite sets. The
   FiniteSystem solver computes its complement by bounded relation elimination;
   the equivalence below relates both to the same canonical derivation rules. -/
def bad (costMode : Bool) (old new : Model) : List Pair :=
  ExecutableClosure.close (FiniteSystem.universe old new) (roots old new) (rules costMode old new)

theorem edgeEligible_exact (costMode : Bool) (oldEdge newEdge : Edge) :
    edgeEligible costMode oldEdge newEdge = true ↔
      oldEdge.label = newEdge.label ∧ CostBound costMode newEdge.cost oldEdge.cost := by
  simp only [edgeEligible,Bool.and_eq_true,decide_eq_true_eq,costMode_exact]

theorem forthPremises_exact (costMode : Bool) (new : Model) (newState : Nat)
    (oldEdge : Edge) (pair : Pair) :
    pair ∈ forthPremises costMode new newState oldEdge ↔
      ∃ newEdge, newEdge ∈ outgoing new newState ∧
        oldEdge.label = newEdge.label ∧ CostBound costMode newEdge.cost oldEdge.cost ∧
        (oldEdge.target,newEdge.target) = pair := by
  simp [forthPremises,edgeEligible_exact,and_assoc]

theorem backPremises_exact (costMode : Bool) (old : Model) (oldState : Nat)
    (newEdge : Edge) (pair : Pair) :
    pair ∈ backPremises costMode old oldState newEdge ↔
      ∃ oldEdge, oldEdge ∈ outgoing old oldState ∧
        oldEdge.label = newEdge.label ∧ CostBound costMode newEdge.cost oldEdge.cost ∧
        (oldEdge.target,newEdge.target) = pair := by
  simp [backPremises,edgeEligible_exact,and_assoc]

theorem roots_exact (old new : Model) (pair : Pair) :
    pair ∈ roots old new ↔ pair ∈ FiniteSystem.universe old new ∧ pair ∉ seed old new := by
  simp [roots]

theorem roots_mismatch (old new : Model) (a b : Nat) :
    (a,b) ∈ roots old new ↔
      a < old.observations.length ∧ b < new.observations.length ∧
      (old.observations[a]? ≠ new.observations[b]? ∨ old.owners[a]? ≠ new.owners[b]?) := by
  rw [roots_exact,universe_exact,seed_exact]
  constructor
  · rintro ⟨⟨ha,hb⟩,notSeed⟩
    refine ⟨ha,hb,?_⟩
    by_cases same : old.observations[a]? = new.observations[b]?
    · exact Or.inr (fun owners => notSeed ⟨ha,hb,same,owners⟩)
    · exact Or.inl same
  · rintro ⟨ha,hb,mismatch⟩
    exact ⟨⟨ha,hb⟩,fun h => mismatch.elim (fun no => no h.2.2.1) (fun no => no h.2.2.2)⟩

theorem rulesAt_exact (costMode : Bool) (old new : Model) (pair : Pair) (premises : List Pair)
    (head : Pair) :
    (premises,head) ∈ rulesAt costMode old new pair ↔ head = pair ∧
      ((∃ edge, edge ∈ outgoing old pair.1 ∧ premises = forthPremises costMode new pair.2 edge) ∨
       (∃ edge, edge ∈ outgoing new pair.2 ∧ premises = backPremises costMode old pair.1 edge)) := by
  simp [rulesAt,Prod.mk.injEq]
  constructor
  · intro h
    rcases h with ⟨edge,member,equal,same⟩ | ⟨edge,member,equal,same⟩
    · exact ⟨same.symm,Or.inl ⟨edge,member,equal.symm⟩⟩
    · exact ⟨same.symm,Or.inr ⟨edge,member,equal.symm⟩⟩
  · rintro ⟨rfl,h⟩
    rcases h with ⟨edge,member,equal⟩ | ⟨edge,member,equal⟩
    · exact Or.inl ⟨edge,member,equal.symm,rfl⟩
    · exact Or.inr ⟨edge,member,equal.symm,rfl⟩

theorem rules_exact (costMode : Bool) (old new : Model) (premises : List Pair) (pair : Pair) :
    (premises,pair) ∈ rules costMode old new ↔ pair ∈ FiniteSystem.universe old new ∧
      ((∃ edge, edge ∈ outgoing old pair.1 ∧ premises = forthPremises costMode new pair.2 edge) ∨
       (∃ edge, edge ∈ outgoing new pair.2 ∧ premises = backPremises costMode old pair.1 edge)) := by
  simp only [rules,List.mem_flatMap,rulesAt_exact]
  constructor
  · rintro ⟨head,member,same,kind⟩
    subst head
    exact ⟨member,kind⟩
  · rintro ⟨member,kind⟩
    exact ⟨pair,member,rfl,kind⟩

theorem roots_bounded (old new : Model) (pair : Pair) (member : pair ∈ roots old new) :
    pair ∈ FiniteSystem.universe old new := ((roots_exact old new pair).mp member).1

theorem heads_bounded (costMode : Bool) (old new : Model) (premises : List Pair) (pair : Pair)
    (member : (premises,pair) ∈ rules costMode old new) : pair ∈ FiniteSystem.universe old new :=
  ((rules_exact costMode old new premises pair).mp member).1

theorem derivable_bounded (costMode : Bool) (old new : Model) (pair : Pair)
    (derived : Derivable costMode old new pair) : pair ∈ FiniteSystem.universe old new := by
  exact Qualification.least (roots_bounded old new)
    (fun premises head rule _ => heads_bounded costMode old new premises head rule) pair derived

theorem derivable_not_solved (costMode : Bool) (old new : Model) (pair : Pair)
    (derived : Derivable costMode old new pair) : pair ∉ solve costMode old new := by
  apply Qualification.least (X := fun pair => pair ∉ solve costMode old new) ?_ ?_ pair derived
  · intro head root solved
    have forbidden := ((roots_exact old new head).mp root).2
    exact forbidden ((solve_simulation costMode old new).observable head.1 head.2 solved)
  · intro premises head rule allBad solved
    obtain ⟨_,kind⟩ := (rules_exact costMode old new premises head).mp rule
    have simulation := (solve_simulation costMode old new).transition head.1 head.2 solved
    rcases kind with ⟨oldEdge,oldOut,rfl⟩ | ⟨newEdge,newOut,rfl⟩
    · obtain ⟨newEdge,newOut,label,cost,target⟩ := simulation.1 oldEdge oldOut
      have listed := (forthPremises_exact costMode new head.2 oldEdge
        (oldEdge.target,newEdge.target)).mpr ⟨newEdge,newOut,label,cost,rfl⟩
      exact allBad _ listed target
    · obtain ⟨oldEdge,oldOut,label,cost,target⟩ := simulation.2 newEdge newOut
      have listed := (backPremises_exact costMode old head.1 newEdge
        (oldEdge.target,newEdge.target)).mpr ⟨oldEdge,oldOut,label,cost,rfl⟩
      exact allBad _ listed target

def Unrefuted (costMode : Bool) (old new : Model) (a b : Nat) : Prop :=
  (a,b) ∈ FiniteSystem.universe old new ∧ ¬ Derivable costMode old new (a,b)

theorem unrefuted_simulation (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) :
    Simulation costMode old new (Unrefuted costMode old new) := by
  classical
  constructor
  · intro a b good
    apply Classical.byContradiction
    intro missing
    exact good.2 (Qualification.Derives.root
      ((roots_exact old new (a,b)).mpr ⟨good.1,missing⟩))
  · intro a b good
    constructor
    · intro oldEdge oldOut
      apply Classical.byContradiction
      intro absent
      have rule : (forthPremises costMode new b oldEdge,(a,b)) ∈ rules costMode old new :=
        (rules_exact costMode old new _ (a,b)).mpr ⟨good.1,Or.inl ⟨oldEdge,oldOut,rfl⟩⟩
      apply good.2
      refine Qualification.Derives.step (B := (graph costMode old new).roots)
        (R := (graph costMode old new).edges) rule ?_
      intro pair member
      obtain ⟨newEdge,newOut,label,cost,rfl⟩ :=
        (forthPremises_exact costMode new b oldEdge pair).mp member
      apply Classical.byContradiction
      intro notBad
      apply absent
      have oldBound := (oldValid.2 oldEdge ((outgoing_exact old a oldEdge).mp oldOut).1).2
      have newBound := (newValid.2 newEdge ((outgoing_exact new b newEdge).mp newOut).1).2
      exact ⟨newEdge,newOut,label,cost,(universe_exact old new _ _).mpr ⟨oldBound,newBound⟩,notBad⟩
    · intro newEdge newOut
      apply Classical.byContradiction
      intro absent
      have rule : (backPremises costMode old a newEdge,(a,b)) ∈ rules costMode old new :=
        (rules_exact costMode old new _ (a,b)).mpr ⟨good.1,Or.inr ⟨newEdge,newOut,rfl⟩⟩
      apply good.2
      refine Qualification.Derives.step (B := (graph costMode old new).roots)
        (R := (graph costMode old new).edges) rule ?_
      intro pair member
      obtain ⟨oldEdge,oldOut,label,cost,rfl⟩ :=
        (backPremises_exact costMode old a newEdge pair).mp member
      apply Classical.byContradiction
      intro notBad
      apply absent
      have oldBound := (oldValid.2 oldEdge ((outgoing_exact old a oldEdge).mp oldOut).1).2
      have newBound := (newValid.2 newEdge ((outgoing_exact new b newEdge).mp newOut).1).2
      exact ⟨oldEdge,oldOut,label,cost,(universe_exact old new _ _).mpr ⟨oldBound,newBound⟩,notBad⟩

theorem solve_iff_not_derivable (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair) :
    pair ∈ solve costMode old new ↔
      pair ∈ FiniteSystem.universe old new ∧ ¬ Derivable costMode old new pair := by
  constructor
  · intro solved
    have observed := (seed_exact old new pair.1 pair.2).mp
      ((solve_simulation costMode old new).observable pair.1 pair.2 solved)
    exact ⟨(universe_exact old new pair.1 pair.2).mpr ⟨observed.1,observed.2.1⟩,
      fun derived => derivable_not_solved costMode old new pair derived solved⟩
  · intro good
    exact solve_greatest costMode old new (Unrefuted costMode old new)
      (unrefuted_simulation costMode old new oldValid newValid) pair.1 pair.2 good

theorem derivable_iff_not_solved (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair) :
    Derivable costMode old new pair ↔
      pair ∈ FiniteSystem.universe old new ∧ pair ∉ solve costMode old new := by
  classical
  constructor
  · intro derived
    exact ⟨derivable_bounded costMode old new pair derived,
      derivable_not_solved costMode old new pair derived⟩
  · rintro ⟨bounded,absent⟩
    apply Classical.byContradiction
    intro underived
    exact absent ((solve_iff_not_derivable costMode old new oldValid newValid pair).mpr ⟨bounded,underived⟩)

theorem bad_exact (costMode : Bool) (old new : Model) (pair : Pair) :
    pair ∈ bad costMode old new ↔ Derivable costMode old new pair :=
  ExecutableClosure.close_exact (FiniteSystem.universe old new) (roots old new)
    (rules costMode old new) (roots_bounded old new) (heads_bounded costMode old new) pair

theorem solve_iff_not_bad (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair) :
    pair ∈ solve costMode old new ↔
      pair ∈ FiniteSystem.universe old new ∧ pair ∉ bad costMode old new := by
  rw [bad_exact]
  exact solve_iff_not_derivable costMode old new oldValid newValid pair

/- The production elimination solver supplies this faster enumeration of bad
   pairs; it does not enumerate all closed subsets of the pair universe. -/
def badFast (costMode : Bool) (old new : Model) : List Pair :=
  (FiniteSystem.universe old new).filter (fun pair => !(solve costMode old new).contains pair)

theorem badFast_exact (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair) :
    pair ∈ badFast costMode old new ↔ Derivable costMode old new pair := by
  simpa [badFast] using (derivable_iff_not_solved costMode old new oldValid newValid pair).symm

theorem bad_algorithms_agree (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair) :
    pair ∈ badFast costMode old new ↔ pair ∈ bad costMode old new := by
  rw [badFast_exact costMode old new oldValid newValid,bad_exact]

theorem incremental_acceptance_exact (priorMode costMode : Bool)
    (priorOld priorNew old new : Model) (oldValid : ValidInput old) (newValid : ValidInput new)
    (pair : Pair) :
    pair ∈ solve costMode old new ↔ pair ∈ FiniteSystem.universe old new ∧
      ¬ HypergraphIncremental.incremental (graph priorMode priorOld priorNew) (graph costMode old new) pair := by
  rw [HypergraphIncremental.incremental_exact]
  exact solve_iff_not_derivable costMode old new oldValid newValid pair

theorem unaffected_refutation_reused (priorMode costMode : Bool)
    (priorOld priorNew old new : Model) (pair : Pair)
    (unchanged : ¬ HypergraphIncremental.Affected
      (graph priorMode priorOld priorNew) (graph costMode old new) pair) :
    Derivable priorMode priorOld priorNew pair ↔ Derivable costMode old new pair :=
  HypergraphIncremental.unaffected_exact unchanged

theorem unaffected_acceptance_reused (priorMode costMode : Bool)
    (priorOld priorNew old new : Model)
    (priorOldValid : ValidInput priorOld) (priorNewValid : ValidInput priorNew)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair)
    (sameUniverse : pair ∈ FiniteSystem.universe priorOld priorNew ↔ pair ∈ FiniteSystem.universe old new)
    (unchanged : ¬ HypergraphIncremental.Affected
      (graph priorMode priorOld priorNew) (graph costMode old new) pair) :
    pair ∈ solve priorMode priorOld priorNew ↔ pair ∈ solve costMode old new := by
  rw [solve_iff_not_derivable priorMode priorOld priorNew priorOldValid priorNewValid,
    solve_iff_not_derivable costMode old new oldValid newValid,sameUniverse,
    unaffected_refutation_reused priorMode costMode priorOld priorNew old new pair unchanged]

/- A finite wire witness is a replayable sequence, not an assumed fixed point.
   A row can use only roots or a complete admitted hyperedge whose premises
   have appeared earlier. In particular, a cycle cannot certify itself. -/
structure WitnessRow where
  head : Pair
  premises : List Pair
  fromRoot : Bool
  deriving DecidableEq, Repr

def rowOK (costMode : Bool) (old new : Model) (known : List Pair) (row : WitnessRow) : Bool :=
  if row.fromRoot then row.premises.isEmpty && (roots old new).contains row.head
  else (rules costMode old new).contains (row.premises,row.head) &&
    row.premises.all (fun pair => known.contains pair)

def replay (costMode : Bool) (old new : Model) : List Pair → List WitnessRow → Option (List Pair)
  | known, [] => some known
  | known, row :: rest =>
      if rowOK costMode old new known row then replay costMode old new (known ++ [row.head]) rest
      else none

def verify (costMode : Bool) (old new : Model) (rows : List WitnessRow) (pair : Pair) : Bool :=
  match replay costMode old new [] rows with
  | none => false
  | some known => known.contains pair

theorem row_sound (costMode : Bool) (old new : Model) (known : List Pair) (row : WitnessRow)
    (sound : ∀ pair, pair ∈ known → Derivable costMode old new pair)
    (accepted : rowOK costMode old new known row = true) : Derivable costMode old new row.head := by
  unfold rowOK at accepted
  split at accepted
  · simp only [Bool.and_eq_true] at accepted
    exact Qualification.Derives.root (List.contains_iff_mem.mp accepted.2)
  · simp only [Bool.and_eq_true] at accepted
    obtain ⟨rule,premises⟩ := accepted
    refine Qualification.Derives.step (B := (graph costMode old new).roots)
      (R := (graph costMode old new).edges) (List.contains_iff_mem.mp rule) ?_
    intro pair present
    exact sound pair (List.contains_iff_mem.mp (List.all_eq_true.mp premises pair present))

theorem replay_sound (costMode : Bool) (old new : Model) (rows : List WitnessRow)
    (known result : List Pair) (sound : ∀ pair, pair ∈ known → Derivable costMode old new pair)
    (accepted : replay costMode old new known rows = some result) :
    ∀ pair, pair ∈ result → Derivable costMode old new pair := by
  induction rows generalizing known with
  | nil =>
      have same : known = result := Option.some.inj accepted
      exact same ▸ sound
  | cons row rest ih =>
      simp only [replay] at accepted
      split at accepted
      · rename_i admissible
        apply ih (known ++ [row.head]) ?_ accepted
        intro pair member
        rcases List.mem_append.mp member with prior | current
        · exact sound pair prior
        · have same := List.mem_singleton.mp current
          exact same ▸ row_sound costMode old new known row sound admissible
      · contradiction

theorem verify_sound (costMode : Bool) (old new : Model) (rows : List WitnessRow) (pair : Pair)
    (accepted : verify costMode old new rows pair = true) : Derivable costMode old new pair := by
  unfold verify at accepted
  cases executed : replay costMode old new [] rows with
  | none => simp [executed] at accepted
  | some result =>
      simp only [executed] at accepted
      exact replay_sound costMode old new rows [] result (by simp) executed pair
        (List.contains_iff_mem.mp accepted)

theorem verified_refutation_rejected (costMode : Bool) (old new : Model)
    (rows : List WitnessRow) (pair : Pair) (accepted : verify costMode old new rows pair = true) :
    pair ∉ solve costMode old new :=
  derivable_not_solved costMode old new pair (verify_sound costMode old new rows pair accepted)

theorem replay_append (costMode : Bool) (old new : Model) (first rest : List WitnessRow) (known : List Pair) :
    replay costMode old new known (first ++ rest) =
      (replay costMode old new known first).bind (fun middle => replay costMode old new middle rest) := by
  induction first generalizing known with
  | nil => rfl
  | cons row first ih =>
      simp only [List.cons_append,replay]
      split
      · exact ih (known ++ [row.head])
      · rfl

theorem replay_extends (costMode : Bool) (old new : Model) (rows : List WitnessRow)
    (known result : List Pair) (accepted : replay costMode old new known rows = some result) :
    ∀ pair, pair ∈ known → pair ∈ result := by
  induction rows generalizing known with
  | nil =>
      have same : known = result := Option.some.inj accepted
      exact fun pair member => same ▸ member
  | cons row rest ih =>
      simp only [replay] at accepted
      split at accepted
      · intro pair present
        exact ih (known ++ [row.head]) accepted pair (List.mem_append_left _ present)
      · contradiction

theorem replay_collect (costMode : Bool) (old new : Model) (premises : List Pair)
    (builders : ∀ pair, pair ∈ premises → ∀ known : List Pair,
      ∃ rows result, replay costMode old new known rows = some result ∧ pair ∈ result)
    (known : List Pair) :
    ∃ rows result, replay costMode old new known rows = some result ∧
      ∀ pair, pair ∈ premises → pair ∈ result := by
  induction premises generalizing known with
  | nil => exact ⟨[],known,rfl,by simp⟩
  | cons first rest ih =>
      obtain ⟨before,middle,ran,found⟩ := builders first List.mem_cons_self known
      obtain ⟨after,result,ranAfter,present⟩ :=
        ih (fun pair member => builders pair (List.mem_cons_of_mem first member)) middle
      refine ⟨before ++ after,result,?_,?_⟩
      · rw [replay_append,ran]
        exact ranAfter
      · intro pair member
        rcases List.mem_cons.mp member with same | later
        · subst pair
          exact replay_extends costMode old new after middle result ranAfter first found
        · exact present pair later

theorem derivable_has_replay (costMode : Bool) (old new : Model) (pair : Pair)
    (derived : Derivable costMode old new pair) :
    ∀ known : List Pair, ∃ rows result,
      replay costMode old new known rows = some result ∧ pair ∈ result := by
  induction derived with
  | @root head admitted =>
      intro known
      let row : WitnessRow := ⟨head,[],true⟩
      have valid : rowOK costMode old new known row = true := by
        simp only [rowOK,row,if_true,List.isEmpty_nil,Bool.true_and]
        exact List.contains_iff_mem.mpr admitted
      refine ⟨[row],known ++ [head],?_,by simp⟩
      simp only [replay,valid,if_true,row]
  | @step premises head admitted _ ih =>
      intro known
      obtain ⟨before,middle,ran,present⟩ := replay_collect costMode old new premises ih known
      let row : WitnessRow := ⟨head,premises,false⟩
      have valid : rowOK costMode old new middle row = true := by
        simp only [rowOK,row,Bool.false_eq_true,if_false,Bool.and_eq_true]
        exact ⟨List.contains_iff_mem.mpr admitted,
          List.all_eq_true.mpr (fun pair member => List.contains_iff_mem.mpr (present pair member))⟩
      refine ⟨before ++ [row],middle ++ [head],?_,by simp⟩
      rw [replay_append,ran]
      change replay costMode old new middle [row] = some (middle ++ [head])
      simp only [replay,valid,if_true,row]

theorem verify_complete (costMode : Bool) (old new : Model) (pair : Pair)
    (derived : Derivable costMode old new pair) :
    ∃ rows, verify costMode old new rows pair = true := by
  obtain ⟨rows,result,ran,present⟩ := derivable_has_replay costMode old new pair derived []
  refine ⟨rows,?_⟩
  simp only [verify,ran]
  exact List.contains_iff_mem.mpr present

theorem finite_witness_exact (costMode : Bool) (old new : Model)
    (oldValid : ValidInput old) (newValid : ValidInput new) (pair : Pair) :
    (∃ rows, verify costMode old new rows pair = true) ↔
      pair ∈ FiniteSystem.universe old new ∧ pair ∉ solve costMode old new := by
  rw [← derivable_iff_not_solved costMode old new oldValid newValid pair]
  exact ⟨fun ⟨rows,accepted⟩ => verify_sound costMode old new rows pair accepted,
    verify_complete costMode old new pair⟩

namespace Controls

def loop : Model := ⟨[0],[0],[⟨0,0,[1],0⟩]⟩
def dead : Model := ⟨[0],[0],[]⟩
def dear : Model := ⟨[0],[0],[⟨0,0,[2],0⟩]⟩
def oldChain : Model := ⟨[0,1],[0,0],[⟨0,0,[1],1⟩]⟩
def newChain : Model := ⟨[0,2],[0,0],[⟨0,0,[1],1⟩]⟩
def branching : Model := ⟨[0,1,2],[0,0,0],[⟨0,0,[1],1⟩,⟨0,0,[1],2⟩]⟩

theorem closed_cycle_does_not_refute :
    roots loop loop = [] ∧ bad false loop loop = [] ∧ solve false loop loop = [(0,0)] := by decide

theorem empty_matching_set_refutes :
    ([],(0,0)) ∈ rules false loop dead ∧ bad false loop dead = [(0,0)] ∧
      verify false loop dead [⟨(0,0),[],false⟩] (0,0) = true := by decide

theorem reverse_direction_is_required :
    ([],(0,0)) ∈ rules false dead loop ∧ solve false dead loop = [] := by decide

theorem cost_certificate_is_separate_from_behavior :
    solve false loop dear = [(0,0)] ∧ solve true loop dear = [] ∧
      verify true loop dear [⟨(0,0),[],false⟩] (0,0) = true := by decide

theorem observation_failure_propagates :
    verify false oldChain newChain
      [⟨(1,1),[],true⟩,⟨(0,0),[(1,1)],false⟩] (0,0) = true ∧
      (0,0) ∈ badFast false oldChain newChain := by decide

theorem owner_failure_is_a_root :
    (0,0) ∈ roots loop {loop with owners := [1]} := by decide

theorem cyclic_claim_is_rejected :
    verify false loop loop [⟨(0,0),[(0,0)],false⟩] (0,0) = false := by decide

theorem forged_root_is_rejected :
    verify false loop loop [⟨(0,0),[],true⟩] (0,0) = false := by decide

theorem all_matching_successors_are_required :
    forthPremises false branching 0 ⟨0,0,[1],1⟩ = [(1,1),(1,2)] ∧
    rowOK false oldChain branching [(1,2)] ⟨(0,0),[(1,1),(1,2)],false⟩ = false ∧
    rowOK false oldChain branching [(1,1),(1,2)] ⟨(0,0),[(1,1),(1,2)],false⟩ = true ∧
    rowOK false oldChain branching [(1,1),(1,2)] ⟨(0,0),[],false⟩ = false := by decide

theorem append_matching_edge_can_restore_acceptance :
    dead.edges ++ loop.edges = loop.edges ∧
      accepts false loop dead 0 0 = false ∧ accepts false loop loop 0 0 = true := by decide

theorem matching_arrival_invalidates_old_refutation :
    HypergraphIncremental.Affected (graph false loop dead) (graph false loop loop) (0,0) := by
  apply HypergraphIncremental.Affected.edge (ps := [])
  change ¬ (([],(0,0)) ∈ rules false loop dead ↔ ([],(0,0)) ∈ rules false loop loop)
  decide

def invalidEndpoint : Model := ⟨[0],[0],[⟨0,0,[1],1⟩]⟩

theorem target_validity_is_necessary :
    validInput invalidEndpoint = false ∧ solve false invalidEndpoint invalidEndpoint = [] ∧
      bad false invalidEndpoint invalidEndpoint = [] := by decide

end Controls

end SystemRefutation
