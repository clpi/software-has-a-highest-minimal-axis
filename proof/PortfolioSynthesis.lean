import CapabilityPortfolio

namespace PortfolioSynthesis

open CapabilityPortfolio ParetoComposition ParetoCircuit

/- A faithful lowering after complete witness enumeration. It works for both
   additive and peak resources because aggregation happens before pruning.
   Each numeric identity decodes to an actual Plan, not a coordinate mixture.
   This reference lowering intentionally retains the exponential enumeration
   cost. Compact additive factor graphs are a separate optimization boundary. -/

def row (peaks : List Bool) (request : Request) (id : Nat) (plan : Plan) : Entry :=
  ⟨id,[],mixedProfile peaks request plan⟩

def encode (peaks : List Bool) (request : Request) : Nat → List Plan → List Entry
  | _, [] => []
  | first, plan :: rest => row peaks request first plan :: encode peaks request (first + 1) rest

def rows (peaks : List Bool) (request : Request) (catalogue : List Offer) : List Entry :=
  encode peaks request 0 (feasibleMixed peaks request catalogue)

def compile (peaks : List Bool) (request : Request) (catalogue : List Offer) : Program :=
  ⟨request.dimensions,[.leaf (rows peaks request catalogue).length (rows peaks request catalogue)],0⟩

def recover (peaks : List Bool) (request : Request) (catalogue : List Offer) (id : Nat) : Option Plan :=
  (feasibleMixed peaks request catalogue)[id]?

def solve (peaks : List Bool) (request : Request) (catalogue : List Offer) (archive : Archive) : Result :=
  run (compile peaks request catalogue) archive

theorem encode_length (peaks : List Bool) (request : Request) (first : Nat) (plans : List Plan) :
    (encode peaks request first plans).length = plans.length := by
  induction plans generalizing first with
  | nil => rfl
  | cons plan plans ih => simp [encode,ih]

theorem encode_lookup (peaks : List Bool) (request : Request) (first : Nat)
    (plans : List Plan) (index : Nat) :
    (encode peaks request first plans)[index]? =
      (plans[index]?).map (row peaks request (first + index)) := by
  induction plans generalizing first index with
  | nil => rfl
  | cons plan plans ih =>
      cases index with
      | zero => simp [encode]
      | succ index => simpa [encode,Nat.add_assoc,Nat.add_comm 1 index] using ih (first + 1) index

theorem encode_members (peaks : List Bool) (request : Request) (first : Nat)
    (plans : List Plan) (entry : Entry) :
    entry ∈ encode peaks request first plans ↔
      ∃ index plan, plans[index]? = some plan ∧ row peaks request (first + index) plan = entry := by
  constructor
  · intro member
    obtain ⟨index,lookup⟩ := List.mem_iff_getElem?.mp member
    rw [encode_lookup] at lookup
    obtain ⟨plan,found,equal⟩ := Option.map_eq_some'.mp lookup
    exact ⟨index,plan,found,equal⟩
  · rintro ⟨index,plan,lookup,equal⟩
    apply List.mem_iff_getElem?.mpr
    exact ⟨index,by rw [encode_lookup,lookup]; exact congrArg some equal⟩

theorem encode_unique (peaks : List Bool) (request : Request) (first : Nat) (plans : List Plan) :
    IdsUnique (encode peaks request first plans) := by
  induction plans generalizing first with
  | nil => simp [IdsUnique,encode]
  | cons plan plans ih =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih (first + 1)⟩
      intro member
      obtain ⟨entry,listed,same⟩ := List.mem_map.mp member
      obtain ⟨index,other,_,identity⟩ := (encode_members peaks request (first + 1) plans entry).mp listed
      have ids := congrArg Entry.id identity
      simp only [row] at ids same
      omega

theorem encode_bounded (peaks : List Bool) (request : Request) (plans : List Plan) :
    Bounded plans.length (encode peaks request 0 plans) := by
  intro entry member
  obtain ⟨index,plan,lookup,equal⟩ := (encode_members peaks request 0 plans entry).mp member
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp lookup
  have ids := congrArg Entry.id equal
  simp only [row,Nat.zero_add] at ids
  omega

theorem project_encoded (peaks : List Bool) (request : Request) (first : Nat) (plans : List Plan) :
    projectRaw [] (encode peaks request first plans) = encode peaks request first plans := by
  induction plans generalizing first with
  | nil => rfl
  | cons plan plans ih =>
      have tail := ih (first + 1)
      change List.map (projectEntry []) (encode peaks request (first + 1) plans) = _ at tail
      simp [encode,projectRaw,projectEntry,row,tail]

theorem compiled_leaves_valid (peaks : List Bool) (request : Request) (catalogue : List Offer) :
    ParetoCircuitSemantics.LeavesValid (compile peaks request catalogue) := by
  intro node member
  have same : node = .leaf (rows peaks request catalogue).length (rows peaks request catalogue) :=
    List.mem_singleton.mp member
  subst node
  change Bounded (rows peaks request catalogue).length (rows peaks request catalogue) ∧
    IdsUnique (rows peaks request catalogue)
  simp only [rows,encode_length]
  exact ⟨encode_bounded peaks request _,encode_unique peaks request 0 _⟩

theorem exhaustive_root (peaks : List Bool) (request : Request) (catalogue : List Offer) :
    ParetoCircuitSemantics.exhaustiveRoot (compile peaks request catalogue) =
      ⟨(rows peaks request catalogue).length,rows peaks request catalogue⟩ := by rfl

theorem native_frontier_exact (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (archive : Archive) (entry : Entry) :
    entry ∈ (solve peaks request catalogue archive).frontier.entries ↔
      entry ∈ normalize request.dimensions (rows peaks request catalogue) := by
  rw [solve,ParetoCircuitSemantics.run_frontier_exact]
  change entry ∈ normalize request.dimensions
    (projectRaw [] (ParetoCircuitSemantics.exhaustiveRoot (compile peaks request catalogue)).entries) ↔ _
  rw [exhaustive_root]
  change entry ∈ normalize request.dimensions (projectRaw [] (encode peaks request 0
    (feasibleMixed peaks request catalogue))) ↔ _
  rw [project_encoded]
  rfl

theorem row_cost (peaks : List Bool) (request : Request) (id : Nat) (plan : Plan)
    (axis : Nat) (bound : axis < request.dimensions) :
    ParetoComposition.cost (row peaks request id plan) axis = mixedCost peaks request plan axis := by
  simp [ParetoComposition.cost,point,ParametricPareto.cost,row,mixedProfile,
    List.getElem?_map,List.getElem?_range bound]

theorem row_dominance (peaks : List Bool) (request : Request) (left right : Nat) (better worse : Plan) :
    ParetoComposition.dominates request.dimensions (row peaks request left better)
      (row peaks request right worse) = dominatesMixed peaks request better worse := by
  apply Bool.eq_iff_iff.mpr
  rw [ParetoComposition.dominates_exact,dominanceMixed_exact]
  have sameBoundary : (row peaks request left better).boundary = (row peaks request right worse).boundary := rfl
  simp only [sameBoundary, true_and]
  constructor
  · rintro ⟨weak,axis,bound,strict⟩
    refine ⟨?_,axis,bound,?_⟩
    · intro i hi
      simpa only [row_cost peaks request left better i hi,
        row_cost peaks request right worse i hi] using weak i hi
    · simpa only [row_cost peaks request left better axis bound,
        row_cost peaks request right worse axis bound] using strict
  · rintro ⟨weak,axis,bound,strict⟩
    refine ⟨?_,axis,bound,?_⟩
    · intro i hi
      simpa only [row_cost peaks request left better i hi,
        row_cost peaks request right worse i hi] using weak i hi
    · simpa only [row_cost peaks request left better axis bound,
        row_cost peaks request right worse axis bound] using strict

theorem lowering_exact (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (archive : Archive) (id : Nat) (plan : Plan)
    (lookup : recover peaks request catalogue id = some plan) :
    row peaks request id plan ∈ (solve peaks request catalogue archive).frontier.entries ↔
      plan ∈ frontierMixed peaks request catalogue := by
  have listed : plan ∈ feasibleMixed peaks request catalogue := List.mem_iff_getElem?.mpr ⟨id,lookup⟩
  have encoded : row peaks request id plan ∈ rows peaks request catalogue := by
    exact (encode_members peaks request 0 _ _).mpr ⟨id,plan,lookup,by simp⟩
  rw [native_frontier_exact,normalize_exact,frontierMixed_exact]
  constructor
  · rintro ⟨_,free⟩
    refine ⟨listed,?_⟩
    intro other present
    obtain ⟨index,found⟩ := List.mem_iff_getElem?.mp present
    have otherEncoded : row peaks request index other ∈ rows peaks request catalogue :=
      (encode_members peaks request 0 _ _).mpr ⟨index,other,found,by simp⟩
    simpa only [row_dominance] using free (row peaks request index other) otherEncoded
  · rintro ⟨_,free⟩
    refine ⟨encoded,?_⟩
    intro other present
    obtain ⟨index,otherPlan,found,equal⟩ := (encode_members peaks request 0 _ _).mp present
    have actual : otherPlan ∈ feasibleMixed peaks request catalogue := List.mem_iff_getElem?.mpr ⟨index,found⟩
    rw [← equal]
    simpa only [row_dominance] using free otherPlan actual

theorem native_witness (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (archive : Archive) (entry : Entry) (member : entry ∈ (solve peaks request catalogue archive).frontier.entries) :
    ∃ plan, recover peaks request catalogue entry.id = some plan ∧
      entry = row peaks request entry.id plan ∧ plan ∈ frontierMixed peaks request catalogue := by
  have full := ((normalize_exact request.dimensions (rows peaks request catalogue) entry).mp
    ((native_frontier_exact peaks request catalogue archive entry).mp member)).1
  obtain ⟨index,plan,lookup,equal⟩ := (encode_members peaks request 0 _ entry).mp full
  have identity : index = entry.id := by simpa only [row,Nat.zero_add] using congrArg Entry.id equal
  subst index
  have rowEqual : row peaks request entry.id plan = entry := by simpa using equal
  refine ⟨plan,lookup,rowEqual.symm,?_⟩
  exact (lowering_exact peaks request catalogue archive entry.id plan lookup).mp (rowEqual.symm ▸ member)

theorem selected_witness (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (archive : Archive) (preference : ParetoAspiration.Preference) (selected : ParametricPareto.Point)
    (chosen : select (compile peaks request catalogue) (solve peaks request catalogue archive) preference = some selected) :
    ∃ plan, recover peaks request catalogue selected.id = some plan ∧
      selected.profile = mixedProfile peaks request plan ∧ plan ∈ frontierMixed peaks request catalogue ∧
      Fits request.dimensions catalogue request.capabilities plan.choices ∧ withinBudgetMixed peaks request plan = true := by
  obtain ⟨entry,member,pointEqual⟩ := List.mem_map.mp (ParametricPareto.choose_correct _ _ selected chosen).1
  obtain ⟨plan,lookup,equal,front⟩ := native_witness peaks request catalogue archive entry member
  have identity : entry.id = selected.id := congrArg ParametricPareto.Point.id pointEqual
  have costs : entry.profile = selected.profile := congrArg ParametricPareto.Point.profile pointEqual
  have witness := mixed_frontier_witness peaks request catalogue plan front
  refine ⟨plan,identity ▸ lookup,?_,front,witness.2.1,witness.2.2.2⟩
  rw [← costs,equal]
  rfl

theorem every_frontier_identity_selectable (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (archive : Archive) (id : Nat) (plan : Plan)
    (lookup : recover peaks request catalogue id = some plan)
    (nondominated : plan ∈ frontierMixed peaks request catalogue) :
    select (compile peaks request catalogue) (solve peaks request catalogue archive)
      (.aspiration (ParetoAspiration.coverageParameters request.dimensions
        (point (row peaks request id plan)))) = some (point (row peaks request id plan)) := by
  have member := (lowering_exact peaks request catalogue archive id plan lookup).mpr nondominated
  have full := (ParetoCircuitSemantics.run_points_exact (compile peaks request catalogue) archive
    (point (row peaks request id plan))).mp (List.mem_map.mpr ⟨row peaks request id plan,member,rfl⟩)
  exact ParetoCircuitSemantics.every_exhaustive_frontier_identity_reachable
    (compile peaks request catalogue) archive (compiled_leaves_valid peaks request catalogue)
    (point (row peaks request id plan)) full

theorem selectable_iff_frontier (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (archive : Archive) (id : Nat) (plan : Plan)
    (lookup : recover peaks request catalogue id = some plan) :
    (∃ preference, select (compile peaks request catalogue) (solve peaks request catalogue archive)
      preference = some (point (row peaks request id plan))) ↔ plan ∈ frontierMixed peaks request catalogue := by
  constructor
  · rintro ⟨preference,chosen⟩
    obtain ⟨actual,found,_,frontier,_⟩ := selected_witness peaks request catalogue archive preference
      (point (row peaks request id plan)) chosen
    change recover peaks request catalogue id = some actual at found
    have same : actual = plan := Option.some.inj (found.symm.trans lookup)
    exact same ▸ frontier
  · intro nondominated
    exact ⟨.aspiration (ParetoAspiration.coverageParameters request.dimensions
      (point (row peaks request id plan))),
      every_frontier_identity_selectable peaks request catalogue archive id plan lookup nondominated⟩

theorem exact_new_evaluations (peaks : List Bool) (request : Request) (catalogue : List Offer) (archive : Archive) :
    (solve peaks request catalogue archive).work.evaluations =
      (EvidenceArchive.missingKeys archive.val (solve peaks request catalogue archive).requests).length :=
  ParetoCircuitWork.run_evaluations_exact _ archive

theorem repeated_zero_work (peaks : List Bool) (request : Request) (catalogue : List Offer) (archive : Archive) :
    (solve peaks request catalogue (solve peaks request catalogue archive).archive).work = {} :=
  ParetoCircuitWork.repeated_run_no_recomputation _ archive

theorem append_revisit_zero_work (peaks : List Bool) (request : Request)
    (catalogue additions : List Offer) (archive : Archive) :
    (solve peaks request catalogue
      (solve peaks request (catalogue ++ additions) (solve peaks request catalogue archive).archive).archive).work = {} := by
  have evaluations := ParetoCircuitWork.nonconsecutive_run_zero
    (compile peaks request catalogue) (compile peaks request (catalogue ++ additions)) archive
  have rest := ParetoCircuitWork.run_zero_evaluations _ _ evaluations
  cases equal : (solve peaks request catalogue
      (solve peaks request (catalogue ++ additions) (solve peaks request catalogue archive).archive).archive).work with
  | mk evals normal joins inputs =>
      change (solve peaks request catalogue
        (solve peaks request (catalogue ++ additions) (solve peaks request catalogue archive).archive).archive).work.evaluations = 0 at evaluations
      change (solve peaks request catalogue
        (solve peaks request (catalogue ++ additions) (solve peaks request catalogue archive).archive).archive).work.normalizationTests = 0 ∧
        (solve peaks request catalogue
        (solve peaks request (catalogue ++ additions) (solve peaks request catalogue archive).archive).archive).work.joinTests = 0 ∧
        (solve peaks request catalogue
        (solve peaks request (catalogue ++ additions) (solve peaks request catalogue archive).archive).archive).work.inputs = 0 at rest
      simp only [equal] at evaluations rest
      simp only [evaluations,rest.1,rest.2.1,rest.2.2]

end PortfolioSynthesis
