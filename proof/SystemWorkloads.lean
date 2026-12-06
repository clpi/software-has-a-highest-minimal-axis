import FiniteSystem

namespace SystemWorkloads

open SystemSemantics

structure Execution where
  state : Nat
  cost : List Nat
  deriving DecidableEq, Repr

structure Result where
  executions : List Execution
  profile : List Nat
  inspectedEdges : Nat
  transitions : Nat
  deriving DecidableEq, Repr

structure Work where
  executions : List Execution
  enabled : Bool
  inspectedEdges : Nat
  transitions : Nat
  deriving DecidableEq, Repr

def matching (model : FiniteSystem.Model) (state label : Nat) : List FiniteSystem.Edge :=
  model.edges.filter (fun edge => decide (edge.source = state) && decide (edge.label = label))

def branch (modes : List Accumulation) (model : FiniteSystem.Model) (label : Nat)
    (execution : Execution) : List Execution :=
  (matching model execution.state label).map (fun edge =>
    ⟨edge.target,(listMixed modes).compose execution.cost edge.cost⟩)

def branches (modes : List Accumulation) (model : FiniteSystem.Model) (label : Nat)
    (executions : List Execution) : List (List Execution) :=
  executions.map (branch modes model label)

def extend (modes : List Accumulation) (model : FiniteSystem.Model) (label : Nat)
    (executions : List Execution) : List Execution :=
  (branches modes model label executions).flatten

def allEnabled (modes : List Accumulation) (model : FiniteSystem.Model) (label : Nat)
    (executions : List Execution) : Bool :=
  (branches modes model label executions).all (fun choices => !choices.isEmpty)

def walk (modes : List Accumulation) (model : FiniteSystem.Model) :
    List Nat → List Execution → Work
  | [], executions => ⟨executions,true,0,0⟩
  | label :: labels, executions =>
    let options := branches modes model label executions
    let next := options.flatten
    let tail := walk modes model labels next
    ⟨tail.executions,options.all (fun choices => !choices.isEmpty) && tail.enabled,
      executions.length * model.edges.length + tail.inspectedEdges,
      next.length + tail.transitions⟩

def envelope (width : Nat) : List Execution → List Nat
  | [] => List.replicate width 0
  | execution :: rest => listPeak.compose execution.cost (envelope width rest)

def evaluate (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) : Option Result :=
  let work := walk modes model labels [⟨initial,[]⟩]
  if work.enabled then
    some ⟨work.executions,envelope modes.length work.executions,
      work.inspectedEdges,work.transitions⟩
  else none

theorem execution_eq (left right : Execution)
    (state : left.state = right.state) (cost : left.cost = right.cost) : left = right := by
  cases left
  cases right
  cases state
  cases cost
  rfl

theorem matching_exact (model : FiniteSystem.Model) (state label : Nat)
    (edge : FiniteSystem.Edge) : edge ∈ matching model state label ↔
      edge ∈ model.edges ∧ edge.source = state ∧ edge.label = label := by
  simp [matching, and_assoc]

theorem branch_exact (modes : List Accumulation) (model : FiniteSystem.Model) (label : Nat)
    (source target : Execution) : target ∈ branch modes model label source ↔
      ∃ edge, edge ∈ matching model source.state label ∧ target.state = edge.target ∧
        target.cost = (listMixed modes).compose source.cost edge.cost := by
  constructor
  · intro member
    obtain ⟨edge,present,same⟩ := List.mem_map.mp member
    subst target
    exact ⟨edge,present,rfl,rfl⟩
  · intro ⟨edge,present,state,cost⟩
    apply List.mem_map.mpr
    exact ⟨edge,present,execution_eq _ _ state.symm cost.symm⟩

theorem extend_exact (modes : List Accumulation) (model : FiniteSystem.Model) (label : Nat)
    (executions : List Execution) (target : Execution) :
    target ∈ extend modes model label executions ↔
      ∃ source, source ∈ executions ∧ target ∈ branch modes model label source := by
  constructor
  · intro member
    obtain ⟨choices,present,hit⟩ := List.mem_flatten.mp member
    obtain ⟨source,sourcePresent,same⟩ := List.mem_map.mp present
    subst choices
    exact ⟨source,sourcePresent,hit⟩
  · intro ⟨source,present,hit⟩
    exact List.mem_flatten.mpr ⟨branch modes model label source,
      List.mem_map.mpr ⟨source,present,rfl⟩,hit⟩

theorem branch_nonempty (modes : List Accumulation) (model : FiniteSystem.Model) (label : Nat)
    (source : Execution) : (branch modes model label source).isEmpty = false ↔
      ∃ edge, edge ∈ matching model source.state label := by
  rw [List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · intro ⟨target,member⟩
    obtain ⟨edge,present,_,_⟩ := (branch_exact modes model label source target).mp member
    exact ⟨edge,present⟩
  · intro ⟨edge,present⟩
    exact ⟨⟨edge.target,(listMixed modes).compose source.cost edge.cost⟩,
      (branch_exact modes model label source _).mpr ⟨edge,present,rfl,rfl⟩⟩

theorem allEnabled_exact (modes : List Accumulation) (model : FiniteSystem.Model) (label : Nat)
    (executions : List Execution) : allEnabled modes model label executions = true ↔
      ∀ source, source ∈ executions → ∃ edge, edge ∈ matching model source.state label := by
  simp only [allEnabled, branches, List.all_map, List.all_eq_true, Function.comp_apply,
    Bool.not_eq_true', branch_nonempty]

theorem matching_step (model : FiniteSystem.Model) (state label : Nat)
    (cost : List Nat) (target : Nat) :
    (FiniteSystem.machine model).step state label cost target ↔
      ∃ edge, edge ∈ matching model state label ∧ edge.cost = cost ∧ edge.target = target := by
  simp [FiniteSystem.machine, matching_exact, and_assoc]

theorem matching_enabled (model : FiniteSystem.Model) (state label : Nat) :
    Enabled (FiniteSystem.machine model) state label ↔
      ∃ edge, edge ∈ matching model state label := by
  constructor
  · intro ⟨cost,target,step⟩
    obtain ⟨edge,present,_,_⟩ := (matching_step model state label cost target).mp step
    exact ⟨edge,present⟩
  · intro ⟨edge,present⟩
    exact ⟨edge.cost,edge.target,(matching_step model state label _ _).mpr ⟨edge,present,rfl,rfl⟩⟩

theorem path_nil_exact (resource : Resource (List Nat)) (model : FiniteSystem.Model)
    (source target : Nat) (cost : List Nat) :
    Path resource (FiniteSystem.machine model) source [] cost target ↔
      cost = resource.zero ∧ target = source := by
  constructor
  · intro path
    cases path
    exact ⟨rfl,rfl⟩
  · intro ⟨zero,same⟩
    subst cost
    subst target
    exact .nil source

theorem path_cons_exact (resource : Resource (List Nat)) (model : FiniteSystem.Model)
    (source target label : Nat) (labels : List Nat) (cost : List Nat) :
    Path resource (FiniteSystem.machine model) source (label :: labels) cost target ↔
      ∃ first middle rest, (FiniteSystem.machine model).step source label first middle ∧
        Path resource (FiniteSystem.machine model) middle labels rest target ∧
        cost = resource.compose first rest := by
  constructor
  · intro path
    cases path with
    | cons edge tail => exact ⟨_,_,_,edge,tail,rfl⟩
  · intro ⟨first,middle,rest,edge,tail,same⟩
    subst cost
    exact .cons edge tail

def Follows (modes : List Accumulation) (model : FiniteSystem.Model)
    (executions : List Execution) (labels : List Nat) (target : Execution) : Prop :=
  ∃ source, source ∈ executions ∧ ∃ suffix,
    Path (listMixed modes) (FiniteSystem.machine model) source.state labels suffix target.state ∧
      target.cost = (listMixed modes).compose source.cost suffix

theorem follows_nil (modes : List Accumulation) (model : FiniteSystem.Model)
    (executions : List Execution) (target : Execution) :
    Follows modes model executions [] target ↔ target ∈ executions := by
  constructor
  · intro ⟨source,present,suffix,path,cost⟩
    obtain ⟨zero,state⟩ := (path_nil_exact _ model _ _ _).mp path
    have sameCost : target.cost = source.cost := by
      simpa only [zero,(listMixed modes).compose_zero] using cost
    have same := execution_eq target source state sameCost
    simpa only [same] using present
  · intro present
    exact ⟨target,present,(listMixed modes).zero,.nil target.state,
      ((listMixed modes).compose_zero target.cost).symm⟩

theorem follows_cons (modes : List Accumulation) (model : FiniteSystem.Model)
    (executions : List Execution) (label : Nat) (labels : List Nat) (target : Execution) :
    Follows modes model executions (label :: labels) target ↔
      Follows modes model (extend modes model label executions) labels target := by
  constructor
  · intro ⟨source,present,suffix,path,total⟩
    obtain ⟨first,middle,rest,step,tail,cost⟩ := (path_cons_exact _ model _ _ _ _ _).mp path
    obtain ⟨edge,edgePresent,edgeCost,edgeTarget⟩ := (matching_step model _ _ _ _).mp step
    let next : Execution := ⟨middle,(listMixed modes).compose source.cost first⟩
    refine ⟨next,(extend_exact modes model label executions next).mpr ⟨source,present,?_⟩,
      rest,tail,?_⟩
    · apply (branch_exact modes model label source next).mpr
      exact ⟨edge,edgePresent,edgeTarget.symm,congrArg ((listMixed modes).compose source.cost) edgeCost.symm⟩
    · change target.cost = (listMixed modes).compose
        ((listMixed modes).compose source.cost first) rest
      rw [(listMixed modes).compose_assoc]
      simpa only [cost] using total
  · intro ⟨next,present,rest,tail,total⟩
    obtain ⟨source,sourcePresent,branchPresent⟩ := (extend_exact modes model label executions next).mp present
    obtain ⟨edge,edgePresent,nextState,nextCost⟩ :=
      (branch_exact modes model label source next).mp branchPresent
    have step := (matching_step model source.state label edge.cost next.state).mpr
      ⟨edge,edgePresent,rfl,nextState.symm⟩
    refine ⟨source,sourcePresent,(listMixed modes).compose edge.cost rest,.cons step tail,?_⟩
    rw [← (listMixed modes).compose_assoc]
    simpa only [nextCost] using total

theorem walk_paths_exact (modes : List Accumulation) (model : FiniteSystem.Model)
    (labels : List Nat) (executions : List Execution) (target : Execution) :
    target ∈ (walk modes model labels executions).executions ↔
      Follows modes model executions labels target := by
  induction labels generalizing executions with
  | nil => exact (follows_nil modes model executions target).symm
  | cons label labels ih =>
    change target ∈ (walk modes model labels (extend modes model label executions)).executions ↔ _
    rw [ih]
    exact (follows_cons modes model executions label labels target).symm

theorem initial_paths_exact (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) (target : Execution) :
    target ∈ (walk modes model labels [⟨initial,[]⟩]).executions ↔
      Path (listMixed modes) (FiniteSystem.machine model) initial labels target.cost target.state := by
  rw [walk_paths_exact]
  constructor
  · intro ⟨source,present,suffix,path,cost⟩
    have same : source = ⟨initial,[]⟩ := List.mem_singleton.mp present
    subst source
    have sameCost : target.cost = suffix := by
      simpa only [(listMixed modes).zero_compose] using cost
    simpa only [sameCost] using path
  · intro path
    exact ⟨⟨initial,[]⟩,by simp,target.cost,path,
      ((listMixed modes).zero_compose target.cost).symm⟩

def UniformlyEnabled (model : FiniteSystem.Model) : Nat → List Nat → Prop
  | _, [] => True
  | state, label :: labels =>
    Enabled (FiniteSystem.machine model) state label ∧
      ∀ cost target, (FiniteSystem.machine model).step state label cost target →
        UniformlyEnabled model target labels

theorem uniform_cons (model : FiniteSystem.Model) (state label : Nat) (labels : List Nat) :
    UniformlyEnabled model state (label :: labels) ↔
      (∃ edge, edge ∈ matching model state label) ∧
        ∀ edge, edge ∈ matching model state label → UniformlyEnabled model edge.target labels := by
  constructor
  · intro enabled
    refine ⟨(matching_enabled model state label).mp enabled.1,?_⟩
    intro edge present
    exact enabled.2 edge.cost edge.target
      ((matching_step model state label _ _).mpr ⟨edge,present,rfl,rfl⟩)
  · intro enabled
    refine ⟨(matching_enabled model state label).mpr enabled.1,?_⟩
    intro cost target step
    obtain ⟨edge,present,_,same⟩ := (matching_step model state label cost target).mp step
    simpa only [same] using enabled.2 edge present

theorem uniform_frontier (modes : List Accumulation) (model : FiniteSystem.Model)
    (executions : List Execution) (label : Nat) (labels : List Nat) :
    (∀ source, source ∈ executions → UniformlyEnabled model source.state (label :: labels)) ↔
      allEnabled modes model label executions = true ∧
        ∀ target, target ∈ extend modes model label executions →
          UniformlyEnabled model target.state labels := by
  constructor
  · intro enabled
    constructor
    · apply (allEnabled_exact modes model label executions).mpr
      intro source present
      exact ((uniform_cons model source.state label labels).mp (enabled source present)).1
    · intro target present
      obtain ⟨source,sourcePresent,branchPresent⟩ := (extend_exact modes model label executions target).mp present
      obtain ⟨edge,edgePresent,same,_⟩ := (branch_exact modes model label source target).mp branchPresent
      have tail := ((uniform_cons model source.state label labels).mp
        (enabled source sourcePresent)).2 edge edgePresent
      simpa only [same] using tail
  · intro enabled source sourcePresent
    apply (uniform_cons model source.state label labels).mpr
    refine ⟨(allEnabled_exact modes model label executions).mp enabled.1 source sourcePresent,?_⟩
    intro edge edgePresent
    let target : Execution := ⟨edge.target,(listMixed modes).compose source.cost edge.cost⟩
    have targetPresent := (extend_exact modes model label executions target).mpr
      ⟨source,sourcePresent,(branch_exact modes model label source target).mpr
        ⟨edge,edgePresent,rfl,rfl⟩⟩
    exact enabled.2 target targetPresent

theorem walk_enabled_exact (modes : List Accumulation) (model : FiniteSystem.Model)
    (labels : List Nat) (executions : List Execution) :
    (walk modes model labels executions).enabled = true ↔
      ∀ source, source ∈ executions → UniformlyEnabled model source.state labels := by
  induction labels generalizing executions with
  | nil => simp [walk, UniformlyEnabled]
  | cons label labels ih =>
    change (allEnabled modes model label executions &&
      (walk modes model labels (extend modes model label executions)).enabled) = true ↔ _
    rw [Bool.and_eq_true,ih]
    exact (uniform_frontier modes model executions label labels).symm

theorem uniform_path_exists (modes : List Accumulation) (model : FiniteSystem.Model)
    (labels : List Nat) (state : Nat) (enabled : UniformlyEnabled model state labels) :
    ∃ cost target, Path (listMixed modes) (FiniteSystem.machine model) state labels cost target := by
  induction labels generalizing state with
  | nil => exact ⟨[],state,.nil state⟩
  | cons label labels ih =>
    obtain ⟨cost,middle,edge⟩ := enabled.1
    obtain ⟨rest,target,tail⟩ := ih middle (enabled.2 cost middle edge)
    exact ⟨(listMixed modes).compose cost rest,target,.cons edge tail⟩

theorem evaluate_fields (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) (result : Result)
    (checked : evaluate modes model initial labels = some result) :
    (walk modes model labels [⟨initial,[]⟩]).enabled = true ∧
      result.executions = (walk modes model labels [⟨initial,[]⟩]).executions ∧
      result.profile = envelope modes.length result.executions ∧
      result.inspectedEdges = (walk modes model labels [⟨initial,[]⟩]).inspectedEdges ∧
      result.transitions = (walk modes model labels [⟨initial,[]⟩]).transitions := by
  unfold evaluate at checked
  dsimp only at checked
  split at checked
  · rename_i enabled
    have same := Option.some.inj checked
    subst result
    exact ⟨enabled,rfl,rfl,rfl,rfl⟩
  · contradiction

theorem evaluate_enabled (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) :
    (∃ result, evaluate modes model initial labels = some result) ↔
      UniformlyEnabled model initial labels := by
  constructor
  · intro ⟨result,checked⟩
    have enabled := (evaluate_fields modes model initial labels result checked).1
    exact (walk_enabled_exact modes model labels [⟨initial,[]⟩]).mp enabled
      ⟨initial,[]⟩ (by simp)
  · intro enabled
    have all : (walk modes model labels [⟨initial,[]⟩]).enabled = true := by
      apply (walk_enabled_exact modes model labels [⟨initial,[]⟩]).mpr
      intro source present
      have same := List.mem_singleton.mp present
      subst source
      exact enabled
    unfold evaluate
    simp only [all,if_true]
    exact ⟨_,rfl⟩

theorem evaluate_paths (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) (result : Result)
    (checked : evaluate modes model initial labels = some result) (target : Execution) :
    target ∈ result.executions ↔
      Path (listMixed modes) (FiniteSystem.machine model) initial labels target.cost target.state := by
  rw [(evaluate_fields modes model initial labels result checked).2.1]
  exact initial_paths_exact modes model initial labels target

theorem evaluate_nonempty (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) (result : Result)
    (checked : evaluate modes model initial labels = some result) : result.executions ≠ [] := by
  have enabled := (evaluate_enabled modes model initial labels).mp ⟨result,checked⟩
  obtain ⟨cost,target,path⟩ := uniform_path_exists modes model labels initial enabled
  have member : (⟨target,cost⟩ : Execution) ∈ result.executions :=
    (evaluate_paths modes model initial labels result checked _).mpr path
  intro empty
  rw [empty] at member
  exact List.not_mem_nil member

theorem peak_coordinate (left right : List Nat) (index : Nat) :
    ListCost.read (listPeak.compose left right) index =
      max (ListCost.read left index) (ListCost.read right index) := by
  exact ListCost.read_combine Nat.max (fun a => Nat.max_eq_right (Nat.zero_le a))
    (fun a => Nat.max_eq_left (Nat.zero_le a)) left right index

theorem zero_coordinate (width index : Nat) : ListCost.read (List.replicate width 0) index = 0 := by
  simp only [ListCost.read,List.getElem?_replicate]
  split <;> rfl

theorem envelope_upper (width : Nat) (executions : List Execution) (execution : Execution)
    (member : execution ∈ executions) : ListCost.LE execution.cost (envelope width executions) := by
  induction executions with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest ih =>
    intro index
    rw [envelope,peak_coordinate]
    rcases List.mem_cons.mp member with same | present
    · subst execution
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih present index) (Nat.le_max_right _ _)

theorem envelope_least (width : Nat) (executions : List Execution) (budget : List Nat)
    (bounded : ∀ execution, execution ∈ executions → ListCost.LE execution.cost budget) :
    ListCost.LE (envelope width executions) budget := by
  induction executions with
  | nil =>
    intro index
    rw [envelope,zero_coordinate]
    exact Nat.zero_le _
  | cons first rest ih =>
    have head := bounded first (by simp)
    have tail := ih (fun execution present => bounded execution (List.mem_cons_of_mem first present))
    intro index
    rw [envelope,peak_coordinate]
    exact Nat.max_le_of_le_of_le (head index) (tail index)

theorem envelope_attained (width : Nat) (executions : List Execution)
    (nonempty : executions ≠ []) (index : Nat) :
    ∃ execution, execution ∈ executions ∧
      ListCost.read (envelope width executions) index = ListCost.read execution.cost index := by
  induction executions with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest ih =>
    by_cases empty : rest = []
    · subst rest
      exact ⟨first,by simp,by simp [envelope,peak_coordinate,zero_coordinate]⟩
    · obtain ⟨tail,present,attains⟩ := ih empty
      by_cases higher : ListCost.read first.cost index ≤ ListCost.read (envelope width rest) index
      · exact ⟨tail,List.mem_cons_of_mem first present,by
          rw [envelope,peak_coordinate,Nat.max_eq_right higher,attains]⟩
      · have lower : ListCost.read (envelope width rest) index ≤ ListCost.read first.cost index := by omega
        exact ⟨first,by simp,by rw [envelope,peak_coordinate,Nat.max_eq_left lower]⟩

theorem evaluate_profile_upper (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) (result : Result)
    (checked : evaluate modes model initial labels = some result) (execution : Execution)
    (member : execution ∈ result.executions) : ListCost.LE execution.cost result.profile := by
  rw [(evaluate_fields modes model initial labels result checked).2.2.1]
  exact envelope_upper modes.length result.executions execution member

theorem evaluate_profile_attained (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) (result : Result)
    (checked : evaluate modes model initial labels = some result) (index : Nat) :
    ∃ execution, execution ∈ result.executions ∧
      ListCost.read result.profile index = ListCost.read execution.cost index := by
  rw [(evaluate_fields modes model initial labels result checked).2.2.1]
  exact envelope_attained modes.length result.executions
    (evaluate_nonempty modes model initial labels result checked) index

theorem uniform_improves (resource : Resource (List Nat)) (old new : FiniteSystem.Model)
    (related : Nat → Nat → Prop)
    (certificate : Improves resource (FiniteSystem.machine old) (FiniteSystem.machine new) related)
    (labels : List Nat) (a b : Nat) (member : related a b) :
    UniformlyEnabled old a labels ↔ UniformlyEnabled new b labels := by
  induction labels generalizing a b with
  | nil => exact Iff.rfl
  | cons label labels ih =>
    constructor
    · intro enabled
      refine ⟨(enabled_exact resource _ _ related certificate a b member label).mp enabled.1,?_⟩
      intro newCost target edge
      obtain ⟨oldCost,oldTarget,oldEdge,nextRelated,_⟩ :=
        certificate.back a b member label newCost target edge
      exact (ih oldTarget target nextRelated).mp (enabled.2 oldCost oldTarget oldEdge)
    · intro enabled
      refine ⟨(enabled_exact resource _ _ related certificate a b member label).mpr enabled.1,?_⟩
      intro oldCost target edge
      obtain ⟨newCost,newTarget,newEdge,nextRelated,_⟩ :=
        certificate.forth a b member label oldCost target edge
      exact (ih target newTarget nextRelated).mpr (enabled.2 newCost newTarget newEdge)

theorem behavior_workloads_exact (modes : List Accumulation) (old new : FiniteSystem.Model)
    (a b : Nat) (accepted : FiniteSystem.accepts false old new a b = true) (labels : List Nat) :
    (∃ result, evaluate modes old a labels = some result) ↔
      ∃ result, evaluate modes new b labels = some result := by
  rw [evaluate_enabled,evaluate_enabled]
  exact uniform_improves (listMixed modes).ignoreCosts old new _
    (FiniteSystem.solve_behavior old new (listMixed modes)) labels a b
    (List.contains_iff_mem.mp accepted)

theorem evaluate_budget_exact (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) (result : Result)
    (checked : evaluate modes model initial labels = some result) (budget : List Nat) :
    ListCost.LE result.profile budget ↔
      ∀ cost target, Path (listMixed modes) (FiniteSystem.machine model) initial labels cost target →
        ListCost.LE cost budget := by
  constructor
  · intro bounded cost target path
    have member := (evaluate_paths modes model initial labels result checked ⟨target,cost⟩).mpr path
    exact ListCost.le_trans _ _ _ (evaluate_profile_upper modes model initial labels result checked _ member) bounded
  · intro bounded
    rw [(evaluate_fields modes model initial labels result checked).2.2.1]
    apply envelope_least
    intro execution member
    exact bounded execution.cost execution.state
      ((evaluate_paths modes model initial labels result checked execution).mp member)

theorem improvement_profile (modes : List Accumulation) (old new : FiniteSystem.Model)
    (a b : Nat) (accepted : FiniteSystem.accepts true old new a b = true)
    (labels : List Nat) (oldResult newResult : Result)
    (oldChecked : evaluate modes old a labels = some oldResult)
    (newChecked : evaluate modes new b labels = some newResult) :
    ListCost.LE newResult.profile oldResult.profile := by
  apply (evaluate_budget_exact modes new b labels newResult newChecked oldResult.profile).mpr
  intro cost target path
  obtain ⟨oldCost,oldTarget,oldPath,_,bound⟩ :=
    FiniteSystem.accepted_path_back old new (listMixed modes) (fun _ _ h => h) a b accepted path
  have member := (evaluate_paths modes old a labels oldResult oldChecked ⟨oldTarget,oldCost⟩).mpr oldPath
  exact ListCost.le_trans _ _ _ bound
    (evaluate_profile_upper modes old a labels oldResult oldChecked _ member)

theorem peak_width (left right : List Nat) :
    (listPeak.compose left right).length = max left.length right.length := by
  change (ListCost.combine Nat.max left right).length = _
  induction left generalizing right with
  | nil => simp [ListCost.combine]
  | cons first rest ih =>
    cases right with
    | nil => simp [ListCost.combine]
    | cons next tail => simp [ListCost.combine,ih]

theorem envelope_width (width : Nat) (executions : List Execution)
    (bounded : ∀ execution, execution ∈ executions → execution.cost.length ≤ width) :
    (envelope width executions).length = width := by
  induction executions with
  | nil => simp [envelope]
  | cons first rest ih =>
    have head := bounded first (by simp)
    have tail := ih (fun execution present => bounded execution (List.mem_cons_of_mem first present))
    rw [envelope,peak_width,tail,Nat.max_eq_right head]

theorem extend_width (modes : List Accumulation) (model : FiniteSystem.Model) (label width : Nat)
    (executions : List Execution)
    (edgeBound : ∀ edge, edge ∈ model.edges → edge.cost.length ≤ width)
    (startBound : ∀ execution, execution ∈ executions → execution.cost.length ≤ width) :
    ∀ execution, execution ∈ extend modes model label executions → execution.cost.length ≤ width := by
  intro target present
  obtain ⟨source,sourcePresent,branchPresent⟩ := (extend_exact modes model label executions target).mp present
  obtain ⟨edge,edgePresent,_,cost⟩ := (branch_exact modes model label source target).mp branchPresent
  rw [cost,mixed_width]
  exact Nat.max_le_of_le_of_le (startBound source sourcePresent)
    (edgeBound edge ((matching_exact model source.state label edge).mp edgePresent).1)

theorem walk_width (modes : List Accumulation) (model : FiniteSystem.Model) (labels : List Nat)
    (width : Nat) (executions : List Execution)
    (edgeBound : ∀ edge, edge ∈ model.edges → edge.cost.length ≤ width)
    (startBound : ∀ execution, execution ∈ executions → execution.cost.length ≤ width) :
    ∀ execution, execution ∈ (walk modes model labels executions).executions → execution.cost.length ≤ width := by
  induction labels generalizing executions with
  | nil => exact startBound
  | cons label labels ih =>
    exact ih (extend modes model label executions)
      (extend_width modes model label width executions edgeBound startBound)

theorem evaluate_width (modes : List Accumulation) (model : FiniteSystem.Model)
    (initial : Nat) (labels : List Nat) (result : Result)
    (checked : evaluate modes model initial labels = some result)
    (edgeBound : ∀ edge, edge ∈ model.edges → edge.cost.length ≤ modes.length) :
    result.profile.length = modes.length := by
  have fields := evaluate_fields modes model initial labels result checked
  rw [fields.2.2.1]
  apply envelope_width
  rw [fields.2.1]
  apply walk_width modes model labels modes.length [⟨initial,[]⟩] edgeBound
  intro execution present
  have same := List.mem_singleton.mp present
  subst execution
  exact Nat.zero_le _

theorem branch_length_bound (modes : List Accumulation) (model : FiniteSystem.Model)
    (label : Nat) (execution : Execution) :
    (branch modes model label execution).length ≤ model.edges.length := by
  simp only [branch,List.length_map]
  exact List.length_filter_le _ _

theorem extend_length_bound (modes : List Accumulation) (model : FiniteSystem.Model)
    (label : Nat) (executions : List Execution) :
    (extend modes model label executions).length ≤ executions.length * model.edges.length := by
  induction executions with
  | nil => simp [extend,branches]
  | cons first rest ih =>
    have head := branch_length_bound modes model label first
    change ((branch modes model label first) ++ extend modes model label rest).length ≤ _
    simp only [List.length_append,List.length_cons,Nat.succ_mul]
    have bound := Nat.add_le_add head ih
    simpa only [Nat.add_comm] using bound

theorem walk_execution_bound (modes : List Accumulation) (model : FiniteSystem.Model)
    (labels : List Nat) (executions : List Execution) :
    (walk modes model labels executions).executions.length ≤
      executions.length * model.edges.length ^ labels.length := by
  induction labels generalizing executions with
  | nil => simp [walk]
  | cons label labels ih =>
    have tail := ih (extend modes model label executions)
    have step := extend_length_bound modes model label executions
    have bound := Nat.le_trans tail (Nat.mul_le_mul_right (model.edges.length ^ labels.length) step)
    simpa only [walk,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm model.edges.length]
      using bound

def treeWork (edges : Nat) : Nat → Nat
  | 0 => 0
  | depth + 1 => edges + edges * treeWork edges depth

theorem walk_inspection_bound (modes : List Accumulation) (model : FiniteSystem.Model)
    (labels : List Nat) (executions : List Execution) :
    (walk modes model labels executions).inspectedEdges ≤
      executions.length * treeWork model.edges.length labels.length := by
  induction labels generalizing executions with
  | nil => simp [walk,treeWork]
  | cons label labels ih =>
    have tail := ih (extend modes model label executions)
    have step := extend_length_bound modes model label executions
    have bound := Nat.le_trans tail (Nat.mul_le_mul_right (treeWork model.edges.length labels.length) step)
    have total := Nat.add_le_add_left bound (executions.length * model.edges.length)
    simpa only [walk,List.length_cons,treeWork,Nat.mul_add,Nat.mul_assoc] using total

theorem walk_transition_bound (modes : List Accumulation) (model : FiniteSystem.Model)
    (labels : List Nat) (executions : List Execution) :
    (walk modes model labels executions).transitions ≤
      executions.length * treeWork model.edges.length labels.length := by
  induction labels generalizing executions with
  | nil => simp [walk,treeWork]
  | cons label labels ih =>
    have tail := ih (extend modes model label executions)
    have step := extend_length_bound modes model label executions
    have bound := Nat.le_trans tail (Nat.mul_le_mul_right (treeWork model.edges.length labels.length) step)
    have total := Nat.add_le_add step bound
    simpa only [walk,List.length_cons,treeWork,Nat.mul_add,Nat.mul_assoc] using total

end SystemWorkloads
