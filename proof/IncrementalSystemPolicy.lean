import IncrementalPolicyKeyed
import IncrementalDominance

namespace IncrementalSystemPolicy
open OptimalController AdaptiveFrontier

/- The cache retains semantic observations, never runtime evidence archives,
   clocks, receipt history, or accounting counters.  These keys guide lookup;
   IncrementalPolicy.repairBy still validates the complete local signature. -/
structure Key where
  context : OnlineSystems.Context
  referenceNode : Nat
  node : Nat
  referenceCost : List Nat
  actualCost : List Nat
  remaining : Nat
  deriving DecidableEq, Repr

def key (state : AdaptiveSystem.State) : Key :=
  ⟨state.core.context,state.core.referenceNode,state.core.node,
    state.core.referenceCost,state.core.actualCost,state.remaining⟩

abbrev Archive := IncrementalPolicy.Archive Key AdaptiveSystem.Action AdaptiveSystem.Move

structure Cache where
  policies : Archive := IncrementalPolicy.Archive.empty
  dominance : IncrementalDominance.Archive := []
  dominanceValid : IncrementalDominance.Valid dominance := by simp [IncrementalDominance.Valid]

structure PreparedResult where
  cache : Cache
  prepared : AdaptiveFrontier.Prepared
  version : Nat
  versionBounded : version < cache.policies.size
  policyWork : IncrementalPolicy.Work
  dominanceWork : IncrementalDominance.Work

def prepare (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) : PreparedResult :=
  let dimensions := state.core.context.metrics.length
  let policies := IncrementalPolicy.repairBy key (resourceModel providers) (fun _ => true)
    dimensions horizon state cache.policies
  let entries := IncrementalPolicy.encodeSamples 0 policies.values
  let comparisons := IncrementalDominance.prepare cache.dominance (List.range dimensions) entries
  {
    cache := ⟨policies.archive,comparisons.archive,
      IncrementalDominance.prepare_valid _ cache.dominanceValid _ _⟩
    prepared := {
      providers := providers,horizon := horizon,state := state,trees := policies.trees
      treesExact := IncrementalPolicy.repairBy_trees key (resourceModel providers) (fun _ => true)
        dimensions horizon state cache.policies
      table := comparisons.table
      tableExact := by
        rw [IncrementalDominance.prepare_exact _ cache.dominanceValid]
        change ParametricPareto.build (List.range dimensions)
          (IncrementalPolicy.encodeSamples 0
            (IncrementalPolicy.repairBy key (resourceModel providers) (fun _ => true)
              dimensions horizon state cache.policies).values) = _
        rw [IncrementalPolicy.repairBy_encoded]
        rfl }
    version := policies.version
    versionBounded := IncrementalPolicy.repairBy_version key (resourceModel providers) (fun _ => true)
      dimensions horizon state cache.policies
    policyWork := policies.work,dominanceWork := comparisons.work }

theorem prepare_trees_exact (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) :
    (prepare providers horizon state cache).prepared.trees =
      (AdaptiveFrontier.prepare providers horizon state).trees :=
  (prepare providers horizon state cache).prepared.treesExact

theorem prepare_table_exact (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) :
    (prepare providers horizon state cache).prepared.table =
      (AdaptiveFrontier.prepare providers horizon state).table :=
  (prepare providers horizon state cache).prepared.tableExact

theorem prepare_frontier_exact (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) :
    preparedFrontier (prepare providers horizon state cache).prepared =
      preparedFrontier (AdaptiveFrontier.prepare providers horizon state) := by
  unfold preparedFrontier
  rw [prepare_table_exact]

theorem prepare_query_exact (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) (preference : ParetoAspiration.Preference) :
    queryPrepared (prepare providers horizon state cache).prepared preference =
      queryPrepared (AdaptiveFrontier.prepare providers horizon state) preference := by
  unfold queryPrepared
  rw [prepare_table_exact]

theorem prepare_policy_accounted (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) :
    IncrementalPolicy.Accounted cache.policies (prepare providers horizon state cache).cache.policies
      (prepare providers horizon state cache).policyWork :=
  IncrementalPolicy.repairBy_accounted key (resourceModel providers) (fun _ => true)
    state.core.context.metrics.length horizon state cache.policies

theorem prepare_policy_warm (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) :
    let first := prepare providers horizon state cache
    let second := prepare providers horizon state first.cache
    second.cache.policies = first.cache.policies ∧ second.version = first.version ∧
      second.policyWork.recomputed = 0 ∧ second.policyWork.producedPolicies = 0 :=
  IncrementalPolicy.repairBy_warm key (resourceModel providers) (fun _ => true)
    state.core.context.metrics.length horizon state cache.policies

theorem prepare_dominance_warm (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) :
    let first := prepare providers horizon state cache
    (prepare providers horizon state first.cache).dominanceWork.computed = 0 := by
  let dimensions := state.core.context.metrics.length
  let policies := IncrementalPolicy.repairBy key (resourceModel providers) (fun _ => true)
    dimensions horizon state cache.policies
  let repeated := IncrementalPolicy.repairBy key (resourceModel providers) (fun _ => true)
    dimensions horizon state policies.archive
  have same : IncrementalPolicy.encodeSamples 0 repeated.values =
      IncrementalPolicy.encodeSamples 0 policies.values := by
    rw [IncrementalPolicy.repairBy_encoded,IncrementalPolicy.repairBy_encoded]
  change (IncrementalDominance.prepare
    (IncrementalDominance.prepare cache.dominance (List.range dimensions)
      (IncrementalPolicy.encodeSamples 0 policies.values)).archive
    (List.range dimensions) (IncrementalPolicy.encodeSamples 0 repeated.values)).work.computed = 0
  rw [same]
  exact IncrementalDominance.prepare_repeat_no_computations cache.dominance cache.dominanceValid _ _

theorem prepare_dominance_storage (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) :
    (prepare providers horizon state cache).cache.dominance.length =
      cache.dominance.length + (prepare providers horizon state cache).dominanceWork.computed :=
  IncrementalDominance.prepare_storage cache.dominance _ _

theorem selected_uses_current_state (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) (preference : ParetoAspiration.Preference)
    (selected : Selection)
    (accepted : selectPrepared (prepare providers horizon state cache).prepared preference = some selected) :
    selected.providers = providers ∧ selected.horizon = horizon ∧ selected.state = state := by
  have projection := selectPrepared_projection _ preference selected accepted
  exact ⟨projection.1,projection.2.1,projection.2.2.1⟩

theorem repaired_continuation_funded (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) (preference : ParetoAspiration.Preference)
    (selected continued : Selection) (outcome : AdaptiveSystem.Move)
    (chosen : selectPrepared (prepare providers horizon state cache).prepared preference = some selected)
    (advanced : continueChecked selected outcome = .ok continued) :
    ∃ action branches,
      selected.tree = Tree.step action branches ∧
      AdaptiveSystem.commit providers state action outcome = .ok continued.state ∧
      continued.state.remaining + action.route.length = state.remaining ∧
      ∃ cost, SystemSemantics.Path (SystemSemantics.listMixed state.core.context.modes)
        (FiniteSystem.machine state.core.baseline) state.core.referenceNode
        (AdaptiveSystem.moveLabels outcome) cost continued.state.core.referenceNode ∧
        continued.state.core.referenceCost =
          (SystemSemantics.listMixed state.core.context.modes).compose state.core.referenceCost cost ∧
        SystemSemantics.ListCost.LE continued.state.core.actualCost
          ((SystemSemantics.listMixed state.core.context.modes).compose state.core.referenceCost cost) := by
  have source := selected_uses_current_state providers horizon state cache preference selected chosen
  obtain ⟨_,action,branches,_,_,shape,_,_,_,_,_,_,committed⟩ :=
    continueChecked_prefix selected outcome continued advanced
  rw [source.1,source.2.2] at committed
  exact ⟨action,branches,shape,committed,
    AdaptiveSystem.commit_budget providers state continued.state action outcome committed,
    AdaptiveSystem.commit_reference providers state continued.state action outcome committed⟩

/- Scalar minimax preserves outcome correlation: terminal weights are applied
   before the adversarial maximum.  The coordinate envelope is never weighted
   to approximate the scalar problem.  Both objectives use the same archive. -/
def scalarModel (providers : List AdaptiveSystem.Candidate) (weights : List Nat) :
    Model Nat AdaptiveSystem.State AdaptiveSystem.Action AdaptiveSystem.Move where
  actions := AdaptiveSystem.actions providers
  actionsNonempty := AdaptiveSystem.actions_nonempty providers
  outcomes := AdaptiveSystem.outcomes providers
  outcomesNonempty := fun state action _ => AdaptiveSystem.outcomes_nonempty providers state action
  next := AdaptiveSystem.next providers
  cost := fun _ _ _ _ => 0
  terminal := fun _ => AdaptiveSystem.potential weights

structure ScalarPrepared where
  providers : List AdaptiveSystem.Candidate
  weights : List Nat
  horizon : Nat
  state : AdaptiveSystem.State
  samples : List (IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
  samplesExact : samples = IncrementalPolicy.fresh (scalarModel providers weights) (fun _ => true)
    1 horizon state

structure ScalarResult where
  cache : Cache
  prepared : ScalarPrepared
  version : Nat
  versionBounded : version < cache.policies.size
  policyWork : IncrementalPolicy.Work

def prepareScalar (providers : List AdaptiveSystem.Candidate) (weights : List Nat) (horizon : Nat)
    (state : AdaptiveSystem.State) (cache : Cache) : ScalarResult :=
  let policies := IncrementalPolicy.repairBy key (scalarModel providers weights) (fun _ => true)
    1 horizon state cache.policies
  {
    cache := {cache with policies := policies.archive}
    prepared := {
      providers := providers,weights := weights,horizon := horizon,state := state,samples := policies.values
      samplesExact := IncrementalPolicy.repairBy_values key (scalarModel providers weights)
        (fun _ => true) 1 horizon state cache.policies }
    version := policies.version
    versionBounded := IncrementalPolicy.repairBy_version key (scalarModel providers weights) (fun _ => true)
      1 horizon state cache.policies
    policyWork := policies.work }

def scalarScore (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move) : Nat :=
  sample.profile[0]?.getD 0

def queryScalar (prepared : ScalarPrepared) :
    Option (IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move) :=
  argmin prepared.samples scalarScore

theorem scalar_samples_exact (prepared : ScalarPrepared) :
    prepared.samples = (enumerate (scalarModel prepared.providers prepared.weights)
      prepared.horizon prepared.state).map
        (IncrementalPolicy.annotate (scalarModel prepared.providers prepared.weights) (fun _ => true)
          1 prepared.horizon prepared.state) := by
  rw [prepared.samplesExact,IncrementalPolicy.fresh_exact]

theorem scalar_trees_exact (prepared : ScalarPrepared) :
    prepared.samples.map IncrementalPolicy.Sample.tree =
      enumerate (scalarModel prepared.providers prepared.weights) prepared.horizon prepared.state := by
  rw [prepared.samplesExact,IncrementalPolicy.fresh_trees]

theorem scalar_sample_annotated (prepared : ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (member : sample ∈ prepared.samples) :
    IncrementalPolicy.Annotated (scalarModel prepared.providers prepared.weights) (fun _ => true)
      1 prepared.horizon prepared.state sample := by
  rw [prepared.samplesExact] at member
  exact IncrementalPolicy.fresh_annotated _ _ _ _ _ sample member

theorem scalar_score_exact (prepared : ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (member : sample ∈ prepared.samples) :
    scalarScore sample = cost (scalarModel prepared.providers prepared.weights)
      prepared.horizon prepared.state sample.tree 0 :=
  IncrementalPolicy.annotated_coordinate _ _ _ _ _ _ (scalar_sample_annotated prepared sample member)
    0 (by decide)

theorem queryScalar_exists (prepared : ScalarPrepared) : ∃ sample, queryScalar prepared = some sample := by
  apply argmin_exists
  intro empty
  have trees := scalar_trees_exact prepared
  rw [empty,List.map_nil] at trees
  exact enumeration_nonempty (scalarModel prepared.providers prepared.weights)
    prepared.horizon prepared.state trees.symm

theorem queryScalar_spec (prepared : ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (selected : queryScalar prepared = some sample) :
    sample ∈ prepared.samples ∧ ∀ other, other ∈ prepared.samples → scalarScore sample ≤ scalarScore other :=
  argmin_spec prepared.samples scalarScore sample selected

theorem queryScalar_tree (prepared : ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (selected : queryScalar prepared = some sample) :
    sample.tree ∈ enumerate (scalarModel prepared.providers prepared.weights) prepared.horizon prepared.state := by
  rw [← scalar_trees_exact prepared]
  exact List.mem_map.mpr ⟨sample,(queryScalar_spec prepared sample selected).1,rfl⟩

theorem queryScalar_step (prepared : ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (selected : queryScalar prepared = some sample) (future : Nat) (positive : prepared.horizon = future+1) :
    ∃ action branches, sample.tree = Tree.step action branches ∧
      action ∈ AdaptiveSystem.actions prepared.providers prepared.state := by
  have member := queryScalar_tree prepared sample selected
  rw [positive] at member
  obtain ⟨action,available,listed⟩ := List.mem_flatMap.mp member
  obtain ⟨branches,_,same⟩ := List.mem_map.mp listed
  exact ⟨action,branches,same.symm,available⟩

theorem queryScalar_minimizes_trees (prepared : ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (selected : queryScalar prepared = some sample)
    (tree : Tree AdaptiveSystem.Action AdaptiveSystem.Move)
    (member : tree ∈ enumerate (scalarModel prepared.providers prepared.weights) prepared.horizon prepared.state) :
    scalarScore sample ≤ cost (scalarModel prepared.providers prepared.weights)
      prepared.horizon prepared.state tree 0 := by
  rw [← scalar_trees_exact prepared] at member
  obtain ⟨other,listed,same⟩ := List.mem_map.mp member
  have bounded := (queryScalar_spec prepared sample selected).2 other listed
  rw [scalar_score_exact prepared other listed,same] at bounded
  exact bounded

theorem prepareScalar_accounted (providers : List AdaptiveSystem.Candidate) (weights : List Nat)
    (horizon : Nat) (state : AdaptiveSystem.State) (cache : Cache) :
    IncrementalPolicy.Accounted cache.policies
      (prepareScalar providers weights horizon state cache).cache.policies
      (prepareScalar providers weights horizon state cache).policyWork :=
  IncrementalPolicy.repairBy_accounted key (scalarModel providers weights) (fun _ => true)
    1 horizon state cache.policies

theorem prepareScalar_warm (providers : List AdaptiveSystem.Candidate) (weights : List Nat)
    (horizon : Nat) (state : AdaptiveSystem.State) (cache : Cache) :
    let first := prepareScalar providers weights horizon state cache
    let second := prepareScalar providers weights horizon state first.cache
    second.cache.policies = first.cache.policies ∧ second.version = first.version ∧
      second.policyWork.recomputed = 0 ∧ second.policyWork.producedPolicies = 0 :=
  IncrementalPolicy.repairBy_warm key (scalarModel providers weights) (fun _ => true)
    1 horizon state cache.policies

theorem maximum_append {X : Type} (left right : List X) (f : X → Nat) :
    maximum (left ++ right) f = max (maximum left f) (maximum right f) := by
  induction left with
  | nil => simp [maximum]
  | cons item rest ih => simp only [List.cons_append,maximum,ih,Nat.max_assoc]

theorem maximum_flatMap {X Y : Type} (items : List X) (children : X → List Y) (f : Y → Nat) :
    maximum (items.flatMap children) f = maximum items (fun item => maximum (children item) f) := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp only [List.flatMap_cons,maximum_append,maximum,ih]

theorem scalar_policy_worst (providers : List AdaptiveSystem.Candidate) (weights : List Nat)
    (horizon : Nat) (state : AdaptiveSystem.State)
    (policy : Policy AdaptiveSystem.Action AdaptiveSystem.Move horizon) :
    maximum (policyLeaves (scalarModel providers weights) state policy) (AdaptiveSystem.potential weights) =
      worst (AdaptiveSystem.controller providers) weights state policy := by
  induction horizon generalizing state with
  | zero => cases policy; simp [policyLeaves,maximum,worst,AdaptiveSystem.controller]
  | succ horizon ih =>
      cases policy with
      | step action after =>
          simp only [policyLeaves,maximum_flatMap,worst,scalarModel,AdaptiveSystem.controller,Nat.zero_add]
          apply maximum_congr
          intro outcome _
          exact ih _ (after outcome)

theorem scalar_cost_worst (providers : List AdaptiveSystem.Candidate) (weights : List Nat)
    (horizon : Nat) (state : AdaptiveSystem.State) (tree : Tree AdaptiveSystem.Action AdaptiveSystem.Move) :
    cost (scalarModel providers weights) horizon state tree 0 =
      worst (AdaptiveSystem.controller providers) weights state (interpret horizon tree) :=
  scalar_policy_worst providers weights horizon state (interpret horizon tree)

theorem scalar_reify_worst (providers : List AdaptiveSystem.Candidate) (weights : List Nat)
    (horizon : Nat) (state : AdaptiveSystem.State)
    (policy : Policy AdaptiveSystem.Action AdaptiveSystem.Move horizon) :
    cost (scalarModel providers weights) horizon state
        (reify (scalarModel providers weights) state policy) 0 =
      worst (AdaptiveSystem.controller providers) weights state policy := by
  unfold cost
  rw [reify_leaves]
  exact scalar_policy_worst providers weights horizon state policy

theorem scalar_admissible_iff (providers : List AdaptiveSystem.Candidate) (weights : List Nat)
    (horizon : Nat) (state : AdaptiveSystem.State)
    (policy : Policy AdaptiveSystem.Action AdaptiveSystem.Move horizon) :
    Admissible (scalarModel providers weights) state policy ↔
      Admissible (AdaptiveSystem.controller providers) state policy := by
  induction horizon generalizing state with
  | zero => cases policy; rfl
  | succ horizon ih =>
      cases policy with
      | step action after =>
          simp only [Admissible,scalarModel,AdaptiveSystem.controller]
          exact and_congr Iff.rfl (forall_congr' (fun outcome => imp_congr Iff.rfl (ih _ (after outcome))))

/- The cached scalar result equals the existing Bellman minimax value, not the
   weighted coordinate envelope.  The upper bound uses the existing attained
   optimum and complete policy enumeration; the lower bound quantifies over
   every admissible outcome-dependent policy. -/
theorem queryScalar_value (prepared : ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (selected : queryScalar prepared = some sample) :
    scalarScore sample = AdaptiveSystem.value prepared.providers prepared.weights prepared.horizon prepared.state := by
  apply Nat.le_antisymm
  · let policy := optimize (AdaptiveSystem.controller prepared.providers) prepared.weights prepared.horizon prepared.state
    have admissible : Admissible (scalarModel prepared.providers prepared.weights) prepared.state policy :=
      (scalar_admissible_iff _ _ _ _ _).mpr (optimize_admissible _ _ _ _)
    have bounded := queryScalar_minimizes_trees prepared sample selected
      (reify (scalarModel prepared.providers prepared.weights) prepared.state policy)
      (enumerate_complete _ _ _ policy admissible)
    rw [scalar_reify_worst,optimize_attains] at bounded
    exact bounded
  · have member := queryScalar_tree prepared sample selected
    have admissible := (scalar_admissible_iff _ _ _ _ _).mp
      (enumerate_sound _ _ _ sample.tree member)
    have bounded := AdaptiveSystem.value_all_policies prepared.providers prepared.weights prepared.horizon
      prepared.state (interpret prepared.horizon sample.tree) admissible
    rw [scalar_score_exact prepared sample (queryScalar_spec prepared sample selected).1,scalar_cost_worst]
    exact bounded

theorem queryScalar_all_policies (prepared : ScalarPrepared)
    (sample : IncrementalPolicy.Sample AdaptiveSystem.Action AdaptiveSystem.Move)
    (selected : queryScalar prepared = some sample)
    (policy : Policy AdaptiveSystem.Action AdaptiveSystem.Move prepared.horizon)
    (admissible : Admissible (AdaptiveSystem.controller prepared.providers) prepared.state policy) :
    scalarScore sample ≤ worst (AdaptiveSystem.controller prepared.providers) prepared.weights prepared.state policy := by
  rw [queryScalar_value prepared sample selected]
  exact AdaptiveSystem.value_all_policies _ _ _ _ policy admissible

namespace Controls

def source : AdaptiveSystem.State := {AdaptiveSystem.Controls.initial with remaining := 0}
def cold := prepare [] 1 source {}
def metadata : AdaptiveSystem.State :=
  ⟨{source.core with nextSeq := 37,epoch := 91,queries := 23,evaluations := 19,pairChecks := 17},
    source.remaining,source.valid⟩
def reused := prepare [] 1 metadata cold.cache

theorem metadata_is_not_retained_in_keys : key metadata = key source := by decide

theorem metadata_payload_reuses :
    reused.version = cold.version ∧ reused.policyWork.recomputed = 0 ∧
      reused.policyWork.producedPolicies = 0 ∧ reused.dominanceWork.computed = 0 := by decide

theorem metadata_preparation_keeps_current_clocks :
    reused.prepared.state.core.nextSeq = 37 ∧ reused.prepared.state.core.epoch = 91 ∧
      reused.prepared.state.core.queries = 23 := by decide

def scalar := prepareScalar [] [1] 1 metadata reused.cache

theorem compatible_objectives_share_payloads :
    scalar.version = reused.version ∧ scalar.policyWork.recomputed = 0 := by decide

def weighted := prepareScalar [] [2] 1 metadata scalar.cache
def restored := prepareScalar [] [1] 1 metadata weighted.cache

theorem changed_weights_repair_and_restore :
    weighted.policyWork.recomputed = 2 ∧ restored.version = scalar.version ∧
      restored.policyWork.recomputed = 0 := by decide

theorem weighted_scalar_is_terminal_first :
    (queryScalar weighted.prepared).map scalarScore = some 20 := by decide

def offPathModel : FiniteSystem.Model :=
  ⟨[0,1],[0,0],[AdaptiveSystem.Controls.edge 10,⟨1,0,[17],1⟩]⟩
def offPathCore := {source.core with active := offPathModel}
def offPathState : AdaptiveSystem.State :=
  ⟨offPathCore,source.remaining,(AdaptiveSystem.validB_exact offPathCore).mp (by decide)⟩
def offPath := prepare [] 1 offPathState cold.cache

theorem full_models_are_not_cache_keys :
    key offPathState = key source ∧ offPathState.core.active ≠ source.core.active := by decide

theorem unchanged_region_of_revised_model_reuses :
    offPath.version = cold.version ∧ offPath.policyWork.recomputed = 0 ∧
      offPath.dominanceWork.computed = 0 := by decide

def changedCore := {source.core with active := AdaptiveSystem.Controls.loop 9}
def changedState : AdaptiveSystem.State :=
  ⟨changedCore,source.remaining,(AdaptiveSystem.validB_exact changedCore).mp (by decide)⟩
def changed := prepare [] 1 changedState offPath.cache
def rollback := prepare [] 1 source changed.cache

theorem same_key_changed_model_is_repaired :
    key changedState = key source ∧ changed.policyWork.recomputed = 2 ∧
      changed.prepared.table.catalogue = [⟨0,[9]⟩] := by decide

theorem model_rollback_recovers_history :
    rollback.version = cold.version ∧ rollback.policyWork.recomputed = 0 ∧
      rollback.dominanceWork.computed = 0 := by decide

end Controls
end IncrementalSystemPolicy
