import OnlineSystems

namespace SystemRuntimeProofs

open Lean SystemSemantics OnlineSystems

def queryKey (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) : Key :=
  ⟨core.context,costMode,before,after⟩

def queryWork (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) : Nat :=
  if queryKey core costMode before after ∈ EvidenceArchive.keys core.archive.val then 0 else 1

def SameExecution (before after : Core) : Prop :=
  after.context = before.context ∧ after.baseline = before.baseline ∧
  after.active = before.active ∧ after.referenceNode = before.referenceNode ∧
  after.node = before.node ∧ after.referenceCost = before.referenceCost ∧
  after.actualCost = before.actualCost ∧ after.word = before.word ∧
  after.moves = before.moves ∧ after.migrations = before.migrations ∧
  after.horizon = before.horizon ∧ after.weights = before.weights ∧
  after.nextSeq = before.nextSeq ∧ after.epoch = before.epoch

def Valid (core : Core) : Prop :=
  (core.referenceNode,core.node) ∈ FiniteSystem.solve true core.baseline core.active ∧
  ListCost.LE core.actualCost core.referenceCost

theorem resolve_value (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) :
    (resolve core costMode before after).2 = evaluateKey (queryKey core costMode before after) := by
  exact EvidenceArchive.demand_value evaluateKey core.archive _

theorem resolve_relation (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) :
    (resolve core costMode before after).2.relation = FiniteSystem.solve costMode before after := by
  rw [resolve_value]
  exact FiniteSystem.evaluate_relation costMode before after

theorem resolve_frame (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) :
    SameExecution core (resolve core costMode before after).1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resolve_counters (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) :
    (resolve core costMode before after).1.queries = core.queries + 1 ∧
    (resolve core costMode before after).1.evaluations =
      core.evaluations + queryWork core costMode before after ∧
    (resolve core costMode before after).1.pairChecks = core.pairChecks +
      queryWork core costMode before after * (evaluateKey (queryKey core costMode before after)).pairChecks := by
  simp [resolve, queryWork, queryKey, EvidenceArchive.demand_value,
    EvidenceArchive.demand_work]

theorem resolve_archive_keys (core : Core) (costMode : Bool)
    (before after : FiniteSystem.Model) (key : Key) :
    key ∈ EvidenceArchive.keys (resolve core costMode before after).1.archive.val ↔
      key = queryKey core costMode before after ∨ key ∈ EvidenceArchive.keys core.archive.val := by
  exact EvidenceArchive.request_keys evaluateKey core.archive.val _ key

theorem resolve_archive_growth (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) :
    (resolve core costMode before after).1.archive.val.entries.length =
      core.archive.val.entries.length + queryWork core costMode before after := by
  change (EvidenceArchive.request evaluateKey core.archive.val _).state.entries.length = _
  rw [EvidenceArchive.request_length, EvidenceArchive.request_work]
  rfl

theorem resolve_count_coherence (core : Core) (costMode : Bool) (before after : FiniteSystem.Model)
    (coherent : core.evaluations = core.archive.val.entries.length) :
    (resolve core costMode before after).1.evaluations =
      (resolve core costMode before after).1.archive.val.entries.length := by
  rw [(resolve_counters core costMode before after).2.1,resolve_archive_growth,coherent]

theorem resolve_valid (core : Core) (costMode : Bool) (before after : FiniteSystem.Model)
    (valid : Valid core) : Valid (resolve core costMode before after).1 := valid

theorem valid_observations (core : Core) (valid : Valid core) :
    core.referenceNode < core.baseline.observations.length ∧
    core.node < core.active.observations.length ∧
    core.baseline.observations[core.referenceNode]? = core.active.observations[core.node]? ∧
    core.baseline.owners[core.referenceNode]? = core.active.owners[core.node]? := by
  exact (FiniteSystem.seed_exact _ _ _ _).mp
    ((FiniteSystem.solve_simulation true _ _).observable _ _ valid.1)

def witnessTest (core : Core) (edge : FiniteSystem.Edge)
    (candidate : FiniteSystem.Edge × Nat) : Bool :=
  candidate.1.source == core.referenceNode && candidate.1.label == edge.label &&
  FiniteSystem.costLE edge.cost candidate.1.cost &&
  (FiniteSystem.solve true core.baseline core.active).contains (candidate.1.target,edge.target)

def referenceWitness (core : Core) (edge : FiniteSystem.Edge) : Option (FiniteSystem.Edge × Nat) :=
  core.baseline.edges.zipIdx.find? (witnessTest core edge)

theorem witness_exact (core : Core) (edge witness : FiniteSystem.Edge) (index : Nat)
    (found : referenceWitness core edge = some (witness,index)) :
    witness ∈ core.baseline.edges ∧ witness.source = core.referenceNode ∧
    witness.label = edge.label ∧ ListCost.LE edge.cost witness.cost ∧
    (witness.target,edge.target) ∈ FiniteSystem.solve true core.baseline core.active := by
  have member := List.mem_of_find?_eq_some found
  have tested := List.find?_some found
  have fields : witness.source = core.referenceNode ∧ witness.label = edge.label ∧
      ListCost.LE edge.cost witness.cost ∧
      (witness.target,edge.target) ∈ FiniteSystem.solve true core.baseline core.active := by
    simpa only [witnessTest, Bool.and_eq_true, beq_iff_eq, FiniteSystem.costLE_exact,
      List.contains_iff_mem, and_assoc] using tested
  have entry : witness ∈ core.baseline.edges := List.fst_mem_of_mem_zipIdx member
  exact ⟨entry,fields⟩

def performedCore (core : Core) (edge witness : FiniteSystem.Edge) : Core :=
  {(resolve core true core.baseline core.active).1 with
    node := edge.target, referenceNode := witness.target,
    actualCost := (listMixed core.context.modes).compose core.actualCost edge.cost,
    referenceCost := (listMixed core.context.modes).compose core.referenceCost witness.cost,
    word := core.word ++ [edge.label], moves := core.moves + 1}

theorem perform_guards (core : Core) (edge : FiniteSystem.Edge) (next : Core) (receipt : Json)
    (accepted : perform core edge = .ok (next,receipt)) :
    edge.source = core.node ∧ edge ∈ core.active.edges ∧
    ∃ witness index, referenceWitness core edge = some (witness,index) ∧
      next = performedCore core edge witness ∧
      ListCost.LE next.actualCost next.referenceCost := by
  simp only [perform, bind, Except.bind, pure, Except.pure] at accepted
  split at accepted
  next rejected => cases accepted
  next enabled =>
    have enabled' : edge.source = core.node ∧ edge ∈ core.active.edges := by
      simpa using enabled
    rw [resolve_relation] at accepted
    split at accepted
    next rejected => cases accepted
    next related =>
      split at accepted
      next witness index found =>
        split at accepted
        next rejected => cases accepted
        next bounded =>
          have result := Except.ok.inj accepted
          have state : performedCore core edge witness = next := congrArg Prod.fst result
          refine ⟨enabled'.1,enabled'.2,witness,index,found,state.symm,?_⟩
          rw [← state]
          apply (FiniteSystem.costLE_exact _ _).mp
          simpa using bounded
      next missing => cases accepted

theorem perform_valid (core : Core) (edge : FiniteSystem.Edge) (next : Core) (receipt : Json)
    (accepted : perform core edge = .ok (next,receipt)) : Valid next := by
  obtain ⟨_,_,witness,index,found,state,bounded⟩ := perform_guards core edge next receipt accepted
  have fields := witness_exact core edge witness index found
  rw [state]
  exact ⟨fields.2.2.2.2,by simpa only [← state] using bounded⟩

theorem witness_exists (core : Core) (edge : FiniteSystem.Edge) (valid : Valid core)
    (enabled : edge ∈ core.active.edges ∧ edge.source = core.node) :
    ∃ witness index, referenceWitness core edge = some (witness,index) := by
  have localSteps := (FiniteSystem.solve_simulation true core.baseline core.active).transition
    core.referenceNode core.node valid.1
  obtain ⟨witness,outgoing,label,cost,targets⟩ := localSteps.2 edge
    ((FiniteSystem.outgoing_exact _ _ _).mpr enabled)
  obtain ⟨member,source⟩ := (FiniteSystem.outgoing_exact _ _ _).mp outgoing
  obtain ⟨index,indexed⟩ := List.mem_iff_getElem?.mp member
  have zipped : (witness,index) ∈ core.baseline.edges.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr indexed
  have tested : witnessTest core edge (witness,index) = true := by
    simp only [witnessTest, source, label, beq_self_eq_true, Bool.true_and,
      FiniteSystem.costLE_exact, List.contains_iff_mem, Bool.and_eq_true]
    exact ⟨cost rfl,targets⟩
  have available : (referenceWitness core edge).isSome = true :=
    List.find?_isSome.mpr ⟨(witness,index),zipped,tested⟩
  cases found : referenceWitness core edge with
  | none => simp [found] at available
  | some pair => exact ⟨pair.1,pair.2,rfl⟩

theorem perform_total (core : Core) (edge : FiniteSystem.Edge) (valid : Valid core)
    (enabled : edge ∈ core.active.edges ∧ edge.source = core.node) :
    ∃ next receipt, perform core edge = .ok (next,receipt) := by
  obtain ⟨witness,index,found⟩ := witness_exists core edge valid enabled
  have edgeBound := (witness_exact core edge witness index found).2.2.2.1
  have cumulative := (listMixed core.context.modes).compose_mono _ _ _ _ valid.2 edgeBound
  have enabledB : (edge.source != core.node || !core.active.edges.contains edge) = false := by
    simp [enabled.1,enabled.2]
  have relatedB : (FiniteSystem.solve true core.baseline core.active).contains
      (core.referenceNode,core.node) = true := List.contains_iff_mem.mpr valid.1
  have costB : FiniteSystem.costLE
      ((listMixed core.context.modes).compose core.actualCost edge.cost)
      ((listMixed core.context.modes).compose core.referenceCost witness.cost) = true :=
    (FiniteSystem.costLE_exact _ _).mpr cumulative
  unfold perform
  simp only [enabledB, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [resolve_relation]
  simp only [resolve]
  rw [relatedB]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold referenceWitness witnessTest at found
  rw [found]
  simp only [costB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_,_,rfl⟩

def migratedCore (old : Core) (model : FiniteSystem.Model) (node : Nat) (overhead : List Nat) : Core :=
  {(resolve (resolve old true old.active model).1 true old.baseline model).1 with
    active := model, node := node,
    actualCost := (listMixed old.context.modes).compose old.actualCost overhead,
    migrations := old.migrations + 1, nextSeq := old.nextSeq + 1, epoch := old.epoch + 1}

theorem migrate_guards (old : Core) (model : FiniteSystem.Model) (node : Nat)
    (overhead : List Nat) (next : Core) (receipt : Json)
    (accepted : migrate old model node overhead = .ok (next,receipt)) :
    FiniteSystem.ValidInput model ∧ node < model.observations.length ∧
    (old.node,node) ∈ FiniteSystem.solve true old.active model ∧
    (old.referenceNode,node) ∈ FiniteSystem.solve true old.baseline model ∧
    next = migratedCore old model node overhead ∧
    ListCost.LE next.actualCost old.referenceCost := by
  simp only [migrate, bind, Except.bind, pure, Except.pure] at accepted
  split at accepted
  next rejected => cases accepted
  next modelValid =>
    split at accepted
    next rejected => cases accepted
    next nodeValid =>
      rw [resolve_relation] at accepted
      split at accepted
      next rejected => cases accepted
      next localValid =>
        rw [resolve_relation] at accepted
        split at accepted
        next rejected => cases accepted
        next referenceValid =>
          split at accepted
          next rejected => cases accepted
          next funded =>
            have state : migratedCore old model node overhead = next :=
              congrArg Prod.fst (Except.ok.inj accepted)
            refine ⟨(FiniteSystem.validInput_exact _).mp (by simpa using modelValid),
              by omega,by simpa using localValid,by simpa using referenceValid,state.symm,?_⟩
            rw [← state]
            apply (FiniteSystem.costLE_exact _ _).mp
            simpa using funded

theorem migrate_valid (old : Core) (model : FiniteSystem.Model) (node : Nat)
    (overhead : List Nat) (next : Core) (receipt : Json)
    (accepted : migrate old model node overhead = .ok (next,receipt)) : Valid next := by
  obtain ⟨_,_,_,related,state,funded⟩ := migrate_guards old model node overhead next receipt accepted
  rw [state]
  exact ⟨related,by simpa only [state] using funded⟩

theorem migrate_total (old : Core) (model : FiniteSystem.Model) (node : Nat)
    (overhead : List Nat) (modelValid : FiniteSystem.ValidInput model)
    (nodeValid : node < model.observations.length)
    (localValid : (old.node,node) ∈ FiniteSystem.solve true old.active model)
    (referenceValid : (old.referenceNode,node) ∈ FiniteSystem.solve true old.baseline model)
    (funded : ListCost.LE ((listMixed old.context.modes).compose old.actualCost overhead)
      old.referenceCost) :
    ∃ next receipt, migrate old model node overhead = .ok (next,receipt) := by
  have validB := (FiniteSystem.validInput_exact model).mpr modelValid
  have localB := List.contains_iff_mem.mpr localValid
  have referenceB := List.contains_iff_mem.mpr referenceValid
  have fundedB := (FiniteSystem.costLE_exact _ _).mpr funded
  unfold migrate
  simp only [validB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
    pure, Except.pure, Nat.not_le.mpr nodeValid]
  rw [resolve_relation,localB]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [resolve_relation,referenceB]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fundedB]
  exact ⟨_,_,rfl⟩

theorem migrate_available_exact (old : Core) (model : FiniteSystem.Model) (node : Nat)
    (overhead : List Nat) :
    (∃ next receipt, migrate old model node overhead = .ok (next,receipt)) ↔
      FiniteSystem.ValidInput model ∧ node < model.observations.length ∧
      (old.node,node) ∈ FiniteSystem.solve true old.active model ∧
      (old.referenceNode,node) ∈ FiniteSystem.solve true old.baseline model ∧
      ListCost.LE ((listMixed old.context.modes).compose old.actualCost overhead) old.referenceCost := by
  constructor
  · rintro ⟨next,receipt,accepted⟩
    obtain ⟨valid,bounded,localProof,referenceProof,state,funded⟩ :=
      migrate_guards old model node overhead next receipt accepted
    exact ⟨valid,bounded,localProof,referenceProof,by simpa only [state] using funded⟩
  · rintro ⟨valid,bounded,localProof,referenceProof,funded⟩
    exact migrate_total old model node overhead valid bounded localProof referenceProof funded

theorem improving_migration_total (old : Core) (model : FiniteSystem.Model) (node : Nat)
    (overhead : List Nat) (valid : Valid old) (modelValid : FiniteSystem.ValidInput model)
    (nodeValid : node < model.observations.length)
    (localValid : (old.node,node) ∈ FiniteSystem.solve true old.active model)
    (funded : ListCost.LE ((listMixed old.context.modes).compose old.actualCost overhead)
      old.referenceCost) :
    ∃ next receipt, migrate old model node overhead = .ok (next,receipt) := by
  have referenceProof := FiniteSystem.accepts_trans true old.baseline old.active model
    old.referenceNode old.node node (List.contains_iff_mem.mpr valid.1)
    (List.contains_iff_mem.mpr localValid)
  exact migrate_total old model node overhead modelValid nodeValid localValid
    (List.contains_iff_mem.mp referenceProof) funded

theorem migration_charges_preserved (old : Core) (model : FiniteSystem.Model) (node : Nat)
    (overhead : List Nat) (next : Core) (receipt : Json)
    (accepted : migrate old model node overhead = .ok (next,receipt)) :
    next.baseline = old.baseline ∧ next.referenceNode = old.referenceNode ∧
    next.referenceCost = old.referenceCost ∧ next.word = old.word ∧ next.moves = old.moves ∧
    next.active = model ∧ next.node = node ∧
    next.actualCost = (listMixed old.context.modes).compose old.actualCost overhead ∧
    ListCost.LE old.actualCost next.actualCost ∧ ListCost.LE next.actualCost old.referenceCost := by
  obtain ⟨_,_,_,_,state,funded⟩ := migrate_guards old model node overhead next receipt accepted
  rw [state]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,mixed_grows _ _ _,
    by simpa only [state] using funded⟩

theorem resolveWorkload_value (core : Core) (model : FiniteSystem.Model) (initial : Nat)
    (word : List Nat) :
    (resolveWorkload core model initial word).2 =
      evaluateWorkload ⟨core.context,model,initial,word⟩ := by
  exact EvidenceArchive.demand_value evaluateWorkload core.workloads _

theorem resolveWorkload_frame (core : Core) (model : FiniteSystem.Model) (initial : Nat)
    (word : List Nat) : SameExecution core (resolveWorkload core model initial word).1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resolveWorkload_counters (core : Core) (model : FiniteSystem.Model) (initial : Nat)
    (word : List Nat) :
    let key : WorkloadKey := ⟨core.context,model,initial,word⟩
    let fresh := if key ∈ EvidenceArchive.keys core.workloads.val then 0 else 1
    (resolveWorkload core model initial word).1.workloadQueries = core.workloadQueries + 1 ∧
    (resolveWorkload core model initial word).1.workloadEvaluations = core.workloadEvaluations + fresh ∧
    (resolveWorkload core model initial word).1.inspectedEdges =
      core.inspectedEdges + fresh * (evaluateWorkload key).inspectedEdges ∧
    (resolveWorkload core model initial word).1.producedTransitions =
      core.producedTransitions + fresh * (evaluateWorkload key).transitions := by
  simp [resolveWorkload, EvidenceArchive.demand_value, EvidenceArchive.demand_work]

inductive Chain (initial : Core) : Core → List Nat → Prop where
  | begin : Chain initial initial []
  | move {before after : Core} {labels : List Nat} {edge : FiniteSystem.Edge} {receipt : Json}
      (previous : Chain initial before labels)
      (accepted : perform before edge = .ok (after,receipt)) :
      Chain initial after (labels ++ [edge.label])
  | migration {before after : Core} {labels : List Nat} {model : FiniteSystem.Model}
      {node : Nat} {overhead : List Nat} {receipt : Json}
      (previous : Chain initial before labels)
      (accepted : migrate before model node overhead = .ok (after,receipt)) :
      Chain initial after labels
  | comparison {before : Core} {labels : List Nat} (costMode : Bool)
      (old new : FiniteSystem.Model) (previous : Chain initial before labels) :
      Chain initial (resolve before costMode old new).1 labels
  | workload {before : Core} {labels : List Nat} (model : FiniteSystem.Model)
      (state : Nat) (word : List Nat) (previous : Chain initial before labels) :
      Chain initial (resolveWorkload before model state word).1 labels

theorem chain_valid (initial final : Core) (labels : List Nat)
    (chain : Chain initial final labels) (valid : Valid initial) : Valid final := by
  induction chain with
  | begin => exact valid
  | move previous accepted _ => exact perform_valid _ _ _ _ accepted
  | migration previous accepted _ => exact migrate_valid _ _ _ _ _ _ accepted
  | comparison costMode old new previous ih => exact resolve_valid _ _ _ _ ih
  | workload model state word previous ih => exact ih

theorem chain_frame (initial final : Core) (labels : List Nat)
    (chain : Chain initial final labels) :
    final.context = initial.context ∧ final.baseline = initial.baseline ∧
    final.word = initial.word ++ labels ∧ final.moves = initial.moves + labels.length := by
  induction chain with
  | begin => simp
  | @move before after labels edge receipt previous accepted ih =>
    obtain ⟨_,_,witness,index,_,state,_⟩ := perform_guards before edge after receipt accepted
    rw [state]
    refine ⟨ih.1,ih.2.1,?_,?_⟩
    · change before.word ++ [edge.label] = _
      rw [ih.2.2.1,List.append_assoc]
    · change before.moves + 1 = _
      rw [ih.2.2.2]
      simp [List.length_append, Nat.add_assoc]
  | @migration before after labels model node overhead receipt previous accepted ih =>
    obtain ⟨_,_,_,_,state,_⟩ := migrate_guards before model node overhead after receipt accepted
    rw [state]
    exact ih
  | comparison costMode old new previous ih => exact ih
  | workload model state word previous ih => exact ih

theorem chain_reference (initial final : Core) (labels : List Nat)
    (chain : Chain initial final labels) :
    ∃ cost, Path (listMixed initial.context.modes) (FiniteSystem.machine initial.baseline)
      initial.referenceNode labels cost final.referenceNode ∧
      final.referenceCost = (listMixed initial.context.modes).compose initial.referenceCost cost := by
  induction chain with
  | begin =>
    exact ⟨[],Path.nil _,((listMixed initial.context.modes).compose_zero _).symm⟩
  | @move before after labels edge receipt previous accepted ih =>
    obtain ⟨_,_,witness,index,found,state,_⟩ := perform_guards before edge after receipt accepted
    obtain ⟨member,source,label,_,_⟩ := witness_exact before edge witness index found
    obtain ⟨cost,path,ledger⟩ := ih
    have frame := chain_frame initial before labels previous
    have machineStep : (FiniteSystem.machine initial.baseline).step before.referenceNode
        edge.label witness.cost witness.target := by
      refine ⟨witness,?_,source,label,rfl,rfl⟩
      rw [← frame.2.1]
      exact member
    have single : Path (listMixed initial.context.modes) (FiniteSystem.machine initial.baseline)
        before.referenceNode [edge.label] witness.cost witness.target := by
      have result := Path.cons machineStep
        (Path.nil (resource := listMixed initial.context.modes) witness.target)
      simpa only [(listMixed initial.context.modes).compose_zero] using result
    rw [state]
    refine ⟨(listMixed initial.context.modes).compose cost witness.cost,
      path_append _ _ path single,?_⟩
    change (listMixed before.context.modes).compose before.referenceCost witness.cost = _
    rw [frame.1,ledger,(listMixed initial.context.modes).compose_assoc]
  | @migration before after labels model node overhead receipt previous accepted ih =>
    obtain ⟨_,_,_,_,state,_⟩ := migrate_guards before model node overhead after receipt accepted
    rw [state]
    exact ih
  | comparison costMode old new previous ih => exact ih
  | workload model state word previous ih => exact ih

theorem chain_cumulative (initial final : Core) (labels : List Nat)
    (chain : Chain initial final labels) (valid : Valid initial) :
    ∃ cost, Path (listMixed initial.context.modes) (FiniteSystem.machine initial.baseline)
      initial.referenceNode labels cost final.referenceNode ∧
      final.referenceCost = (listMixed initial.context.modes).compose initial.referenceCost cost ∧
      ListCost.LE final.actualCost ((listMixed initial.context.modes).compose initial.referenceCost cost) := by
  obtain ⟨cost,path,ledger⟩ := chain_reference initial final labels chain
  exact ⟨cost,path,ledger,by rw [← ledger]; exact (chain_valid _ _ _ chain valid).2⟩

theorem valid_future_bound (core : Core) (valid : Valid core)
    {labels cost : List Nat} {target : Nat}
    (future : Path (listMixed core.context.modes) (FiniteSystem.machine core.active)
      core.node labels cost target) :
    ∃ referenceCost referenceTarget,
      Path (listMixed core.context.modes) (FiniteSystem.machine core.baseline)
        core.referenceNode labels referenceCost referenceTarget ∧
      (referenceTarget,target) ∈ FiniteSystem.solve true core.baseline core.active ∧
      ListCost.LE ((listMixed core.context.modes).compose core.actualCost cost)
        ((listMixed core.context.modes).compose core.referenceCost referenceCost) := by
  obtain ⟨referenceCost,referenceTarget,path,related,bounded⟩ :=
    FiniteSystem.accepted_path_back core.baseline core.active (listMixed core.context.modes)
      (fun _ _ h => h) core.referenceNode core.node (List.contains_iff_mem.mpr valid.1) future
  exact ⟨referenceCost,referenceTarget,path,related,
    (listMixed core.context.modes).compose_mono _ _ _ _ valid.2 bounded⟩

theorem compounding_endpoint (initial final : Core) (executed : List Nat)
    (chain : Chain initial final executed) (valid : Valid initial)
    {labels cost : List Nat} {target : Nat}
    (future : Path (listMixed final.context.modes) (FiniteSystem.machine final.active)
      final.node labels cost target) :
    ∃ pastCost futureCost referenceTarget,
      Path (listMixed initial.context.modes) (FiniteSystem.machine initial.baseline)
        initial.referenceNode (executed ++ labels)
        ((listMixed initial.context.modes).compose pastCost futureCost) referenceTarget ∧
      ListCost.LE ((listMixed initial.context.modes).compose final.actualCost cost)
        ((listMixed initial.context.modes).compose initial.referenceCost
          ((listMixed initial.context.modes).compose pastCost futureCost)) := by
  obtain ⟨pastCost,past,ledger⟩ := chain_reference initial final executed chain
  have frame := chain_frame initial final executed chain
  obtain ⟨futureCost,referenceTarget,reference,_,bounded⟩ :=
    valid_future_bound final (chain_valid initial final executed chain valid) future
  rw [frame.1,frame.2.1] at reference
  rw [frame.1,ledger,(listMixed initial.context.modes).compose_assoc] at bounded
  exact ⟨pastCost,futureCost,referenceTarget,path_append _ _ past reference,bounded⟩

theorem resolve_repeat_zero_work (core : Core) (costMode : Bool) (before after : FiniteSystem.Model) :
    let next := (resolve core costMode before after).1
    queryWork next costMode before after = 0 ∧
    (resolve next costMode before after).1.evaluations = next.evaluations ∧
    (resolve next costMode before after).1.pairChecks = next.pairChecks := by
  let next := (resolve core costMode before after).1
  have present : queryKey next costMode before after ∈ EvidenceArchive.keys next.archive.val := by
    exact (resolve_archive_keys core costMode before after _).mpr (Or.inl rfl)
  have noWork : queryWork next costMode before after = 0 := by
    simp only [queryWork,if_pos present]
  have counters := resolve_counters next costMode before after
  exact ⟨noWork,by simpa only [noWork,Nat.add_zero] using counters.2.1,
    by simpa only [noWork,Nat.zero_mul,Nat.add_zero] using counters.2.2⟩

def replayAction (current : Option Core) (request : Json) : Except String (Option Core) := do
  let op ← (← request.getObjVal? "op").getStr?
  if readOnly op || op = "snapshot" || op = "restore" then
    throw "non-mutating or nested replay entry"
  let next ← transition current request
  return some next.1

def replayFold (recipe : List Json) : Except String (Option Core) :=
  recipe.foldlM replayAction none

def replayFinish : Option Core → Except String Core
  | some core => .ok core
  | none => .error "empty reconstruction recipe"

theorem replay_equation (recipe : List Json) :
    replay recipe = (replayFold recipe).bind replayFinish := by
  unfold OnlineSystems.replay
  change ((replayFold recipe) >>= fun current => match current with
    | some core => pure core
    | _ => throw "empty reconstruction recipe") = _
  cases folded : replayFold recipe with
  | error message => rfl
  | ok current => cases current <;> rfl

theorem replay_success (recipe : List Json) (core : Core) :
    replay recipe = .ok core ↔ replayFold recipe = .ok (some core) := by
  rw [replay_equation]
  cases folded : replayFold recipe with
  | error message => simp [Except.bind]
  | ok current => cases current <;> simp [Except.bind,replayFinish]

theorem replay_action_success (current : Option Core) (request : Json) (op : String)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : Core) (receipt : Json)
    (accepted : transition current request = .ok (next,receipt)) :
    replayAction current request = .ok (some next) := by
  simp only [replayAction, parsed, bind, Except.bind, Json.getStr?, recordable.1,
    recordable.2.1, recordable.2.2, Bool.false_or, decide_false, Bool.false_eq_true,
    ↓reduceIte, accepted, pure, Except.pure]

theorem replay_single (request : Json) (op : String)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : Core) (receipt : Json)
    (accepted : transition none request = .ok (next,receipt)) :
    replay [request] = .ok next := by
  apply (replay_success _ _).mpr
  have action := replay_action_success none request op parsed recordable next receipt accepted
  simp only [replayFold, List.foldlM_cons, List.foldlM_nil, action,
    bind, Except.bind, pure, Except.pure]

theorem replay_extend (recipe : List Json) (current : Core) (request : Json) (op : String)
    (previous : replay recipe = .ok current)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : Core) (receipt : Json)
    (accepted : transition (some current) request = .ok (next,receipt)) :
    replay (recipe ++ [request]) = .ok next := by
  have folded := (replay_success recipe current).mp previous
  change recipe.foldlM replayAction none = .ok (some current) at folded
  have action := replay_action_success (some current) request op parsed recordable next receipt accepted
  apply (replay_success _ _).mpr
  simp only [replayFold, List.foldlM_append, folded, bind, Except.bind,
    List.foldlM_cons, List.foldlM_nil, action, pure, Except.pure]

theorem mutation_step_replays (old : Session) (request : Json) (op : String)
    (recorded : replay old.recipe = .ok old.core)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : Session) (receipt : Json)
    (accepted : step (some old) request = .ok (next,receipt)) :
    replay next.recipe = .ok next.core := by
  simp only [step, parsed, bind, Except.bind, Json.getStr?, recordable.2.1,
    recordable.2.2, ↓reduceIte, Option.map, pure, Except.pure] at accepted
  cases performed : transition (some old.core) request with
  | error message => simp only [performed, Except.bind] at accepted; cases accepted
  | ok value =>
    rcases value with ⟨core,response⟩
    simp only [performed, Except.bind, recordable.1, Bool.false_eq_true, ↓reduceIte,
      Option.getD_some, pure, Except.pure] at accepted
    have state : ({core := core, recipe := old.recipe ++ [request]} : Session) = next :=
      congrArg Prod.fst (Except.ok.inj accepted)
    rw [← state]
    exact replay_extend old.recipe old.core request op recorded parsed recordable core response performed

theorem first_mutation_replays (request : Json) (op : String)
    (parsed : request.getObjVal? "op" = .ok (.str op))
    (recordable : readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
    (next : Session) (receipt : Json)
    (accepted : step none request = .ok (next,receipt)) :
    replay next.recipe = .ok next.core := by
  simp only [step, parsed, bind, Except.bind, Json.getStr?, recordable.2.1,
    recordable.2.2, ↓reduceIte, Option.map, pure, Except.pure] at accepted
  cases performed : transition none request with
  | error message => simp only [performed, Except.bind] at accepted; cases accepted
  | ok value =>
    rcases value with ⟨core,response⟩
    simp only [performed, Except.bind, recordable.1, Bool.false_eq_true, ↓reduceIte,
      Option.getD_none, List.nil_append, pure, Except.pure] at accepted
    have state : ({core := core, recipe := [request]} : Session) = next :=
      congrArg Prod.fst (Except.ok.inj accepted)
    rw [← state]
    exact replay_single request op parsed recordable core response performed

inductive Recorded : Session → Prop where
  | first {request : Json} {op : String} {next : Session} {receipt : Json}
      (parsed : request.getObjVal? "op" = .ok (.str op))
      (recordable : readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
      (accepted : step none request = .ok (next,receipt)) : Recorded next
  | append {old next : Session} {request : Json} {op : String} {receipt : Json}
      (previous : Recorded old)
      (parsed : request.getObjVal? "op" = .ok (.str op))
      (recordable : readOnly op = false ∧ op ≠ "snapshot" ∧ op ≠ "restore")
      (accepted : step (some old) request = .ok (next,receipt)) : Recorded next

theorem recorded_replays (session : Session) (recorded : Recorded session) :
    replay session.recipe = .ok session.core := by
  induction recorded with
  | first parsed recordable accepted => exact first_mutation_replays _ _ parsed recordable _ _ accepted
  | append previous parsed recordable accepted ih =>
    exact mutation_step_replays _ _ _ ih parsed recordable _ _ accepted

theorem transition_tick_valid (old next : Core) (request receipt : Json)
    (valid : Valid old) (parsed : request.getObjVal? "op" = .ok (.str "tick"))
    (accepted : transition (some old) request = .ok (next,receipt)) : Valid next := by
  simp [OnlineSystems.transition, parsed, bind, Except.bind, pure, Except.pure,
    Json.getStr?, Option.map] at accepted
  repeat first | cases accepted | split at accepted
  · exact valid
  · split at accepted
    next failed => cases accepted
    next value performed =>
      split at accepted
      next failed => cases accepted
      next measured =>
        have state := congrArg Prod.fst (Except.ok.inj accepted)
        have invariant := perform_valid old _ value.1 value.2 performed
        cases state
        exact invariant
  · cases accepted

theorem transition_tick_successor (old next : Core) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "tick"))
    (accepted : transition (some old) request = .ok (next,receipt)) :
    old.horizon ≠ 0 ∧ next.horizon = old.horizon - 1 ∧ next.nextSeq = old.nextSeq + 1 ∧
    ∃ move, move ∈ AutomataControl.outcomes old.active ⟨old.node,old.actualCost⟩
        (AutomataControl.choose old.active old.context.modes old.weights (old.horizon-1)
          ⟨old.node,old.actualCost⟩) ∧
      next.node = (AutomataControl.successor old.context.modes ⟨old.node,old.actualCost⟩ move).node ∧
      next.actualCost =
        (AutomataControl.successor old.context.modes ⟨old.node,old.actualCost⟩ move).accumulated := by
  simp [OnlineSystems.transition, parsed, bind, Except.bind, pure, Except.pure,
    Json.getStr?, Option.map] at accepted
  repeat first | cases accepted | split at accepted
  · refine ⟨by assumption,rfl,rfl,none,?_,rfl,rfl⟩
    exact List.mem_of_getElem? (by assumption)
  · rename_i edge lookup checked
    split at accepted
    next failed => cases accepted
    next value performed =>
      split at accepted
      next failed => cases accepted
      next measured =>
        have state := congrArg Prod.fst (Except.ok.inj accepted)
        cases state
        refine ⟨by assumption,rfl,rfl,some edge,?_,?_⟩
        · exact List.mem_of_getElem? (by assumption)
        · simpa [AutomataControl.execute] using measured
  · cases accepted

theorem transition_tick_minimax_bound (old next : Core) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "tick"))
    (accepted : transition (some old) request = .ok (next,receipt)) :
    AutomataControl.potential old.weights next.actualCost +
      OptimalController.value (AutomataControl.model old.active old.context.modes)
        old.weights next.horizon ⟨next.node,next.actualCost⟩ ≤
      AutomataControl.potential old.weights old.actualCost +
      OptimalController.value (AutomataControl.model old.active old.context.modes)
        old.weights old.horizon ⟨old.node,old.actualCost⟩ := by
  obtain ⟨positive,horizon,_,move,legal,node,cost⟩ :=
    transition_tick_successor old next request receipt parsed accepted
  have bounded := AutomataControl.selected_accumulated_bound old.active old.context.modes
    old.weights (old.horizon-1) ⟨old.node,old.actualCost⟩ move legal
  have horizonEq : old.horizon - 1 + 1 = old.horizon := by omega
  have stateEq : (⟨next.node,next.actualCost⟩ : AutomataControl.State) =
      AutomataControl.successor old.context.modes ⟨old.node,old.actualCost⟩ move :=
    by rw [node,cost]
  rw [horizonEq,← stateEq] at bounded
  simpa only [horizon] using bounded


def executionView (core : Core) :=
  (core.context,core.baseline,core.active,core.referenceNode,core.node,
    core.referenceCost,core.actualCost,core.word,core.moves,core.migrations,
    core.horizon,core.weights,core.epoch)

theorem view_valid (before after : Core) (same : executionView after = executionView before)
    (valid : Valid before) : Valid after := by
  simp only [executionView,Prod.mk.injEq] at same
  obtain ⟨_,baseline,active,referenceNode,node,referenceCost,actualCost,_⟩ := same
  simpa only [Valid,baseline,active,referenceNode,node,referenceCost,actualCost] using valid

theorem foldlM_preserves {S A V : Type} (action : S → A → Except String S) (view : S → V)
    (localFrame : ∀ before item after, action before item = .ok after → view after = view before)
    (items : List A) (before after : S) (accepted : items.foldlM action before = .ok after) :
    view after = view before := by
  induction items generalizing before with
  | nil =>
    simp only [List.foldlM_nil,pure,Except.pure,Except.ok.injEq] at accepted
    exact congrArg view accepted.symm
  | cons item items ih =>
    simp only [List.foldlM_cons,bind,Except.bind] at accepted
    cases first : action before item with
    | error message => simp only [first] at accepted; cases accepted
    | ok middle =>
      simp only [first] at accepted
      exact (ih middle accepted).trans (localFrame before item middle first)

def capabilityStep (core : Core) (capability : Capability) : Except String Core := do
  let (core,measurement) := resolveWorkload core capability.contract capability.initial capability.word
  if !measurement.enabled then throw "capability word is not uniformly enabled by its contract"
  return core

theorem capabilityStep_frame (before after : Core) (capability : Capability)
    (accepted : capabilityStep before capability = .ok after) :
    executionView after = executionView before := by
  simp only [capabilityStep,bind,Except.bind,pure,Except.pure] at accepted
  split at accepted
  next rejected => cases accepted
  next enabled =>
    have same := Except.ok.inj accepted
    rw [← same]
    rfl

abbrev OfferState := Core × List CapabilityPortfolio.Offer × List Json × List (Nat × Nat × Nat)

def offerStep (old : Core) (capabilities : List Capability) (dimensions : Nat) :
    OfferState → Json → Except String OfferState :=
fun (core,catalogue,verdicts,identities) raw => do
    OnlineHma.keys raw ["provider","implementation","capability","boundary","model","state"]
    let provider ← (← raw.getObjVal? "provider").getNat?
    let implementation ← (← raw.getObjVal? "implementation").getNat?
    let id ← (← raw.getObjVal? "capability").getNat?
    let identity := (provider,implementation,id)
    if identities.contains identity then throw "duplicate provider implementation capability identity"
    let some capability := capabilities.find? (fun capability => capability.id == id)
      | throw "offer capability has no contract"
    let boundary ← OnlineCircuit.boundary (← raw.getObjVal? "boundary")
    let model ← decodeModel old.context (← raw.getObjVal? "model")
    let initial ← (← raw.getObjVal? "state").getNat?
    if initial ≥ model.observations.length then throw "offer state outside model"
    let (core,certificate) := resolve core false capability.contract model
    let admitted := certificate.relation.contains (capability.initial,initial)
    let fields := [("provider",toJson provider),("implementation",toJson implementation),("capability",toJson id)]
    if !admitted then
      return (core,catalogue,verdicts ++ [Json.mkObj (fields ++ [("qualified",toJson false),("reason",toJson "no observation-and-owner-preserving bisimulation")])],identity :: identities)
    let (core,measurement) := resolveWorkload core model initial capability.word
    if !measurement.enabled then throw "qualified provider lost a uniformly enabled workload"
    let profile := (SystemWorkloads.envelope dimensions measurement.executions).map Int.ofNat
    let offer : CapabilityPortfolio.Offer := ⟨provider,implementation,id,boundary,profile⟩
    return (core,catalogue ++ [offer],verdicts ++ [Json.mkObj (fields ++ [
      ("qualified",toJson true),("measurement",workloadJson dimensions measurement),
      ("offer",offerJson offer)])],identity :: identities)

theorem offerStep_frame (old : Core) (capabilities : List Capability) (dimensions : Nat)
    (before after : OfferState) (raw : Json)
    (accepted : offerStep old capabilities dimensions before raw = .ok after) :
    executionView after.1 = executionView before.1 := by
  rcases before with ⟨core,catalogue,verdicts,identities⟩
  simp [offerStep,bind,Except.bind,pure,Except.pure] at accepted
  repeat first | cases accepted | split at accepted
  all_goals repeat first | rfl | cases accepted | split at accepted

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem portfolio_frame (old next : Core) (request receipt : Json)
    (accepted : portfolio old request = .ok (next,receipt)) :
    executionView next = executionView old ∧ next.nextSeq = old.nextSeq + 1 := by
  simp only [OnlineSystems.portfolio,bind,Except.bind,pure,Except.pure] at accepted
  repeat first | cases accepted | split at accepted
  all_goals repeat first | cases accepted | split at accepted
  all_goals
    have first := foldlM_preserves capabilityStep executionView
      (fun before item after h => capabilityStep_frame before after item h) _ old _ (by assumption)
    have second := foldlM_preserves (offerStep old _ old.context.metrics.length)
      (fun state => executionView state.1)
      (fun before item after h => offerStep_frame old _ old.context.metrics.length before after item h)
      _ (_,[],[],[]) _ (by assumption)
    repeat first | exact ⟨second.trans first,rfl⟩ | cases accepted | split at accepted

theorem portfolio_valid (old next : Core) (request receipt : Json) (valid : Valid old)
    (accepted : portfolio old request = .ok (next,receipt)) : Valid next :=
  view_valid old next (portfolio_frame old next request receipt accepted).1 valid

theorem transition_portfolio_valid (old next : Core) (request receipt : Json)
    (valid : Valid old) (parsed : request.getObjVal? "op" = .ok (.str "portfolio"))
    (accepted : transition (some old) request = .ok (next,receipt)) : Valid next := by
  simp [OnlineSystems.transition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | cases accepted | split at accepted
  exact portfolio_valid old next request receipt valid accepted

theorem transition_advance_valid (old next : Core) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "advance"))
    (accepted : transition (some old) request = .ok (next,receipt)) : Valid next := by
  simp [OnlineSystems.transition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | cases accepted | split at accepted
  · have invariant := perform_valid _ _ _ _ (by assumption)
    exact invariant
  · cases accepted

theorem transition_migrate_valid (old next : Core) (request receipt : Json)
    (parsed : request.getObjVal? "op" = .ok (.str "migrate"))
    (accepted : transition (some old) request = .ok (next,receipt)) : Valid next := by
  simp [OnlineSystems.transition,parsed,bind,Except.bind,pure,Except.pure,Json.getStr?] at accepted
  repeat first | cases accepted | split at accepted
  exact migrate_valid old _ _ _ next receipt accepted

end SystemRuntimeProofs
