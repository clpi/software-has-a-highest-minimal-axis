import OnlineController
import ParetoPolicy
import PolicyAtlas
import OnlinePareto

namespace OnlinePolicy

open Lean OptimalController ParetoPolicy

def weightOf (weights : List Nat) (i : Nat) : Nat := (weights[i]?).getD 0

def Ledger (dimensions : Nat) (spent budget initial : List Nat) : Prop :=
  ∀ i : Fin dimensions, weightOf spent i.val + weightOf budget i.val = weightOf initial i.val

instance (dimensions : Nat) (spent budget initial : List Nat) : Decidable (Ledger dimensions spent budget initial) := by
  unfold Ledger
  infer_instance

structure Packed where
  n : Nat
  a : Nat
  o : Nat
  horizon : Nat
  table : OnlineController.Table n a o
  weights : List Nat
  budget : List Nat
  initialBound : List Nat
  state : Fin (n + 1)
  records : {rs : List (Record (Fin (n + 1)) (a + 1) (o + 1) horizon) //
    rs = cache (OnlineController.componentModel table) table.raw.dimensions horizon state}
  pareto : ParametricPareto.Certified
  axes : pareto.val.axes = List.range table.raw.dimensions
  catalogue : pareto.val.catalogue = ParetoPolicy.boundedCatalogue
    (OnlineController.componentModel table) table.raw.dimensions horizon state (weightOf budget)
  feasible : pareto.val.catalogue ≠ []
  nextSeq : Nat
  epoch : Nat
  spent : List Nat
  ledger : Ledger table.raw.dimensions spent budget initialBound
  cumulativeProfiles : Nat
  cumulativeComparisons : Nat
  atlas : PolicyAtlas.Atlas (OnlineController.componentModel table) table.raw.dimensions horizon
  aspiration : Option ParetoAspiration.Parameters
  coldProfiles : Nat
  coldComparisons : Nat

def preferenceOf (packed : Packed) : ParetoAspiration.Preference :=
  match packed.aspiration with
  | none => .linear packed.weights
  | some parameters => .aspiration parameters

def withPreference (packed : Packed) (preference : ParetoAspiration.Preference) : Packed :=
  match preference with
  | .linear weights => {packed with weights := weights, aspiration := none}
  | .aspiration parameters => {packed with aspiration := some parameters}

def selected (packed : Packed) : Option ParametricPareto.Point :=
  ParetoAspiration.Preference.select packed.pareto.val (preferenceOf packed)

def selectedRecord (packed : Packed) :
    Option (Record (Fin (packed.n + 1)) (packed.a + 1) (packed.o + 1) packed.horizon) := do
  let p ← selected packed
  packed.records.val.find? (fun r => r.id == p.id)

def policyJson {a o : Nat} : {h : Nat} → Policy (Fin a) (Fin o) h → Json
  | 0, .stop => Json.null
  | _ + 1, .step action after => Json.mkObj [("action", toJson action.val),
      ("after", toJson ((List.finRange o).map (fun out => policyJson (after out))))]

def firstAction {a o : Nat} : {h : Nat} → Policy (Fin a) (Fin o) h → Option Nat
  | 0, .stop => none
  | _ + 1, .step action _ => some action.val

def rootAction {a o : Nat} : {h : Nat} → Policy (Fin a) (Fin o) h → Option (Fin a)
  | 0, .stop => none
  | _ + 1, .step action _ => some action

def sourceJson {n a : Nat} : Source (Fin n) (Fin a) → Json
  | .terminal s => Json.arr #[toJson "terminal", toJson s.val]
  | .branch s a => Json.arr #[toJson "branch", toJson s.val, toJson a.val]

def recordJson {n a o h : Nat} (r : Record (Fin n) a o h) : Json :=
  Json.mkObj [("id", toJson r.id), ("admitted", toJson r.admitted),
    ("profile", toJson r.profile), ("dependencies", toJson (r.dependencies.map sourceJson))]

def pointJson (p : ParametricPareto.Point) : Json :=
  Json.mkObj [("id", toJson p.id), ("profile", toJson p.profile)]

def atlasLayerJson {n a o h d : Nat} {M : Model Nat (Fin n) (Fin a) (Fin o)}
    (layer : PolicyAtlas.Layer M d h) : List Json :=
  (List.finRange n).map (fun s =>
    let work := layer.work.get s
    Json.mkObj [("state", toJson s.val), ("remaining", toJson h),
      ("recomputed_ids", toJson work.profileIds), ("profiles_reused", toJson work.profilesReused),
      ("comparisons_needed", toJson work.comparisons), ("comparisons_reused", toJson work.comparisonsReused)])

def atlasWorkJson {n a o d : Nat} {M : Model Nat (Fin n) (Fin a) (Fin o)} :
    {h : Nat} → PolicyAtlas.Atlas M d h → List Json
  | 0, .zero layer => atlasLayerJson layer
  | _ + 1, .succ layer lower => atlasWorkJson lower ++ atlasLayerJson layer

def observe (packed : Packed) (profileIds : List Nat) (reusedProfiles comparisons reusedComparisons : Nat)
    (reset : Bool) (atlasChanged : Bool := false) : Json :=
  let picked := selected packed
  let record := selectedRecord packed
  let atlasProfiles := if atlasChanged then PolicyAtlas.profileWork packed.atlas else 0
  let atlasComparisons := if atlasChanged then PolicyAtlas.comparisonWork packed.atlas else 0
  let result := [("objective", toJson (if packed.aspiration.isSome then "aspiration-coordinatewise-worst" else "weighted-coordinatewise-worst")),
    ("state", toJson packed.state.val), ("remaining", toJson packed.horizon),
    ("next_seq", toJson packed.nextSeq), ("epoch", toJson packed.epoch),
    ("weights", toJson packed.weights), ("spent", toJson packed.spent),
    ("budget", toJson packed.budget), ("initial_bound", toJson packed.initialBound),
    ("selected", match picked with | none => Json.null | some p => pointJson p),
    ("action", match record with | none => Json.null | some r => toJson (firstAction r.policy)),
    ("policy", match record with | none => Json.null | some r => policyJson r.policy),
    ("weighted_cost", match picked with
      | none => Json.null
      | some p => toJson (ParametricPareto.weighted packed.pareto.val.axes (weightOf packed.weights) p)),
    ("policies", toJson (packed.records.val.map recordJson)),
    ("catalogue", toJson (packed.pareto.val.catalogue.map pointJson)),
    ("frontier", toJson ((ParametricPareto.frontier packed.pareto.val).map pointJson)),
    ("comparisons", toJson (packed.pareto.val.comparisons.map (fun c =>
      Json.arr #[toJson c.left.id, toJson c.right.id, toJson c.value]))),
    ("profiles_needed", toJson profileIds.length), ("profiles_reused", toJson reusedProfiles),
    ("recomputed_ids", toJson profileIds), ("comparisons_needed", toJson comparisons),
    ("comparisons_reused", toJson reusedComparisons),
    ("atlas_scope", toJson "all-states-all-remaining-horizons"),
    ("comparison_scope", toJson "unrestricted-policy-cell"),
    ("atlas_cells", toJson ((packed.n + 1) * (packed.horizon + 1))),
    ("atlas_records", toJson (PolicyAtlas.recordCount packed.atlas)),
    ("atlas_comparisons", toJson (PolicyAtlas.matrixCount packed.atlas)),
    ("atlas_profiles_needed", toJson atlasProfiles),
    ("atlas_profiles_reused", toJson (if atlasChanged then PolicyAtlas.profileReuse packed.atlas else PolicyAtlas.recordCount packed.atlas)),
    ("atlas_comparisons_needed", toJson atlasComparisons),
    ("atlas_comparisons_reused", toJson (if atlasChanged then PolicyAtlas.comparisonReuse packed.atlas else PolicyAtlas.matrixCount packed.atlas)),
    ("atlas_updates", toJson (if atlasChanged then atlasWorkJson packed.atlas else [])),
    ("cold_profiles_needed", toJson (if reset then atlasProfiles else 0)),
    ("cold_comparisons_needed", toJson (if reset then atlasComparisons else 0)),
    ("revision_profiles_needed", toJson (if reset then 0 else atlasProfiles)),
    ("revision_comparisons_needed", toJson (if reset then 0 else atlasComparisons)),
    ("cumulative_profiles", toJson packed.cumulativeProfiles),
    ("cumulative_comparisons", toJson packed.cumulativeComparisons),
    ("cumulative_cold_profiles", toJson packed.coldProfiles),
    ("cumulative_cold_comparisons", toJson packed.coldComparisons),
    ("cumulative_revision_profiles", toJson (packed.cumulativeProfiles - packed.coldProfiles)),
    ("cumulative_revision_comparisons", toJson (packed.cumulativeComparisons - packed.coldComparisons)),
    ("problem_reset", toJson reset)]
  Json.mkObj (result ++ if packed.aspiration.isSome then
    [("preference", OnlinePareto.preferenceJson (preferenceOf packed)),
     ("objective_cost", match picked with
      | none => Json.null
      | some p => toJson (ParetoAspiration.Preference.objective packed.pareto.val.axes (preferenceOf packed) p))] else [])

def observeWork (packed : Packed) (reset : Bool) : Json :=
  let work := (PolicyAtlas.top packed.atlas).work.get packed.state
  observe packed work.profileIds work.profilesReused work.comparisons work.comparisonsReused reset true

def observeIdle (packed : Packed) : Json :=
  observe packed [] packed.records.val.length 0
    ((PolicyAtlas.top packed.atlas).paretos.get packed.state).val.comparisons.length false

def initialPoint (axes : List Nat) (catalogue : List ParametricPareto.Point) (weights : List Nat) :
    ParametricPareto.Point :=
  (ParametricPareto.choose (ParametricPareto.key axes (weightOf weights)) catalogue).getD ⟨0, []⟩

theorem initialPoint_mem (axes : List Nat) (catalogue : List ParametricPareto.Point) (weights : List Nat)
    (hne : catalogue ≠ []) : initialPoint axes catalogue weights ∈ catalogue := by
  cases h : ParametricPareto.choose (ParametricPareto.key axes (weightOf weights)) catalogue with
  | none => exact False.elim (hne ((ParametricPareto.choose_none _ _).mp h))
  | some p => simpa [initialPoint, h] using (ParametricPareto.choose_correct _ _ p h).1

def initialBudget (dimensions : Nat) (p : ParametricPareto.Point) : List Nat :=
  (List.range dimensions).map (fun i => (ParametricPareto.cost p i).toNat)

theorem initialBudget_fits (dimensions : Nat) (p : ParametricPareto.Point) :
    within dimensions (weightOf (initialBudget dimensions p)) p = true := by
  apply (within_exact dimensions _ p).mpr
  intro i hi
  simp only [weightOf, initialBudget, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]
  change ParametricPareto.cost p i ≤ ((ParametricPareto.cost p i).toNat : Int)
  omega

def initialPreferencePoint (full : ParametricPareto.Certified) (weights : List Nat)
    (aspiration : Option ParetoAspiration.Parameters) : ParametricPareto.Point :=
  match aspiration with
  | none => initialPoint full.val.axes full.val.catalogue weights
  | some parameters => (ParetoAspiration.Preference.select full.val (.aspiration parameters)).getD ⟨0, []⟩

theorem initialPreferencePoint_mem (full : ParametricPareto.Certified) (weights : List Nat)
    (aspiration : Option ParetoAspiration.Parameters) (nonempty : full.val.catalogue ≠ []) :
    initialPreferencePoint full weights aspiration ∈ full.val.catalogue := by
  cases aspiration with
  | none => exact initialPoint_mem _ _ _ nonempty
  | some parameters =>
    obtain ⟨p, hp⟩ := ParetoAspiration.Preference.selects_nonempty full.val full.property (.aspiration parameters) nonempty
    simp only [initialPreferencePoint, hp, Option.getD_some]
    exact (ParetoAspiration.Preference.selected_nondominated full.val full.property (.aspiration parameters) p hp).1

def start (input : OnlineController.Input) (weights : List Nat) (horizon : Nat)
    (state : Fin (input.n + 1)) (aspiration : Option ParetoAspiration.Parameters := none) : Packed :=
  let atlas := PolicyAtlas.build (OnlineController.componentModel input.table) input.table.raw.dimensions horizon
  let layer := PolicyAtlas.top atlas
  let records := layer.records.get state
  let full := layer.paretos.get state
  have fullExact : full.val.catalogue = ParetoPolicy.catalogue (OnlineController.componentModel input.table)
      input.table.raw.dimensions horizon state := by
    rw [layer.catalogueExact, layer.recordsExact, cache_catalogue_exact]
  have fullNonempty : full.val.catalogue ≠ [] := by
    rw [fullExact]
    exact catalogue_nonempty _ _ _ _
  let p := initialPreferencePoint full weights aspiration
  let budget := initialBudget input.table.raw.dimensions p
  let pareto := PolicyAtlas.project layer state (weightOf budget)
  have catalogueExact := PolicyAtlas.project_catalogue layer state (weightOf budget)
  have feasible : pareto.val.catalogue ≠ [] := by
    have hp : p ∈ pareto.val.catalogue := by
      change p ∈ (cacheCatalogue records).filter _
      apply List.mem_filter.mpr
      rw [← layer.catalogueExact state]
      exact ⟨initialPreferencePoint_mem full weights aspiration fullNonempty, initialBudget_fits _ p⟩
    intro he
    rw [he] at hp
    simp at hp
  have ledger : Ledger input.table.raw.dimensions (List.replicate input.table.raw.dimensions 0) budget budget := by
    intro i
    simp [weightOf, i.isLt]
  let profileWork := PolicyAtlas.profileWork atlas
  let comparisonWork := PolicyAtlas.comparisonWork atlas
  ⟨input.n, input.a, input.o, horizon, input.table, weights, budget, budget, state,
    ⟨records, layer.recordsExact state⟩, pareto, rfl, catalogueExact, feasible, 1, 0,
    List.replicate input.table.raw.dimensions 0, ledger, profileWork, comparisonWork,
    atlas, aspiration, profileWork, comparisonWork⟩

def revisedIds (old : Packed) (table : OnlineController.Table old.n old.a old.o) : List Nat :=
  (old.records.val.filter (fun r => !(r.dependencies.all
    (sameSource (OnlineController.componentModel old.table) (OnlineController.componentModel table)
      old.table.raw.dimensions)))).map (fun r => r.id)

def revise (old : Packed) (input : OnlineController.Input) (weights : List Nat) : Except String Packed := do
  if hn : input.n = old.n then
    if ha : input.a = old.a then
      if ho : input.o = old.o then
        let table : OnlineController.Table old.n old.a old.o := hn ▸ ha ▸ ho ▸ input.table
        if hd : table.raw.dimensions = old.table.raw.dimensions then
          let atlas : PolicyAtlas.Atlas (OnlineController.componentModel table) table.raw.dimensions old.horizon := by
            rw [hd]
            exact PolicyAtlas.revise (OnlineController.componentModel old.table)
              (OnlineController.componentModel table) old.table.raw.dimensions old.atlas
          let layer := PolicyAtlas.top atlas
          let records := layer.records.get old.state
          let pareto := PolicyAtlas.project layer old.state (weightOf old.budget)
          if feasible : pareto.val.catalogue ≠ [] then
            have ledger : Ledger table.raw.dimensions old.spent old.budget old.initialBound := by
              rw [hd]
              exact old.ledger
            return ⟨old.n, old.a, old.o, old.horizon, table, weights, old.budget, old.initialBound, old.state,
              ⟨records, layer.recordsExact old.state⟩, pareto, rfl,
              PolicyAtlas.project_catalogue layer old.state (weightOf old.budget), feasible,
              old.nextSeq + 1, old.epoch, old.spent, ledger,
              old.cumulativeProfiles + PolicyAtlas.profileWork atlas,
              old.cumulativeComparisons + PolicyAtlas.comparisonWork atlas,
              atlas, old.aspiration, old.coldProfiles, old.coldComparisons⟩
          else throw "model revision violates committed outcome budget"
        else throw "dimension change requires rebase"
      else throw "outcome universe change requires rebase"
    else throw "action universe change requires rebase"
  else throw "state universe change requires rebase"

def restore (old : Packed) (horizon : Nat)
    (atlas : PolicyAtlas.Atlas (OnlineController.componentModel old.table) old.table.raw.dimensions horizon)
    (state : Fin (old.n + 1)) (budget spent : List Nat) (advanceClock cold : Bool) : Except String Packed := do
  let layer := PolicyAtlas.top atlas
  let records := layer.records.get state
  let pareto := PolicyAtlas.project layer state (weightOf budget)
  if feasible : pareto.val.catalogue ≠ [] then
    if ledger : Ledger old.table.raw.dimensions spent budget old.initialBound then
      let profiles := if cold then PolicyAtlas.profileWork atlas else 0
      let comparisons := if cold then PolicyAtlas.comparisonWork atlas else 0
      return ⟨old.n, old.a, old.o, horizon, old.table, old.weights, budget, old.initialBound,
        state, ⟨records, layer.recordsExact state⟩, pareto, rfl,
        PolicyAtlas.project_catalogue layer state (weightOf budget), feasible,
        old.nextSeq + (if advanceClock then 1 else 0), old.epoch, spent, ledger,
        old.cumulativeProfiles + profiles, old.cumulativeComparisons + comparisons,
        atlas, old.aspiration, old.coldProfiles + profiles, old.coldComparisons + comparisons⟩
    else throw "outcome violates cumulative component budget"
  else throw "no policy fits residual component budget"

def reconstruct (old : Packed) (horizon : Nat) (state : Fin (old.n + 1))
    (budget spent : List Nat) (advanceClock : Bool) : Except String Packed :=
  restore old horizon (PolicyAtlas.build (OnlineController.componentModel old.table)
    old.table.raw.dimensions horizon) state budget spent advanceClock true

def acceptOutcome (old : Packed) (out : Fin (old.o + 1)) : Except String Packed := do
  let some record := selectedRecord old | throw "certified policy lookup failed"
  let some action := rootAction record.policy | throw "no remaining decision horizon"
  if out ∉ (OnlineController.componentModel old.table).outcomes old.state action then
    throw "unsupported empirical outcome"
  let nextState := (OnlineController.componentModel old.table).next old.state action out
  let spent := (List.range old.table.raw.dimensions).map (fun i =>
    (old.spent[i]?).getD 0 + (OnlineController.componentModel old.table).cost i old.state action out)
  let budget := (List.range old.table.raw.dimensions).map (fun i =>
    (old.budget[i]?).getD 0 - (OnlineController.componentModel old.table).cost i old.state action out)
  restore old (old.horizon - 1) (PolicyAtlas.previous old.atlas) nextState budget spent true false

def decodeInitial (input : OnlineController.Input) (request : Json) :
    Except String (List Nat × Option ParetoAspiration.Parameters) := do
  let weights := (← OnlinePareto.initialWeights input.table.raw.dimensions request).toList
  match request.getObjVal? "preference" with
  | .error _ => return (weights, none)
  | .ok value =>
    match ← OnlinePareto.decodePreference input.table.raw.dimensions value with
    | .linear replacement => return (replacement, none)
    | .aspiration parameters => return (weights, some parameters)

def step (old : Option Packed) (request : Json) : Except String (Packed × Json) := do
  let op ← (← request.getObjVal? "op").getStr?
  if op = "start" then
    OnlinePareto.optionalKeys request ["op", "model", "horizon", "state"] ["weights", "preference"]
    if old.isSome then throw "policy session already started"
    let input ← OnlineController.decode (← request.getObjVal? "model")
    let (weights, aspiration) ← decodeInitial input request
    let horizon ← (← request.getObjVal? "horizon").getNat?
    let state ← OnlineController.bounded (input.n + 1) (← request.getObjVal? "state")
    let next := start input weights horizon state aspiration
    return (next, observeWork next true)
  else
    let some old := old | throw "policy session not started"
    let seq ← (← request.getObjVal? "seq").getNat?
    let epoch ← (← request.getObjVal? "epoch").getNat?
    if seq != old.nextSeq || epoch != old.epoch then throw "stale policy sequence or epoch"
    if op = "parameters" then
      OnlineHma.keys request ["op", "seq", "epoch", "weights"]
      let weights ← OnlineController.costList old.table.raw.dimensions (← request.getObjVal? "weights")
      let next := {old with weights := weights, aspiration := none, nextSeq := old.nextSeq + 1}
      return (next, observeIdle next)
    else if op = "preference" then
      OnlineHma.keys request ["op", "seq", "epoch", "preference"]
      let preference ← OnlinePareto.decodePreference old.table.raw.dimensions (← request.getObjVal? "preference")
      let next := withPreference {old with nextSeq := old.nextSeq + 1} preference
      return (next, observeIdle next)
    else if op = "revise" then
      OnlinePareto.optionalKeys request ["op", "seq", "epoch", "model", "weights"] ["preference"]
      let input ← OnlineController.decode (← request.getObjVal? "model")
      let weights ← OnlineController.costList input.table.raw.dimensions (← request.getObjVal? "weights")
      let requestedPreference ← match request.getObjVal? "preference" with
        | .error _ => pure none
        | .ok value => pure (some (← OnlinePareto.decodePreference input.table.raw.dimensions value))
      let next ← revise old input weights
      let next := match requestedPreference with
        | none => next
        | some preference => withPreference next preference
      return (next, observeWork next false)
    else if op = "outcome" then
      OnlineHma.keys request ["op", "seq", "epoch", "outcome"]
      let out ← OnlineController.bounded (old.o + 1) (← request.getObjVal? "outcome")
      let next ← acceptOutcome old out
      return (next, observeIdle next)
    else if op = "rebase" then
      OnlinePareto.optionalKeys request ["op", "seq", "epoch", "model", "horizon", "state"] ["weights", "preference"]
      let input ← OnlineController.decode (← request.getObjVal? "model")
      let (weights, aspiration) ← decodeInitial input request
      let horizon ← (← request.getObjVal? "horizon").getNat?
      let state ← OnlineController.bounded (input.n + 1) (← request.getObjVal? "state")
      let fresh := start input weights horizon state aspiration
      let next := {fresh with
        nextSeq := old.nextSeq + 1
        epoch := old.epoch + 1
        cumulativeProfiles := old.cumulativeProfiles + fresh.cumulativeProfiles
        cumulativeComparisons := old.cumulativeComparisons + fresh.cumulativeComparisons
        coldProfiles := old.coldProfiles + fresh.coldProfiles
        coldComparisons := old.coldComparisons + fresh.coldComparisons}
      return (next, observeWork next true)
    else if op = "inspect" || op = "checkpoint" then
      OnlineHma.keys request ["op", "seq", "epoch"]
      if op = "inspect" then return (old, observeIdle old)
      let next ← reconstruct old old.horizon old.state old.budget old.spent false
      return (next, observeWork next true)
    else throw "unknown policy operation"

theorem selected_catalogue (packed : Packed) (p : ParametricPareto.Point)
    (h : selected packed = some p) : p ∈ ParetoPolicy.catalogue
      (OnlineController.componentModel packed.table) packed.table.raw.dimensions packed.horizon packed.state := by
  have hp := ParetoAspiration.Preference.selected_global packed.pareto.val packed.pareto.property
    (preferenceOf packed) p h
  have hm := (ParametricPareto.frontier_exact packed.pareto.val packed.pareto.property p).mp hp.1
  rw [packed.catalogue] at hm
  exact (List.mem_filter.mp hm.1).1

theorem selected_bounded (packed : Packed) (p : ParametricPareto.Point)
    (h : selected packed = some p) : p ∈ ParetoPolicy.boundedCatalogue
      (OnlineController.componentModel packed.table) packed.table.raw.dimensions packed.horizon packed.state
        (weightOf packed.budget) := by
  have hp := ParetoAspiration.Preference.selected_global packed.pareto.val packed.pareto.property
    (preferenceOf packed) p h
  have hm := (ParametricPareto.frontier_exact packed.pareto.val packed.pareto.property p).mp hp.1
  rw [packed.catalogue] at hm
  exact hm.1

theorem selected_policy_global (packed : Packed) (p : ParametricPareto.Point)
    (h : selected packed = some p) :
    (∀ policy : Policy (Fin (packed.a + 1)) (Fin (packed.o + 1)) packed.horizon,
      BudgetAdmissible (OnlineController.componentModel packed.table) packed.table.raw.dimensions
        (weightOf packed.budget) packed.state policy →
      ParetoAspiration.Preference.objective (List.range packed.table.raw.dimensions) (preferenceOf packed) p ≤
        ParetoAspiration.Preference.objective (List.range packed.table.raw.dimensions) (preferenceOf packed)
          (point (OnlineController.componentModel packed.table) packed.table.raw.dimensions 0 packed.state policy)) ∧
    (∀ policy : Policy (Fin (packed.a + 1)) (Fin (packed.o + 1)) packed.horizon,
      Admissible (OnlineController.componentModel packed.table) packed.state policy →
      ParametricPareto.dominates (List.range packed.table.raw.dimensions)
        (point (OnlineController.componentModel packed.table) packed.table.raw.dimensions 0 packed.state policy) p = false) := by
  have hp := ParetoAspiration.Preference.selected_global packed.pareto.val packed.pareto.property
    (preferenceOf packed) p h
  have hf := (ParametricPareto.frontier_exact packed.pareto.val packed.pareto.property p).mp hp.1
  constructor
  · intro policy valid
    obtain ⟨id, hid⟩ := bounded_catalogue_complete (OnlineController.componentModel packed.table)
      packed.table.raw.dimensions packed.horizon packed.state (weightOf packed.budget) policy valid
    have hm : point (OnlineController.componentModel packed.table) packed.table.raw.dimensions id packed.state policy
        ∈ packed.pareto.val.catalogue := by rw [packed.catalogue]; exact hid
    have hh := hp.2 _ hm
    rw [packed.axes] at hh
    exact hh
  · intro policy valid
    have hfront := (ParametricPareto.frontier_original packed.pareto.val packed.pareto.property p).mp hp.1
    change p ∈ FiniteFrontier.frontier packed.pareto.val.catalogue
      (ParametricPareto.dominates packed.pareto.val.axes) at hfront
    rw [packed.catalogue, packed.axes] at hfront
    exact bounded_frontier_nondominated (OnlineController.componentModel packed.table)
      packed.table.raw.dimensions packed.horizon packed.state (weightOf packed.budget) p hfront policy valid

theorem selected_policy_linear (packed : Packed) (linear : packed.aspiration = none)
    (p : ParametricPareto.Point) (h : selected packed = some p) :
    ∀ policy : Policy (Fin (packed.a + 1)) (Fin (packed.o + 1)) packed.horizon,
      BudgetAdmissible (OnlineController.componentModel packed.table) packed.table.raw.dimensions
        (weightOf packed.budget) packed.state policy →
      ParametricPareto.weighted (List.range packed.table.raw.dimensions) (weightOf packed.weights) p ≤
        ParametricPareto.weighted (List.range packed.table.raw.dimensions) (weightOf packed.weights)
          (point (OnlineController.componentModel packed.table) packed.table.raw.dimensions 0 packed.state policy) := by
  simpa [preferenceOf, linear, ParetoAspiration.Preference.objective, ParetoAspiration.Preference.weightsOf, weightOf]
    using (selected_policy_global packed p h).1

theorem catalogue_unique_ids (M : Model Nat S (Fin actions) (Fin outcomes))
    (dimensions horizon : Nat) (s : S) :
    ((ParetoPolicy.catalogue M dimensions horizon s).map ParametricPareto.Point.id).Nodup := by
  unfold ParetoPolicy.catalogue
  simp only [List.map_map, List.Nodup, List.pairwise_map, Function.comp_def, point]
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact Nat.ne_of_lt hij

theorem bounded_unique_ids (M : Model Nat S (Fin actions) (Fin outcomes))
    (dimensions horizon : Nat) (s : S) (budget : Nat → Nat) :
    ((boundedCatalogue M dimensions horizon s budget).map ParametricPareto.Point.id).Nodup := by
  unfold boundedCatalogue List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.filter
  exact List.pairwise_map.mp (catalogue_unique_ids M dimensions horizon s)

theorem session_unique_ids (packed : Packed) : ParetoAspiration.UniqueIds packed.pareto.val := by
  unfold ParetoAspiration.UniqueIds
  rw [packed.catalogue]
  exact bounded_unique_ids _ _ _ _ _

theorem every_budget_frontier_identity_reachable (packed : Packed) (p : ParametricPareto.Point)
    (frontier : p ∈ ParametricPareto.frontier packed.pareto.val) :
    selected (withPreference packed (.aspiration (ParetoAspiration.coverageParameters packed.table.raw.dimensions p))) = some p := by
  exact ParetoAspiration.Preference.every_frontier_identity_reachable packed.pareto.val packed.pareto.property
    (session_unique_ids packed) packed.table.raw.dimensions packed.axes p frontier

theorem initial_commitment_identity_reachable (full : ParametricPareto.Certified)
    (dimensions : Nat) (axes : full.val.axes = List.range dimensions)
    (unique : ParetoAspiration.UniqueIds full.val) (weights : List Nat) (p : ParametricPareto.Point)
    (frontier : p ∈ ParametricPareto.frontier full.val) :
    initialPreferencePoint full weights (some (ParetoAspiration.coverageParameters dimensions p)) = p := by
  have selected := ParetoAspiration.Preference.every_frontier_identity_reachable full.val full.property
    unique dimensions axes p frontier
  simp [initialPreferencePoint, selected]

theorem unrestricted_cell_unique {states actions outcomes dimensions horizon : Nat}
    {M : Model Nat (Fin states) (Fin actions) (Fin outcomes)} (layer : PolicyAtlas.Layer M dimensions horizon) (state : Fin states) :
    ParetoAspiration.UniqueIds (layer.paretos.get state).val := by
  unfold ParetoAspiration.UniqueIds
  rw [layer.catalogueExact, layer.recordsExact, cache_catalogue_exact]
  exact catalogue_unique_ids _ _ _ _

theorem start_aspiration_identity (input : OnlineController.Input) (weights : List Nat) (horizon : Nat)
    (state : Fin (input.n + 1)) (p : ParametricPareto.Point)
    (frontier : p ∈ ParametricPareto.frontier ((PolicyAtlas.top
      (PolicyAtlas.build (OnlineController.componentModel input.table) input.table.raw.dimensions horizon)).paretos.get state).val) :
    selected (start input weights horizon state
      (some (ParetoAspiration.coverageParameters input.table.raw.dimensions p))) = some p := by
  let atlas := PolicyAtlas.build (OnlineController.componentModel input.table) input.table.raw.dimensions horizon
  let layer := PolicyAtlas.top atlas
  let full := layer.paretos.get state
  let parameters := ParetoAspiration.coverageParameters input.table.raw.dimensions p
  let fresh := start input weights horizon state (some parameters)
  have first : initialPreferencePoint full weights (some parameters) = p :=
    initial_commitment_identity_reachable full input.table.raw.dimensions (layer.axesExact state)
      (unrestricted_cell_unique layer state) weights p frontier
  have budget : fresh.budget = initialBudget input.table.raw.dimensions p := by
    change initialBudget _ (initialPreferencePoint full weights (some parameters)) = _
    rw [first]
  have fullCatalogue : full.val.catalogue = ParetoPolicy.catalogue (OnlineController.componentModel input.table)
      input.table.raw.dimensions horizon state := by
    rw [layer.catalogueExact, layer.recordsExact, cache_catalogue_exact]
  have freshCatalogue : fresh.pareto.val.catalogue =
      full.val.catalogue.filter (within input.table.raw.dimensions (weightOf fresh.budget)) := by
    rw [fresh.catalogue, fullCatalogue]
    rfl
  have fullMember := (ParametricPareto.frontier_exact full.val full.property p).mp frontier
  have retained : p ∈ ParametricPareto.frontier fresh.pareto.val := by
    apply (ParametricPareto.frontier_exact fresh.pareto.val fresh.pareto.property p).mpr
    constructor
    · rw [freshCatalogue]
      apply List.mem_filter.mpr
      exact ⟨fullMember.1, by rw [budget]; exact initialBudget_fits _ p⟩
    · intro q hq
      rw [freshCatalogue] at hq
      have hh := fullMember.2 q (List.mem_filter.mp hq).1
      rw [layer.axesExact] at hh
      rw [fresh.axes]
      exact hh
  exact ParetoAspiration.Preference.every_frontier_identity_reachable fresh.pareto.val fresh.pareto.property
    (session_unique_ids fresh) fresh.table.raw.dimensions fresh.axes p retained

theorem selectedRecord_corresponds (packed : Packed)
    (record : Record (Fin (packed.n + 1)) (packed.a + 1) (packed.o + 1) packed.horizon)
    (h : selectedRecord packed = some record) :
    BudgetAdmissible (OnlineController.componentModel packed.table) packed.table.raw.dimensions
      (weightOf packed.budget) packed.state record.policy ∧
      ∃ p, selected packed = some p ∧
        p = point (OnlineController.componentModel packed.table) packed.table.raw.dimensions
          record.id packed.state record.policy := by
  cases hp : selected packed with
  | none => simp [selectedRecord, hp] at h
  | some p =>
    have hr : packed.records.val.find? (fun r => r.id == p.id) = some record := by
      simpa [selectedRecord, hp] using h
    have hrid : record.id = p.id := by simpa using List.find?_some hr
    have hrmem := List.mem_of_find?_eq_some hr
    rw [packed.records.property] at hrmem
    have lookupRecord := (cache_record_lookup (OnlineController.componentModel packed.table)
      packed.table.raw.dimensions packed.horizon packed.state record hrmem).1
    obtain ⟨policy, lookupPolicy, valid, he⟩ := catalogue_lookup (OnlineController.componentModel packed.table)
      packed.table.raw.dimensions packed.horizon packed.state p (selected_catalogue packed p hp)
    rw [hrid, lookupPolicy] at lookupRecord
    have hpolicy : policy = record.policy := Option.some.inj lookupRecord
    rw [hpolicy] at valid he
    have hw := (List.mem_filter.mp (selected_bounded packed p hp)).2
    rw [he] at hw
    have hb := (point_within (OnlineController.componentModel packed.table) packed.table.raw.dimensions
      p.id (weightOf packed.budget) packed.state record.policy).mp hw
    exact ⟨⟨valid, hb⟩, p, rfl, by simpa [hrid] using he⟩

theorem selected_prefix_bound (packed : Packed)
    (record : Record (Fin (packed.n + 1)) (packed.a + 1) (packed.o + 1) packed.horizon)
    (h : selectedRecord packed = some record) :
    ∀ i : Fin packed.table.raw.dimensions,
      weightOf packed.spent i.val + worst (OnlineController.componentModel packed.table) i.val packed.state record.policy ≤
        weightOf packed.initialBound i.val := by
  intro i
  have bound := (selectedRecord_corresponds packed record h).1.2 i.val i.isLt
  have ledger := packed.ledger i
  omega

theorem root_outcome_feasible (M : Model Nat S (Fin a) (Fin o)) (dimensions horizon : Nat)
    (budget : Nat → Nat) (state : S) (policy : Policy (Fin a) (Fin o) horizon)
    (action : Fin a) (ha : rootAction policy = some action)
    (valid : BudgetAdmissible M dimensions budget state policy)
    (out : Fin o) (supported : out ∈ M.outcomes state action) :
    (∀ i, i < dimensions → M.cost i state action out ≤ budget i) ∧
      boundedCatalogue M dimensions (horizon - 1) (M.next state action out)
        (fun i => budget i - M.cost i state action out) ≠ [] := by
  cases horizon with
  | zero => cases policy; simp [rootAction] at ha
  | succ h =>
    cases policy with
    | step act after =>
      have he : act = action := by simpa [rootAction] using ha
      subst action
      exact ⟨(budget_continuation M dimensions h budget state act after valid out supported).1,
        budget_continuation_exists M dimensions h budget state act after valid out supported⟩

theorem mapped_value (dimensions : Nat) (f : Nat → Nat) (i : Nat) (hi : i < dimensions) :
    weightOf ((List.range dimensions).map f) i = f i := by
  simp only [weightOf, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem within_budget_congr (dimensions : Nat) (left right : Nat → Nat)
    (same : ∀ i, i < dimensions → left i = right i) (p : ParametricPareto.Point) :
    within dimensions left p = within dimensions right p := by
  apply all_congr
  intro i hi
  rw [same i (List.mem_range.mp hi)]

theorem bounded_budget_congr (M : Model Nat S (Fin a) (Fin o)) (dimensions horizon : Nat)
    (state : S) (left right : Nat → Nat) (same : ∀ i, i < dimensions → left i = right i) :
    boundedCatalogue M dimensions horizon state left = boundedCatalogue M dimensions horizon state right := by
  unfold boundedCatalogue
  have he : within dimensions left = within dimensions right := by
    funext p
    exact within_budget_congr dimensions left right same p
  rw [he]

theorem restore_accepts (old : Packed) (horizon : Nat)
    (atlas : PolicyAtlas.Atlas (OnlineController.componentModel old.table) old.table.raw.dimensions horizon)
    (state : Fin (old.n + 1)) (budget spent : List Nat) (advanceClock cold : Bool)
    (feasible : boundedCatalogue (OnlineController.componentModel old.table) old.table.raw.dimensions
      horizon state (weightOf budget) ≠ [])
    (ledger : Ledger old.table.raw.dimensions spent budget old.initialBound) :
    ∃ next, restore old horizon atlas state budget spent advanceClock cold = .ok next := by
  have hf : (PolicyAtlas.project (PolicyAtlas.top atlas) state (weightOf budget)).val.catalogue ≠ [] := by
    rw [PolicyAtlas.project_catalogue]
    exact feasible
  unfold restore
  dsimp only
  rw [dif_pos hf, dif_pos ledger]
  exact ⟨_, rfl⟩

theorem reconstruct_accepts (old : Packed) (horizon : Nat) (state : Fin (old.n + 1))
    (budget spent : List Nat) (advanceClock : Bool)
    (feasible : boundedCatalogue (OnlineController.componentModel old.table) old.table.raw.dimensions
      horizon state (weightOf budget) ≠ [])
    (ledger : Ledger old.table.raw.dimensions spent budget old.initialBound) :
    ∃ next, reconstruct old horizon state budget spent advanceClock = .ok next :=
  restore_accepts old horizon _ state budget spent advanceClock true feasible ledger

theorem selected_outcome_accepts (old : Packed)
    (record : Record (Fin (old.n + 1)) (old.a + 1) (old.o + 1) old.horizon)
    (recordFound : selectedRecord old = some record) (action : Fin (old.a + 1))
    (actionFound : rootAction record.policy = some action) (out : Fin (old.o + 1))
    (supported : out ∈ (OnlineController.componentModel old.table).outcomes old.state action) :
    ∃ next, acceptOutcome old out = .ok next := by
  have valid := (selectedRecord_corresponds old record recordFound).1
  have bound := root_outcome_feasible (OnlineController.componentModel old.table)
    old.table.raw.dimensions old.horizon (weightOf old.budget) old.state record.policy
    action actionFound valid out supported
  let spent := (List.range old.table.raw.dimensions).map (fun i =>
    weightOf old.spent i + (OnlineController.componentModel old.table).cost i old.state action out)
  let budget := (List.range old.table.raw.dimensions).map (fun i =>
    weightOf old.budget i - (OnlineController.componentModel old.table).cost i old.state action out)
  have budgetValues : ∀ i, i < old.table.raw.dimensions → weightOf budget i =
      weightOf old.budget i - (OnlineController.componentModel old.table).cost i old.state action out := by
    intro i hi
    exact mapped_value _ _ i hi
  have feasible : boundedCatalogue (OnlineController.componentModel old.table) old.table.raw.dimensions
      (old.horizon - 1) ((OnlineController.componentModel old.table).next old.state action out)
      (weightOf budget) ≠ [] := by
    rw [bounded_budget_congr _ _ _ _ _ _ budgetValues]
    exact bound.2
  have ledger : Ledger old.table.raw.dimensions spent budget old.initialBound := by
    intro i
    change weightOf spent i.val + weightOf budget i.val = _
    rw [mapped_value _ _ i.val i.isLt, budgetValues i.val i.isLt]
    exact budget_ledger_step _ _ _ _ (old.ledger i) (bound.1 i.val i.isLt)
  obtain ⟨next, hn⟩ := restore_accepts old (old.horizon - 1) (PolicyAtlas.previous old.atlas)
    ((OnlineController.componentModel old.table).next old.state action out) budget spent true false feasible ledger
  refine ⟨next, ?_⟩
  simpa [acceptOutcome, recordFound, actionFound, supported, budget, spent, weightOf] using hn

theorem start_profile_work_exact (input : OnlineController.Input) (weights : List Nat) (horizon : Nat)
    (state : Fin (input.n + 1)) (aspiration : Option ParetoAspiration.Parameters) :
    (start input weights horizon state aspiration).cumulativeProfiles =
      (input.n + 1) * PolicyAtlas.policyVolume (input.a + 1) (input.o + 1) horizon :=
  PolicyAtlas.build_profile_count _ _ _

theorem start_comparison_work_exact (input : OnlineController.Input) (weights : List Nat) (horizon : Nat)
    (state : Fin (input.n + 1)) (aspiration : Option ParetoAspiration.Parameters) :
    (start input weights horizon state aspiration).cumulativeComparisons =
      PolicyAtlas.matrixVolume (OnlineController.componentModel input.table) input.table.raw.dimensions horizon :=
  PolicyAtlas.build_comparison_count _ _ _

theorem revision_cumulative_work (old : Packed) (input : OnlineController.Input) (weights : List Nat)
    (next : Packed) (accepted : revise old input weights = .ok next) :
    next.cumulativeProfiles = old.cumulativeProfiles + PolicyAtlas.profileWork next.atlas ∧
      next.cumulativeComparisons = old.cumulativeComparisons + PolicyAtlas.comparisonWork next.atlas ∧
      next.coldProfiles = old.coldProfiles ∧ next.coldComparisons = old.coldComparisons := by
  unfold revise at accepted
  split at accepted
  next hn =>
    split at accepted
    next ha =>
      split at accepted
      next ho =>
        dsimp only at accepted
        split at accepted
        next hd =>
          split at accepted
          next feasible => cases accepted; exact ⟨rfl,rfl,rfl,rfl⟩
          next denied => cases accepted
        next denied => cases accepted
      next denied => cases accepted
    next denied => cases accepted
  next denied => cases accepted

theorem restore_cumulative_work (old : Packed) (horizon : Nat)
    (atlas : PolicyAtlas.Atlas (OnlineController.componentModel old.table) old.table.raw.dimensions horizon)
    (state : Fin (old.n + 1)) (budget spent : List Nat) (advanceClock cold : Bool) (next : Packed)
    (accepted : restore old horizon atlas state budget spent advanceClock cold = .ok next) :
    next.cumulativeProfiles = old.cumulativeProfiles + (if cold then PolicyAtlas.profileWork atlas else 0) ∧
      next.cumulativeComparisons = old.cumulativeComparisons + (if cold then PolicyAtlas.comparisonWork atlas else 0) ∧
      next.coldProfiles = old.coldProfiles + (if cold then PolicyAtlas.profileWork atlas else 0) ∧
      next.coldComparisons = old.coldComparisons + (if cold then PolicyAtlas.comparisonWork atlas else 0) := by
  unfold restore at accepted
  dsimp only at accepted
  split at accepted
  next feasible =>
    split at accepted
    next ledger => cases accepted; exact ⟨rfl,rfl,rfl,rfl⟩
    next denied => cases accepted
  next denied => cases accepted

theorem restore_reuses_atlas (old : Packed) (horizon : Nat)
    (atlas : PolicyAtlas.Atlas (OnlineController.componentModel old.table) old.table.raw.dimensions horizon)
    (state : Fin (old.n + 1)) (budget spent : List Nat) (advanceClock cold : Bool) (next : Packed)
    (accepted : restore old horizon atlas state budget spent advanceClock cold = .ok next) :
    HEq next.atlas atlas := by
  unfold restore at accepted
  dsimp only at accepted
  split at accepted
  next feasible =>
    split at accepted
    next ledger => cases accepted; rfl
    next denied => cases accepted
  next denied => cases accepted

theorem restore_no_evaluations (old : Packed) (horizon : Nat)
    (atlas : PolicyAtlas.Atlas (OnlineController.componentModel old.table) old.table.raw.dimensions horizon)
    (state : Fin (old.n + 1)) (budget spent : List Nat) (advanceClock : Bool) (next : Packed)
    (accepted : restore old horizon atlas state budget spent advanceClock false = .ok next) :
    next.cumulativeProfiles = old.cumulativeProfiles ∧ next.cumulativeComparisons = old.cumulativeComparisons ∧
      next.coldProfiles = old.coldProfiles ∧ next.coldComparisons = old.coldComparisons := by
  unfold restore at accepted
  dsimp only at accepted
  split at accepted
  next feasible =>
    split at accepted
    next ledger => cases accepted; simp
    next denied => cases accepted
  next denied => cases accepted

theorem outcome_reuses_lower_atlas (old : Packed) (out : Fin (old.o + 1)) (next : Packed)
    (accepted : acceptOutcome old out = .ok next) : HEq next.atlas (PolicyAtlas.previous old.atlas) := by
  cases hr : selectedRecord old with
  | none => simp [acceptOutcome, hr] at accepted
  | some record =>
    cases ha : rootAction record.policy with
    | none => simp [acceptOutcome, hr, ha] at accepted
    | some action =>
      by_cases hs : out ∈ (OnlineController.componentModel old.table).outcomes old.state action
      · simp only [acceptOutcome, hr, ha, hs, not_true_eq_false, ↓reduceIte] at accepted
        exact restore_reuses_atlas old _ _ _ _ _ _ _ next accepted
      · simp [acceptOutcome, hr, ha, hs] at accepted
        cases accepted

theorem outcome_no_evaluations (old : Packed) (out : Fin (old.o + 1)) (next : Packed)
    (accepted : acceptOutcome old out = .ok next) :
    next.cumulativeProfiles = old.cumulativeProfiles ∧ next.cumulativeComparisons = old.cumulativeComparisons ∧
      next.coldProfiles = old.coldProfiles ∧ next.coldComparisons = old.coldComparisons := by
  cases hr : selectedRecord old with
  | none => simp [acceptOutcome, hr] at accepted
  | some record =>
    cases ha : rootAction record.policy with
    | none => simp [acceptOutcome, hr, ha] at accepted
    | some action =>
      by_cases hs : out ∈ (OnlineController.componentModel old.table).outcomes old.state action
      · simp only [acceptOutcome, hr, ha, hs, not_true_eq_false, ↓reduceIte] at accepted
        exact restore_no_evaluations old _ _ _ _ _ _ next accepted
      · simp [acceptOutcome, hr, ha, hs] at accepted
        cases accepted

def outcomePrefix : Packed → List Nat → Except String Packed
  | old, [] => .ok old
  | old, out :: rest =>
      if h : out < old.o + 1 then do
        let next ← acceptOutcome old ⟨out, h⟩
        outcomePrefix next rest
      else .error "outcome outside declared carrier"

theorem every_outcome_prefix_no_evaluations (old next : Packed) (outcomes : List Nat)
    (accepted : outcomePrefix old outcomes = .ok next) :
    next.cumulativeProfiles = old.cumulativeProfiles ∧ next.cumulativeComparisons = old.cumulativeComparisons ∧
      next.coldProfiles = old.coldProfiles ∧ next.coldComparisons = old.coldComparisons := by
  induction outcomes generalizing old with
  | nil => cases accepted; exact ⟨rfl,rfl,rfl,rfl⟩
  | cons out rest ih =>
    unfold outcomePrefix at accepted
    split at accepted
    next bounded =>
      cases hstep : acceptOutcome old ⟨out, bounded⟩ with
      | error error => simp [hstep] at accepted; cases accepted
      | ok middle =>
        have htail : outcomePrefix middle rest = .ok next := by simpa [hstep] using accepted
        have step := outcome_no_evaluations old ⟨out, bounded⟩ middle hstep
        have tail := ih middle htail
        exact ⟨tail.1.trans step.1, tail.2.1.trans step.2.1,
          tail.2.2.1.trans step.2.2.1, tail.2.2.2.trans step.2.2.2⟩
    next denied => cases accepted

theorem selectedRecord_exists (packed : Packed) :
    ∃ record, selectedRecord packed = some record := by
  obtain ⟨p, hp⟩ := ParetoAspiration.Preference.selects_nonempty packed.pareto.val packed.pareto.property
    (preferenceOf packed) packed.feasible
  have hc := selected_catalogue packed p hp
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hc
  let record := materialize (OnlineController.componentModel packed.table) packed.table.raw.dimensions
    i.val packed.state ((policies (packed.a + 1) (packed.o + 1) packed.horizon).get i)
  have hm : record ∈ packed.records.val := by
    rw [packed.records.property]
    exact List.mem_map.mpr ⟨i, (List.mem_filter.mp hi).1, rfl⟩
  have hid : record.id = p.id := congrArg ParametricPareto.Point.id he
  have existsRecord : ∃ r, r ∈ packed.records.val ∧ (r.id == p.id) = true :=
    ⟨record, hm, by simp [hid]⟩
  cases hf : packed.records.val.find? (fun r => r.id == p.id) with
  | none =>
    have some := List.find?_isSome.mpr existsRecord
    simp [hf] at some
  | some result =>
    exact ⟨result, by simp [selectedRecord, selected, hp, hf]⟩

theorem rootAction_exists {a o h : Nat} (policy : Policy (Fin a) (Fin o) h) (positive : 0 < h) :
    ∃ action, rootAction policy = some action := by
  cases h with
  | zero => omega
  | succ h => cases policy with | step a after => exact ⟨a, rfl⟩

theorem positive_session_total (packed : Packed) (positive : 0 < packed.horizon) :
    ∃ record action, selectedRecord packed = some record ∧ rootAction record.policy = some action ∧
      ∀ out, out ∈ (OnlineController.componentModel packed.table).outcomes packed.state action →
        ∃ next, acceptOutcome packed out = .ok next := by
  obtain ⟨record, hr⟩ := selectedRecord_exists packed
  obtain ⟨action, ha⟩ := rootAction_exists record.policy positive
  exact ⟨record, action, hr, ha, fun out ho => selected_outcome_accepts packed record hr action ha out ho⟩

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut state : Option Packed := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do
      let request ← Json.parse line
      step state request
    match result with
    | .error message =>
      output.putStrLn (Json.compress (Json.mkObj [("ok", toJson false), ("error", toJson message)]))
    | .ok (next, observation) =>
      state := some next
      output.putStrLn (Json.compress (Json.mkObj [("ok", toJson true), ("observation", observation)]))
    output.flush

end OnlinePolicy
