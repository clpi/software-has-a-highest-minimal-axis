import ParetoCircuitWork
import ParetoCircuitSemantics

namespace CapabilityPortfolio

open ParetoComposition

/- A capability request is an independent invocation. Offers describe actual
   provider implementations; this layer neither resets a running protocol nor
   invents a state correspondence for migration between implementations. -/
structure Offer where
  provider : Nat
  implementation : Nat
  capability : Nat
  boundary : Boundary
  profile : List Int
  deriving DecidableEq, Repr

structure Request where
  dimensions : Nat
  capabilities : List Nat
  dispatch : List Int
  switching : List Int
  budget : Option (List Int)
  deriving DecidableEq, Repr

inductive Route where
  | direct (provider : Nat)
  | hybrid
  deriving DecidableEq, Repr

structure Plan where
  route : Route
  choices : List Offer
  deriving DecidableEq, Repr

def costAt (profile : List Int) (axis : Nat) : Int := (profile[axis]?).getD 0

def validRequest (request : Request) : Bool :=
  decide (request.dispatch.length = request.dimensions ∧
    request.switching.length = request.dimensions) &&
  request.dispatch.all (fun c => decide (0 ≤ c)) &&
  request.switching.all (fun c => decide (0 ≤ c)) &&
  match request.budget with
  | none => true
  | some bound => decide (bound.length = request.dimensions)

def eligible (dimensions capability : Nat) (offer : Offer) : Bool :=
  decide (offer.capability = capability ∧ offer.profile.length = dimensions ∧
    offer.boundary.Pairwise (fun a b => a.1 < b.1))

def bindings : List Offer → Boundary
  | [] => []
  | offer :: rest => mergeBoundary offer.boundary (bindings rest)

def assignments (dimensions : Nat) (catalogue : List Offer) : List Nat → List (List Offer)
  | [] => [[]]
  | capability :: rest =>
      (catalogue.filter (eligible dimensions capability)).flatMap (fun offer =>
        ((assignments dimensions catalogue rest).filter
          (fun chosen => compatible offer.boundary (bindings chosen))).map (offer :: ·))

def Fits (dimensions : Nat) (catalogue : List Offer) : List Nat → List Offer → Prop
  | [], [] => True
  | capability :: requests, offer :: choices =>
      offer ∈ catalogue ∧ eligible dimensions capability offer = true ∧
      Fits dimensions catalogue requests choices ∧
      compatible offer.boundary (bindings choices) = true
  | _, _ => False

def providers (catalogue : List Offer) : List Nat := EvidenceArchive.distinct (catalogue.map Offer.provider)

def allFrom (provider : Nat) (choices : List Offer) : Bool :=
  choices.all (fun offer => offer.provider == provider)

def directPlans (dimensions : Nat) (catalogue : List Offer) (capabilities : List Nat)
    (provider : Nat) : List Plan :=
  ((assignments dimensions catalogue capabilities).filter (allFrom provider)).map
    (fun choices => ⟨.direct provider,choices⟩)

def candidates (request : Request) (catalogue : List Offer) : List Plan :=
  if validRequest request then
    (providers catalogue).flatMap (directPlans request.dimensions catalogue request.capabilities) ++
    (assignments request.dimensions catalogue request.capabilities).map (fun choices => ⟨.hybrid,choices⟩)
  else []

def baseCost (choices : List Offer) (axis : Nat) : Int :=
  (choices.map (fun offer => costAt offer.profile axis)).sum

def change (previous : Option Nat) (provider : Nat) : Nat :=
  match previous with
  | none => 0
  | some old => if old = provider then 0 else 1

def switchesFrom : Option Nat → List Offer → Nat
  | _, [] => 0
  | previous, offer :: rest => change previous offer.provider + switchesFrom (some offer.provider) rest

def switches (choices : List Offer) : Nat := switchesFrom none choices

def charges (plan : Plan) : Nat × Nat :=
  match plan.route with
  | .direct _ => (0,0)
  | .hybrid => (plan.choices.length,switches plan.choices)

def cost (request : Request) (plan : Plan) (axis : Nat) : Int :=
  baseCost plan.choices axis + (charges plan).1 * costAt request.dispatch axis +
    (charges plan).2 * costAt request.switching axis

def profile (request : Request) (plan : Plan) : List Int :=
  (List.range request.dimensions).map (cost request plan)

def withinBudget (request : Request) (plan : Plan) : Bool :=
  match request.budget with
  | none => true
  | some bound => decide (bound.length = request.dimensions) &&
      (List.range request.dimensions).all (fun axis => decide (cost request plan axis ≤ costAt bound axis))

def feasible (request : Request) (catalogue : List Offer) : List Plan :=
  (candidates request catalogue).filter (withinBudget request)

def dominates (request : Request) (better worse : Plan) : Bool :=
  FiniteFrontier.strictPareto (List.range request.dimensions) (cost request) better worse

def frontier (request : Request) (catalogue : List Offer) : List Plan :=
  FiniteFrontier.frontier (feasible request catalogue) (dominates request)

def directFrontier (request : Request) (catalogue : List Offer) (provider : Nat) : List Plan :=
  FiniteFrontier.frontier
    ((feasible request catalogue).filter (fun p => decide (p.route = .direct provider)))
    (dominates request)

theorem eligible_exact (dimensions capability : Nat) (offer : Offer) :
    eligible dimensions capability offer = true ↔
      offer.capability = capability ∧ offer.profile.length = dimensions ∧
        offer.boundary.Pairwise (fun a b => a.1 < b.1) := by
  simp only [eligible, decide_eq_true_eq]

theorem assignments_exact (dimensions : Nat) (catalogue : List Offer)
    (capabilities : List Nat) (choices : List Offer) :
    choices ∈ assignments dimensions catalogue capabilities ↔ Fits dimensions catalogue capabilities choices := by
  induction capabilities generalizing choices with
  | nil => cases choices <;> simp [assignments, Fits]
  | cons capability rest ih =>
      cases choices with
      | nil => simp [assignments, Fits]
      | cons offer choices =>
          simp [assignments, Fits, List.mem_flatMap, List.mem_map, List.mem_filter, ih, and_assoc]
          constructor
          · rintro ⟨a,member,ok,rest,fits,compat,same,tail⟩
            subst a
            subst rest
            exact ⟨member,ok,fits,compat⟩
          · rintro ⟨member,ok,fits,compat⟩
            exact ⟨offer,member,ok,choices,fits,compat,rfl,rfl⟩

theorem fits_length (dimensions : Nat) (catalogue : List Offer) (capabilities : List Nat)
    (choices : List Offer) (fits : Fits dimensions catalogue capabilities choices) :
    choices.length = capabilities.length := by
  induction capabilities generalizing choices with
  | nil => cases choices <;> simp_all [Fits]
  | cons capability rest ih =>
      cases choices with
      | nil => contradiction
      | cons offer choices => exact congrArg Nat.succ (ih choices fits.2.2.1)

theorem fits_coverage (dimensions : Nat) (catalogue : List Offer) (capabilities : List Nat)
    (choices : List Offer) (fits : Fits dimensions catalogue capabilities choices)
    (capability : Nat) (requested : capability ∈ capabilities) :
    ∃ offer, offer ∈ choices ∧ offer ∈ catalogue ∧ offer.capability = capability := by
  induction capabilities generalizing choices with
  | nil => contradiction
  | cons first rest ih =>
      cases choices with
      | nil => contradiction
      | cons offer choices =>
          rcases List.mem_cons.mp requested with same | later
          · exact ⟨offer,List.mem_cons_self,fits.1,
              (eligible_exact dimensions first offer).mp fits.2.1 |>.1.trans same.symm⟩
          · obtain ⟨found,member,listed,cap⟩ := ih choices fits.2.2.1 later
            exact ⟨found,List.mem_cons_of_mem _ member,listed,cap⟩

theorem missing_capability_refuses (dimensions : Nat) (catalogue : List Offer)
    (capabilities : List Nat) (capability : Nat) (requested : capability ∈ capabilities)
    (missing : ∀ offer, offer ∈ catalogue → offer.capability ≠ capability) :
    assignments dimensions catalogue capabilities = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro choices member
  obtain ⟨offer,_,listed,equal⟩ := fits_coverage dimensions catalogue capabilities choices
    ((assignments_exact dimensions catalogue capabilities choices).mp member) capability requested
  exact missing offer listed equal

theorem fits_mono (dimensions : Nat) (older newer : List Offer)
    (extension : ∀ offer, offer ∈ older → offer ∈ newer)
    (capabilities : List Nat) (choices : List Offer)
    (fits : Fits dimensions older capabilities choices) : Fits dimensions newer capabilities choices := by
  induction capabilities generalizing choices with
  | nil => cases choices <;> simp_all [Fits]
  | cons capability rest ih =>
      cases choices with
      | nil => contradiction
      | cons offer choices =>
          exact ⟨extension offer fits.1,fits.2.1,ih choices fits.2.2.1,fits.2.2.2⟩

theorem assignments_mono (dimensions : Nat) (older newer : List Offer)
    (extension : ∀ offer, offer ∈ older → offer ∈ newer)
    (capabilities : List Nat) (choices : List Offer)
    (member : choices ∈ assignments dimensions older capabilities) :
    choices ∈ assignments dimensions newer capabilities := by
  apply (assignments_exact dimensions newer capabilities choices).mpr
  exact fits_mono dimensions older newer extension capabilities choices
    ((assignments_exact dimensions older capabilities choices).mp member)

theorem providers_exact (catalogue : List Offer) (provider : Nat) :
    provider ∈ providers catalogue ↔ ∃ offer, offer ∈ catalogue ∧ offer.provider = provider := by
  simp only [providers, EvidenceArchive.distinct_members, List.mem_map]

theorem hybrid_member (request : Request) (catalogue : List Offer) (choices : List Offer) :
    (⟨.hybrid,choices⟩ : Plan) ∈ candidates request catalogue ↔
      validRequest request = true ∧ Fits request.dimensions catalogue request.capabilities choices := by
  by_cases valid : validRequest request = true
  · simp [candidates, valid, directPlans, List.mem_flatMap, assignments_exact]
  · simp [candidates, valid]

theorem direct_member (request : Request) (catalogue : List Offer) (provider : Nat) (choices : List Offer) :
    (⟨.direct provider,choices⟩ : Plan) ∈ candidates request catalogue ↔
      validRequest request = true ∧ provider ∈ providers catalogue ∧
        Fits request.dimensions catalogue request.capabilities choices ∧ allFrom provider choices = true := by
  by_cases valid : validRequest request = true
  · simp [candidates, valid, directPlans, List.mem_flatMap, assignments_exact, and_assoc]
    constructor
    · rintro ⟨p,present,chosen,fits,same,identity,selection⟩
      subst p
      subst chosen
      exact ⟨present,fits,same⟩
    · rintro ⟨present,fits,same⟩
      exact ⟨provider,present,choices,fits,same,rfl,rfl⟩
  · simp [candidates, valid]

theorem candidate_witness (request : Request) (catalogue : List Offer) (plan : Plan)
    (member : plan ∈ candidates request catalogue) :
    validRequest request = true ∧ Fits request.dimensions catalogue request.capabilities plan.choices := by
  rcases plan with ⟨route,choices⟩
  cases route with
  | hybrid => exact (hybrid_member request catalogue choices).mp member
  | direct provider =>
      have h := (direct_member request catalogue provider choices).mp member
      exact ⟨h.1,h.2.2.1⟩

theorem candidates_mono (request : Request) (older newer : List Offer)
    (extension : ∀ offer, offer ∈ older → offer ∈ newer) (plan : Plan)
    (member : plan ∈ candidates request older) : plan ∈ candidates request newer := by
  rcases plan with ⟨route,choices⟩
  cases route with
  | hybrid =>
      obtain ⟨valid,fits⟩ := (hybrid_member request older choices).mp member
      exact (hybrid_member request newer choices).mpr
        ⟨valid,fits_mono _ older newer extension _ choices fits⟩
  | direct provider =>
      obtain ⟨valid,present,fits,same⟩ := (direct_member request older provider choices).mp member
      obtain ⟨offer,listed,identity⟩ := (providers_exact older provider).mp present
      exact (direct_member request newer provider choices).mpr
        ⟨valid,(providers_exact newer provider).mpr ⟨offer,extension offer listed,identity⟩,
          fits_mono _ older newer extension _ choices fits,same⟩

theorem feasible_exact (request : Request) (catalogue : List Offer) (plan : Plan) :
    plan ∈ feasible request catalogue ↔
      plan ∈ candidates request catalogue ∧ withinBudget request plan = true := by
  simp only [feasible, List.mem_filter]

theorem feasible_mono (request : Request) (older newer : List Offer)
    (extension : ∀ offer, offer ∈ older → offer ∈ newer) (plan : Plan)
    (member : plan ∈ feasible request older) : plan ∈ feasible request newer := by
  obtain ⟨old,budget⟩ := (feasible_exact request older plan).mp member
  exact (feasible_exact request newer plan).mpr ⟨candidates_mono request older newer extension plan old,budget⟩

theorem append_preserves_feasible (request : Request) (older additions : List Offer) (plan : Plan)
    (member : plan ∈ feasible request older) : plan ∈ feasible request (older ++ additions) :=
  feasible_mono request older (older ++ additions) (fun _ h => List.mem_append_left _ h) plan member

theorem budget_exact (request : Request) (plan : Plan) (bound : List Int)
    (specified : request.budget = some bound) :
    withinBudget request plan = true ↔ bound.length = request.dimensions ∧
      ∀ axis, axis < request.dimensions → cost request plan axis ≤ costAt bound axis := by
  simp only [withinBudget, specified, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]

theorem frontier_exact (request : Request) (catalogue : List Offer) (plan : Plan) :
    plan ∈ frontier request catalogue ↔ plan ∈ feasible request catalogue ∧
      ∀ other, other ∈ feasible request catalogue → dominates request other plan = false :=
  FiniteFrontier.frontier_exact _ _ _

theorem dominance_exact (request : Request) (better worse : Plan) :
    dominates request better worse = true ↔
      (∀ axis, axis < request.dimensions → cost request better axis ≤ cost request worse axis) ∧
      ∃ axis, axis < request.dimensions ∧ cost request better axis < cost request worse axis := by
  simp only [dominates, FiniteFrontier.pareto_exact, List.mem_range]

theorem dominance_irrefl (request : Request) (plan : Plan) : dominates request plan plan = false := by
  apply false_of_not_true
  intro h
  obtain ⟨_,axis,_,bad⟩ := (dominance_exact request plan plan).mp h
  exact Int.lt_irrefl _ bad

theorem dominance_trans (request : Request) (first second third : Plan)
    (ab : dominates request first second = true) (bc : dominates request second third = true) :
    dominates request first third = true := by
  obtain ⟨weak,i,hi,strict⟩ := (dominance_exact request first second).mp ab
  obtain ⟨weak',_⟩ := (dominance_exact request second third).mp bc
  exact (dominance_exact request first third).mpr
    ⟨fun j hj => Int.le_trans (weak j hj) (weak' j hj),i,hi,
      Int.lt_of_lt_of_le strict (weak' i hi)⟩

theorem frontier_basis (request : Request) (catalogue : List Offer) :
    Basis (dominates request) (feasible request catalogue) (frontier request catalogue) :=
  ParetoComposition.frontier_basis _ (dominance_irrefl request) (dominance_trans request) _

theorem portfolio_lower_bound (request : Request) (catalogue : List Offer) (baseline : Plan)
    (available : baseline ∈ feasible request catalogue) :
    ∃ selected, selected ∈ frontier request catalogue ∧
      ∀ axis, axis < request.dimensions → cost request selected axis ≤ cost request baseline axis := by
  obtain ⟨selected,member,replaces⟩ := (frontier_basis request catalogue).2 baseline available
  refine ⟨selected,member,?_⟩
  rcases replaces with rfl | strict
  · exact fun _ _ => Int.le_refl _
  · exact ((dominance_exact request selected baseline).mp strict).1

theorem frontier_witness (request : Request) (catalogue : List Offer) (plan : Plan)
    (member : plan ∈ frontier request catalogue) :
    Fits request.dimensions catalogue request.capabilities plan.choices ∧
      plan.choices.length = request.capabilities.length ∧ withinBudget request plan = true := by
  obtain ⟨candidate,budget⟩ := (feasible_exact request catalogue plan).mp
    ((frontier_exact request catalogue plan).mp member).1
  have fits := (candidate_witness request catalogue plan candidate).2
  exact ⟨fits,fits_length _ _ _ _ fits,budget⟩

theorem frontier_no_missing_capability (request : Request) (catalogue : List Offer) (capability : Nat)
    (requested : capability ∈ request.capabilities)
    (missing : ∀ offer, offer ∈ catalogue → offer.capability ≠ capability) :
    frontier request catalogue = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro plan member
  obtain ⟨offer,_,listed,equal⟩ := fits_coverage _ catalogue request.capabilities plan.choices
    (frontier_witness request catalogue plan member).1 capability requested
  exact missing offer listed equal

theorem direct_cost (request : Request) (provider : Nat) (choices : List Offer) (axis : Nat) :
    cost request ⟨.direct provider,choices⟩ axis = baseCost choices axis := by
  simp [cost, charges]

def stepCost (request : Request) (previous : Option Nat) (offer : Offer) (axis : Nat) : Int :=
  costAt offer.profile axis + costAt request.dispatch axis +
    change previous offer.provider * costAt request.switching axis

def traceCost (request : Request) (previous : Option Nat) (choices : List Offer) (axis : Nat) : Int :=
  match choices with
  | [] => 0
  | offer :: rest => stepCost request previous offer axis + traceCost request (some offer.provider) rest axis

def pays (request : Request) (previous : Option Nat) : List Offer → List Offer → Bool
  | [], [] => true
  | chosen :: choices, fixed :: baseline =>
      (List.range request.dimensions).all (fun axis =>
        decide (stepCost request previous chosen axis ≤ costAt fixed.profile axis)) &&
      pays request (some chosen.provider) choices baseline
  | _, _ => false

theorem trace_cost_exact (request : Request) (previous : Option Nat) (choices : List Offer) (axis : Nat) :
    traceCost request previous choices axis = baseCost choices axis +
      choices.length * costAt request.dispatch axis +
      switchesFrom previous choices * costAt request.switching axis := by
  induction choices generalizing previous with
  | nil => simp [traceCost, baseCost, switchesFrom]
  | cons offer rest ih =>
      simp only [traceCost, stepCost, baseCost, List.map_cons, List.sum_cons,
        List.length_cons, switchesFrom, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega

theorem hybrid_trace_cost (request : Request) (choices : List Offer) (axis : Nat) :
    cost request ⟨.hybrid,choices⟩ axis = traceCost request none choices axis := by
  rw [trace_cost_exact]
  rfl

theorem paid_steps_dominate (request : Request) (previous : Option Nat)
    (choices baseline : List Offer) (paid : pays request previous choices baseline = true)
    (axis : Nat) (within : axis < request.dimensions) :
    traceCost request previous choices axis ≤ baseCost baseline axis := by
  induction choices generalizing previous baseline with
  | nil => cases baseline <;> simp_all [pays, traceCost, baseCost]
  | cons chosen choices ih =>
      cases baseline with
      | nil => contradiction
      | cons fixed baseline =>
          simp only [pays, Bool.and_eq_true] at paid
          obtain ⟨head,tail⟩ := paid
          have stepBound := of_decide_eq_true ((List.all_eq_true.mp head) axis (List.mem_range.mpr within))
          exact Int.add_le_add stepBound (ih (some chosen.provider) baseline tail)

theorem charged_dispatch_dominates (request : Request) (choices baseline : List Offer)
    (provider : Nat) (paid : pays request none choices baseline = true) :
    ∀ axis, axis < request.dimensions →
      cost request ⟨.hybrid,choices⟩ axis ≤ cost request ⟨.direct provider,baseline⟩ axis := by
  intro axis within
  rw [hybrid_trace_cost, direct_cost]
  exact paid_steps_dominate request none choices baseline paid axis within

theorem strict_envelope (request : Request) (catalogue : List Offer) (hybrid : Plan)
    (available : hybrid ∈ feasible request catalogue) (baselines : List Plan)
    (strict : ∀ baseline, baseline ∈ baselines → dominates request hybrid baseline = true) :
    ∃ selected, selected ∈ frontier request catalogue ∧
      ∀ baseline, baseline ∈ baselines → dominates request selected baseline = true := by
  obtain ⟨selected,member,replaces⟩ := (frontier_basis request catalogue).2 hybrid available
  refine ⟨selected,member,?_⟩
  intro baseline listed
  rcases replaces with rfl | better
  · exact strict baseline listed
  · exact dominance_trans request selected hybrid baseline better (strict baseline listed)

/- Mixed metrics are evaluated on complete real execution witnesses. A peak
   coordinate takes max over actual events, including each charged fee. No
   intermediate additive identity-pruning rule is used on this path. -/
def hybridEvents (request : Request) : Option Nat → List Offer → List (List Int)
  | _, [] => []
  | previous, offer :: rest =>
      offer.profile :: request.dispatch ::
        ((if change previous offer.provider = 0 then [] else [request.switching]) ++
          hybridEvents request (some offer.provider) rest)

def events (request : Request) (plan : Plan) : List (List Int) :=
  match plan.route with
  | .direct _ => plan.choices.map Offer.profile
  | .hybrid => hybridEvents request none plan.choices

def eventCost (peaks : List Bool) (axis : Nat) : List (List Int) → Int
  | [] => 0
  | event :: rest =>
      if (peaks[axis]?).getD false then max (costAt event axis) (eventCost peaks axis rest)
      else costAt event axis + eventCost peaks axis rest

def mixedCost (peaks : List Bool) (request : Request) (plan : Plan) (axis : Nat) : Int :=
  eventCost peaks axis (events request plan)

def mixedProfile (peaks : List Bool) (request : Request) (plan : Plan) : List Int :=
  (List.range request.dimensions).map (mixedCost peaks request plan)

def withinBudgetMixed (peaks : List Bool) (request : Request) (plan : Plan) : Bool :=
  match request.budget with
  | none => true
  | some bound => decide (bound.length = request.dimensions) &&
      (List.range request.dimensions).all (fun axis =>
        decide (mixedCost peaks request plan axis ≤ costAt bound axis))

def feasibleMixed (peaks : List Bool) (request : Request) (catalogue : List Offer) : List Plan :=
  if peaks.length = request.dimensions then
    (candidates request catalogue).filter (withinBudgetMixed peaks request)
  else []

def dominatesMixed (peaks : List Bool) (request : Request) (better worse : Plan) : Bool :=
  FiniteFrontier.strictPareto (List.range request.dimensions) (mixedCost peaks request) better worse

def frontierMixed (peaks : List Bool) (request : Request) (catalogue : List Offer) : List Plan :=
  FiniteFrontier.frontier (feasibleMixed peaks request catalogue) (dominatesMixed peaks request)

def directFrontierMixed (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (provider : Nat) : List Plan :=
  FiniteFrontier.frontier
    ((feasibleMixed peaks request catalogue).filter (fun p => decide (p.route = .direct provider)))
    (dominatesMixed peaks request)

theorem change_zero_or_one (previous : Option Nat) (provider : Nat) :
    change previous provider = 0 ∨ change previous provider = 1 := by
  cases previous with
  | none => exact Or.inl rfl
  | some old => by_cases same : old = provider <;> simp [change,same]

theorem hybrid_events_sum (request : Request) (previous : Option Nat)
    (choices : List Offer) (axis : Nat) :
    ((hybridEvents request previous choices).map (fun p => costAt p axis)).sum =
      traceCost request previous choices axis := by
  induction choices generalizing previous with
  | nil => rfl
  | cons offer rest ih =>
      rcases change_zero_or_one previous offer.provider with zero | one
      · simp [hybridEvents,zero,traceCost,stepCost,ih,Int.add_assoc]
      · simp [hybridEvents,one,traceCost,stepCost,ih,Int.add_assoc]

theorem events_sum (request : Request) (plan : Plan) (axis : Nat) :
    ((events request plan).map (fun p => costAt p axis)).sum = cost request plan axis := by
  rcases plan with ⟨route,choices⟩
  cases route with
  | direct provider => simp [events,baseCost,direct_cost,List.map_map,Function.comp_def]
  | hybrid => rw [hybrid_trace_cost]; exact hybrid_events_sum request none choices axis

theorem eventCost_additive (peaks : List Bool) (axis : Nat) (values : List (List Int))
    (additive : (peaks[axis]?).getD false = false) :
    eventCost peaks axis values = (values.map (fun p => costAt p axis)).sum := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [eventCost,additive,ih]

theorem false_modes (dimensions axis : Nat) :
    ((List.replicate dimensions false)[axis]?).getD false = false := by
  by_cases bound : axis < dimensions <;> simp [List.getElem?_replicate,bound]

theorem mixedCost_additive (request : Request) (plan : Plan) (axis : Nat) :
    mixedCost (List.replicate request.dimensions false) request plan axis = cost request plan axis := by
  rw [mixedCost,eventCost_additive _ axis _ (false_modes request.dimensions axis),events_sum]

theorem mixedProfile_additive (request : Request) (plan : Plan) :
    mixedProfile (List.replicate request.dimensions false) request plan = profile request plan := by
  have same : mixedCost (List.replicate request.dimensions false) request plan = cost request plan :=
    funext (mixedCost_additive request plan)
  simp only [mixedProfile,profile,same]

theorem feasibleMixed_exact (peaks : List Bool) (request : Request) (catalogue : List Offer) (plan : Plan) :
    plan ∈ feasibleMixed peaks request catalogue ↔ peaks.length = request.dimensions ∧
      plan ∈ candidates request catalogue ∧ withinBudgetMixed peaks request plan = true := by
  by_cases shape : peaks.length = request.dimensions <;> simp [feasibleMixed,shape]

theorem frontierMixed_exact (peaks : List Bool) (request : Request) (catalogue : List Offer) (plan : Plan) :
    plan ∈ frontierMixed peaks request catalogue ↔ plan ∈ feasibleMixed peaks request catalogue ∧
      ∀ other, other ∈ feasibleMixed peaks request catalogue → dominatesMixed peaks request other plan = false :=
  FiniteFrontier.frontier_exact _ _ _

theorem dominanceMixed_exact (peaks : List Bool) (request : Request) (better worse : Plan) :
    dominatesMixed peaks request better worse = true ↔
      (∀ axis, axis < request.dimensions → mixedCost peaks request better axis ≤ mixedCost peaks request worse axis) ∧
      ∃ axis, axis < request.dimensions ∧ mixedCost peaks request better axis < mixedCost peaks request worse axis := by
  simp only [dominatesMixed,FiniteFrontier.pareto_exact,List.mem_range]

theorem dominanceMixed_irrefl (peaks : List Bool) (request : Request) (plan : Plan) :
    dominatesMixed peaks request plan plan = false := by
  apply false_of_not_true
  intro h
  obtain ⟨_,axis,_,bad⟩ := (dominanceMixed_exact peaks request plan plan).mp h
  exact Int.lt_irrefl _ bad

theorem dominanceMixed_trans (peaks : List Bool) (request : Request) (first second third : Plan)
    (ab : dominatesMixed peaks request first second = true)
    (bc : dominatesMixed peaks request second third = true) : dominatesMixed peaks request first third = true := by
  obtain ⟨weak,i,hi,strict⟩ := (dominanceMixed_exact peaks request first second).mp ab
  obtain ⟨weak',_⟩ := (dominanceMixed_exact peaks request second third).mp bc
  exact (dominanceMixed_exact peaks request first third).mpr
    ⟨fun j hj => Int.le_trans (weak j hj) (weak' j hj),i,hi,Int.lt_of_lt_of_le strict (weak' i hi)⟩

theorem frontierMixed_basis (peaks : List Bool) (request : Request) (catalogue : List Offer) :
    Basis (dominatesMixed peaks request) (feasibleMixed peaks request catalogue)
      (frontierMixed peaks request catalogue) :=
  ParetoComposition.frontier_basis _ (dominanceMixed_irrefl peaks request)
    (dominanceMixed_trans peaks request) _

theorem mixed_portfolio_lower_bound (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (baseline : Plan) (available : baseline ∈ feasibleMixed peaks request catalogue) :
    ∃ selected, selected ∈ frontierMixed peaks request catalogue ∧
      ∀ axis, axis < request.dimensions → mixedCost peaks request selected axis ≤ mixedCost peaks request baseline axis := by
  obtain ⟨selected,member,replaces⟩ := (frontierMixed_basis peaks request catalogue).2 baseline available
  refine ⟨selected,member,?_⟩
  rcases replaces with rfl | strict
  · exact fun _ _ => Int.le_refl _
  · exact ((dominanceMixed_exact peaks request selected baseline).mp strict).1

theorem mixed_frontier_witness (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (plan : Plan) (member : plan ∈ frontierMixed peaks request catalogue) :
    peaks.length = request.dimensions ∧ Fits request.dimensions catalogue request.capabilities plan.choices ∧
      plan.choices.length = request.capabilities.length ∧ withinBudgetMixed peaks request plan = true := by
  obtain ⟨shape,candidate,budget⟩ := (feasibleMixed_exact peaks request catalogue plan).mp
    ((frontierMixed_exact peaks request catalogue plan).mp member).1
  have fits := (candidate_witness request catalogue plan candidate).2
  exact ⟨shape,fits,fits_length _ _ _ _ fits,budget⟩

theorem mixed_append_preserves_feasible (peaks : List Bool) (request : Request)
    (older additions : List Offer) (plan : Plan) (member : plan ∈ feasibleMixed peaks request older) :
    plan ∈ feasibleMixed peaks request (older ++ additions) := by
  obtain ⟨shape,candidate,budget⟩ := (feasibleMixed_exact peaks request older plan).mp member
  exact (feasibleMixed_exact peaks request (older ++ additions) plan).mpr
    ⟨shape,candidates_mono request older (older ++ additions) (fun _ h => List.mem_append_left _ h) plan candidate,budget⟩

theorem mixed_budget_exact (peaks : List Bool) (request : Request) (plan : Plan) (bound : List Int)
    (specified : request.budget = some bound) :
    withinBudgetMixed peaks request plan = true ↔ bound.length = request.dimensions ∧
      ∀ axis, axis < request.dimensions → mixedCost peaks request plan axis ≤ costAt bound axis := by
  simp only [withinBudgetMixed,specified,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]

theorem mixed_no_missing_capability (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (capability : Nat) (requested : capability ∈ request.capabilities)
    (missing : ∀ offer, offer ∈ catalogue → offer.capability ≠ capability) :
    frontierMixed peaks request catalogue = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro plan member
  obtain ⟨offer,_,listed,equal⟩ := fits_coverage _ catalogue request.capabilities plan.choices
    (mixed_frontier_witness peaks request catalogue plan member).2.1 capability requested
  exact missing offer listed equal

theorem all_additive_frontier (request : Request) (catalogue : List Offer) :
    frontierMixed (List.replicate request.dimensions false) request catalogue = frontier request catalogue := by
  simp only [frontierMixed,frontier,feasibleMixed,List.length_replicate,if_true,feasible]
  have budgets : withinBudgetMixed (List.replicate request.dimensions false) request = withinBudget request := by
    funext plan
    cases h : request.budget <;> simp [withinBudgetMixed,withinBudget,h,mixedCost_additive]
  have dominance : dominatesMixed (List.replicate request.dimensions false) request = dominates request := by
    funext better worse
    have same : mixedCost (List.replicate request.dimensions false) request = cost request := by
      funext plan axis
      exact mixedCost_additive request plan axis
    simp only [dominatesMixed,dominates,same]
  rw [budgets,dominance]

def supports (dimensions : Nat) (catalogue : List Offer) (capability : Nat) : Bool :=
  catalogue.any (eligible dimensions capability)

def covers (dimensions : Nat) (catalogue : List Offer) (capabilities : List Nat) : Bool :=
  capabilities.all (supports dimensions catalogue)

theorem supports_exact (dimensions : Nat) (catalogue : List Offer) (capability : Nat) :
    supports dimensions catalogue capability = true ↔
      ∃ offer, offer ∈ catalogue ∧ offer.capability = capability ∧
        offer.profile.length = dimensions ∧ offer.boundary.Pairwise (fun a b => a.1 < b.1) := by
  simp only [supports,List.any_eq_true,eligible_exact]

theorem fits_supports (dimensions : Nat) (catalogue : List Offer) (capabilities : List Nat)
    (choices : List Offer) (fits : Fits dimensions catalogue capabilities choices)
    (capability : Nat) (requested : capability ∈ capabilities) : supports dimensions catalogue capability = true := by
  induction capabilities generalizing choices with
  | nil => contradiction
  | cons first rest ih =>
      cases choices with
      | nil => contradiction
      | cons offer choices =>
          rcases List.mem_cons.mp requested with same | later
          · subst capability
            exact List.any_eq_true.mpr ⟨offer,fits.1,fits.2.1⟩
          · exact ih choices fits.2.2.1 later

theorem feasible_covers (peaks : List Bool) (request : Request) (catalogue : List Offer) (plan : Plan)
    (feasible : plan ∈ feasibleMixed peaks request catalogue) :
    covers request.dimensions catalogue request.capabilities = true := by
  have fits := (candidate_witness request catalogue plan
    ((feasibleMixed_exact peaks request catalogue plan).mp feasible).2.1).2
  exact List.all_eq_true.mpr (fits_supports _ _ _ _ fits)

def CatalogueEquivalent (left right : List Offer) : Prop := ∀ offer, offer ∈ left ↔ offer ∈ right

theorem feasible_extensional (peaks : List Bool) (request : Request) (left right : List Offer)
    (same : CatalogueEquivalent left right) (plan : Plan) :
    plan ∈ feasibleMixed peaks request left ↔ plan ∈ feasibleMixed peaks request right := by
  rw [feasibleMixed_exact,feasibleMixed_exact]
  constructor
  · rintro ⟨shape,member,budget⟩
    exact ⟨shape,candidates_mono request left right (fun offer h => (same offer).mp h) plan member,budget⟩
  · rintro ⟨shape,member,budget⟩
    exact ⟨shape,candidates_mono request right left (fun offer h => (same offer).mpr h) plan member,budget⟩

theorem frontier_extensional (peaks : List Bool) (request : Request) (left right : List Offer)
    (same : CatalogueEquivalent left right) (plan : Plan) :
    plan ∈ frontierMixed peaks request left ↔ plan ∈ frontierMixed peaks request right := by
  rw [frontierMixed_exact,frontierMixed_exact]
  constructor
  · rintro ⟨member,free⟩
    exact ⟨(feasible_extensional peaks request left right same plan).mp member,
      fun other h => free other ((feasible_extensional peaks request left right same other).mpr h)⟩
  · rintro ⟨member,free⟩
    exact ⟨(feasible_extensional peaks request left right same plan).mpr member,
      fun other h => free other ((feasible_extensional peaks request left right same other).mp h)⟩

theorem append_improves_envelope (peaks : List Bool) (request : Request)
    (older additions : List Offer) (oldPlan : Plan) (old : oldPlan ∈ frontierMixed peaks request older) :
    ∃ newPlan, newPlan ∈ frontierMixed peaks request (older ++ additions) ∧
      ∀ axis, axis < request.dimensions → mixedCost peaks request newPlan axis ≤ mixedCost peaks request oldPlan axis := by
  exact mixed_portfolio_lower_bound peaks request (older ++ additions) oldPlan
    (mixed_append_preserves_feasible peaks request older additions oldPlan
      ((frontierMixed_exact peaks request older oldPlan).mp old).1)

/- This local test charges actual overhead before accepting a dispatch step.
   Peak axes require every executed event to fit the fixed step's peak bound;
   additive axes compare the sum of this step's real charges. -/
def paysMixed (peaks : List Bool) (request : Request) (previous : Option Nat) :
    List Offer → List Offer → Bool
  | [], [] => true
  | chosen :: choices, fixed :: baseline =>
      (List.range request.dimensions).all (fun axis =>
        if (peaks[axis]?).getD false then
          decide (costAt chosen.profile axis ≤ costAt fixed.profile axis ∧
            costAt request.dispatch axis ≤ costAt fixed.profile axis ∧
            (change previous chosen.provider = 0 ∨ costAt request.switching axis ≤ costAt fixed.profile axis))
        else decide (stepCost request previous chosen axis ≤ costAt fixed.profile axis)) &&
      paysMixed peaks request (some chosen.provider) choices baseline
  | _, _ => false

theorem paid_mixed_steps_dominate (peaks : List Bool) (request : Request)
    (previous : Option Nat) (choices baseline : List Offer)
    (paid : paysMixed peaks request previous choices baseline = true)
    (axis : Nat) (within : axis < request.dimensions) :
    eventCost peaks axis (hybridEvents request previous choices) ≤
      eventCost peaks axis (baseline.map Offer.profile) := by
  induction choices generalizing previous baseline with
  | nil => cases baseline <;> simp_all [paysMixed,hybridEvents,eventCost]
  | cons chosen choices ih =>
      cases baseline with
      | nil => contradiction
      | cons fixed baseline =>
          simp only [paysMixed,Bool.and_eq_true] at paid
          obtain ⟨head,tail⟩ := paid
          have stepBound := (List.all_eq_true.mp head) axis (List.mem_range.mpr within)
          have tailBound := ih (some chosen.provider) baseline tail
          cases mode : (peaks[axis]?).getD false with
          | false =>
              simp only [mode,Bool.false_eq_true,if_false,decide_eq_true_eq] at stepBound
              rcases change_zero_or_one previous chosen.provider with zero | one
              · simp only [hybridEvents,zero,if_true,List.nil_append,List.map_cons,
                  eventCost,mode,Bool.false_eq_true,if_false]
                simp only [stepCost,zero,Int.natCast_zero,Int.zero_mul,Int.add_zero] at stepBound
                omega
              · simp only [hybridEvents,one,Nat.one_ne_zero,if_false,List.singleton_append,
                  List.map_cons,eventCost,mode,Bool.false_eq_true,if_false]
                simp only [stepCost,one,Int.natCast_one,Int.one_mul] at stepBound
                omega
          | true =>
              simp only [mode,if_true,decide_eq_true_eq] at stepBound
              rcases change_zero_or_one previous chosen.provider with zero | one
              · simp only [hybridEvents,zero,if_true,List.nil_append,List.map_cons,
                  eventCost,mode,if_true]
                omega
              · have fee : costAt request.switching axis ≤ costAt fixed.profile axis := by
                  rcases stepBound.2.2 with impossible | fee
                  · omega
                  · exact fee
                simp only [hybridEvents,one,Nat.one_ne_zero,if_false,List.singleton_append,
                  List.map_cons,eventCost,mode,if_true]
                omega

theorem charged_mixed_dispatch_dominates (peaks : List Bool) (request : Request)
    (choices baseline : List Offer) (provider : Nat)
    (paid : paysMixed peaks request none choices baseline = true) :
    ∀ axis, axis < request.dimensions →
      mixedCost peaks request ⟨.hybrid,choices⟩ axis ≤
        mixedCost peaks request ⟨.direct provider,baseline⟩ axis := by
  intro axis within
  exact paid_mixed_steps_dominate peaks request none choices baseline paid axis within

theorem mixed_strict_envelope (peaks : List Bool) (request : Request) (catalogue : List Offer)
    (hybrid : Plan) (available : hybrid ∈ feasibleMixed peaks request catalogue) (baselines : List Plan)
    (strict : ∀ baseline, baseline ∈ baselines → dominatesMixed peaks request hybrid baseline = true) :
    ∃ selected, selected ∈ frontierMixed peaks request catalogue ∧
      ∀ baseline, baseline ∈ baselines → dominatesMixed peaks request selected baseline = true := by
  obtain ⟨selected,member,replaces⟩ := (frontierMixed_basis peaks request catalogue).2 hybrid available
  refine ⟨selected,member,?_⟩
  intro baseline listed
  rcases replaces with rfl | better
  · exact strict baseline listed
  · exact dominanceMixed_trans peaks request selected hybrid baseline better (strict baseline listed)

namespace Controls

def a0 : Offer := ⟨0,0,0,[],[0]⟩
def a1 : Offer := ⟨0,1,1,[],[10]⟩
def b0 : Offer := ⟨1,0,0,[],[10]⟩
def b1 : Offer := ⟨1,1,1,[],[0]⟩
def catalogue : List Offer := [a0,a1,b0,b1]
def request : Request := ⟨1,[0,1],[1],[1],none⟩

theorem hybrid_strictly_beats_all_fixed :
    frontier request catalogue = [⟨.hybrid,[a0,b1]⟩] ∧
    profile request ⟨.hybrid,[a0,b1]⟩ = [3] ∧
    profile request ⟨.direct 0,[a0,a1]⟩ = [10] ∧
    profile request ⟨.direct 1,[b0,b1]⟩ = [10] := by decide

theorem constrained_provider_retained :
    directFrontier request catalogue 0 = [⟨.direct 0,[a0,a1]⟩] := by decide

theorem charged_switch_is_real : charges ⟨.hybrid,[a0,b1]⟩ = (2,1) := by decide

theorem unavailable_capability_is_not_free :
    frontier {request with capabilities := [0,2]} catalogue = [] := by decide

theorem incompatible_capabilities_refused :
    assignments 1 [⟨0,0,0,[(0,0)],[0]⟩,⟨1,0,1,[(0,1)],[0]⟩] [0,1] = [] := by decide

theorem overhead_can_defeat_dispatch :
    (frontier {request with dispatch := [6]} catalogue).all (fun p => p.route != .hybrid) = true := by decide

theorem sequential_peak_is_not_sum :
    mixedProfile [true] request ⟨.direct 0,[⟨0,0,0,[],[4]⟩,⟨0,1,1,[],[7]⟩]⟩ = [7] ∧
    profile request ⟨.direct 0,[⟨0,0,0,[],[4]⟩,⟨0,1,1,[],[7]⟩]⟩ = [11] := by decide

theorem peak_charges_switch_event :
    mixedProfile [true] {request with switching := [9]} ⟨.hybrid,[a0,b1]⟩ = [9] := by decide

theorem peak_equal_identity_fibers_retained :
    let catalogue : List Offer := [⟨0,0,0,[],[1]⟩,⟨0,1,0,[],[2]⟩,⟨0,2,1,[],[2]⟩]
    (directFrontierMixed [true] {request with dispatch := [0], switching := [0]} catalogue 0).length = 2 := by decide

end Controls

end CapabilityPortfolio
