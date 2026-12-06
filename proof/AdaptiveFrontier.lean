import OptimalController
import ParetoAspiration
import EvidenceArchive
import AdaptiveSystem

namespace AdaptiveFrontier
set_option linter.unusedSectionVars false
open OptimalController

inductive Tree (A O : Type) where
  | stop
  | step (action : A) (branches : List (O × Tree A O))
  deriving Inhabited, Repr

variable {S A O : Type} [DecidableEq O] [Inhabited A]

def branch : List (O × Tree A O) → O → Option (Tree A O)
  | [], _ => none
  | (key,value) :: rest, outcome =>
      if key = outcome then some value else branch rest outcome

def rootAction : Tree A O → Option A
  | .stop => none
  | .step action _ => some action

def continuation (tree : Tree A O) (outcome : O) : Option (Tree A O) :=
  match tree with
  | .stop => none
  | .step _ branches => branch branches outcome

def sections (choices : O → List (Tree A O)) : List O → List (List (O × Tree A O))
  | [] => [[]]
  | outcome :: rest =>
      (choices outcome).flatMap (fun tree => (sections choices rest).map ((outcome,tree) :: ·))

def enumerate (M : Model Nat S A O) : Nat → S → List (Tree A O)
  | 0, _ => [.stop]
  | n + 1, state =>
      (M.actions state).flatMap (fun action =>
        (sections (fun outcome => enumerate M n (M.next state action outcome))
          (EvidenceArchive.distinct (M.outcomes state action))).map (Tree.step action))

def interpret : (n : Nat) → Tree A O → Policy A O n
  | 0, _ => .stop
  | n + 1, .stop => .step default (fun _ => interpret n .stop)
  | n + 1, .step action branches =>
      .step action (fun outcome => interpret n ((branch branches outcome).getD .stop))

def reify (M : Model Nat S A O) : {n : Nat} → S → Policy A O n → Tree A O
  | 0, _, .stop => .stop
  | _ + 1, state, .step action after =>
      .step action ((EvidenceArchive.distinct (M.outcomes state action)).map
        (fun outcome => (outcome,reify M (M.next state action outcome) (after outcome))))

theorem branch_member (branches : List (O × Tree A O)) (outcome : O) (tree : Tree A O)
    (found : branch branches outcome = some tree) : (outcome,tree) ∈ branches := by
  induction branches with
  | nil => simp [branch] at found
  | cons pair rest ih =>
    rcases pair with ⟨key,value⟩
    simp only [branch] at found
    split at found
    · rename_i equal
      subst key
      have same : value = tree := Option.some.inj found
      subst value
      simp
    · exact List.mem_cons_of_mem _ (ih found)

theorem branch_map (outcomes : List O) (values : O → Tree A O) (outcome : O)
    (member : outcome ∈ outcomes) :
    branch (outcomes.map (fun o => (o,values o))) outcome = some (values outcome) := by
  induction outcomes with
  | nil => simp at member
  | cons first rest ih =>
    simp only [List.map_cons,branch]
    split
    · rename_i same
      subst first
      rfl
    · rename_i different
      exact ih ((List.mem_cons.mp member).resolve_left (Ne.symm different))

theorem sections_map (choices : O → List (Tree A O)) (outcomes : List O)
    (values : O → Tree A O) (members : ∀ o, o ∈ outcomes → values o ∈ choices o) :
    outcomes.map (fun o => (o,values o)) ∈ sections choices outcomes := by
  induction outcomes with
  | nil => simp [sections]
  | cons outcome rest ih =>
    apply List.mem_flatMap.mpr
    refine ⟨values outcome,members outcome (by simp),?_⟩
    apply List.mem_map.mpr
    exact ⟨rest.map (fun o => (o,values o)),ih (fun o ho => members o (by simp [ho])),rfl⟩

theorem sections_keys (choices : O → List (Tree A O)) (outcomes : List O)
    (branches : List (O × Tree A O)) (member : branches ∈ sections choices outcomes) :
    branches.map Prod.fst = outcomes := by
  induction outcomes generalizing branches with
  | nil => simpa [sections] using member
  | cons outcome rest ih =>
    obtain ⟨tree,_,mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp mapped
    simp [ih tail ht]

theorem sections_values (choices : O → List (Tree A O)) (outcomes : List O)
    (branches : List (O × Tree A O)) (member : branches ∈ sections choices outcomes) :
    ∀ outcome tree, (outcome,tree) ∈ branches → tree ∈ choices outcome := by
  induction outcomes generalizing branches with
  | nil =>
    have empty : branches = [] := by simpa [sections] using member
    subst branches
    simp
  | cons outcome rest ih =>
    obtain ⟨tree,ht,mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp mapped
    intro o child present
    rcases List.mem_cons.mp present with same | later
    · cases same
      exact ht
    · exact ih tail htail o child later

theorem branch_exists (branches : List (O × Tree A O)) (outcome : O)
    (present : outcome ∈ branches.map Prod.fst) : ∃ tree, branch branches outcome = some tree := by
  induction branches with
  | nil => simp at present
  | cons pair rest ih =>
    rcases pair with ⟨key,value⟩
    simp only [branch]
    split
    · exact ⟨value,rfl⟩
    · rename_i different
      apply ih
      simpa [List.map_cons,different,Ne.symm different] using present

theorem enumerate_step (M : Model Nat S A O) (n : Nat) (state : S)
    (action : A) (branches : List (O × Tree A O)) :
    Tree.step action branches ∈ enumerate M (n + 1) state ↔
      action ∈ M.actions state ∧
      branches ∈ sections (fun outcome => enumerate M n (M.next state action outcome))
        (EvidenceArchive.distinct (M.outcomes state action)) := by
  simp only [enumerate,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨a,ha,bs,hbs,equal⟩
    cases equal
    exact ⟨ha,hbs⟩
  · rintro ⟨ha,hbs⟩
    exact ⟨action,ha,branches,hbs,rfl⟩

theorem enumerate_sound (M : Model Nat S A O) (n : Nat) (state : S) (tree : Tree A O)
    (member : tree ∈ enumerate M n state) : Admissible M state (interpret n tree) := by
  induction n generalizing state tree with
  | zero => trivial
  | succ n ih =>
    cases tree with
    | stop => simp [enumerate] at member
    | step action branches =>
      obtain ⟨legal,listed⟩ := (enumerate_step M n state action branches).mp member
      refine ⟨legal,?_⟩
      intro outcome possible
      have key : outcome ∈ branches.map Prod.fst := by
        rw [sections_keys _ _ _ listed]
        exact (EvidenceArchive.distinct_members _ _).mpr possible
      obtain ⟨child,found⟩ := branch_exists branches outcome key
      have childListed := sections_values _ _ _ listed outcome child (branch_member _ _ _ found)
      simpa only [interpret,found,Option.getD_some] using ih _ child childListed

theorem enumerate_complete (M : Model Nat S A O) (n : Nat) (state : S) (policy : Policy A O n)
    (valid : Admissible M state policy) : reify M state policy ∈ enumerate M n state := by
  induction n generalizing state with
  | zero => cases policy; simp [reify,enumerate]
  | succ n ih =>
    cases policy with
    | step action after =>
      apply (enumerate_step M n state action _).mpr
      refine ⟨valid.1,sections_map _ _ _ ?_⟩
      intro outcome member
      exact ih _ (after outcome)
        (valid.2 outcome ((EvidenceArchive.distinct_members _ _).mp member))

theorem continuation_possible (M : Model Nat S A O) (n : Nat) (state : S)
    (action : A) (branches : List (O × Tree A O))
    (member : Tree.step action branches ∈ enumerate M (n + 1) state)
    (outcome : O) (child : Tree A O)
    (found : continuation (.step action branches) outcome = some child) :
    action ∈ M.actions state ∧ outcome ∈ M.outcomes state action := by
  obtain ⟨legal,listed⟩ := (enumerate_step M n state action branches).mp member
  refine ⟨legal,?_⟩
  have present : outcome ∈ branches.map Prod.fst :=
    List.mem_map.mpr ⟨(outcome,child),branch_member branches outcome child found,rfl⟩
  rw [sections_keys _ _ _ listed] at present
  exact (EvidenceArchive.distinct_members _ _).mp present

theorem continuation_enumerated (M : Model Nat S A O) (n : Nat) (state : S)
    (action : A) (branches : List (O × Tree A O))
    (member : Tree.step action branches ∈ enumerate M (n + 1) state)
    (outcome : O) (_possible : outcome ∈ M.outcomes state action) (child : Tree A O)
    (found : continuation (.step action branches) outcome = some child) :
    child ∈ enumerate M n (M.next state action outcome) :=
  sections_values _ _ _ ((enumerate_step M n state action branches).mp member).2
    outcome child (branch_member branches outcome child found)

def policyLeaves (M : Model Nat S A O) : {n : Nat} → S → Policy A O n → List S
  | 0, state, .stop => [state]
  | _ + 1, state, .step action after =>
      (M.outcomes state action).flatMap (fun outcome =>
        policyLeaves M (M.next state action outcome) (after outcome))

def leaves (M : Model Nat S A O) (n : Nat) (state : S) (tree : Tree A O) : List S :=
  policyLeaves M state (interpret n tree)

def cost (M : Model Nat S A O) (n : Nat) (state : S) (tree : Tree A O) (axis : Nat) : Nat :=
  OptimalController.maximum (leaves M n state tree) (M.terminal axis)

def profile (M : Model Nat S A O) (dimensions n : Nat) (state : S) (tree : Tree A O) : List Int :=
  (List.range dimensions).map (fun axis => (cost M n state tree axis : Int))

def point (M : Model Nat S A O) (dimensions n id : Nat) (state : S) (tree : Tree A O) :
    ParametricPareto.Point := ⟨id,profile M dimensions n state tree⟩

def encode (M : Model Nat S A O) (dimensions n : Nat) (state : S) :
    Nat → List (Tree A O) → List ParametricPareto.Point
  | _, [] => []
  | id, tree :: rest => point M dimensions n id state tree :: encode M dimensions n state (id+1) rest

def catalogue (M : Model Nat S A O) (dimensions n : Nat) (state : S) : List ParametricPareto.Point :=
  encode M dimensions n state 0 (enumerate M n state)

def recover (M : Model Nat S A O) (n : Nat) (state : S) (id : Nat) : Option (Tree A O) :=
  (enumerate M n state)[id]?

def paretoState (M : Model Nat S A O) (dimensions n : Nat) (state : S) : ParametricPareto.State :=
  ParametricPareto.build (List.range dimensions) (catalogue M dimensions n state)

def frontier (M : Model Nat S A O) (dimensions n : Nat) (state : S) : List ParametricPareto.Point :=
  ParametricPareto.frontier (paretoState M dimensions n state)

def select (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (preference : ParetoAspiration.Preference) : Option ParametricPareto.Point :=
  preference.select (paretoState M dimensions n state)


inductive Execution (M : Model Nat S A O) : {n : Nat} → S → Policy A O n → S → Prop where
  | stop (state : S) : Execution M state .stop state
  | step {n : Nat} {state final : S} {action : A} {after : O → Policy A O n}
      (available : action ∈ M.actions state) (outcome : O)
      (possible : outcome ∈ M.outcomes state action)
      (suffix : Execution M (M.next state action outcome) (after outcome) final) :
      Execution M state (.step action after) final

theorem policyLeaves_exact (M : Model Nat S A O) (n : Nat) (state : S)
    (policy : Policy A O n) (valid : Admissible M state policy) (final : S) :
    final ∈ policyLeaves M state policy ↔ Execution M state policy final := by
  induction n generalizing state final with
  | zero =>
    cases policy
    constructor
    · intro member
      have same : final = state := List.mem_singleton.mp member
      subst final
      exact .stop state
    · intro ran
      cases ran
      simp [policyLeaves]
  | succ n ih =>
    cases policy with
    | step action after =>
      constructor
      · intro member
        obtain ⟨outcome,possible,leaf⟩ := List.mem_flatMap.mp member
        exact .step valid.1 outcome possible
          ((ih _ (after outcome) (valid.2 outcome possible) final).mp leaf)
      · intro ran
        cases ran with
        | step available outcome possible suffix =>
          exact List.mem_flatMap.mpr ⟨outcome,possible,
            (ih _ (after outcome) (valid.2 outcome possible) final).mpr suffix⟩

theorem policyLeaves_nonempty (M : Model Nat S A O) (n : Nat) (state : S)
    (policy : Policy A O n) (valid : Admissible M state policy) :
    policyLeaves M state policy ≠ [] := by
  induction n generalizing state with
  | zero => cases policy; simp [policyLeaves]
  | succ n ih =>
    cases policy with
    | step action after =>
      obtain ⟨outcome,possible⟩ := List.exists_mem_of_ne_nil _ (M.outcomesNonempty state action valid.1)
      obtain ⟨final,leaf⟩ := List.exists_mem_of_ne_nil _ (ih _ (after outcome) (valid.2 outcome possible))
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨outcome,possible,leaf⟩)

theorem flatMap_congr_members {X Y : Type} (xs : List X) (f g : X → List Y)
    (same : ∀ x, x ∈ xs → f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [same x (by simp),ih (fun y hy => same y (by simp [hy]))]

theorem reify_leaves (M : Model Nat S A O) (n : Nat) (state : S) (policy : Policy A O n) :
    leaves M n state (reify M state policy) = policyLeaves M state policy := by
  induction n generalizing state with
  | zero => cases policy; rfl
  | succ n ih =>
    cases policy with
    | step action after =>
      change (M.outcomes state action).flatMap _ = (M.outcomes state action).flatMap _
      apply flatMap_congr_members
      intro outcome possible
      have found := branch_map (EvidenceArchive.distinct (M.outcomes state action))
        (fun o => reify M (M.next state action o) (after o)) outcome
        ((EvidenceArchive.distinct_members _ _).mpr possible)
      simp only [found,Option.getD_some]
      exact ih _ (after outcome)

theorem leaves_nonempty (M : Model Nat S A O) (n : Nat) (state : S) (tree : Tree A O)
    (member : tree ∈ enumerate M n state) : leaves M n state tree ≠ [] :=
  policyLeaves_nonempty M n state (interpret n tree) (enumerate_sound M n state tree member)

theorem cost_upper (M : Model Nat S A O) (n : Nat) (state : S) (tree : Tree A O)
    (final : S) (member : final ∈ leaves M n state tree) (axis : Nat) :
    M.terminal axis final ≤ cost M n state tree axis :=
  OptimalController.maximum_upper _ _ _ member

theorem cost_attained (M : Model Nat S A O) (n : Nat) (state : S) (tree : Tree A O)
    (member : tree ∈ enumerate M n state) (axis : Nat) :
    ∃ final, Execution M state (interpret n tree) final ∧ cost M n state tree axis = M.terminal axis final := by
  obtain ⟨final,leaf,equal⟩ := OptimalController.maximum_attained _ (M.terminal axis)
    (leaves_nonempty M n state tree member)
  exact ⟨final,(policyLeaves_exact M n state _ (enumerate_sound M n state tree member) final).mp leaf,equal⟩

theorem continuation_leaf (M : Model Nat S A O) (n : Nat) (state : S)
    (action : A) (branches : List (O × Tree A O)) (outcome : O)
    (possible : outcome ∈ M.outcomes state action) (child : Tree A O)
    (found : continuation (.step action branches) outcome = some child) (final : S)
    (leaf : final ∈ leaves M n (M.next state action outcome) child) :
    final ∈ leaves M (n+1) state (.step action branches) := by
  apply List.mem_flatMap.mpr
  refine ⟨outcome,possible,?_⟩
  change branch branches outcome = some child at found
  simpa only [found,Option.getD_some] using leaf

theorem maximum_le {X : Type} (xs : List X) (f : X → Nat) (bound : Nat)
    (all : ∀ x, x ∈ xs → f x ≤ bound) : OptimalController.maximum xs f ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨all x (by simp),ih (fun y hy => all y (by simp [hy]))⟩

theorem continuation_cost_le (M : Model Nat S A O) (n : Nat) (state : S)
    (action : A) (branches : List (O × Tree A O)) (outcome : O)
    (possible : outcome ∈ M.outcomes state action) (child : Tree A O)
    (found : continuation (.step action branches) outcome = some child) (axis : Nat) :
    cost M n (M.next state action outcome) child axis ≤
      cost M (n+1) state (.step action branches) axis := by
  unfold cost
  apply maximum_le
  intro final leaf
  exact cost_upper M (n+1) state (.step action branches) final
    (continuation_leaf M n state action branches outcome possible child found final leaf) axis

theorem profile_cost (M : Model Nat S A O) (dimensions n id : Nat) (state : S)
    (tree : Tree A O) (axis : Nat) (bounded : axis < dimensions) :
    ParametricPareto.cost (point M dimensions n id state tree) axis =
      (cost M n state tree axis : Int) := by
  simp [ParametricPareto.cost,point,profile,List.getElem?_map,List.getElem?_range bounded]

theorem encode_length (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (first : Nat) (trees : List (Tree A O)) :
    (encode M dimensions n state first trees).length = trees.length := by
  induction trees generalizing first with
  | nil => rfl
  | cons tree rest ih => simp [encode,ih]

theorem encode_member (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (first : Nat) (trees : List (Tree A O)) (entry : ParametricPareto.Point) :
    entry ∈ encode M dimensions n state first trees ↔
      ∃ index tree, trees[index]? = some tree ∧
        entry = point M dimensions n (first + index) state tree := by
  induction trees generalizing first with
  | nil => simp [encode]
  | cons tree rest ih =>
    constructor
    · intro member
      rcases List.mem_cons.mp member with same | later
      · exact ⟨0,tree,rfl,by simpa using same⟩
      · obtain ⟨index,child,found,equal⟩ := (ih (first+1)).mp later
        exact ⟨index+1,child,found,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using equal⟩
    · rintro ⟨index,child,found,equal⟩
      cases index with
      | zero =>
        have same : tree = child := Option.some.inj found
        subst child
        exact List.mem_cons.mpr (Or.inl (by simpa using equal))
      | succ index =>
        apply List.mem_cons.mpr
        right
        apply (ih (first+1)).mpr
        exact ⟨index,child,found,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using equal⟩

theorem encode_id_ge (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (first : Nat) (trees : List (Tree A O)) (entry : ParametricPareto.Point)
    (member : entry ∈ encode M dimensions n state first trees) : first ≤ entry.id := by
  obtain ⟨index,tree,_,rfl⟩ := (encode_member M dimensions n state first trees entry).mp member
  exact Nat.le_add_right _ _

theorem encode_unique (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (first : Nat) (trees : List (Tree A O)) :
    ((encode M dimensions n state first trees).map ParametricPareto.Point.id).Nodup := by
  induction trees generalizing first with
  | nil => simp [encode]
  | cons tree rest ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry,listed,same⟩ := List.mem_map.mp member
      have lower := encode_id_ge M dimensions n state (first+1) rest entry listed
      change entry.id = first at same
      omega
    · exact ih _

theorem catalogue_exact (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (entry : ParametricPareto.Point) :
    entry ∈ catalogue M dimensions n state ↔ ∃ tree,
      recover M n state entry.id = some tree ∧
      entry = point M dimensions n entry.id state tree ∧ tree ∈ enumerate M n state := by
  constructor
  · intro member
    obtain ⟨index,tree,found,equal⟩ := (encode_member M dimensions n state 0 _ entry).mp member
    have same : entry.id = index := by simp [equal,point]
    refine ⟨tree,?_,?_,List.mem_iff_getElem?.mpr ⟨index,found⟩⟩
    · simpa only [recover,same] using found
    · simpa only [Nat.zero_add,← same] using equal
  · rintro ⟨tree,found,equal,_⟩
    apply (encode_member M dimensions n state 0 _ entry).mpr
    exact ⟨entry.id,tree,found,by simpa only [Nat.zero_add] using equal⟩

theorem valid (M : Model Nat S A O) (dimensions n : Nat) (state : S) :
    ParametricPareto.Valid (paretoState M dimensions n state) :=
  ParametricPareto.build_valid _ _

theorem unique_ids (M : Model Nat S A O) (dimensions n : Nat) (state : S) :
    ParetoAspiration.UniqueIds (paretoState M dimensions n state) :=
  encode_unique M dimensions n state 0 _


theorem selected_witness (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (preference : ParetoAspiration.Preference) (entry : ParametricPareto.Point)
    (selected : select M dimensions n state preference = some entry) :
    ∃ tree, recover M n state entry.id = some tree ∧
      entry = point M dimensions n entry.id state tree ∧ tree ∈ enumerate M n state ∧
      entry ∈ frontier M dimensions n state ∧ ∀ other ∈ catalogue M dimensions n state,
        preference.objective (List.range dimensions) entry ≤ preference.objective (List.range dimensions) other := by
  have global := preference.selected_global _ (valid M dimensions n state) entry selected
  have member := (ParametricPareto.frontier_exact _ (valid M dimensions n state) entry).mp global.1
  obtain ⟨tree,found,equal,listed⟩ := (catalogue_exact M dimensions n state entry).mp member.1
  exact ⟨tree,found,equal,listed,global⟩

theorem enumeration_nonempty (M : Model Nat S A O) (n : Nat) (state : S) :
    enumerate M n state ≠ [] :=
  List.ne_nil_of_mem (enumerate_complete M n state (OptimalController.optimize M 0 n state)
    (OptimalController.optimize_admissible M 0 n state))

theorem catalogue_nonempty (M : Model Nat S A O) (dimensions n : Nat) (state : S) :
    catalogue M dimensions n state ≠ [] := by
  intro empty
  have lengths := encode_length M dimensions n state 0 (enumerate M n state)
  change (catalogue M dimensions n state).length = _ at lengths
  rw [empty] at lengths
  exact enumeration_nonempty M n state (List.eq_nil_of_length_eq_zero lengths.symm)

theorem selection_exists (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (preference : ParetoAspiration.Preference) : ∃ entry, select M dimensions n state preference = some entry :=
  preference.selects_nonempty _ (valid M dimensions n state) (catalogue_nonempty M dimensions n state)

theorem all_identities (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (entry : ParametricPareto.Point) (member : entry ∈ frontier M dimensions n state) :
    select M dimensions n state
      (.aspiration (ParetoAspiration.coverageParameters dimensions entry)) = some entry :=
  ParetoAspiration.Preference.every_frontier_identity_reachable _ (valid M dimensions n state)
    (unique_ids M dimensions n state) dimensions rfl entry member

theorem selectable_iff_frontier (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (entry : ParametricPareto.Point) :
    (∃ preference, select M dimensions n state preference = some entry) ↔ entry ∈ frontier M dimensions n state :=
  ParetoAspiration.Preference.selectable_iff_frontier _ (valid M dimensions n state)
    (unique_ids M dimensions n state) dimensions rfl entry

def resourceModel (providers : List AdaptiveSystem.Candidate) :
    Model Nat AdaptiveSystem.State AdaptiveSystem.Action AdaptiveSystem.Move where
  actions := AdaptiveSystem.actions providers
  actionsNonempty := AdaptiveSystem.actions_nonempty providers
  outcomes := AdaptiveSystem.outcomes providers
  outcomesNonempty := fun state action _ => AdaptiveSystem.outcomes_nonempty providers state action
  next := AdaptiveSystem.next providers
  cost := fun _ _ _ _ => 0
  terminal := fun axis state => SystemSemantics.ListCost.read state.core.actualCost axis

structure Prepared where
  providers : List AdaptiveSystem.Candidate
  horizon : Nat
  state : AdaptiveSystem.State
  trees : List (Tree AdaptiveSystem.Action AdaptiveSystem.Move)
  treesExact : trees = enumerate (resourceModel providers) horizon state
  table : ParametricPareto.State
  tableExact : table = paretoState (resourceModel providers) state.core.context.metrics.length horizon state

def prepare (providers : List AdaptiveSystem.Candidate) (horizon : Nat) (state : AdaptiveSystem.State) : Prepared :=
  let trees := enumerate (resourceModel providers) horizon state
  let entries := encode (resourceModel providers) state.core.context.metrics.length horizon state 0 trees
  ⟨providers,horizon,state,trees,rfl,
    ParametricPareto.build (List.range state.core.context.metrics.length) entries,rfl⟩

def preparedFrontier (prepared : Prepared) : List ParametricPareto.Point :=
  ParametricPareto.frontier prepared.table

def queryPrepared (prepared : Prepared) (preference : ParetoAspiration.Preference) : Option ParametricPareto.Point :=
  preference.select prepared.table

structure Selection where
  providers : List AdaptiveSystem.Candidate
  horizon : Nat
  state : AdaptiveSystem.State
  tree : Tree AdaptiveSystem.Action AdaptiveSystem.Move
  entry : ParametricPareto.Point
  dimensions : Nat
  profileLength : entry.profile.length = dimensions
  member : tree ∈ enumerate (resourceModel providers) horizon state
  bound : ∀ axis, axis < dimensions →
    (cost (resourceModel providers) horizon state tree axis : Int) ≤ ParametricPareto.cost entry axis

def selectPrepared (prepared : Prepared) (preference : ParetoAspiration.Preference) : Option Selection :=
  match chosen : queryPrepared prepared preference with
  | none => none
  | some entry =>
    match found : prepared.trees[entry.id]? with
    | none => none
    | some tree =>
      have selected : select (resourceModel prepared.providers) prepared.state.core.context.metrics.length
          prepared.horizon prepared.state preference = some entry := by
        simpa only [queryPrepared,prepared.tableExact,select] using chosen
      have lookup : recover (resourceModel prepared.providers) prepared.horizon prepared.state entry.id = some tree := by
        simpa only [prepared.treesExact,recover] using found
      have identified : entry = point (resourceModel prepared.providers) prepared.state.core.context.metrics.length
          prepared.horizon entry.id prepared.state tree ∧
          tree ∈ enumerate (resourceModel prepared.providers) prepared.horizon prepared.state := by
        obtain ⟨actual,actualLookup,equal,member,_,_⟩ := selected_witness (resourceModel prepared.providers)
          prepared.state.core.context.metrics.length prepared.horizon prepared.state preference entry selected
        have same : actual = tree := Option.some.inj (actualLookup.symm.trans lookup)
        subst actual
        exact ⟨equal,member⟩
      some {
        providers := prepared.providers,horizon := prepared.horizon,state := prepared.state,tree := tree,entry := entry
        dimensions := prepared.state.core.context.metrics.length
        profileLength := by rw [identified.1]; simp [point,profile]
        member := identified.2
        bound := by
          intro axis bounded
          rw [identified.1,profile_cost _ _ _ _ _ _ axis bounded]
          exact Int.le_refl _ }

def selectChecked (providers : List AdaptiveSystem.Candidate) (horizon : Nat)
    (state : AdaptiveSystem.State) (preference : ParetoAspiration.Preference) : Option Selection :=
  selectPrepared (prepare providers horizon state) preference

def continueChecked (selected : Selection) (outcome : AdaptiveSystem.Move) : Except String Selection :=
  match horizonEq : selected.horizon with
  | 0 => .error "selected policy is complete"
  | n + 1 =>
    match shape : selected.tree with
    | .stop => .error "selected policy has no continuation"
    | .step action branches =>
      match found : continuation (.step action branches) outcome with
      | none => .error "outcome is not in the selected policy"
      | some child =>
        match executed : AdaptiveSystem.commit selected.providers selected.state action outcome with
        | .error message => .error message
        | .ok successor =>
          have member : Tree.step action branches ∈ enumerate (resourceModel selected.providers) (n+1) selected.state := by
            simpa only [horizonEq,shape] using selected.member
          have legal := continuation_possible (resourceModel selected.providers) n selected.state action branches member outcome child found
          have nextEq : AdaptiveSystem.next selected.providers selected.state action outcome = successor := by
            simp only [AdaptiveSystem.next,executed,Except.toOption,Option.getD]
          .ok {
            providers := selected.providers,horizon := n,state := successor,tree := child,entry := selected.entry
            dimensions := selected.dimensions,profileLength := selected.profileLength
            member := by
              have listed := continuation_enumerated (resourceModel selected.providers) n selected.state action branches member
                outcome legal.2 child found
              change child ∈ enumerate (resourceModel selected.providers) n
                (AdaptiveSystem.next selected.providers selected.state action outcome) at listed
              simpa only [nextEq] using listed
            bound := by
              intro axis bounded
              have previous := selected.bound axis bounded
              rw [horizonEq,shape] at previous
              have future := continuation_cost_le (resourceModel selected.providers) n selected.state action branches
                outcome legal.2 child found axis
              change cost (resourceModel selected.providers) n
                (AdaptiveSystem.next selected.providers selected.state action outcome) child axis ≤ _ at future
              rw [nextEq] at future
              exact Int.le_trans (Int.ofNat_le.mpr future) previous }

theorem prepared_frontier_exact (prepared : Prepared) :
    preparedFrontier prepared =
      frontier (resourceModel prepared.providers) prepared.state.core.context.metrics.length prepared.horizon prepared.state := by
  simp only [preparedFrontier,prepared.tableExact,frontier]

theorem prepared_query_exact (prepared : Prepared) (preference : ParetoAspiration.Preference) :
    queryPrepared prepared preference =
      select (resourceModel prepared.providers) prepared.state.core.context.metrics.length
        prepared.horizon prepared.state preference := by
  simp only [queryPrepared,prepared.tableExact,select]

theorem prepared_count (prepared : Prepared) :
    prepared.trees.length = (enumerate (resourceModel prepared.providers) prepared.horizon prepared.state).length := by
  rw [prepared.treesExact]

theorem Selection.execution_bound (selected : Selection) (final : AdaptiveSystem.State)
    (ran : Execution (resourceModel selected.providers) selected.state (interpret selected.horizon selected.tree) final)
    (axis : Nat) (bounded : axis < selected.dimensions) :
    (SystemSemantics.ListCost.read final.core.actualCost axis : Int) ≤ ParametricPareto.cost selected.entry axis := by
  have leaf := (policyLeaves_exact (resourceModel selected.providers) selected.horizon selected.state _
    (enumerate_sound _ _ _ _ selected.member) final).mpr ran
  exact Int.le_trans (Int.ofNat_le.mpr (cost_upper _ _ _ _ final leaf axis)) (selected.bound axis bounded)


theorem catalogue_complete (M : Model Nat S A O) (dimensions n : Nat) (state : S)
    (policy : Policy A O n) (validPolicy : Admissible M state policy) :
    ∃ entry, entry ∈ catalogue M dimensions n state ∧
      ∀ axis, axis < dimensions → ParametricPareto.cost entry axis =
        (OptimalController.maximum (policyLeaves M state policy) (M.terminal axis) : Int) := by
  have member := enumerate_complete M n state policy validPolicy
  obtain ⟨id,found⟩ := List.mem_iff_getElem?.mp member
  let entry := point M dimensions n id state (reify M state policy)
  refine ⟨entry,(catalogue_exact M dimensions n state entry).mpr
    ⟨reify M state policy,found,rfl,member⟩,?_⟩
  intro axis bounded
  rw [profile_cost M dimensions n id state _ axis bounded]
  simp only [cost,reify_leaves]

theorem selectPrepared_projection (prepared : Prepared) (preference : ParetoAspiration.Preference)
    (selected : Selection) (accepted : selectPrepared prepared preference = some selected) :
    selected.providers = prepared.providers ∧ selected.horizon = prepared.horizon ∧
    selected.state = prepared.state ∧ selected.dimensions = prepared.state.core.context.metrics.length ∧
    queryPrepared prepared preference = some selected.entry ∧
    prepared.trees[selected.entry.id]? = some selected.tree := by
  unfold selectPrepared at accepted
  split at accepted
  · cases accepted
  · rename_i entry chosen
    split at accepted
    · cases accepted
    · rename_i tree found
      cases accepted
      exact ⟨rfl,rfl,rfl,rfl,chosen,found⟩

theorem selectPrepared_exists (prepared : Prepared) (preference : ParetoAspiration.Preference) :
    ∃ selected, selectPrepared prepared preference = some selected := by
  obtain ⟨entry,chosen⟩ := selection_exists (resourceModel prepared.providers)
    prepared.state.core.context.metrics.length prepared.horizon prepared.state preference
  obtain ⟨tree,lookup,_,_,_,_⟩ := selected_witness (resourceModel prepared.providers)
    prepared.state.core.context.metrics.length prepared.horizon prepared.state preference entry chosen
  have first : queryPrepared prepared preference = some entry := by
    simpa only [prepared_query_exact] using chosen
  have second : prepared.trees[entry.id]? = some tree := by
    simpa only [prepared.treesExact,recover] using lookup
  unfold selectPrepared
  split
  · rename_i missing
    rw [first] at missing
    cases missing
  · rename_i actual chosen
    have same : actual = entry := Option.some.inj (chosen.symm.trans first)
    subst actual
    split
    · rename_i missing
      rw [second] at missing
      cases missing
    · exact ⟨_,rfl⟩

theorem continueChecked_prefix (selected : Selection) (outcome : AdaptiveSystem.Move)
    (continued : Selection) (accepted : continueChecked selected outcome = .ok continued) :
    ∃ n action branches child,
      selected.horizon = n+1 ∧ selected.tree = Tree.step action branches ∧
      continuation (.step action branches) outcome = some child ∧
      continued.horizon = n ∧ continued.tree = child ∧ continued.providers = selected.providers ∧
      continued.entry = selected.entry ∧ continued.dimensions = selected.dimensions ∧
      AdaptiveSystem.commit selected.providers selected.state action outcome = .ok continued.state := by
  unfold continueChecked at accepted
  split at accepted
  · cases accepted
  · rename_i n horizonEq
    split at accepted
    · cases accepted
    · rename_i action branches shape
      split at accepted
      · cases accepted
      · rename_i child found
        split at accepted
        · cases accepted
        · rename_i successor executed
          cases accepted
          exact ⟨n,action,branches,child,horizonEq,shape,found,rfl,rfl,rfl,rfl,rfl,executed⟩

theorem continueChecked_original_bound (selected : Selection) (outcome : AdaptiveSystem.Move)
    (continued : Selection) (accepted : continueChecked selected outcome = .ok continued)
    (final : AdaptiveSystem.State)
    (ran : Execution (resourceModel continued.providers) continued.state (interpret continued.horizon continued.tree) final)
    (axis : Nat) (bounded : axis < selected.dimensions) :
    (SystemSemantics.ListCost.read final.core.actualCost axis : Int) ≤ ParametricPareto.cost selected.entry axis := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,entry,dimensions,_⟩ := continueChecked_prefix selected outcome continued accepted
  have bound := continued.execution_bound final ran axis (by simpa only [dimensions] using bounded)
  simpa only [entry] using bound

end AdaptiveFrontier
