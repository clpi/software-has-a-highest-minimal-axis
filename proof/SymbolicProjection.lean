import SymbolicFamily
import SymbolicDAG

namespace SymbolicProjection

open OptimalController IncrementalPolicy

/-- A node is bound to the complete source state, not a cache-key hint. -/
structure Node (S A O : Type) where
  horizon : Nat
  state : S
  signature : Signature A O
  deriving DecidableEq

def profile {S A O : Type} (M : Model Nat S A O) (dimensions : Nat) (state : S) : List Nat :=
  (List.range dimensions).map (fun axis => M.terminal axis state)

def key {S A O : Type} (node : Node S A O) : Nat × S := (node.horizon,node.state)

/-- The checker compares only one source step. Its global consequence is proved
    below; callers never supply a global semantic faithfulness assertion. -/
def LocalValid {S A O : Type} [DecidableEq O] (M : Model Nat S A O)
    (goal : S → Bool) (dimensions : Nat) (nodes : List (Node S A O))
    (index : Nat) (node : Node S A O) : Prop :=
  match node.horizon,node.signature with
  | 0,.leaf values accepted => values = profile M dimensions node.state ∧ accepted = goal node.state
  | horizon+1,.step width branches =>
      width = dimensions ∧ branches.map Prod.fst = M.actions node.state ∧
      ∀ branch ∈ branches,
        branch.2.map Prod.fst = EvidenceArchive.distinct (M.outcomes node.state branch.1) ∧
        ∀ edge ∈ branch.2, edge.2 < index ∧
          (nodes[edge.2]?).map key = some (horizon,M.next node.state branch.1 edge.1)
  | _,_ => False

instance {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions : Nat)
    (nodes : List (Node S A O)) (index : Nat) (node : Node S A O) :
    Decidable (LocalValid M goal dimensions nodes index node) := by
  unfold LocalValid
  split <;> infer_instance

def Valid {S A O : Type} [DecidableEq O] (M : Model Nat S A O)
    (goal : S → Bool) (dimensions : Nat) (nodes : List (Node S A O)) : Prop :=
  ∀ index : Fin nodes.length, LocalValid M goal dimensions nodes index.val nodes[index.val]

instance {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions : Nat)
    (nodes : List (Node S A O)) : Decidable (Valid M goal dimensions nodes) := by
  unfold Valid
  infer_instance

theorem valid_get {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} {nodes : List (Node S A O)}
    (valid : Valid M goal dimensions nodes) {index : Nat} {node : Node S A O}
    (found : nodes[index]? = some node) : LocalValid M goal dimensions nodes index node := by
  obtain ⟨bounded,equal⟩ := List.getElem?_eq_some_iff.mp found
  have checked := valid ⟨index,bounded⟩
  simpa only [equal] using checked

structure Graph {S A O : Type} [DecidableEq O] (M : Model Nat S A O)
    (goal : S → Bool) (dimensions : Nat) where
  nodes : List (Node S A O)
  valid : Valid M goal dimensions nodes

structure Root {S A O : Type} [DecidableEq O] (M : Model Nat S A O)
    (goal : S → Bool) (dimensions horizon : Nat) (state : S) where
  graph : Graph M goal dimensions
  index : Nat
  exact : (graph.nodes[index]?).map key = some (horizon,state)
  visits : Nat
  hits : Nat
  edges : Nat

structure Build (S A O : Type) where
  nodes : List (Node S A O) := []
  visits : Nat := 0
  hits : Nat := 0
  edges : Nat := 0

/-- Only states reachable within the requested finite horizon are visited. Memo
    equality includes the full state and depth. Nothing enumerates policies. -/
def build {S A O : Type} [DecidableEq S] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions limit : Nat) :
    Nat → S → Build S A O → Except String (Nat × Build S A O)
  | horizon,state,prior => do
      let prior := {prior with visits := prior.visits+1}
      match prior.nodes.zipIdx.find? (fun entry =>
          decide (entry.1.horizon = horizon ∧ entry.1.state = state)) with
      | some entry => return (entry.2,{prior with hits := prior.hits+1})
      | none =>
          let (signature,built) ← match horizon with
            | 0 => pure (.leaf (profile M dimensions state) (goal state),prior)
            | depth+1 => do
                let mut current := prior
                let mut branches := []
                for action in M.actions state do
                  let mut outcomes := []
                  for outcome in EvidenceArchive.distinct (M.outcomes state action) do
                    let (child,next) ← build M goal dimensions limit depth (M.next state action outcome) current
                    current := {next with edges := next.edges+1}
                    outcomes := outcomes ++ [(outcome,child)]
                  branches := branches ++ [(action,outcomes)]
                pure (.step dimensions branches,current)
          if built.nodes.length ≥ limit then throw "reachable source DAG exceeds node limit"
          let index := built.nodes.length
          return (index,{built with nodes := built.nodes ++ [⟨horizon,state,signature⟩]})

def project {S A O : Type} [DecidableEq S] [DecidableEq A] [DecidableEq O]
    (M : Model Nat S A O) (goal : S → Bool) (dimensions limit horizon : Nat) (state : S) :
    Except String (Root M goal dimensions horizon state) := do
  let (index,built) ← build M goal dimensions limit horizon state {}
  if valid : Valid M goal dimensions built.nodes then
    if exact : (built.nodes[index]?).map key = some (horizon,state) then
      return ⟨⟨built.nodes,valid⟩,index,exact,built.visits,built.hits,built.edges⟩
    else throw "source projection root check failed"
  else throw "source projection local check failed"

/-- Reference unfolding for proofs. Runtime counts use a topological cache. -/
def expand {S A O : Type} (nodes : List (Node S A O)) (predicate : List Nat → Bool) :
    Nat → Nat → SymbolicFamily.Expr
  | 0,_ => .empty
  | fuel+1,index =>
      match nodes[index]? with
      | none => .empty
      | some node => match node.signature with
        | .leaf values accepted => .leaf (accepted && predicate values)
        | .step _ branches => SymbolicFamily.choices (branches.map (fun branch =>
            SymbolicFamily.products (branch.2.map (fun edge => expand nodes predicate fuel edge.2))))

def qualifiedGoal {S A O : Type} (M : Model Nat S A O) (goal : S → Bool)
    (dimensions : Nat) (predicate : List Nat → Bool) (state : S) : Bool :=
  goal state && predicate (profile M dimensions state)

theorem expand_source {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} {nodes : List (Node S A O)}
    (valid : Valid M goal dimensions nodes) (predicate : List Nat → Bool)
    (horizon : Nat) (index : Nat) (node : Node S A O)
    (found : nodes[index]? = some node) (depth : node.horizon = horizon) :
    expand nodes predicate (horizon+1) index =
      SymbolicFamily.source M (qualifiedGoal M goal dimensions predicate) horizon node.state := by
  induction horizon generalizing index node with
  | zero =>
      have checked := valid_get valid found
      unfold LocalValid at checked
      rw [depth] at checked
      cases shape : node.signature with
      | leaf values accepted =>
          rw [shape] at checked
          simp only [expand,found,shape,SymbolicFamily.source]
          rw [checked.1,checked.2]
          rfl
      | step width branches => simp [shape] at checked
  | succ horizon ih =>
      have checked := valid_get valid found
      unfold LocalValid at checked
      rw [depth] at checked
      cases shape : node.signature with
      | leaf values accepted => simp [shape] at checked
      | step width branches =>
          rw [shape] at checked
          simp only [expand,found,shape,SymbolicFamily.source]
          apply congrArg SymbolicFamily.choices
          rw [← checked.2.1,List.map_map]
          apply IncrementalPolicy.map_congr
          intro branch member
          apply congrArg SymbolicFamily.products
          have branchChecked := checked.2.2 branch member
          rw [← branchChecked.1,List.map_map]
          apply IncrementalPolicy.map_congr
          intro edge listed
          have childChecked := (branchChecked.2 edge listed).2
          cases childFound : nodes[edge.2]? with
          | none => simp [childFound] at childChecked
          | some child =>
              rw [childFound] at childChecked
              have childEqual := Option.some.inj childChecked
              have childDepth := congrArg Prod.fst childEqual
              have childState : child.state = M.next node.state branch.1 edge.1 := congrArg Prod.snd childEqual
              have exact := ih edge.2 child childFound childDepth
              simpa only [expand,childFound,childState,Function.comp_def] using exact

theorem Root.source_correct {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions horizon : Nat} {state : S}
    (root : Root M goal dimensions horizon state) (predicate : List Nat → Bool) :
    expand root.graph.nodes predicate (horizon+1) root.index =
      SymbolicFamily.source M (qualifiedGoal M goal dimensions predicate) horizon state := by
  have exact := root.exact
  cases found : root.graph.nodes[root.index]? with
  | none => simp [found] at exact
  | some node =>
      rw [found] at exact
      have equal := Option.some.inj exact
      have depth := congrArg Prod.fst equal
      have stateEq : node.state = state := congrArg Prod.snd equal
      simpa only [key,stateEq] using expand_source root.graph.valid predicate horizon root.index node found depth


theorem earlier {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} {nodes : List (Node S A O)}
    (valid : Valid M goal dimensions nodes) {index : Nat} {node : Node S A O}
    (found : nodes[index]? = some node) :
    ∀ child ∈ IncrementalPolicy.dependencies node.signature, child < index := by
  have checked := valid_get valid found
  unfold LocalValid at checked
  cases depth : node.horizon with
  | zero =>
      cases shape : node.signature with
      | leaf values accepted => simp [shape,IncrementalPolicy.dependencies]
      | step width branches => simp [depth,shape] at checked
  | succ horizon =>
      cases shape : node.signature with
      | leaf values accepted => simp [depth,shape] at checked
      | step width branches =>
          simp only [depth,shape] at checked
          intro child member
          obtain ⟨branch,listed,member⟩ := List.mem_flatMap.mp member
          obtain ⟨edge,present,equal⟩ := List.mem_map.mp member
          subst child
          exact (checked.2.2 branch listed).2 edge present |>.1

/-- The actual topological expression cache has the same source semantics as
    the reference bounded unfolding. This connects the executable count fold
    to complete source enumeration without executing either enumeration. -/
theorem cached_source {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} {nodes : List (Node S A O)}
    (valid : Valid M goal dimensions nodes) (predicate : List Nat → Bool)
    (horizon : Nat) (index : Nat) (node : Node S A O)
    (found : nodes[index]? = some node) (depth : node.horizon = horizon) :
    (SymbolicDAG.expansions predicate (nodes.map Node.signature))[index]?.getD .empty =
      SymbolicFamily.source M (qualifiedGoal M goal dimensions predicate) horizon node.state := by
  induction horizon generalizing index node with
  | zero =>
      have checked := valid_get valid found
      unfold LocalValid at checked
      rw [depth] at checked
      have stored := SymbolicDAG.expansions_at predicate (nodes.map Node.signature) index node.signature
        (by simp [List.getElem?_map,found]) (earlier valid found)
      rw [stored]
      cases shape : node.signature with
      | leaf values accepted =>
          rw [shape] at checked
          simp only [Option.getD_some,SymbolicDAG.expression,shape,SymbolicFamily.source]
          rw [checked.1,checked.2]
          rfl
      | step width branches => simp [shape] at checked
  | succ horizon ih =>
      have checked := valid_get valid found
      unfold LocalValid at checked
      rw [depth] at checked
      have stored := SymbolicDAG.expansions_at predicate (nodes.map Node.signature) index node.signature
        (by simp [List.getElem?_map,found]) (earlier valid found)
      rw [stored]
      cases shape : node.signature with
      | leaf values accepted => simp [shape] at checked
      | step width branches =>
          rw [shape] at checked
          simp only [Option.getD_some,SymbolicDAG.expression,shape,SymbolicFamily.source]
          apply congrArg SymbolicFamily.choices
          rw [← checked.2.1,List.map_map]
          apply IncrementalPolicy.map_congr
          intro branch member
          apply congrArg SymbolicFamily.products
          have branchChecked := checked.2.2 branch member
          rw [← branchChecked.1,List.map_map]
          apply IncrementalPolicy.map_congr
          intro edge listed
          have childChecked := (branchChecked.2 edge listed).2
          cases childFound : nodes[edge.2]? with
          | none => simp [childFound] at childChecked
          | some child =>
              rw [childFound] at childChecked
              have equal := Option.some.inj childChecked
              have childDepth : child.horizon = horizon := congrArg Prod.fst equal
              have childState : child.state = M.next node.state branch.1 edge.1 := congrArg Prod.snd equal
              simpa only [childState,Function.comp_def] using ih edge.2 child childFound childDepth

theorem Root.cached_source {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions horizon : Nat} {state : S}
    (root : Root M goal dimensions horizon state) (predicate : List Nat → Bool) :
    (SymbolicDAG.expansions predicate (root.graph.nodes.map Node.signature))[root.index]?.getD .empty =
      SymbolicFamily.source M (qualifiedGoal M goal dimensions predicate) horizon state := by
  have exact := root.exact
  cases found : root.graph.nodes[root.index]? with
  | none => simp [found] at exact
  | some node =>
      rw [found] at exact
      have equal := Option.some.inj exact
      have depth : node.horizon = horizon := congrArg Prod.fst equal
      have stateEq : node.state = state := congrArg Prod.snd equal
      simpa only [stateEq] using SymbolicProjection.cached_source root.graph.valid predicate horizon root.index node found depth

theorem Graph.earlier_signatures {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (graph : Graph M goal dimensions) :
    SymbolicDAG.Earlier (graph.nodes.map Node.signature) := by
  intro index signature found
  cases nodeFound : graph.nodes[index]? with
  | none => simp [List.getElem?_map,nodeFound] at found
  | some node =>
      have same : node.signature = signature := by simpa [List.getElem?_map,nodeFound] using found
      subst signature
      exact earlier graph.valid nodeFound

theorem Root.counts_source {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions horizon : Nat} {state : S}
    (root : Root M goal dimensions horizon state) (predicate : List Nat → Bool) :
    (SymbolicDAG.counts predicate (root.graph.nodes.map Node.signature))[root.index]?.getD ⟨0,0⟩ =
      SymbolicDAG.metrics (SymbolicFamily.source M (qualifiedGoal M goal dimensions predicate) horizon state) := by
  rw [SymbolicDAG.count_at,root.cached_source]

end SymbolicProjection
