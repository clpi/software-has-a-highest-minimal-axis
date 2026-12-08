import SymbolicProjection

namespace SymbolicDecode
open SymbolicFamily SymbolicDAG SymbolicProjection OptimalController AdaptiveFrontier

def edge {O : Type} (item : O × Nat × Nat) : O × Nat := (item.1,item.2.1)

def volume {O : Type} (sizes : Nat → Nat) : List (O × Nat) → Nat
  | [] => 1
  | item :: rest => sizes item.2 * volume sizes rest

def pack {O : Type} (sizes : Nat → Nat) : List (O × Nat × Nat) → Nat
  | [] => 0
  | item :: rest => item.2.2 * volume sizes (rest.map edge) + pack sizes rest

def offset {A O : Type} (sizes : Nat → Nat) (branches : List (A × List (O × Nat)))
    (position : Nat) : Nat :=
  ((branches.take position).map (fun branch => volume sizes branch.2)).sum

def fill {O V : Type} (values : Nat → List V) : List (O × Nat × Nat) → Option (List (O × V))
  | [] => some []
  | item :: rest => do
      let value ← (values item.2.1)[item.2.2]?
      let remaining ← fill values rest
      return (item.1,value) :: remaining

theorem volume_congr {O : Type} (first second : Nat → Nat) (edges : List (O × Nat))
    (equal : ∀ item, item ∈ edges → first item.2 = second item.2) :
    volume first edges = volume second edges := by
  induction edges with
  | nil => rfl
  | cons item rest ih =>
      rw [volume,volume,equal item (by simp),ih (fun entry member => equal entry (by simp [member]))]

theorem pack_congr {O : Type} (first second : Nat → Nat) (items : List (O × Nat × Nat))
    (equal : ∀ item, item ∈ items → first item.2.1 = second item.2.1) :
    pack first items = pack second items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      rw [pack,pack,ih (fun entry member => equal entry (by simp [member]))]
      congr 2
      apply volume_congr
      intro child member
      obtain ⟨row,listed,rfl⟩ := List.mem_map.mp member
      exact equal row (by simp [listed])

theorem pack_bounded {O : Type} (sizes : Nat → Nat) (items : List (O × Nat × Nat))
    (bounded : ∀ item, item ∈ items → item.2.2 < sizes item.2.1) :
    pack sizes items < volume sizes (items.map edge) := by
  induction items with
  | nil => simp [pack,volume]
  | cons item rest ih =>
      have tail := ih (fun entry member => bounded entry (by simp [member]))
      have head := bounded item (by simp)
      change item.2.2 * volume sizes (rest.map edge) + pack sizes rest <
        sizes item.2.1 * volume sizes (rest.map edge)
      calc
        _ < (item.2.2+1) * volume sizes (rest.map edge) := by
          rw [Nat.add_mul,Nat.one_mul]
          omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem combinations_volume {O V : Type} (values : Nat → List V) (edges : List (O × Nat)) :
    (IncrementalPolicy.combinations (edges.map (fun item => (item.1,values item.2)))).length =
      volume (fun index => (values index).length) edges := by
  induction edges with
  | nil => rfl
  | cons item rest ih =>
      change (cartesian (fun value remaining => (item.1,value) :: remaining)
        (values item.2) (IncrementalPolicy.combinations (rest.map (fun item => (item.1,values item.2))))).length = _
      rw [cartesian_length,ih]
      rfl

theorem combinations_ranked {O V : Type} (values : Nat → List V)
    (items : List (O × Nat × Nat))
    (bounded : ∀ item, item ∈ items → item.2.2 < (values item.2.1).length) :
    (IncrementalPolicy.combinations (items.map (fun item => (item.1,values item.2.1))))[pack
      (fun index => (values index).length) items]? = fill values items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      have tailBound := pack_bounded (fun index => (values index).length) rest
        (fun entry member => bounded entry (by simp [member]))
      have length : (IncrementalPolicy.combinations (rest.map (fun item => (item.1,values item.2.1)))).length =
          volume (fun index => (values index).length) (rest.map edge) := by
        simpa only [List.map_map,Function.comp_def,edge] using combinations_volume values (rest.map edge)
      have positive : 0 < volume (fun index => (values index).length) (rest.map edge) := by omega
      have quotient : pack (fun index => (values index).length) (item :: rest) /
          volume (fun index => (values index).length) (rest.map edge) = item.2.2 := by
        rw [pack,Nat.mul_comm item.2.2,Nat.mul_add_div positive,Nat.div_eq_of_lt tailBound,Nat.add_zero]
      have remainder : pack (fun index => (values index).length) (item :: rest) %
          volume (fun index => (values index).length) (rest.map edge) =
          pack (fun index => (values index).length) rest := by
        rw [pack,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt tailBound]
      change (cartesian (fun value remaining => (item.1,value) :: remaining) (values item.2.1)
        (IncrementalPolicy.combinations (rest.map (fun item => (item.1,values item.2.1)))))[pack
        (fun index => (values index).length) (item :: rest)]? = _
      rw [cartesian_get,length,quotient,remainder,
        ih (fun entry member => bounded entry (by simp [member]))]
      rfl

theorem fill_exists {O V : Type} (values : Nat → List V) (items : List (O × Nat × Nat))
    (bounded : ∀ item, item ∈ items → item.2.2 < (values item.2.1).length) :
    ∃ filled, fill values items = some filled := by
  induction items with
  | nil => exact ⟨[],rfl⟩
  | cons item rest ih =>
      have head := bounded item (by simp)
      obtain ⟨filled,found⟩ := ih (fun entry member => bounded entry (by simp [member]))
      refine ⟨(item.1,(values item.2.1)[item.2.2]) :: filled,?_⟩
      simp only [fill,List.getElem?_eq_getElem head,found]
      rfl

theorem fill_child {O V : Type} (values : Nat → List V) (items : List (O × Nat × Nat))
    (filled : List (O × V)) (computed : fill values items = some filled)
    (position : Nat) (outcome : O) (index original : Nat)
    (found : items[position]? = some (outcome,index,original)) :
    ∃ value, filled[position]? = some (outcome,value) ∧ (values index)[original]? = some value := by
  induction items generalizing filled position with
  | nil => simp at found
  | cons item rest ih =>
      change ((values item.2.1)[item.2.2]?).bind (fun value =>
        (fill values rest).bind (fun remaining => some ((item.1,value) :: remaining))) = some filled at computed
      simp only [Option.bind_eq_some] at computed
      obtain ⟨value,valueFound,remaining,remainingFound,finish⟩ := computed
      have same : (item.1,value) :: remaining = filled := Option.some.inj finish
      subst filled
      cases position with
      | zero =>
          have sameItem : item = (outcome,index,original) := Option.some.inj found
          subst item
          exact ⟨value,rfl,valueFound⟩
      | succ position => exact ih remaining remainingFound position found

theorem flatMap_at {X V : Type} (values : X → List V) (items : List X)
    (position : Nat) (item : X) (found : items[position]? = some item)
    (localRank : Nat) (bounded : localRank < (values item).length) :
    (items.flatMap values)[((items.take position).map (fun entry => (values entry).length)).sum + localRank]? =
      (values item)[localRank]? := by
  induction items generalizing position with
  | nil => simp at found
  | cons first rest ih =>
      cases position with
      | zero =>
          have same : first = item := Option.some.inj found
          subst first
          simp [List.getElem?_append,bounded]
      | succ position =>
          simp only [List.flatMap_cons,List.take_succ_cons,List.map_cons,List.sum_cons]
          rw [List.getElem?_append]
          rw [if_neg (by omega)]
          have difference : (values first).length +
              ((rest.take position).map (fun entry => (values entry).length)).sum + localRank -
              (values first).length =
              ((rest.take position).map (fun entry => (values entry).length)).sum + localRank := by omega
          rw [difference]
          exact ih position found

def layer {A O : Type} (values : Nat → List (Tree A O))
    (branches : List (A × List (O × Nat))) : List (Tree A O) :=
  branches.flatMap (fun branch =>
    (IncrementalPolicy.combinations (branch.2.map (fun item => (item.1,values item.2)))).map
      (Tree.step branch.1))

theorem layer_ranked {A O : Type} (values : Nat → List (Tree A O))
    (branches : List (A × List (O × Nat))) (position : Nat) (action : A) (edges : List (O × Nat))
    (found : branches[position]? = some (action,edges)) (items : List (O × Nat × Nat))
    (ordered : items.map edge = edges)
    (bounded : ∀ item, item ∈ items → item.2.2 < (values item.2.1).length)
    (filled : List (O × Tree A O)) (computed : fill values items = some filled) :
    (layer values branches)[offset (fun index => (values index).length) branches position +
      pack (fun index => (values index).length) items]? = some (.step action filled) := by
  have inside : pack (fun index => (values index).length) items <
      ((IncrementalPolicy.combinations (edges.map (fun item => (item.1,values item.2)))).map
        (Tree.step action)).length := by
    rw [List.length_map,combinations_volume,← ordered]
    exact pack_bounded _ _ bounded
  have selected := flatMap_at (fun branch : A × List (O × Nat) =>
    (IncrementalPolicy.combinations (branch.2.map (fun item => (item.1,values item.2)))).map
      (Tree.step branch.1)) branches position (action,edges) found
      (pack (fun index => (values index).length) items) inside
  simp only [List.length_map,combinations_volume] at selected
  change (layer values branches)[offset (fun index => (values index).length) branches position +
    pack (fun index => (values index).length) items]? = _ at selected
  rw [selected,List.getElem?_map,← ordered]
  simp only [List.map_map,Function.comp_def,edge]
  rw [combinations_ranked values items bounded,computed]
  rfl

def sourceTrees {S A O : Type} [DecidableEq O] (M : Model Nat S A O)
    (nodes : List (Node S A O)) (index : Nat) : List (Tree A O) :=
  match nodes[index]? with
  | none => []
  | some node => enumerate M node.horizon node.state

theorem source_layer {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (graph : Graph M goal dimensions)
    (index : Nat) (node : Node S A O) (found : graph.nodes[index]? = some node)
    (width : Nat) (branches : List (A × List (O × Nat)))
    (shape : node.signature = .step width branches) :
    layer (sourceTrees M graph.nodes) branches = enumerate M node.horizon node.state := by
  have checked := valid_get graph.valid found
  unfold LocalValid at checked
  cases depth : node.horizon with
  | zero => simp [depth,shape] at checked
  | succ horizon =>
      simp only [depth,shape] at checked
      rw [layer,enumerate,← checked.2.1,List.flatMap_map]
      apply IncrementalPolicy.flatMap_congr
      intro branch member
      apply congrArg (List.map (Tree.step branch.1))
      rw [← IncrementalPolicy.combinations_sections]
      have branchChecked := checked.2.2 branch member
      rw [← branchChecked.1,List.map_map]
      apply congrArg IncrementalPolicy.combinations
      apply IncrementalPolicy.map_congr
      intro item listed
      have child := (branchChecked.2 item listed).2
      cases childFound : graph.nodes[item.2]? with
      | none => simp [childFound] at child
      | some next =>
          rw [childFound] at child
          have equal := Option.some.inj child
          have depthEq : next.horizon = horizon := congrArg Prod.fst equal
          have stateEq : next.state = M.next node.state branch.1 item.1 := congrArg Prod.snd equal
          simp [sourceTrees,childFound,depthEq,stateEq,Function.comp_def]

theorem cached_source_size {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (graph : Graph M goal dimensions) (predicate : List Nat → Bool) (cached : Array Summary)
    (countsExact : cached = counts predicate (graph.nodes.map Node.signature)) (index : Nat) :
    (cached[index]?.getD ⟨0,0⟩).total = (sourceTrees M graph.nodes index).length := by
  rw [countsExact,count_at]
  cases found : graph.nodes[index]? with
  | none =>
      have outside := List.getElem?_eq_none_iff.mp found
      have absent : (expansions predicate (graph.nodes.map Node.signature))[index]? = none := by
        apply Array.getElem?_eq_none
        simpa [expansions,fold_size] using outside
      simp [sourceTrees,found,absent,metrics,total]
  | some node =>
      rw [cached_source graph.valid predicate node.horizon index node found rfl]
      exact (source_total M _ node.horizon node.state).trans (by simp [sourceTrees,found])

/-- This certificate relates one-layer arithmetic to the original ordered
    source enumeration. The complete recovered trees occur only in its proof. -/
structure LayerCertificate {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} (graph : Graph M goal dimensions)
    (index parentRank position : Nat) (items : List (O × Nat × Nat)) where
  action : A
  semantic : ∃ node filled, graph.nodes[index]? = some node ∧
    recover M node.horizon node.state parentRank = some (.step action filled) ∧
    fill (sourceTrees M graph.nodes) items = some filled
  binding : ∃ node width branches edges, graph.nodes[index]? = some node ∧
    node.signature = .step width branches ∧ branches[position]? = some (action,edges) ∧
    items.map edge = edges

theorem layer_certificate {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (graph : Graph M goal dimensions) (predicate : List Nat → Bool) (cached : Array Summary)
    (countsExact : cached = counts predicate (graph.nodes.map Node.signature))
    (index parentRank position : Nat) (items : List (O × Nat × Nat))
    (node : Node S A O) (nodeFound : graph.nodes[index]? = some node)
    (width : Nat) (branches : List (A × List (O × Nat))) (shape : node.signature = .step width branches)
    (action : A) (edges : List (O × Nat)) (found : branches[position]? = some (action,edges))
    (ordered : items.map edge = edges)
    (bounded : ∀ item, item ∈ items → item.2.2 < (cached[item.2.1]?.getD ⟨0,0⟩).total)
    (recomposed : offset (fun child => (cached[child]?.getD ⟨0,0⟩).total) branches position +
      pack (fun child => (cached[child]?.getD ⟨0,0⟩).total) items = parentRank) :
    ∃ filled, recover M node.horizon node.state parentRank = some (.step action filled) ∧
      fill (sourceTrees M graph.nodes) items = some filled := by
  have sizes : (fun child => (cached[child]?.getD ⟨0,0⟩).total) =
      (fun child => (sourceTrees M graph.nodes child).length) := by
    funext child
    exact cached_source_size graph predicate cached countsExact child
  have boundedSource : ∀ item, item ∈ items → item.2.2 < (sourceTrees M graph.nodes item.2.1).length := by
    intro item member
    simpa only [cached_source_size graph predicate cached countsExact item.2.1] using bounded item member
  obtain ⟨filled,computed⟩ := fill_exists (sourceTrees M graph.nodes) items boundedSource
  have selected := layer_ranked (sourceTrees M graph.nodes) branches position action edges found items
    ordered boundedSource filled computed
  rw [sizes] at recomposed
  rw [source_layer graph index node nodeFound width branches shape,recomposed] at selected
  exact ⟨filled,selected,computed⟩

def certifyLayer {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat}
    (graph : Graph M goal dimensions) (predicate : List Nat → Bool) (cached : Array Summary)
    (countsExact : cached = counts predicate (graph.nodes.map Node.signature))
    (index parentRank position : Nat) (items : List (O × Nat × Nat)) :
    Except String (LayerCertificate graph index parentRank position items) := do
  match nodeFound : graph.nodes[index]? with
  | none => throw "layer certificate references a missing parent node"
  | some node =>
      match shape : node.signature with
      | .leaf _ _ => throw "terminal policy has no source layer"
      | .step width branches =>
          match found : branches[position]? with
          | none => throw "layer certificate action position is outside source menu"
          | some (action,edges) =>
              if ordered : items.map edge = edges then
                if bounded : ∀ item, item ∈ items → item.2.2 < (cached[item.2.1]?.getD ⟨0,0⟩).total then
                  if recomposed : offset (fun child => (cached[child]?.getD ⟨0,0⟩).total) branches position +
                      pack (fun child => (cached[child]?.getD ⟨0,0⟩).total) items = parentRank then
                    return ⟨action,(by
                      obtain ⟨filled,recovered,computed⟩ := layer_certificate graph predicate cached countsExact
                        index parentRank position items node nodeFound width branches shape action edges found
                        ordered bounded recomposed
                      exact ⟨node,filled,nodeFound,recovered,computed⟩),
                      ⟨node,width,branches,edges,nodeFound,shape,found,ordered⟩⟩
                  else throw "layer certificate does not reconstruct the original parent rank"
                else throw "layer certificate contains an out-of-range original child rank"
              else throw "layer certificate changes ordered source outcome identities"

theorem LayerCertificate.child_exact {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} {graph : Graph M goal dimensions}
    {index parentRank position : Nat} {items : List (O × Nat × Nat)}
    (certificate : LayerCertificate graph index parentRank position items)
    (childPosition : Nat) (outcome : O) (childIndex childRank : Nat)
    (found : items[childPosition]? = some (outcome,childIndex,childRank)) :
    ∃ node filled childNode childTree,
      graph.nodes[index]? = some node ∧
      recover M node.horizon node.state parentRank = some (.step certificate.action filled) ∧
      filled[childPosition]? = some (outcome,childTree) ∧
      graph.nodes[childIndex]? = some childNode ∧
      recover M childNode.horizon childNode.state childRank = some childTree := by
  obtain ⟨node,filled,nodeFound,recovered,computed⟩ := certificate.semantic
  obtain ⟨child,childFound,childRecovered⟩ := fill_child (sourceTrees M graph.nodes) items filled computed
    childPosition outcome childIndex childRank found
  cases stored : graph.nodes[childIndex]? with
  | none => simp [sourceTrees,stored] at childRecovered
  | some childNode =>
      exact ⟨node,filled,childNode,child,nodeFound,recovered,childFound,rfl,
        by simpa [sourceTrees,stored,recover] using childRecovered⟩

theorem LayerCertificate.child_source {S A O : Type} [DecidableEq O] {M : Model Nat S A O}
    {goal : S → Bool} {dimensions : Nat} {graph : Graph M goal dimensions}
    {index parentRank position : Nat} {items : List (O × Nat × Nat)}
    (certificate : LayerCertificate graph index parentRank position items)
    (childPosition : Nat) (outcome : O) (childIndex childRank : Nat)
    (found : items[childPosition]? = some (outcome,childIndex,childRank)) :
    ∃ node, graph.nodes[index]? = some node ∧
      (graph.nodes[childIndex]?).map key =
        some (node.horizon-1,M.next node.state certificate.action outcome) := by
  obtain ⟨node,width,branches,edges,nodeFound,shape,branchFound,ordered⟩ := certificate.binding
  have checked := valid_get graph.valid nodeFound
  unfold LocalValid at checked
  cases depth : node.horizon with
  | zero => simp [depth,shape] at checked
  | succ horizon =>
      simp only [depth,shape] at checked
      have branchMember : (certificate.action,edges) ∈ branches := List.mem_iff_getElem?.mpr ⟨position,branchFound⟩
      have edgeMember : (outcome,childIndex) ∈ edges := by
        rw [← ordered]
        exact List.mem_map.mpr ⟨(outcome,childIndex,childRank),List.mem_iff_getElem?.mpr ⟨childPosition,found⟩,rfl⟩
      exact ⟨node,nodeFound,by simpa only [depth,Nat.add_sub_cancel_right] using
        ((checked.2.2 (certificate.action,edges) branchMember).2 (outcome,childIndex) edgeMember).2⟩

theorem LayerCertificate.child_continuation {S A O : Type} [DecidableEq O] [Inhabited A]
    {M : Model Nat S A O} {goal : S → Bool} {dimensions : Nat} {graph : Graph M goal dimensions}
    {index parentRank position : Nat} {items : List (O × Nat × Nat)}
    (certificate : LayerCertificate graph index parentRank position items)
    (childPosition : Nat) (outcome : O) (childIndex childRank : Nat)
    (found : items[childPosition]? = some (outcome,childIndex,childRank)) :
    ∃ node filled childNode childTree,
      graph.nodes[index]? = some node ∧
      recover M node.horizon node.state parentRank = some (.step certificate.action filled) ∧
      continuation (.step certificate.action filled) outcome = some childTree ∧
      graph.nodes[childIndex]? = some childNode ∧
      recover M childNode.horizon childNode.state childRank = some childTree := by
  obtain ⟨node,filled,childNode,child,nodeFound,recovered,childFound,stored,childRecovered⟩ :=
    certificate.child_exact childPosition outcome childIndex childRank found
  have listed : Tree.step certificate.action filled ∈ enumerate M node.horizon node.state :=
    List.mem_iff_getElem?.mpr ⟨parentRank,recovered⟩
  cases depth : node.horizon with
  | zero => simp [depth,enumerate] at listed
  | succ horizon =>
      have enumerated :=  (enumerate_step M horizon node.state certificate.action filled).mp (by simpa only [depth] using listed)
      have keys := sections_keys _ _ _ enumerated.2
      have unique : (filled.map Prod.fst).Nodup := by
        rw [keys]
        exact EvidenceArchive.distinct_nodup _
      have member : (outcome,child) ∈ filled := List.mem_iff_getElem?.mpr ⟨childPosition,childFound⟩
      have actual : continuation (.step certificate.action filled) outcome = some child := by
        have mapped := IncrementalPolicy.branch_mapped filled id unique outcome child member
        have eta : (fun item : O × Tree A O => (item.1,id item.2)) = id := rfl
        rw [eta,List.map_id] at mapped
        exact mapped
      exact ⟨node,filled,childNode,child,nodeFound,recovered,actual,stored,childRecovered⟩

end SymbolicDecode
