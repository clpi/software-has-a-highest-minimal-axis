import ParetoCircuitWork
import ParetoCircuitSemantics

namespace BinaryCircuit

open ParetoComposition ParetoCircuit

/- One shared binary leaf followed by n joins represents n+1 independent
   choices. Full expansion has 2^(n+1) identities; the reusable boundary
   frontier is a singleton. Work counts below are the engine's measured
   semantic operations, not total machine instructions or lookup time. -/

def zero : Entry := ⟨0,[],[0]⟩
def one : Entry := ⟨1,[],[1]⟩
def bits : List Entry := [zero,one]

def nodes : Nat → List Node
  | 0 => [.leaf 2 bits]
  | n + 1 => nodes n ++ [.join n 0]

def program (n : Nat) : Program := ⟨1,nodes n,n⟩

def choices : Nat → List Entry
  | 0 => bits
  | n + 1 => joinRaw 1 2 (choices n) bits

def fullTable (n : Nat) : Table := ⟨2 ^ (n + 1),choices n⟩
def reducedTable (n : Nat) : Table := ⟨2 ^ (n + 1),[zero]⟩

def sequence (table : Nat → Table) : Nat → Array Table
  | 0 => #[table 0]
  | n + 1 => (sequence table n).push (table (n + 1))

theorem nodes_length (n : Nat) : (nodes n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nodes, ih]

theorem sequence_size (table : Nat → Table) (n : Nat) :
    (sequence table n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sequence, ih]

theorem sequence_first (table : Nat → Table) (n : Nat) :
    tableAt (sequence table n) 0 = table 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [sequence, tableAt, Array.getElem?_push, sequence_size,
        Nat.zero_ne_add_one, if_false] using ih

theorem sequence_last (table : Nat → Table) (n : Nat) :
    tableAt (sequence table n) n = table n := by
  cases n with
  | zero => rfl
  | succ n => simp only [sequence, tableAt, Array.getElem?_push, sequence_size,
      if_true, Option.getD_some]

theorem fullFold_append (dimensions : Nat) (values : Array Table) (first rest : List Node) :
    fullFold dimensions values (first ++ rest) =
      fullFold dimensions (fullFold dimensions values first) rest := by
  induction first generalizing values with
  | nil => rfl
  | cons node first ih =>
      simpa only [List.cons_append, fullFold] using
        ih (values.push (fullNode dimensions values node))

theorem reducedFold_append (dimensions : Nat) (values : Array Table) (first rest : List Node) :
    reducedFold dimensions values (first ++ rest) =
      reducedFold dimensions (reducedFold dimensions values first) rest := by
  induction first generalizing values with
  | nil => rfl
  | cons node first ih =>
      simpa only [List.cons_append, reducedFold] using
        ih (values.push (evaluateKey (nodeKey dimensions values node)).table)

theorem leaf_evaluation : evaluateKey (.normalize 1 2 bits) =
    ⟨reducedTable 0,3,0,2⟩ := by decide

theorem join_evaluation (capacity : Nat) :
    evaluateKey (.join 1 capacity 2 [zero] [zero]) =
      ⟨⟨capacity * 2,[zero]⟩,1,1,1⟩ := by rfl

theorem project_evaluation (capacity : Nat) :
    evaluateKey (.project 1 capacity [] [zero]) = ⟨⟨capacity,[zero]⟩,1,0,1⟩ := by rfl

theorem full_values (n : Nat) :
    fullFold 1 #[] (nodes n) = sequence fullTable n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [nodes, fullFold_append, ih, fullFold, fullNode,
        sequence_last, sequence_first]
      simp only [fullTable, choices, sequence, Nat.pow_succ]

theorem reduced_values (n : Nat) :
    reducedFold 1 #[] (nodes n) = sequence reducedTable n := by
  induction n with
  | zero =>
      simp only [nodes, reducedFold, nodeKey, leaf_evaluation]
      rfl
  | succ n ih =>
      simp only [nodes, reducedFold_append, ih, reducedFold, nodeKey,
        sequence_last, sequence_first, reducedTable]
      rw [show 2 ^ (0 + 1) = 2 by decide, join_evaluation]
      simp only [sequence, reducedTable, Nat.pow_succ]

theorem actual_values (n : Nat) (archive : Archive) :
    (run (program n) archive).values = sequence reducedTable n := by
  rw [run_values]
  exact reduced_values n

theorem actual_frontier (n : Nat) (archive : Archive) :
    (run (program n) archive).frontier = reducedTable n := by
  rw [run_frontier]
  change (evaluateKey (.project 1 (tableAt (reducedFold 1 #[] (nodes n)) n).capacity []
    (tableAt (reducedFold 1 #[] (nodes n)) n).entries)).table = reducedTable n
  rw [reduced_values, sequence_last]
  exact congrArg Evaluation.table (project_evaluation _)

theorem exhaustive_root (n : Nat) :
    ParetoCircuitSemantics.exhaustiveRoot (program n) = fullTable n := by
  change tableAt (fullFold 1 #[] (nodes n)) n = fullTable n
  rw [full_values, sequence_last]

theorem join_bits_length (entries : List Entry) :
    (joinRaw 1 2 entries bits).length = entries.length * 2 := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      simp [joinRaw, product, bits, zero, one, compatible, ih,
        Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at *
      omega

theorem choices_length (n : Nat) : (choices n).length = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [choices, join_bits_length, ih, Nat.pow_succ]

theorem bits_bounded : Bounded 2 bits := by
  simp [Bounded, bits, zero, one]

theorem bits_unique : IdsUnique bits := by
  change [0,1].Nodup
  decide

theorem choices_bounded (n : Nat) : Bounded (2 ^ (n + 1)) (choices n) := by
  induction n with
  | zero => exact bits_bounded
  | succ n ih =>
      simpa only [Nat.pow_succ] using join_raw_bounded 1 (2 ^ (n + 1)) 2
        (choices n) bits ih bits_bounded

theorem choices_unique (n : Nat) : IdsUnique (choices n) := by
  induction n with
  | zero => exact bits_unique
  | succ n ih =>
      exact join_raw_unique 1 2 (choices n) bits ih bits_unique bits_bounded

theorem exponential_exhaustive_identities (n : Nat) :
    (ParetoCircuitSemantics.exhaustiveRoot (program n)).entries.length = 2 ^ (n + 1) ∧
    IdsUnique (ParetoCircuitSemantics.exhaustiveRoot (program n)).entries := by
  rw [exhaustive_root]
  exact ⟨choices_length n,choices_unique n⟩

theorem singleton_materialized_frontier (n : Nat) (archive : Archive) :
    (run (program n) archive).frontier.entries = [zero] ∧
    (run (program n) archive).frontier.capacity = 2 ^ (n + 1) := by
  rw [actual_frontier]
  exact ⟨rfl,rfl⟩

def WorkLE (a b : Work) : Prop :=
  a.evaluations ≤ b.evaluations ∧ a.normalizationTests ≤ b.normalizationTests ∧
  a.joinTests ≤ b.joinTests ∧ a.inputs ≤ b.inputs

theorem work_add_assoc (a b c : Work) : a.add (b.add c) = (a.add b).add c := by
  cases a; cases b; cases c
  simp [Work.add, Nat.add_assoc]

theorem work_zero_add (a : Work) : ({} : Work).add a = a := by
  cases a
  simp [Work.add]

theorem work_add_zero (a : Work) : a.add {} = a := by
  cases a
  simp [Work.add]

theorem work_add_le {a b c d : Work} (left : WorkLE a b) (right : WorkLE c d) :
    WorkLE (a.add c) (b.add d) := by
  rcases left with ⟨h1,h2,h3,h4⟩
  rcases right with ⟨h5,h6,h7,h8⟩
  exact ⟨Nat.add_le_add h1 h5,Nat.add_le_add h2 h6,
    Nat.add_le_add h3 h7,Nat.add_le_add h4 h8⟩

theorem demand_work_le (archive : Archive) (key : Key) :
    WorkLE (currentWork (EvidenceArchive.demand evaluateKey archive key).2.1
      (EvidenceArchive.demand evaluateKey archive key).2.2)
      (currentWork (evaluateKey key) 1) := by
  rw [EvidenceArchive.demand_value, EvidenceArchive.demand_work]
  split <;> simp [WorkLE, currentWork]

/- A structural upper bound charging each demanded operation once. It runs on
   the actual reduced child values, and the following theorem relates it to
   the native engine's demand counters for every certified initial archive. -/
def budgetFold (dimensions : Nat) : Array Table → List Node → Work
  | _, [] => {}
  | values, node :: rest =>
      let value := evaluateKey (nodeKey dimensions values node)
      (currentWork value 1).add (budgetFold dimensions (values.push value.table) rest)

theorem execute_budget (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node) :
    WorkLE (executeFold dimensions archive values nodes).work (budgetFold dimensions values nodes) := by
  induction nodes generalizing archive values with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons node nodes ih =>
      have rest := ih (EvidenceArchive.demand evaluateKey archive (nodeKey dimensions values node)).1
        (values.push (EvidenceArchive.demand evaluateKey archive (nodeKey dimensions values node)).2.1.table)
      have both := work_add_le (demand_work_le archive (nodeKey dimensions values node)) rest
      simpa only [executeFold, budgetFold, EvidenceArchive.demand_value] using both

theorem budgetFold_append (dimensions : Nat) (values : Array Table) (first rest : List Node) :
    budgetFold dimensions values (first ++ rest) =
      (budgetFold dimensions values first).add
        (budgetFold dimensions (reducedFold dimensions values first) rest) := by
  induction first generalizing values with
  | nil => simp only [List.nil_append, budgetFold, reducedFold, work_zero_add]
  | cons node first ih =>
      simp only [List.cons_append, budgetFold, reducedFold, ih, work_add_assoc]

def budget (program : Program) : Work :=
  let values := reducedFold program.dimensions #[] program.nodes
  let root := tableAt values program.root
  (budgetFold program.dimensions #[] program.nodes).add
    (currentWork (evaluateKey (.project program.dimensions root.capacity [] root.entries)) 1)

theorem run_budget (program : Program) (archive : Archive) :
    WorkLE (run program archive).work (budget program) := by
  have beforeBound := execute_budget program.dimensions archive #[] program.nodes
  let executed := executeFold program.dimensions archive #[] program.nodes
  let root := tableAt executed.values program.root
  let key := Key.project program.dimensions root.capacity [] root.entries
  have last := demand_work_le executed.archive key
  have both := work_add_le beforeBound last
  simpa only [run, budget, executed, root, key, execute_values] using both

theorem binary_budgetFold (n : Nat) :
    budgetFold 1 #[] (nodes n) = ⟨n + 1,n + 3,n,n + 2⟩ := by
  induction n with
  | zero =>
      simp only [nodes, budgetFold, nodeKey, leaf_evaluation, work_add_zero]
      rfl
  | succ n ih =>
      rw [nodes, budgetFold_append, ih, reduced_values]
      simp only [budgetFold, nodeKey, sequence_last, sequence_first, reducedTable]
      rw [show 2 ^ (0 + 1) = 2 by decide, join_evaluation]
      simp [currentWork, Work.add, Nat.add_assoc]

theorem binary_budget (n : Nat) : budget (program n) = ⟨n + 2,n + 4,n,n + 3⟩ := by
  simp only [budget, program, reduced_values, sequence_last, reducedTable,
    binary_budgetFold, project_evaluation]
  simp [currentWork, Work.add, Nat.add_assoc]

theorem actual_work_linear (n : Nat) (archive : Archive) :
    (run (program n) archive).work.evaluations ≤ n + 2 ∧
    (run (program n) archive).work.normalizationTests ≤ n + 4 ∧
    (run (program n) archive).work.joinTests ≤ n ∧
    (run (program n) archive).work.inputs ≤ n + 3 := by
  have bound := run_budget (program n) archive
  rw [binary_budget] at bound
  exact bound

theorem repeated_work_zero (n : Nat) (archive : Archive) :
    (run (program n) (run (program n) archive).archive).work = {} :=
  ParetoCircuitWork.repeated_run_no_recomputation (program n) archive

def leafKey : Key := .normalize 1 2 bits
def joinKey (n : Nat) : Key := .join 1 (2 ^ (n + 1)) 2 [zero] [zero]
def finalKey (n : Nat) : Key := .project 1 (2 ^ (n + 1)) [] [zero]

def calls : Nat → List Key
  | 0 => [leafKey]
  | n + 1 => calls n ++ [joinKey n]

theorem execute_requests_append (dimensions : Nat) (archive : Archive) (values : Array Table)
    (first rest : List Node) :
    (executeFold dimensions archive values (first ++ rest)).requests =
      (executeFold dimensions archive values first).requests ++
        (executeFold dimensions (executeFold dimensions archive values first).archive
          (executeFold dimensions archive values first).values rest).requests := by
  induction first generalizing archive values with
  | nil => rfl
  | cons node first ih =>
      simp only [List.cons_append, executeFold, List.cons_append, ih]

theorem actual_node_calls (n : Nat) (archive : Archive) :
    (executeFold 1 archive #[] (nodes n)).requests = calls n := by
  induction n generalizing archive with
  | zero => rfl
  | succ n ih =>
      rw [nodes, execute_requests_append, ih]
      simp only [executeFold, execute_values, reduced_values, nodeKey,
        sequence_last, sequence_first, reducedTable]
      rfl

theorem actual_calls (n : Nat) (archive : Archive) :
    (run (program n) archive).requests = calls n ++ [finalKey n] := by
  simp only [run, program, actual_node_calls, execute_values, reduced_values,
    sequence_last, reducedTable, finalKey]

theorem calls_length (n : Nat) : (calls n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [calls, ih]

theorem joinKey_injective (a b : Nat) (same : joinKey a = joinKey b) : a = b := by
  have powers : 2 ^ (a + 1) = 2 ^ (b + 1) := by
    simpa only [joinKey, Key.join.injEq, and_true, true_and] using same
  have ab := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq powers)
  have ba := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq powers.symm)
  omega

theorem calls_members (n : Nat) (key : Key) :
    key ∈ calls n ↔ key = leafKey ∨ ∃ i, i < n ∧ key = joinKey i := by
  induction n with
  | zero => simp [calls]
  | succ n ih =>
      simp only [calls, List.mem_append, List.mem_singleton, ih]
      constructor
      · intro h
        rcases h with h | h
        · rcases h with h | ⟨i,hi,hkey⟩
          · exact Or.inl h
          · exact Or.inr ⟨i,Nat.lt.step hi,hkey⟩
        · exact Or.inr ⟨n,Nat.lt_succ_self n,h⟩
      · intro h
        rcases h with h | ⟨i,hi,hkey⟩
        · exact Or.inl (Or.inl h)
        · by_cases earlier : i < n
          · exact Or.inl (Or.inr ⟨i,earlier,hkey⟩)
          · have same : i = n := by omega
            subst i
            exact Or.inr hkey

theorem calls_nodup (n : Nat) : (calls n).Nodup := by
  induction n with
  | zero => simp [calls]
  | succ n ih =>
      apply nodup_append_of (calls n) [joinKey n] ih (by simp)
      intro a ha b hb same
      have bkey : b = joinKey n := List.mem_singleton.mp hb
      rw [bkey] at same
      rcases (calls_members n a).mp ha with leaf | ⟨i,hi,hkey⟩
      · rw [leaf] at same
        cases same
      · have impossible := joinKey_injective i n (hkey.symm.trans same)
        omega

theorem requests_nodup (n : Nat) : (calls n ++ [finalKey n]).Nodup := by
  apply nodup_append_of (calls n) [finalKey n] (calls_nodup n) (by simp)
  intro a ha b hb same
  have bkey : b = finalKey n := List.mem_singleton.mp hb
  rw [bkey] at same
  rcases (calls_members n a).mp ha with leaf | ⟨i,_,hkey⟩
  · rw [leaf] at same
    cases same
  · rw [hkey] at same
    cases same

theorem distinct_of_nodup {K : Type} [DecidableEq K] (xs : List K) (unique : xs.Nodup) :
    EvidenceArchive.distinct xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have h := List.nodup_cons.mp unique
      simp only [EvidenceArchive.distinct, h.1, if_false, ih h.2]

theorem exact_cold_evaluations (n : Nat) :
    (run (program n) emptyArchive).work.evaluations = n + 2 := by
  rw [ParetoCircuitWork.run_evaluations_replay]
  change (EvidenceArchive.replay evaluateKey EvidenceArchive.empty
    (run (program n) emptyArchive).requests).work = n + 2
  rw [EvidenceArchive.replay_empty_work, actual_calls, distinct_of_nodup _ (requests_nodup n)]
  simp [calls_length, Nat.add_assoc]

theorem archive_growth (n : Nat) (archive : Archive) :
    (run (program n) archive).archive.val.entries.length =
      archive.val.entries.length + (run (program n) archive).work.evaluations := by
  rw [ParetoCircuitWork.run_archive_replay, EvidenceArchive.replay_length,
    ← ParetoCircuitWork.run_evaluations_replay]

theorem archive_growth_linear (n : Nat) (archive : Archive) :
    (run (program n) archive).archive.val.entries.length ≤ archive.val.entries.length + (n + 2) := by
  rw [archive_growth]
  exact Nat.add_le_add_left (actual_work_linear n archive).1 _

theorem cold_archive_size (n : Nat) :
    (run (program n) emptyArchive).archive.val.entries.length = n + 2 := by
  rw [archive_growth, exact_cold_evaluations]
  simp [emptyArchive, EvidenceArchive.empty]

theorem sum_append_nat (first rest : List Nat) : (first ++ rest).sum = first.sum + rest.sum := by
  induction first with
  | nil => simp
  | cons head first ih => simp [ih, Nat.add_assoc]

theorem retained_entries (n : Nat) :
    ((sequence reducedTable n).toList.map (fun table => table.entries.length)).sum = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sequence, reducedTable, sum_append_nat, ih]

theorem actual_retained_entries (n : Nat) (archive : Archive) :
    ((run (program n) archive).values.toList.map (fun table => table.entries.length)).sum = n + 1 := by
  rw [actual_values]
  exact retained_entries n

theorem budgetFold_evaluations (dimensions : Nat) (values : Array Table) (nodes : List Node) :
    (budgetFold dimensions values nodes).evaluations = nodes.length := by
  induction nodes generalizing values with
  | nil => rfl
  | cons node nodes ih => simp [budgetFold, currentWork, Work.add, ih, Nat.add_comm]

theorem execute_evaluations_bound (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node) : (executeFold dimensions archive values nodes).work.evaluations ≤ nodes.length := by
  have bound := (execute_budget dimensions archive values nodes).1
  rwa [budgetFold_evaluations] at bound

theorem demand_evaluations_bound (archive : Archive) (key : Key) :
    (EvidenceArchive.demand evaluateKey archive key).2.2 ≤ 1 := by
  rw [EvidenceArchive.demand_work]
  split <;> decide

theorem execute_all_misses (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node)
    (full : (executeFold dimensions archive values nodes).work.evaluations = nodes.length) :
    (executeFold dimensions archive values nodes).work = budgetFold dimensions values nodes := by
  induction nodes generalizing archive values with
  | nil => rfl
  | cons node nodes ih =>
      let requested := EvidenceArchive.demand evaluateKey archive (nodeKey dimensions values node)
      let more := values.push requested.2.1.table
      let rest := executeFold dimensions requested.1 more nodes
      have count : requested.2.2 + rest.work.evaluations = nodes.length + 1 := by
        simpa only [executeFold, Work.add, currentWork, List.length_cons] using full
      have bound : rest.work.evaluations ≤ nodes.length :=
        execute_evaluations_bound dimensions requested.1 more nodes
      have missBound : requested.2.2 ≤ 1 := demand_evaluations_bound archive (nodeKey dimensions values node)
      have miss : requested.2.2 = 1 := by omega
      have restFull : rest.work.evaluations = nodes.length := by omega
      have restWork := ih requested.1 more restFull
      change (currentWork requested.2.1 requested.2.2).add rest.work = _
      rw [show rest.work = budgetFold dimensions more nodes from restWork, miss]
      simp only [budgetFold, more, requested, EvidenceArchive.demand_value]

theorem run_all_misses (program : Program) (archive : Archive)
    (full : (run program archive).work.evaluations = program.nodes.length + 1) :
    (run program archive).work = budget program := by
  let executed := executeFold program.dimensions archive #[] program.nodes
  let root := tableAt executed.values program.root
  let key := Key.project program.dimensions root.capacity [] root.entries
  let requested := EvidenceArchive.demand evaluateKey executed.archive key
  have count : executed.work.evaluations + requested.2.2 = program.nodes.length + 1 := by
    simpa only [run, Work.add, currentWork] using full
  have bound : executed.work.evaluations ≤ program.nodes.length :=
    execute_evaluations_bound program.dimensions archive #[] program.nodes
  have missBound : requested.2.2 ≤ 1 := demand_evaluations_bound executed.archive key
  have miss : requested.2.2 = 1 := by omega
  have earlierFull : executed.work.evaluations = program.nodes.length := by omega
  have earlierWork := execute_all_misses program.dimensions archive #[] program.nodes earlierFull
  change executed.work.add (currentWork requested.2.1 requested.2.2) = _
  rw [show executed.work = budgetFold program.dimensions #[] program.nodes from earlierWork, miss]
  simp only [budget, requested, EvidenceArchive.demand_value, key, root, executed, execute_values]

theorem exact_cold_work (n : Nat) :
    (run (program n) emptyArchive).work = ⟨n + 2,n + 4,n,n + 3⟩ := by
  have allCalls : (run (program n) emptyArchive).work.evaluations = (program n).nodes.length + 1 := by
    rw [exact_cold_evaluations]
    simp [program, nodes_length, Nat.add_assoc]
  rw [run_all_misses (program n) emptyArchive allCalls, binary_budget]

namespace Controls

theorem two_choices_full : (choices 1).length = 4 := by decide

theorem two_choices_actual_work :
    (run (program 1) emptyArchive).work = ⟨3,5,1,4⟩ := by decide

theorem sixty_four_capacity :
    (run (program 63) emptyArchive).frontier.capacity = 18446744073709551616 := by
  rw [actual_frontier]
  rfl

theorem sixty_four_work :
    (run (program 63) emptyArchive).work = ⟨65,67,63,66⟩ := exact_cold_work 63

theorem sixty_four_retained :
    ((run (program 63) emptyArchive).values.toList.map (fun table => table.entries.length)).sum = 64 :=
  actual_retained_entries 63 emptyArchive

end Controls

end BinaryCircuit
