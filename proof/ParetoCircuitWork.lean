import ParetoCircuit

namespace ParetoCircuitWork

open ParetoCircuit

/- These laws concern the actual circuit executor and its request trace.
   The count is local to one accepted linear sequence of requests from an
   arbitrary certified initial archive. It is not a sum of branch histories. -/

theorem execute_archive_replay (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node) :
    (executeFold dimensions archive values nodes).archive.val =
      (EvidenceArchive.replay evaluateKey archive.val
        (executeFold dimensions archive values nodes).requests).state := by
  induction nodes generalizing archive values with
  | nil => rfl
  | cons node nodes ih =>
    simp only [executeFold, EvidenceArchive.replay]
    exact ih _ _

theorem execute_evaluations_replay (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node) :
    (executeFold dimensions archive values nodes).work.evaluations =
      (EvidenceArchive.replay evaluateKey archive.val
        (executeFold dimensions archive values nodes).requests).work := by
  induction nodes generalizing archive values with
  | nil => rfl
  | cons node nodes ih =>
    simp only [executeFold, Work.add, currentWork, EvidenceArchive.replay]
    rw [ih]
    rfl

theorem execute_keys (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node) (key : Key) :
    key ∈ EvidenceArchive.keys (executeFold dimensions archive values nodes).archive.val ↔
      key ∈ EvidenceArchive.keys archive.val ∨ key ∈ (executeFold dimensions archive values nodes).requests := by
  rw [execute_archive_replay, EvidenceArchive.replay_keys]

theorem execute_evaluations_exact (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node) :
    (executeFold dimensions archive values nodes).work.evaluations =
      (EvidenceArchive.missingKeys archive.val
        (executeFold dimensions archive values nodes).requests).length := by
  rw [execute_evaluations_replay, EvidenceArchive.replay_work_exact evaluateKey archive.val archive.property]

inductive Metric where
  | normalization | joins | inputs
  deriving DecidableEq, Repr

def evaluationCharge : Metric → Evaluation → Nat
  | .normalization, value => value.normalizationTests
  | .joins, value => value.joinTests
  | .inputs, value => value.inputs

def workCharge : Metric → Work → Nat
  | .normalization, work => work.normalizationTests
  | .joins, work => work.joinTests
  | .inputs, work => work.inputs

def credit (metric : Metric) (archive : EvidenceArchive.State Key Evaluation) : Nat :=
  (archive.entries.map (fun entry => evaluationCharge metric entry.2)).sum

theorem workCharge_add (metric : Metric) (left right : Work) :
    workCharge metric (left.add right) = workCharge metric left + workCharge metric right := by
  cases metric <;> rfl

theorem workCharge_current (metric : Metric) (value : Evaluation) (miss : Nat) :
    workCharge metric (currentWork value miss) = miss * evaluationCharge metric value := by
  cases metric <;> rfl

theorem demand_credit (metric : Metric) (archive : Archive) (key : Key) :
    credit metric (EvidenceArchive.demand evaluateKey archive key).1.val =
      credit metric archive.val + (EvidenceArchive.demand evaluateKey archive key).2.2 *
        evaluationCharge metric (EvidenceArchive.demand evaluateKey archive key).2.1 := by
  cases found : EvidenceArchive.lookup archive.val key <;>
    simp [EvidenceArchive.demand, EvidenceArchive.request, found, credit, Nat.add_comm]

theorem execute_credit_balance (metric : Metric) (dimensions : Nat) (archive : Archive)
    (values : Array Table) (nodes : List Node) :
    credit metric (executeFold dimensions archive values nodes).archive.val =
      credit metric archive.val + workCharge metric (executeFold dimensions archive values nodes).work := by
  induction nodes generalizing archive values with
  | nil => cases metric <;> simp [executeFold, workCharge]
  | cons node nodes ih =>
    simp only [executeFold, workCharge_add, workCharge_current]
    rw [ih, demand_credit]
    omega

theorem execute_requests_independent (dimensions : Nat) (left right : Archive) (values : Array Table)
    (nodes : List Node) :
    (executeFold dimensions left values nodes).requests =
      (executeFold dimensions right values nodes).requests := by
  induction nodes generalizing left right values with
  | nil => rfl
  | cons node nodes ih =>
    simp only [executeFold, EvidenceArchive.demand_value]
    rw [ih]

theorem execute_zero_evaluations (dimensions : Nat) (archive : Archive) (values : Array Table)
    (nodes : List Node) (zero : (executeFold dimensions archive values nodes).work.evaluations = 0) :
    (executeFold dimensions archive values nodes).work.normalizationTests = 0 ∧
      (executeFold dimensions archive values nodes).work.joinTests = 0 ∧
      (executeFold dimensions archive values nodes).work.inputs = 0 := by
  induction nodes generalizing archive values with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons node nodes ih =>
    let requested := EvidenceArchive.demand evaluateKey archive (nodeKey dimensions values node)
    let rest := executeFold dimensions requested.1 (values.push requested.2.1.table) nodes
    have balance : requested.2.2 + rest.work.evaluations = 0 := zero
    have missZero : requested.2.2 = 0 := by omega
    have restZero : rest.work.evaluations = 0 := by omega
    have tail := ih requested.1 (values.push requested.2.1.table) restZero
    change (currentWork requested.2.1 requested.2.2).normalizationTests + rest.work.normalizationTests = 0 ∧
      (currentWork requested.2.1 requested.2.2).joinTests + rest.work.joinTests = 0 ∧
      (currentWork requested.2.1 requested.2.2).inputs + rest.work.inputs = 0
    simp only [currentWork, missZero, Nat.zero_mul, Nat.zero_add]
    exact tail

theorem run_archive_replay (program : Program) (archive : Archive) :
    (run program archive).archive.val =
      (EvidenceArchive.replay evaluateKey archive.val (run program archive).requests).state := by
  simp only [run, EvidenceArchive.replay_append, EvidenceArchive.replay]
  rw [← execute_archive_replay]
  rfl

theorem run_evaluations_replay (program : Program) (archive : Archive) :
    (run program archive).work.evaluations =
      (EvidenceArchive.replay evaluateKey archive.val (run program archive).requests).work := by
  simp only [run, Work.add, currentWork, EvidenceArchive.replay_append, EvidenceArchive.replay]
  rw [← execute_archive_replay, ← execute_evaluations_replay]
  rfl

theorem run_keys (program : Program) (archive : Archive) (key : Key) :
    key ∈ EvidenceArchive.keys (run program archive).archive.val ↔
      key ∈ EvidenceArchive.keys archive.val ∨ key ∈ (run program archive).requests := by
  rw [run_archive_replay, EvidenceArchive.replay_keys]

theorem run_evaluations_exact (program : Program) (archive : Archive) :
    (run program archive).work.evaluations =
      (EvidenceArchive.missingKeys archive.val (run program archive).requests).length := by
  rw [run_evaluations_replay, EvidenceArchive.replay_work_exact evaluateKey archive.val archive.property]

theorem run_credit_balance (metric : Metric) (program : Program) (archive : Archive) :
    credit metric (run program archive).archive.val =
      credit metric archive.val + workCharge metric (run program archive).work := by
  simp only [run, workCharge_add, workCharge_current]
  rw [demand_credit, execute_credit_balance]
  omega

theorem run_requests_independent (program : Program) (left right : Archive) :
    (run program left).requests = (run program right).requests := by
  simp only [run, execute_values]
  rw [execute_requests_independent program.dimensions left right]

theorem run_zero_evaluations (program : Program) (archive : Archive)
    (zero : (run program archive).work.evaluations = 0) :
    (run program archive).work.normalizationTests = 0 ∧
      (run program archive).work.joinTests = 0 ∧
      (run program archive).work.inputs = 0 := by
  let executed := executeFold program.dimensions archive #[] program.nodes
  let key := Key.project program.dimensions (tableAt executed.values program.root).capacity []
    (tableAt executed.values program.root).entries
  let requested := EvidenceArchive.demand evaluateKey executed.archive key
  have balance : executed.work.evaluations + requested.2.2 = 0 := zero
  have executionZero : executed.work.evaluations = 0 := by omega
  have missZero : requested.2.2 = 0 := by omega
  have earlier := execute_zero_evaluations program.dimensions archive #[] program.nodes executionZero
  change executed.work.normalizationTests + (currentWork requested.2.1 requested.2.2).normalizationTests = 0 ∧
    executed.work.joinTests + (currentWork requested.2.1 requested.2.2).joinTests = 0 ∧
    executed.work.inputs + (currentWork requested.2.1 requested.2.2).inputs = 0
  simp only [currentWork, missZero, Nat.zero_mul, Nat.add_zero]
  exact earlier

theorem repeated_run_zero (program : Program) (archive : Archive) :
    (run program (run program archive).archive).work.evaluations = 0 := by
  rw [run_evaluations_replay]
  apply EvidenceArchive.replay_known_zero evaluateKey _ (run program archive).archive.property
  intro key present
  rw [run_requests_independent program (run program archive).archive archive] at present
  exact (run_keys program archive key).mpr (Or.inr present)

theorem repeated_run_no_recomputation (program : Program) (archive : Archive) :
    (run program (run program archive).archive).work = ({} : Work) := by
  have evaluations := repeated_run_zero program archive
  have rest := run_zero_evaluations program (run program archive).archive evaluations
  cases workEq : (run program (run program archive).archive).work with
  | mk evals normalization joins inputs =>
    simp only [workEq] at evaluations rest
    simp only [evaluations, rest.1, rest.2.1, rest.2.2]

theorem nonconsecutive_run_zero (first intervening : Program) (archive : Archive) :
    (run first (run intervening (run first archive).archive).archive).work.evaluations = 0 := by
  rw [run_evaluations_replay]
  apply EvidenceArchive.replay_known_zero evaluateKey _
    (run intervening (run first archive).archive).archive.property
  intro key present
  rw [run_requests_independent first (run intervening (run first archive).archive).archive archive] at present
  apply (run_keys intervening (run first archive).archive key).mpr
  exact Or.inl ((run_keys first archive key).mpr (Or.inr present))

structure Campaign where
  archive : Archive
  requests : List Key
  work : Work

def runMany : List Program → Archive → Campaign
  | [], archive => ⟨archive, [], {}⟩
  | program :: programs, archive =>
    let first := run program archive
    let remaining := runMany programs first.archive
    ⟨remaining.archive, first.requests ++ remaining.requests, first.work.add remaining.work⟩

theorem runMany_archive_replay (programs : List Program) (archive : Archive) :
    (runMany programs archive).archive.val =
      (EvidenceArchive.replay evaluateKey archive.val (runMany programs archive).requests).state := by
  induction programs generalizing archive with
  | nil => rfl
  | cons program programs ih =>
    simp only [runMany, EvidenceArchive.replay_append]
    rw [ih, ← run_archive_replay]

theorem runMany_evaluations_replay (programs : List Program) (archive : Archive) :
    (runMany programs archive).work.evaluations =
      (EvidenceArchive.replay evaluateKey archive.val (runMany programs archive).requests).work := by
  induction programs generalizing archive with
  | nil => rfl
  | cons program programs ih =>
    simp only [runMany, Work.add, EvidenceArchive.replay_append]
    rw [← run_archive_replay, ← run_evaluations_replay, ih]

theorem runMany_keys (programs : List Program) (archive : Archive) (key : Key) :
    key ∈ EvidenceArchive.keys (runMany programs archive).archive.val ↔
      key ∈ EvidenceArchive.keys archive.val ∨ key ∈ (runMany programs archive).requests := by
  rw [runMany_archive_replay, EvidenceArchive.replay_keys]

theorem runMany_evaluations_exact (programs : List Program) (archive : Archive) :
    (runMany programs archive).work.evaluations =
      (EvidenceArchive.missingKeys archive.val (runMany programs archive).requests).length := by
  rw [runMany_evaluations_replay, EvidenceArchive.replay_work_exact evaluateKey archive.val archive.property]

theorem runMany_credit_balance (metric : Metric) (programs : List Program) (archive : Archive) :
    credit metric (runMany programs archive).archive.val =
      credit metric archive.val + workCharge metric (runMany programs archive).work := by
  induction programs generalizing archive with
  | nil => cases metric <;> simp [runMany, workCharge]
  | cons program programs ih =>
    simp only [runMany, workCharge_add]
    rw [ih, run_credit_balance]
    omega

theorem runMany_requests_spec (programs : List Program) (archive : Archive) :
    (runMany programs archive).requests =
      programs.flatMap (fun program => (run program emptyArchive).requests) := by
  induction programs generalizing archive with
  | nil => rfl
  | cons program programs ih =>
    simp only [runMany, List.flatMap_cons]
    rw [run_requests_independent program archive emptyArchive, ih]

theorem runMany_requests_independent (programs : List Program) (left right : Archive) :
    (runMany programs left).requests = (runMany programs right).requests := by
  rw [runMany_requests_spec, runMany_requests_spec]

theorem runMany_evaluations_order_independent (first second : List Program) (archive : Archive)
    (same : ∀ program, program ∈ first ↔ program ∈ second) :
    (runMany first archive).work.evaluations = (runMany second archive).work.evaluations := by
  rw [runMany_evaluations_replay, runMany_evaluations_replay]
  apply EvidenceArchive.replay_order_independent_work evaluateKey archive.val archive.property
  intro key
  simp only [runMany_requests_spec, List.mem_flatMap, same]

theorem runMany_contains_requests (programs : List Program) (archive : Archive)
    (program : Program) (present : program ∈ programs) (otherArchive : Archive) (key : Key)
    (requested : key ∈ (run program otherArchive).requests) :
    key ∈ (runMany programs archive).requests := by
  induction programs generalizing archive with
  | nil => simp at present
  | cons head remaining ih =>
    rcases List.mem_cons.mp present with rfl | later
    · apply List.mem_append_left
      rwa [run_requests_independent program archive otherArchive]
    · exact List.mem_append_right _ (ih (run head archive).archive later)

theorem every_prior_version_reuses (programs : List Program) (archive : Archive)
    (program : Program) (present : program ∈ programs) :
    (run program (runMany programs archive).archive).work.evaluations = 0 := by
  rw [run_evaluations_replay]
  apply EvidenceArchive.replay_known_zero evaluateKey _ (runMany programs archive).archive.property
  intro key requested
  apply (runMany_keys programs archive key).mpr
  exact Or.inr (runMany_contains_requests programs archive program present
    (runMany programs archive).archive key requested)

theorem every_prior_version_no_recomputation (programs : List Program) (archive : Archive)
    (program : Program) (present : program ∈ programs) :
    (run program (runMany programs archive).archive).work = ({} : Work) := by
  have evaluations := every_prior_version_reuses programs archive program present
  have rest := run_zero_evaluations program (runMany programs archive).archive evaluations
  cases workEq : (run program (runMany programs archive).archive).work with
  | mk evals normalization joins inputs =>
    simp only [workEq] at evaluations rest
    simp only [evaluations, rest.1, rest.2.1, rest.2.2]

namespace Controls

def initial : Program := ⟨1,[.leaf 2 [⟨0,[],[0]⟩,⟨1,[],[1]⟩]],0⟩
def hiddenEdit : Program := ⟨1,[.leaf 2 [⟨0,[],[0]⟩,⟨1,[],[9]⟩]],0⟩
def visibleEdit : Program := ⟨1,[.leaf 2 [⟨0,[],[2]⟩,⟨1,[],[1]⟩]],0⟩

theorem cold_demands : (run initial emptyArchive).work.evaluations = 2 := by decide

theorem repeated_native_work :
    (run initial (run initial emptyArchive).archive).work = ({} : Work) := by decide

theorem hidden_edit_one_new_key :
    (run hiddenEdit (run initial emptyArchive).archive).work.evaluations = 1 := by decide

theorem hidden_edit_preserves_frontier :
    (run hiddenEdit (run initial emptyArchive).archive).frontier =
      (run initial emptyArchive).frontier := by decide

theorem nonconsecutive_native_reuse :
    (run initial (run visibleEdit (run initial emptyArchive).archive).archive).work = ({} : Work) := by decide

theorem cumulative_version_evaluations :
    (runMany [initial,hiddenEdit,visibleEdit,initial] emptyArchive).work.evaluations = 5 := by decide

end Controls

end ParetoCircuitWork
