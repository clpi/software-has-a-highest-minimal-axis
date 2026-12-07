import ParetoAspiration

namespace IncrementalDominance

open ParametricPareto

structure Key where
  axes : List Nat
  left : List Int
  right : List Int
  deriving DecidableEq, Repr

def key (axes : List Nat) (left right : Point) : Key :=
  ⟨axes,left.profile,right.profile⟩

def evaluate (k : Key) : Bool :=
  dominates k.axes ⟨0,k.left⟩ ⟨0,k.right⟩

theorem evaluate_key (axes : List Nat) (left right : Point) :
    evaluate (key axes left right) = dominates axes left right := rfl

theorem key_identity_independent (axes : List Nat) (left right : Point) (i j : Nat) :
    key axes ⟨i,left.profile⟩ ⟨j,right.profile⟩ = key axes left right := rfl

structure Entry where
  key : Key
  value : Bool
  deriving DecidableEq, Repr

abbrev Archive := List Entry

def Valid (archive : Archive) : Prop :=
  ∀ entry ∈ archive, entry.value = evaluate entry.key

theorem empty_valid : Valid [] := by simp [Valid]

def lookup : Archive → Key → Option Bool
  | [], _ => none
  | entry :: rest, k => if entry.key = k then some entry.value else lookup rest k

def probes : Archive → Key → Nat
  | [], _ => 0
  | entry :: rest, k => if entry.key = k then 1 else 1 + probes rest k

def search : Archive → Key → Option Bool × Nat
  | [], _ => (none,0)
  | entry :: rest, k =>
      if entry.key = k then (some entry.value,1)
      else let result := search rest k; (result.1,1+result.2)

@[simp] theorem search_eq (archive : Archive) (k : Key) :
    search archive k = (lookup archive k,probes archive k) := by
  induction archive with
  | nil => rfl
  | cons entry rest ih =>
    by_cases same : entry.key = k <;> simp [search,lookup,probes,ih,same]

theorem lookup_exact (archive : Archive) (valid : Valid archive) (k : Key) (value : Bool)
    (found : lookup archive k = some value) : value = evaluate k := by
  induction archive with
  | nil => simp [lookup] at found
  | cons entry rest ih =>
    simp only [lookup] at found
    split at found
    · rename_i equal
      have same : entry.value = value := Option.some.inj found
      rw [← same,← equal]
      exact valid entry (by simp)
    · exact ih (fun e he => valid e (by simp [he])) found

theorem lookup_append (archive suffix : Archive) (k : Key) (value : Bool)
    (found : lookup archive k = some value) : lookup (archive ++ suffix) k = some value := by
  induction archive with
  | nil => simp [lookup] at found
  | cons entry rest ih =>
    simp only [List.cons_append,lookup] at *
    split at found
    · rename_i equal
      simp [equal,found]
    · rename_i different
      simp only [different,if_false]
      exact ih found

theorem lookup_append_new (archive : Archive) (k : Key)
    (absent : lookup archive k = none) :
    lookup (archive ++ [⟨k,evaluate k⟩]) k = some (evaluate k) := by
  induction archive with
  | nil => simp [lookup]
  | cons entry rest ih =>
    simp only [lookup] at absent
    split at absent
    · contradiction
    · rename_i different
      simp only [List.cons_append,lookup,different,if_false]
      exact ih absent

structure Work where
  probes : Nat := 0
  reused : Nat := 0
  computed : Nat := 0
  deriving DecidableEq, Repr

def Work.add (left right : Work) : Work :=
  ⟨left.probes+right.probes,left.reused+right.reused,left.computed+right.computed⟩

structure Answer where
  archive : Archive
  value : Bool
  work : Work
  deriving DecidableEq, Repr

def ensure (archive : Archive) (k : Key) : Answer :=
  let found := search archive k
  match found.1 with
  | some value => ⟨archive,value,⟨found.2,1,0⟩⟩
  | none => ⟨archive ++ [⟨k,evaluate k⟩],evaluate k,⟨found.2,0,1⟩⟩

theorem ensure_exact (archive : Archive) (valid : Valid archive) (k : Key) :
    (ensure archive k).value = evaluate k := by
  simp only [ensure,search_eq]
  split
  · rename_i value found
    exact lookup_exact archive valid k value found
  · rfl

theorem ensure_valid (archive : Archive) (valid : Valid archive) (k : Key) :
    Valid (ensure archive k).archive := by
  simp only [ensure,search_eq]
  split
  · exact valid
  · intro entry member
    rcases List.mem_append.mp member with old | fresh
    · exact valid entry old
    · have same := List.mem_singleton.mp fresh
      subst entry
      rfl

theorem ensure_extends (archive : Archive) (k : Key) :
    ∃ suffix, (ensure archive k).archive = archive ++ suffix := by
  simp only [ensure,search_eq]
  split
  · exact ⟨[],(List.append_nil _).symm⟩
  · exact ⟨_,rfl⟩

theorem ensure_present (archive : Archive) (valid : Valid archive) (k : Key) :
    lookup (ensure archive k).archive k = some (evaluate k) := by
  simp only [ensure,search_eq]
  split
  · rename_i value found
    rw [found,lookup_exact archive valid k value found]
  · rename_i absent
    exact lookup_append_new archive k absent

theorem ensure_partition (archive : Archive) (k : Key) :
    (ensure archive k).work.reused + (ensure archive k).work.computed = 1 := by
  simp only [ensure,search_eq]
  split <;> rfl

theorem ensure_storage (archive : Archive) (k : Key) :
    (ensure archive k).archive.length = archive.length + (ensure archive k).work.computed := by
  simp only [ensure,search_eq]
  split <;> simp

theorem ensure_hit (archive : Archive) (k : Key) (value : Bool)
    (found : lookup archive k = some value) :
    ensure archive k = ⟨archive,value,⟨probes archive k,1,0⟩⟩ := by simp [ensure,found]

structure Collection where
  archive : Archive
  cells : List Cell
  work : Work
  deriving DecidableEq, Repr

def collect (axes : List Nat) : Archive → List (Point × Point) → Collection
  | archive, [] => ⟨archive,[],{}⟩
  | archive, pair :: rest =>
      let first := ensure archive (key axes pair.1 pair.2)
      let tail := collect axes first.archive rest
      ⟨tail.archive,⟨pair.1,pair.2,first.value⟩ :: tail.cells,first.work.add tail.work⟩

theorem collect_valid (axes : List Nat) (archive : Archive) (valid : Valid archive)
    (pairs : List (Point × Point)) : Valid (collect axes archive pairs).archive := by
  induction pairs generalizing archive with
  | nil => exact valid
  | cons pair rest ih => exact ih _ (ensure_valid archive valid _)

theorem collect_exact (axes : List Nat) (archive : Archive) (valid : Valid archive)
    (pairs : List (Point × Point)) :
    (collect axes archive pairs).cells = ParametricPareto.cells pairs (dominates axes) := by
  induction pairs generalizing archive with
  | nil => rfl
  | cons pair rest ih =>
    simp only [collect,ParametricPareto.cells,List.map_cons]
    rw [ih _ (ensure_valid archive valid _),ensure_exact archive valid _,evaluate_key]
    rfl

theorem collect_extends (axes : List Nat) (archive : Archive) (pairs : List (Point × Point)) :
    ∃ suffix, (collect axes archive pairs).archive = archive ++ suffix := by
  induction pairs generalizing archive with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons pair rest ih =>
    obtain ⟨first,firstEq⟩ := ensure_extends archive (key axes pair.1 pair.2)
    obtain ⟨last,lastEq⟩ := ih (ensure archive (key axes pair.1 pair.2)).archive
    exact ⟨first ++ last,by simpa only [collect,firstEq,List.append_assoc] using lastEq⟩

theorem collect_partition (axes : List Nat) (archive : Archive) (pairs : List (Point × Point)) :
    (collect axes archive pairs).work.reused + (collect axes archive pairs).work.computed = pairs.length := by
  induction pairs generalizing archive with
  | nil => rfl
  | cons pair rest ih =>
    have first := ensure_partition archive (key axes pair.1 pair.2)
    have tail := ih (ensure archive (key axes pair.1 pair.2)).archive
    simp only [collect,Work.add,List.length_cons] at *
    omega

theorem collect_storage (axes : List Nat) (archive : Archive) (pairs : List (Point × Point)) :
    (collect axes archive pairs).archive.length = archive.length + (collect axes archive pairs).work.computed := by
  induction pairs generalizing archive with
  | nil => simp [collect]
  | cons pair rest ih =>
    have first := ensure_storage archive (key axes pair.1 pair.2)
    have tail := ih (ensure archive (key axes pair.1 pair.2)).archive
    simp only [collect,Work.add] at *
    omega

def Covered (archive : Archive) (axes : List Nat) (pairs : List (Point × Point)) : Prop :=
  ∀ pair ∈ pairs, ∃ value, lookup archive (key axes pair.1 pair.2) = some value

theorem covered_append (archive suffix : Archive) (axes : List Nat) (pairs : List (Point × Point))
    (covered : Covered archive axes pairs) : Covered (archive ++ suffix) axes pairs := by
  intro pair member
  obtain ⟨value,found⟩ := covered pair member
  exact ⟨value,lookup_append archive suffix _ value found⟩

theorem collect_covered (axes : List Nat) (archive : Archive) (valid : Valid archive)
    (pairs : List (Point × Point)) : Covered (collect axes archive pairs).archive axes pairs := by
  induction pairs generalizing archive with
  | nil => simp [Covered]
  | cons pair rest ih =>
    have head := ensure_present archive valid (key axes pair.1 pair.2)
    obtain ⟨suffix,extended⟩ := collect_extends axes (ensure archive (key axes pair.1 pair.2)).archive rest
    intro item member
    rcases List.mem_cons.mp member with same | later
    · subst item
      refine ⟨evaluate (key axes pair.1 pair.2),?_⟩
      change lookup (collect axes (ensure archive (key axes pair.1 pair.2)).archive rest).archive _ = _
      rw [extended]
      exact lookup_append _ suffix _ _ head
    · exact ih _ (ensure_valid archive valid _) item later

theorem collect_warm (axes : List Nat) (archive : Archive) (pairs : List (Point × Point))
    (covered : Covered archive axes pairs) : (collect axes archive pairs).work.computed = 0 := by
  induction pairs generalizing archive with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨value,found⟩ := covered pair (by simp)
    have tail : Covered archive axes rest := fun item member => covered item (by simp [member])
    simpa [collect,ensure,found,Work.add] using ih archive tail

structure Result where
  archive : Archive
  table : ParametricPareto.State
  work : Work
  deriving Repr

def prepare (archive : Archive) (axes : List Nat) (catalogue : List Point) : Result :=
  let result := collect axes archive (ParametricPareto.pairs catalogue)
  ⟨result.archive,⟨axes,catalogue,result.cells⟩,result.work⟩

theorem prepare_exact (archive : Archive) (valid : Valid archive)
    (axes : List Nat) (catalogue : List Point) :
    (prepare archive axes catalogue).table = ParametricPareto.build axes catalogue := by
  simp only [prepare,ParametricPareto.build,collect_exact axes archive valid]

theorem prepare_valid (archive : Archive) (valid : Valid archive)
    (axes : List Nat) (catalogue : List Point) : Valid (prepare archive axes catalogue).archive :=
  collect_valid axes archive valid _

theorem prepare_table_valid (archive : Archive) (valid : Valid archive)
    (axes : List Nat) (catalogue : List Point) : ParametricPareto.Valid (prepare archive axes catalogue).table := by
  rw [prepare_exact archive valid]
  exact ParametricPareto.build_valid axes catalogue

theorem prepare_extends (archive : Archive) (axes : List Nat) (catalogue : List Point) :
    ∃ suffix, (prepare archive axes catalogue).archive = archive ++ suffix :=
  collect_extends axes archive _

theorem prepare_partition (archive : Archive) (axes : List Nat) (catalogue : List Point) :
    (prepare archive axes catalogue).work.reused + (prepare archive axes catalogue).work.computed =
      catalogue.length * catalogue.length :=
  (collect_partition axes archive _).trans (pairs_length catalogue)

theorem prepare_storage (archive : Archive) (axes : List Nat) (catalogue : List Point) :
    (prepare archive axes catalogue).archive.length = archive.length +
      (prepare archive axes catalogue).work.computed := collect_storage axes archive _

theorem prepare_repeat_no_computations (archive : Archive) (valid : Valid archive)
    (axes : List Nat) (catalogue : List Point) :
    (prepare (prepare archive axes catalogue).archive axes catalogue).work.computed = 0 :=
  collect_warm axes _ _ (collect_covered axes archive valid _)

theorem prepare_frontier (archive : Archive) (valid : Valid archive)
    (axes : List Nat) (catalogue : List Point) :
    ParametricPareto.frontier (prepare archive axes catalogue).table =
      ParametricPareto.frontier (ParametricPareto.build axes catalogue) := by rw [prepare_exact archive valid]

theorem prepare_selection (archive : Archive) (valid : Valid archive)
    (axes : List Nat) (catalogue : List Point) (preference : ParetoAspiration.Preference) :
    preference.select (prepare archive axes catalogue).table =
      preference.select (ParametricPareto.build axes catalogue) := by rw [prepare_exact archive valid]

def exampleCatalogue : List Point := [⟨0,[0,5]⟩,⟨1,[3,3]⟩,⟨2,[5,0]⟩,⟨3,[3,3]⟩]

theorem equal_profiles_share_comparisons : (prepare [] [0,1] exampleCatalogue).work.computed = 9 := by decide

theorem changed_ids_reuse_comparisons :
    (prepare (prepare [] [0,1] exampleCatalogue).archive [0,1]
      [⟨10,[0,5]⟩,⟨11,[3,3]⟩,⟨12,[5,0]⟩,⟨13,[3,3]⟩]).work.computed = 0 := by decide

theorem one_profile_edit_reuses_nine_cells :
    (prepare (prepare [] [0,1] exampleCatalogue).archive [0,1]
      [⟨0,[0,5]⟩,⟨1,[3,3]⟩,⟨2,[5,0]⟩,⟨3,[2,4]⟩]).work.reused = 9 := by decide

theorem one_profile_edit_computes_seven_cells :
    (prepare (prepare [] [0,1] exampleCatalogue).archive [0,1]
      [⟨0,[0,5]⟩,⟨1,[3,3]⟩,⟨2,[5,0]⟩,⟨3,[2,4]⟩]).work.computed = 7 := by decide

end IncrementalDominance
