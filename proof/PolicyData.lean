import AdaptiveFrontier

namespace PolicyData
open AdaptiveFrontier

mutual
def treeDecide [DecidableEq A] [DecidableEq O] :
    (left right : Tree A O) → Decidable (left = right)
  | .stop, .stop => isTrue rfl
  | .stop, .step _ _ => isFalse (by intro equal; cases equal)
  | .step _ _, .stop => isFalse (by intro equal; cases equal)
  | .step action branches, .step other rest =>
      match decEq action other with
      | isFalse different => isFalse (fun equal => different (Tree.step.inj equal).1)
      | isTrue same =>
          match branchesDecide branches rest with
          | isFalse different => isFalse (fun equal => different (Tree.step.inj equal).2)
          | isTrue sameBranches => isTrue (by cases same; cases sameBranches; rfl)
termination_by structural left _ => left

def branchesDecide [DecidableEq A] [DecidableEq O] :
    (left right : List (O × Tree A O)) → Decidable (left = right)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro equal; cases equal)
  | _ :: _, [] => isFalse (by intro equal; cases equal)
  | (outcome,tree) :: rest, (other,next) :: tail =>
      match decEq outcome other with
      | isFalse different =>
          isFalse (fun equal => different (Prod.mk.inj (List.cons.inj equal).1).1)
      | isTrue same =>
          match treeDecide tree next with
          | isFalse different =>
              isFalse (fun equal => different (Prod.mk.inj (List.cons.inj equal).1).2)
          | isTrue sameTree =>
              match branchesDecide rest tail with
              | isFalse different => isFalse (fun equal => different (List.cons.inj equal).2)
              | isTrue sameTail => isTrue (by cases same; cases sameTree; cases sameTail; rfl)
termination_by structural left _ => left
end

instance treeDecidableEq [DecidableEq A] [DecidableEq O] : DecidableEq (Tree A O) := treeDecide

namespace Controls

def left : Tree Nat Nat := .step 1 [(0,.step 2 [(1,.stop)]),(1,.stop)]

theorem equal_tree : left = left := by decide

theorem branch_differs : left ≠ .step 1 [(0,.step 3 [(1,.stop)]),(1,.stop)] := by decide

theorem outcome_differs : left ≠ .step 1 [(0,.step 2 [(2,.stop)]),(1,.stop)] := by decide

theorem length_differs : left ≠ .step 1 [(0,.step 2 [(1,.stop)])] := by decide

end Controls
end PolicyData
