import FiniteCheck
import LawfulVariation

namespace VariationControls

open Hma HmaCheck LawfulVariation

/-- Both components belong to the one engaged edge; neither is isolated. -/
def joint : Inst (Fin 2) Bool (Fin 2) Bool where
  axes := [0,1]
  axesnodup := by decide
  axescomplete := by decide
  comps := [0,1]
  contract := [false,true].flatMap (fun a => [false,true].map
    (fun c => fun axis => if axis = 0 then a else c))
  beh := fun x component => if component = 0 then x 0 != x 1 else x 0
  edges := [[0,1]]
  weight := fun _ => 1
  weightpos := by
    intro edge member _
    simp at member
    subst member
    decide

def selected : Fin 2 → Bool := axisSet [0]

theorem selected_highest : highest joint selected := by
  exact (tableHighestIff joint [0]).mp (by decide)

theorem engaged_preserved : engagedlist joint selected = engagedlist joint allaxes := by
  decide

def behaviorImages (S : Fin 2 → Bool) : List (Option (List Bool × List Bool)) :=
  (enumerate joint S).map (image joint S)

/-- Varying c alone gives 00 -> 10 in behavior coordinates (p,q). -/
theorem full_joint_change : some ([false,false],[true,false]) ∈ behaviorImages allaxes := by
  decide

/-- Varying a toggles p and q together; its full image cannot contain that pair. -/
theorem selected_missing_joint_change :
    some ([false,false],[true,false]) ∉ behaviorImages selected := by
  decide

/-- Equality of engaged edges does not establish coverage of joint behavior pairs. -/
theorem highest_not_joint_behavior_coverage :
    highest joint selected ∧ engagedlist joint selected = engagedlist joint allaxes ∧
    ∃ endpoints, endpoints ∈ behaviorImages allaxes ∧ endpoints ∉ behaviorImages selected := by
  exact ⟨selected_highest,engaged_preserved,_,full_joint_change,selected_missing_joint_change⟩

end VariationControls
