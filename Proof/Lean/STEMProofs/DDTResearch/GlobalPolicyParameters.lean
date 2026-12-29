-- Module STEMProofs.DDTResearch.GlobalPolicyParameters, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalPolicySemantics
import STEMProofs.DDTResearch.GlobalPolicyChecks
import STEMProofs.DDTResearch.GlobalAnchorSemantics

/-! The finite policy inequalities instantiated at the actual algebraic transfer root. -/

namespace DDT.GlobalPolicyNumeric

open Matrix Transfer

noncomputable def parameters : Fin 5 → ℝ :=
  ![1, dualObjective isolatedRoot, globalAnchor isolatedRoot 0 4,
    globalAnchor isolatedRoot 1 4, globalAnchor isolatedRoot 2 4]

theorem parameters_zero : parameters 0 = 1 := rfl

theorem parameters_sum : parameters 1 = parameters 2 + parameters 3 + parameters 4 :=
  dual_objective_eq_global_anchors isolatedRoot

theorem parameters_bounds : ParameterBounds parameters := by
  have h0 := abs_le.mp (isolatedRoot_anchor_enclosure 0 4)
  have h1 := abs_le.mp (isolatedRoot_anchor_enclosure 1 4)
  have h2 := abs_le.mp (isolatedRoot_anchor_enclosure 2 4)
  have ht := isolatedRoot_objective_enclosure
  norm_num [GlobalAnchorNumeric.anchorInteger, GlobalAnchorNumeric.anchorIntegers,
    GlobalAnchorNumeric.scale, GlobalAnchorNumeric.tLower, GlobalAnchorNumeric.tUpper] at h0 h1 h2 ht
  intro i
  fin_cases i <;>
    norm_num [parameters, parameterLower, parameterUpper, parameterScale] <;>
    constructor <;> linarith

theorem actual_local_bound (node : Fin 4096) (letter : Fin 2) :
    realApex parameters (nextNode node.val letter.val) +
      realPotential parameters (nextNode node.val letter.val) -
      realPotential parameters node.val - realRate node.val letter.val ≤
        dualObjective isolatedRoot / 3 - 4 / 3 :=
  local_bound_of_row parameters parameters_zero parameters_bounds parameters_sum cycle_rate_sum
    node.val letter (row_certificate node.val node.isLt)

theorem actual_policy_choice (node : Fin 4096) (letter : Fin 2) (state : Fin 3) :
    Alpha.allowed state (moveA node.val letter.val state.val) (moveB node.val letter.val state.val)
      (moveX node.val letter.val state.val) = true ∧
    realRate node.val letter.val ≤ (moveGain node.val letter.val state.val : ℝ) +
      realPhi (nextNode node.val letter.val) (moveTarget node.val letter.val state.val).val -
      realPhi node.val state.val :=
  choice_of_row node.val letter state (row_certificate node.val node.isLt)

#print axioms parameters_bounds
#print axioms actual_local_bound
#print axioms actual_policy_choice

end DDT.GlobalPolicyNumeric
