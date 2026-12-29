-- Module STEMProofs.DDTResearch.TransferObjective, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.TransferFeasibility
import STEMProofs.DDTResearch.TransferSlack

/-! Equality of the primal affine and dual apex objectives at a polynomial zero. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DDT.Transfer

open Matrix

noncomputable def dualObjective (x : Point) : ℝ :=
  ∑ k : Fin 3, (coordinate x k 7 ^ 2 + coordinate x k 8 ^ 2 + coordinate x k 12 ^ 2)

theorem dual_objective_eq_apex (x : Point) :
    dualObjective x = ∑ k : Fin 3, (Q x k 4 4 + R x k 3 3) := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [Q, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  norm_num [qFactor, rFactor, Fin.ext_iff, pow_two] <;> rfl

noncomputable def weightedStationarity (x : Point) : ℝ :=
  ∑ i : Fin 39, x ⟨i.val, by omega⟩ * rawPolynomial x ⟨27 + i.val, by omega⟩

noncomputable def weightedConstraints (x : Point) : ℝ :=
  ∑ k : Fin 3, ∑ j : Fin 9, multiplier x k j * rawPolynomial x (constraintIndex k j)

theorem objective_polynomial_identity (x : Point) :
    dualObjective x - (∑ k : Fin 3, primalCost x k) - weightedStationarity x -
      weightedConstraints x = 0 := by
  have htwo : ∀ h : 2 < 66, x (⟨2, h⟩ : Fin 66) = x 2 := fun _ => rfl
  simp_rw [primal_cost_identity]
  norm_num [dualObjective, weightedStationarity, weightedConstraints, coordinate,
    multiplier, rawPolynomial, extendedVariable, constraintIndex,
    RootNumeric.polynomialTerms, Fin.sum_univ_succ]
  norm_num [Fin.succ]
  try simp only [htwo]
  ring

theorem objective_equality (x : Point) (hx : rawPolynomial x = 0) :
    dualObjective x = ∑ k : Fin 3, primalCost x k := by
  have hs : weightedStationarity x = 0 := by simp [weightedStationarity, hx]
  have hc : weightedConstraints x = 0 := by simp [weightedConstraints, hx]
  have h := objective_polynomial_identity x
  rw [hs, hc] at h
  linarith

#print axioms dual_objective_eq_apex
#print axioms objective_polynomial_identity
#print axioms objective_equality

end DDT.Transfer
