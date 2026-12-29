-- Module STEMProofs.DDTResearch.TransferRoot, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.RootPolynomialIdentity
import STEMProofs.DDTResearch.TransferFeasibility

/-! The isolated algebraic point used by the transfer certificate. -/

namespace DDT.Transfer

noncomputable def isolatedRoot : Point :=
  RootNumeric.exists_unique_polynomial_zero.exists.choose

theorem isolatedRoot_mem_ball :
    isolatedRoot ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30) :=
  RootNumeric.exists_unique_polynomial_zero.exists.choose_spec.1

theorem isolatedRoot_polynomial_zero : rawPolynomial isolatedRoot = 0 := by
  change RootNumeric.polynomialSystem isolatedRoot = 0
  exact RootNumeric.exists_unique_polynomial_zero.exists.choose_spec.2

theorem isolatedRoot_feasible : ∀ k j, constraint isolatedRoot k j = 0 :=
  feasible_of_polynomial_zero isolatedRoot isolatedRoot_polynomial_zero

theorem coordinate_bound_of_mem_ball (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30)) (i : Fin 66) :
    |x i - RootNumeric.center i| ≤ (1 : ℝ) / 10^30 := by
  have hnorm : ‖x - RootNumeric.center‖ ≤ (1 : ℝ) / 10^30 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have h := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / 10^30)).mp hnorm i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using h

theorem isolatedRoot_coordinate_bound (i : Fin 66) :
    |isolatedRoot i - RootNumeric.center i| ≤ (1 : ℝ) / 10^30 :=
  coordinate_bound_of_mem_ball isolatedRoot isolatedRoot_mem_ball i

#print axioms isolatedRoot_polynomial_zero
#print axioms isolatedRoot_feasible
#print axioms isolatedRoot_coordinate_bound

end DDT.Transfer
