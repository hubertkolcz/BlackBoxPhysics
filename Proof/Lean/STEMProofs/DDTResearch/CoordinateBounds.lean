-- Module STEMProofs.DDTResearch.CoordinateBounds, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NormNum

/-! Row-sum certificates for linear maps on finite products with the sup norm. -/

namespace DDT

open Matrix
open scoped Matrix.Norms.Operator

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

noncomputable def matrixMap (M : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  ContinuousLinearMap.mk (Matrix.mulVecLin M)

theorem matrixMap_apply (M : Matrix m n ℝ) (x : n → ℝ) : matrixMap M x = M *ᵥ x := rfl

theorem matrixMap_norm_le (M : Matrix m n ℝ) (K : NNReal)
    (hrows : ∀ i, ∑ j, ‖M i j‖ ≤ (K : ℝ)) : ‖matrixMap M‖ ≤ (K : ℝ) := by
  change ‖ContinuousLinearMap.mk (Matrix.mulVecLin M)‖ ≤ (K : ℝ)
  rw [← Matrix.linfty_opNorm_eq_opNorm, Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i : m => ∑ j : n, ‖M i j‖₊) ≤ K := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_sum, coe_nnnorm] using hrows i
  exact_mod_cast h

theorem matrixMap_mul (M : Matrix m n ℝ) (N : Matrix n p ℝ) :
    matrixMap (M * N) = (matrixMap M).comp (matrixMap N) := by
  ext x i
  exact congrFun (Matrix.mulVec_mulVec x M N).symm i

theorem matrixMap_sub (M N : Matrix m n ℝ) :
    matrixMap (M - N) = matrixMap M - matrixMap N := by
  ext x i
  exact congrFun (Matrix.sub_mulVec M N x) i

theorem matrixMap_one [DecidableEq n] :
    matrixMap (1 : Matrix n n ℝ) = ContinuousLinearMap.id ℝ (n → ℝ) := by
  ext x i
  exact congrFun (Matrix.one_mulVec x) i

theorem matrixMap_inverse_residual_le [DecidableEq n]
    (A J : Matrix n n ℝ) (K : NNReal)
    (hrows : ∀ i, ∑ j, ‖(1 - A * J) i j‖ ≤ (K : ℝ)) :
    ‖ContinuousLinearMap.id ℝ (n → ℝ) - (matrixMap A).comp (matrixMap J)‖ ≤ (K : ℝ) := by
  have h := matrixMap_norm_le (1 - A * J) K hrows
  simpa only [matrixMap_sub, matrixMap_mul, matrixMap_one] using h

#print axioms matrixMap_inverse_residual_le

end DDT
