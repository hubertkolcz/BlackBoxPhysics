-- Module STEMProofs.DDTResearch.SparseBilinear, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Ring

/-! Finite sparse quadratic data interpreted on products with the sup norm. -/

namespace DDT

variable {m n p t : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype t]

noncomputable def sparseBilinearValue (c : m → t → ℝ)
    (a : m → t → n) (b : m → t → p) (x : n → ℝ) (y : p → ℝ) : m → ℝ :=
  fun i => ∑ j, c i j * x (a i j) * y (b i j)

noncomputable def sparseBilinearLinear (c : m → t → ℝ)
    (a : m → t → n) (b : m → t → p) :
    (n → ℝ) →ₗ[ℝ] (p → ℝ) →ₗ[ℝ] (m → ℝ) :=
  LinearMap.mk₂ ℝ (sparseBilinearValue c a b)
    (by intro x x' y; ext i; simp [sparseBilinearValue, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intro r x y
      ext i
      simp only [sparseBilinearValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring)
    (by intro x y y'; ext i; simp [sparseBilinearValue, mul_add, Finset.sum_add_distrib])
    (by
      intro r x y
      ext i
      simp only [sparseBilinearValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring)

theorem sparseBilinearValue_bound (c : m → t → ℝ)
    (a : m → t → n) (b : m → t → p) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ i, ∑ j, ‖c i j‖ ≤ K) (x : n → ℝ) (y : p → ℝ) :
    ‖sparseBilinearValue c a b x y‖ ≤ K * ‖x‖ * ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hK (norm_nonneg x)) (norm_nonneg y))).2
  intro i
  calc
    ‖∑ j, c i j * x (a i j) * y (b i j)‖
        ≤ ∑ j, ‖c i j * x (a i j) * y (b i j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c i j‖ * ‖x‖ * ‖y‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm x (a i j)) (norm_nonneg _))
        (norm_le_pi_norm y (b i j)) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ j, ‖c i j‖) * ‖x‖ * ‖y‖ := by rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ K * ‖x‖ * ‖y‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hc i) (norm_nonneg x)) (norm_nonneg y)

noncomputable def sparseBilinear (c : m → t → ℝ)
    (a : m → t → n) (b : m → t → p) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ i, ∑ j, ‖c i j‖ ≤ K) :
    (n → ℝ) →L[ℝ] (p → ℝ) →L[ℝ] (m → ℝ) :=
  (sparseBilinearLinear c a b).mkContinuous₂ K
    (sparseBilinearValue_bound c a b K hK hc)

theorem sparseBilinear_apply (c : m → t → ℝ)
    (a : m → t → n) (b : m → t → p) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ i, ∑ j, ‖c i j‖ ≤ K) (x : n → ℝ) (y : p → ℝ) :
    sparseBilinear c a b K hK hc x y = sparseBilinearValue c a b x y := rfl

theorem sparseBilinear_norm_le (c : m → t → ℝ)
    (a : m → t → n) (b : m → t → p) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ i, ∑ j, ‖c i j‖ ≤ K) :
    ‖sparseBilinear c a b K hK hc‖ ≤ K :=
  (sparseBilinearLinear c a b).mkContinuous₂_norm_le hK _

#print axioms sparseBilinear_norm_le

end DDT
