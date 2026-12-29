-- Module STEMProofs.DDTResearch.KernelPSD, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Real.Basic

/-! A generic PSD bridge for the rank charts of the period-three certificate. -/

namespace DDT

open Matrix

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]

theorem kernel_graph_psd
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (D : Matrix b b ℝ)
    (M : Matrix b a ℝ) (hD : D.PosSemidef)
    (hbottom : Bᵀ + D * M = 0) (htop : A + B * M = 0) :
    (fromBlocks A B Bᵀ D).PosSemidef := by
  have hBt : Bᵀ = -(D * M) := eq_neg_of_add_eq_zero_left hbottom
  have hDt : Dᵀ = D := by simpa using hD.isHermitian.eq
  have hB : B = -(Mᵀ * D) := by
    have h := congrArg Matrix.transpose hBt
    simpa only [transpose_transpose, transpose_neg, transpose_mul, hDt] using h
  have hA : A = Mᵀ * D * M := by
    have h := eq_neg_of_add_eq_zero_left htop
    simpa only [hB, Matrix.neg_mul, neg_neg] using h
  have hp := hD.conjTranspose_mul_mul_same (fromCols (-M) (1 : Matrix b b ℝ))
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols,
    transpose_neg, transpose_one, fromRows_mul, fromRows_mul_fromCols] at hp
  have hexplicit : (fromBlocks (Mᵀ * D * M) (-(Mᵀ * D)) (-(D * M)) D).PosSemidef := by
    simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, Matrix.mul_one] using hp
  rw [← hA, ← hB, ← hBt] at hexplicit
  exact hexplicit

theorem kernel_pivot_psd [DecidableEq a]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (D : Matrix b b ℝ)
    (U : Matrix a a ℝ) (L : Matrix b a ℝ)
    (hD : D.PosSemidef) (hU : IsUnit U.det)
    (hbottom : Bᵀ * U + D * L = 0) (htop : A * U + B * L = 0) :
    (fromBlocks A B Bᵀ D).PosSemidef := by
  apply kernel_graph_psd A B D (L * U⁻¹) hD
  · have h := congrArg (fun X : Matrix b a ℝ => X * U⁻¹) hbottom
    rw [Matrix.add_mul, Matrix.mul_nonsing_inv_cancel_right U Bᵀ hU,
      Matrix.zero_mul, Matrix.mul_assoc] at h
    exact h
  · have h := congrArg (fun X : Matrix a a ℝ => X * U⁻¹) htop
    rw [Matrix.add_mul, Matrix.mul_nonsing_inv_cancel_right U A hU,
      Matrix.zero_mul, Matrix.mul_assoc] at h
    exact h

theorem symmetric_kernel_completion
    (S : Matrix b b ℝ) (hs : Sᵀ = S) (u v : b → ℝ) (pivot : b)
    (hu : S *ᵥ u = 0) (hv : ∀ i, i ≠ pivot → (S *ᵥ v) i = 0)
    (hp : u pivot ≠ 0) : S *ᵥ v = 0 := by
  have hbil := Matrix.dotProduct_transpose_mulVec S u v
  rw [hs, hu, dotProduct_zero] at hbil
  have hsum : u ⬝ᵥ (S *ᵥ v) = u pivot * (S *ᵥ v) pivot := by
    apply Finset.sum_eq_single pivot
    · intro i _ hi
      simp [hv i hi]
    · simp
  rw [hsum] at hbil
  have hz : (S *ᵥ v) pivot = 0 := (mul_eq_zero.mp hbil).resolve_left hp
  funext i
  by_cases hi : i = pivot
  · simpa [hi] using hz
  · exact hv i hi

#print axioms kernel_graph_psd
#print axioms kernel_pivot_psd
#print axioms symmetric_kernel_completion

end DDT
