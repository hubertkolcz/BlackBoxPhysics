-- Module STEMProofs.DDTResearch.PSDGlue, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Star.Real

/-! Positive-semidefinite completion over a positive-definite separator. -/

namespace DDT

open Matrix

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

theorem block_diagonal_psd (A : Matrix a a ℝ) (F : Matrix b b ℝ)
    (hA : A.PosSemidef) (hF : F.PosSemidef) :
    (fromBlocks A 0 0 F).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks (by simp) hF.isHermitian) ?_
  intro v
  have ha := hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
  have hf := hF.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
  simpa [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type,
    Function.comp_def] using add_nonneg ha hf

theorem glue_psd_over_posDef [DecidableEq c]
    (C : Matrix c c ℝ) (B : Matrix c a ℝ) (E : Matrix c b ℝ)
    (A : Matrix a a ℝ) (F : Matrix b b ℝ) (hC : C.PosDef)
    (hleft : (fromBlocks C B Bᵀ A).PosSemidef)
    (hright : (fromBlocks C E Eᵀ F).PosSemidef) :
    (fromBlocks C (fromCols B E) (fromRows Bᵀ Eᵀ)
      (fromBlocks A (Bᵀ * C⁻¹ * E) (Eᵀ * C⁻¹ * B) F)).PosSemidef := by
  let : Invertible C := hC.isUnit.invertible
  have hl : (A - Bᵀ * C⁻¹ * B).PosSemidef := by
    apply (Matrix.PosDef.fromBlocks₁₁ B A hC).mp
    simpa only [conjTranspose_eq_transpose_of_trivial] using hleft
  have hr : (F - Eᵀ * C⁻¹ * E).PosSemidef := by
    apply (Matrix.PosDef.fromBlocks₁₁ E F hC).mp
    simpa only [conjTranspose_eq_transpose_of_trivial] using hright
  have hdiag := block_diagonal_psd _ _ hl hr
  have hprod : (fromCols B E)ᴴ * C⁻¹ * fromCols B E =
      fromBlocks (Bᵀ * C⁻¹ * B) (Bᵀ * C⁻¹ * E)
        (Eᵀ * C⁻¹ * B) (Eᵀ * C⁻¹ * E) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols,
      fromRows_mul, fromRows_mul_fromCols]
  have hsubtract :
      fromBlocks A (Bᵀ * C⁻¹ * E) (Eᵀ * C⁻¹ * B) F -
        (fromCols B E)ᴴ * C⁻¹ * fromCols B E =
      fromBlocks (A - Bᵀ * C⁻¹ * B) 0 0 (F - Eᵀ * C⁻¹ * E) := by
    rw [hprod]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  have hfull := (Matrix.PosDef.fromBlocks₁₁ (fromCols B E)
    (fromBlocks A (Bᵀ * C⁻¹ * E) (Eᵀ * C⁻¹ * B) F) hC).mpr
    (hsubtract.symm ▸ hdiag)
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_fromCols] using hfull

#print axioms glue_psd_over_posDef

end DDT
