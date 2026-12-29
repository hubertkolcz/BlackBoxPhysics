-- Module STEMProofs.DDTResearch.PositiveExtension, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Extending a positive leading principal block by one coordinate.
Together with PositiveThree this reduces the size-four/five certificate blocks
to exact leading-minor checks without large rational LDL witnesses.
-/

namespace DDT

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem posDef_block_extension (A : Matrix I I ℝ) (B : Matrix I (Fin 1) ℝ)
    (D : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.PosDef)
    (hd : 0 < (fromBlocks A B Bᵀ D).det) : (fromBlocks A B Bᵀ D).PosDef := by
  let : Invertible A := hA.isUnit.invertible
  let S := D - Bᵀ * A⁻¹ * B
  have heq : (fromBlocks A B Bᵀ D).det = A.det * S.det := by
    simpa only [S, Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ A B Bᵀ D
  have hs : 0 < S 0 0 := by
    have ha := hA.det_pos
    rw [heq, Matrix.det_fin_one] at hd
    exact (mul_pos_iff_of_pos_left ha).mp hd
  have hsPSD : S.PosSemidef := by
    have hdiag : S = Matrix.diagonal (fun _ : Fin 1 => S 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal (fun _ => hs.le)
  have hPSD : (fromBlocks A B Bᵀ D).PosSemidef := by
    apply (Matrix.PosDef.fromBlocks₁₁ B D hA).mpr
    simpa only [conjTranspose_eq_transpose_of_trivial] using hsPSD
  exact hPSD.posDef_iff_det_ne_zero.mpr hd.ne'

theorem posDef_of_prefix_and_det (n : ℕ) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian)
    (hprefix : (M.submatrix Fin.castSucc Fin.castSucc).PosDef)
    (hdet : 0 < M.det) : M.PosDef := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let A := M.submatrix (fun i => e (.inl i)) (fun j => e (.inl j))
  let B := M.submatrix (fun i => e (.inl i)) (fun j => e (.inr j))
  let D := M.submatrix (fun i => e (.inr i)) (fun j => e (.inr j))
  have hs (i j : Fin (n+1)) : M j i = M i j := by simpa using hM.apply i j
  have heq : fromBlocks A B Bᵀ D = M.submatrix e e := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hs _ _
    · rfl
  have hA : A.PosDef := hprefix
  have hd : 0 < (fromBlocks A B Bᵀ D).det := by
    rw [heq, Matrix.det_submatrix_equiv_self]
    exact hdet
  have hp := (posDef_block_extension A B D hA hd).posSemidef
  rw [heq] at hp
  have hf := hp.submatrix e.symm
  have hPSD : M.PosSemidef := by
    convert hf using 1
    ext i j
    simp [Matrix.submatrix]
  exact hPSD.posDef_iff_det_ne_zero.mpr hdet.ne'

#print axioms posDef_block_extension
#print axioms posDef_of_prefix_and_det

end DDT
