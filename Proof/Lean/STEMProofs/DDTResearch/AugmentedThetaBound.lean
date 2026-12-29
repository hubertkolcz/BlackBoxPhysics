-- Module STEMProofs.DDTResearch.AugmentedThetaBound, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ThetaSDP
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! A theta bound stated directly in entries of an augmented PSD matrix. -/

namespace DDT

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem augmented_apex_ge_one (M : Matrix (V ⊕ Unit) (V ⊕ Unit) ℝ)
    (hM : M.PosSemidef) (v : V)
    (hdiag : M (.inl v) (.inl v) = 1) (hhandle : M (.inl v) (.inr ()) = 1) :
    1 ≤ M (.inr ()) (.inr ()) := by
  have hreverse : M (.inr ()) (.inl v) = 1 := by
    have h := hM.isHermitian.apply (.inl v) (.inr ())
    simpa [hhandle] using h
  let e : Fin 2 → V ⊕ Unit := ![.inl v, .inr ()]
  have h := (hM.submatrix e).dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e,
    Matrix.submatrix, hdiag, hhandle, hreverse] at h
  linarith

theorem lovaszTheta_le_augmented_entries (G : SimpleGraph V)
    (M : Matrix (V ⊕ Unit) (V ⊕ Unit) ℝ) (hM : M.PosSemidef)
    (hdiag : ∀ v, M (.inl v) (.inl v) = 1)
    (hhandle : ∀ v, M (.inl v) (.inr ()) = 1)
    (hsupport : ∀ v w, v ≠ w → ¬G.Adj v w → M (.inl v) (.inl w) = 0) :
    lovaszTheta G ≤ M (.inr ()) (.inr ()) := by
  classical
  let K := M.submatrix (Sum.inl : V → V ⊕ Unit) Sum.inl
  let c := M (.inr ()) (.inr ())
  have hc : 0 < c := lt_of_lt_of_le (by norm_num)
    (augmented_apex_ge_one M hM (Classical.arbitrary V)
      (hdiag _) (hhandle _))
  have hblocks : Matrix.fromBlocks K onesColumn onesColumnᵀ
      (Matrix.diagonal fun _ : Unit => c) = M := by
    ext i j
    cases i with
    | inl v =>
      cases j with
      | inl w => rfl
      | inr u => cases u; simpa [Matrix.fromBlocks, onesColumn] using (hhandle v).symm
    | inr u =>
      cases u
      cases j with
      | inl v =>
        have h := hM.isHermitian.apply (.inl v) (.inr ())
        simpa [Matrix.fromBlocks, onesColumn, hhandle] using h.symm
      | inr u => cases u; simp [Matrix.fromBlocks, c]
  apply lovaszTheta_le_augmented G K c hc hdiag hsupport
  rw [hblocks]
  exact hM

#print axioms augmented_apex_ge_one
#print axioms lovaszTheta_le_augmented_entries

end DDT
