-- Module STEMProofs.DDTResearch.ThetaFinite, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ThetaSDP
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-! Boundedness of the trace-one theta SDP for every finite graph. -/

namespace DDT

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_identity_sub_ones_psd :
    ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - onesMatrix).PosSemidef := by
  have hsym : ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - onesMatrix).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [onesMatrix, Matrix.one_apply, eq_comm]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym
  intro z
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := z)
  have hform : z ⬝ᵥ (((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - onesMatrix) *ᵥ z) =
      (Fintype.card V : ℝ) * (∑ i, z i ^ 2) - (∑ i, z i)^2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul]
    simp [Matrix.mulVec, dotProduct, onesMatrix, ← Finset.sum_mul, pow_two]
  simp only [star_trivial]
  rw [hform]
  simpa only [Finset.card_univ] using sub_nonneg.mpr hc

theorem thetaValues_bddAbove (G : SimpleGraph V) : BddAbove (thetaValues G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro r (rfl | ⟨X, hX, rfl⟩)
  · positivity
  · apply theta_objective_le G (1 : Matrix V V ℝ) X (Fintype.card V : ℝ) hX
    · intro i
      simp
    · intro i j hij _
      simp [Matrix.one_apply, hij]
    · exact card_identity_sub_ones_psd

theorem lovaszTheta_nonneg (G : SimpleGraph V) : 0 ≤ lovaszTheta G :=
  le_csSup (thetaValues_bddAbove G) (Or.inl rfl)

#print axioms thetaValues_bddAbove
#print axioms lovaszTheta_nonneg

end DDT
