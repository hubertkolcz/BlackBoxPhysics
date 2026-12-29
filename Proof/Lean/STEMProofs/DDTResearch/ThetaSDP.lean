-- Module STEMProofs.DDTResearch.ThetaSDP, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Matrix.Order
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith

/-!
The trace-one SDP convention for the Lovasz theta number used by this project.
The inserted zero handles the graph with no vertices; it does not change the
supremum whenever a feasible trace-one matrix is present.
-/

namespace DDT

open Matrix
open scoped MatrixOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

def onesMatrix : Matrix V V ℝ := fun _ _ => 1

def ThetaFeasible (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ i j, G.Adj i j → X i j = 0

def thetaValues (G : SimpleGraph V) : Set ℝ :=
  {r | r = 0 ∨ ∃ X : Matrix V V ℝ, ThetaFeasible G X ∧ r = (onesMatrix * X).trace}

noncomputable def lovaszTheta (G : SimpleGraph V) : ℝ := sSup (thetaValues G)

theorem trace_product_nonneg (M X : Matrix V V ℝ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (M * X).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hB, star_eq_conjTranspose]
  have h := (hM.mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.trace_mul_cycle B M Bᴴ, Matrix.trace_mul_cycle Bᴴ B M,
    Matrix.mul_assoc] at h
  exact h

omit [DecidableEq V] in
theorem trace_sparse_product (G : SimpleGraph V) (K X : Matrix V V ℝ)
    (hX : ThetaFeasible G X) (hdiag : ∀ i, K i i = 1)
    (hsupport : ∀ i j, i ≠ j → ¬G.Adj i j → K i j = 0) :
    (K * X).trace = 1 := by
  calc
    (K * X).trace = X.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [hdiag]
      · intro j _ hji
        by_cases he : G.Adj i j
        · simp [hX.2.2 j i he.symm]
        · simp [hsupport i j hji.symm he]
      · simp
    _ = 1 := hX.2.1

theorem theta_objective_le (G : SimpleGraph V) (K X : Matrix V V ℝ) (c : ℝ)
    (hX : ThetaFeasible G X) (hdiag : ∀ i, K i i = 1)
    (hsupport : ∀ i j, i ≠ j → ¬G.Adj i j → K i j = 0)
    (hdual : (c • K - onesMatrix).PosSemidef) :
    (onesMatrix * X).trace ≤ c := by
  have h := trace_product_nonneg (c • K - onesMatrix) X hdual hX.1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    trace_sparse_product G K X hX hdiag hsupport] at h
  simpa using h

theorem lovaszTheta_le (G : SimpleGraph V) (K : Matrix V V ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hdiag : ∀ i, K i i = 1)
    (hsupport : ∀ i j, i ≠ j → ¬G.Adj i j → K i j = 0)
    (hdual : (c • K - onesMatrix).PosSemidef) : lovaszTheta G ≤ c := by
  apply csSup_le (show (thetaValues G).Nonempty from ⟨0, Or.inl rfl⟩)
  rintro r (rfl | ⟨X, hX, rfl⟩)
  · exact hc
  · exact theta_objective_le G K X c hX hdiag hsupport hdual

omit [DecidableEq V] in
theorem theta_objective_le_lovaszTheta (G : SimpleGraph V) (X : Matrix V V ℝ)
    (hX : ThetaFeasible G X) (hbounded : BddAbove (thetaValues G)) :
    (onesMatrix * X).trace ≤ lovaszTheta G := by
  exact le_csSup hbounded (Or.inr ⟨X, hX, rfl⟩)

def onesColumn : Matrix V Unit ℝ := fun _ _ => 1

omit [DecidableEq V] in
theorem augmented_dual_psd (K : Matrix V V ℝ) (c : ℝ) (hc : 0 < c)
    (h : (fromBlocks K onesColumn onesColumnᵀ (diagonal fun _ : Unit => c)).PosSemidef) :
    (c • K - onesMatrix).PosSemidef := by
  let D : Matrix Unit Unit ℝ := diagonal fun _ => c
  have hD : D.PosDef := Matrix.PosDef.diagonal (fun _ => hc)
  let : Invertible D := hD.isUnit.invertible
  have h' : (fromBlocks K onesColumn onesColumnᴴ D).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, D] using h
  have hs := (Matrix.PosDef.fromBlocks₂₂ K onesColumn hD).mp h'
  have hprod : onesColumn * D⁻¹ * onesColumnᴴ = c⁻¹ • (onesMatrix : Matrix V V ℝ) := by
    ext i j
    simp [D, Matrix.inv_subsingleton, Matrix.mul_apply, onesColumn, onesMatrix,
      Ring.inverse_eq_inv]
  rw [hprod] at hs
  have hp := hs.smul hc.le
  simpa only [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using hp

theorem lovaszTheta_le_augmented (G : SimpleGraph V) (K : Matrix V V ℝ)
    (c : ℝ) (hc : 0 < c) (hdiag : ∀ i, K i i = 1)
    (hsupport : ∀ i j, i ≠ j → ¬G.Adj i j → K i j = 0)
    (h : (fromBlocks K onesColumn onesColumnᵀ (diagonal fun _ : Unit => c)).PosSemidef) :
    lovaszTheta G ≤ c :=
  lovaszTheta_le G K c hc.le hdiag hsupport (augmented_dual_psd K c hc h)

omit [DecidableEq V] in
theorem ones_objective_eq_sum (B : Matrix V V ℝ) :
    (onesMatrix * B).trace = ∑ i, ∑ j, B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, onesMatrix, one_mul]
  exact Finset.sum_comm

theorem augmented_primal_lower (G : SimpleGraph V) (B : Matrix V V ℝ)
    (b : Matrix V Unit ℝ) (hT : 0 < B.trace)
    (hS : (fromBlocks B b bᵀ (1 : Matrix Unit Unit ℝ)).PosSemidef)
    (hzero : ∀ i j, G.Adj i j → B i j = 0)
    (hbounded : BddAbove (thetaValues G)) :
    -B.trace - 2 * (∑ i, b i ()) ≤ lovaszTheta G := by
  have hB : B.PosSemidef := by
    exact hS.submatrix (Sum.inl : V → V ⊕ Unit)
  let X := B.trace⁻¹ • B
  have hX : ThetaFeasible G X := by
    refine ⟨hB.smul (inv_pos.mpr hT).le, ?_, ?_⟩
    · simp [X, Matrix.trace_smul, hT.ne']
    · intro i j hij
      simp [X, hzero i j hij]
  have hx := theta_objective_le_lovaszTheta G X hX hbounded
  have hquad := hS.dotProduct_mulVec_nonneg
    (Sum.elim (fun _ : V => (1 : ℝ)) (fun _ : Unit => B.trace))
  have hquadratic : 0 ≤ (∑ i, ∑ j, B i j) +
      2 * B.trace * (∑ i, b i ()) + B.trace * B.trace := by
    simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hquad
    nlinarith
  have hobj : (onesMatrix * X).trace = (∑ i, ∑ j, B i j) / B.trace := by
    simp [X, Matrix.trace_smul, ones_objective_eq_sum, div_eq_mul_inv,
      mul_comm]
  rw [hobj] at hx
  have hlower : -B.trace - 2 * (∑ i, b i ()) ≤ (∑ i, ∑ j, B i j) / B.trace := by
    apply (le_div_iff₀ hT).mpr
    nlinarith
  exact hlower.trans hx

#print axioms lovaszTheta_le
#print axioms augmented_primal_lower

end DDT
