-- Module STEMProofs.DDTResearch.QuadraticRoot, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ContractionRoot
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! A small-data root certificate for the quadratic transfer KKT system. -/

namespace DDT

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

noncomputable def centeredQuadratic (center f0 : E) (J : E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] E) (x : E) : E :=
  f0 + J (x - center) + B (x - center) (x - center)

theorem quadratic_root_certificate (center f0 : E) (J A : E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] E) (radius : ℝ) (K : NNReal)
    (hr : 0 ≤ radius) (hK : K < 1)
    (hnear : ‖ContinuousLinearMap.id ℝ E - A.comp J‖ < 1)
    (hbudget : ‖ContinuousLinearMap.id ℝ E - A.comp J‖ +
      2 * ‖A‖ * ‖B‖ * radius ≤ (K : ℝ))
    (hres : ‖A f0‖ + (K : ℝ) * radius ≤ radius) :
    ∃! x : E, x ∈ closedBall center radius ∧ centeredQuadratic center f0 J B x = 0 := by
  let R := ContinuousLinearMap.id ℝ E - A.comp J
  have hA : Function.Injective A :=
    injective_preconditioner_of_residual A.toLinearMap J.toLinearMap ‖R‖ hnear
      (fun x => by simpa [R] using R.le_opNorm x)
  let Df : E → E →L[ℝ] E := fun x => J + (B (x - center) + B.flip (x - center))
  apply exists_unique_zero_of_derivative_certificate
    (centeredQuadratic center f0 J B) A Df center radius K hr hK hA
  · intro x _
    have hs : HasFDerivAt (fun y : E => y - center) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const center
    have hb := B.hasFDerivAt_of_bilinear hs hs
    have heq : B.precompR E (x - center) (ContinuousLinearMap.id ℝ E) +
        B.precompL E (ContinuousLinearMap.id ℝ E) (x - center) =
        B (x - center) + B.flip (x - center) := by
      ext y
      rfl
    rw [heq] at hb
    have hJ := J.hasFDerivAt.comp x hs
    have hf := (hJ.const_add f0).add hb
    rw [ContinuousLinearMap.comp_id] at hf
    change HasFDerivAt (fun y => f0 + J (y - center) + B (y - center) (y - center))
      (J + (B (x - center) + B.flip (x - center))) x
    exact hf
  · intro x hx
    have hxnorm : ‖x - center‖ ≤ radius := by simpa only [mem_closedBall, dist_eq_norm] using hx
    let H := B (x - center) + B.flip (x - center)
    have hb1 := B.le_opNorm (x - center)
    have hb2 := B.flip.le_opNorm (x - center)
    rw [ContinuousLinearMap.opNorm_flip] at hb2
    have hH : ‖H‖ ≤ 2 * ‖B‖ * radius := by
      have hh := norm_add_le (B (x - center)) (B.flip (x - center))
      have hm := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg B)
      dsimp [H]
      nlinarith
    have heq : ContinuousLinearMap.id ℝ E - A.comp (Df x) = R - A.comp H := by
      ext y
      simp [R, Df, H]
      abel
    rw [heq]
    have hc := A.opNorm_comp_le H
    have hn := norm_sub_le R (A.comp H)
    have hm := mul_le_mul_of_nonneg_left hH (norm_nonneg A)
    dsimp [R] at hn
    nlinarith
  · simpa [centeredQuadratic] using hres

theorem quadratic_root_of_coarse_bounds (center f0 : E) (J A : E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] E)
    (hA : ‖A‖ ≤ 62) (hB : ‖B‖ ≤ 6)
    (hR : ‖ContinuousLinearMap.id ℝ E - A.comp J‖ ≤ (1 : ℝ) / 10^20)
    (hf : ‖f0‖ ≤ (1 : ℝ) / 10^80) :
    ∃! x : E, x ∈ closedBall center ((1 : ℝ) / 10^30) ∧
      centeredQuadratic center f0 J B x = 0 := by
  have hab : ‖A‖ * ‖B‖ ≤ 372 := by
    have h := mul_le_mul hA hB (norm_nonneg B) (by norm_num : (0 : ℝ) ≤ 62)
    norm_num at h
    exact h
  have haf : ‖A f0‖ ≤ (62 : ℝ) / 10^80 := by
    have h := mul_le_mul hA hf (norm_nonneg f0) (by norm_num : (0 : ℝ) ≤ 62)
    exact (A.le_opNorm f0).trans (by nlinarith)
  apply quadratic_root_certificate center f0 J A B ((1 : ℝ) / 10^30)
    ((1 : NNReal) / 10^18)
  · norm_num
  · norm_num
  · norm_num at hR
    linarith
  · norm_num at hR ⊢
    nlinarith
  · norm_num at haf ⊢
    linarith

#print axioms quadratic_root_certificate
#print axioms quadratic_root_of_coarse_bounds

end DDT
