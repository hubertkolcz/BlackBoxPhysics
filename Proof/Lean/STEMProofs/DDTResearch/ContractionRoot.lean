-- Module STEMProofs.DDTResearch.ContractionRoot, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
Analytic bridge for the rational contraction certificates.

This file proves a generic lemma only. It does not identify the polynomial
system, replay the rational data, or prove the all-word optimality theorem.
-/

namespace DDT

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem mapsTo_closedBall_of_residual
    (T : E → E) (center : E) (radius : ℝ) (K : NNReal)
    (hr : 0 ≤ radius)
    (hlip : ∀ x ∈ closedBall center radius, ∀ y ∈ closedBall center radius,
      dist (T x) (T y) ≤ (K : ℝ) * dist x y)
    (hres : dist (T center) center + (K : ℝ) * radius ≤ radius) :
    MapsTo T (closedBall center radius) (closedBall center radius) := by
  intro x hx
  have hc : center ∈ closedBall center radius := mem_closedBall_self hr
  have hxc : dist x center ≤ radius := hx
  change dist (T x) center ≤ radius
  calc
    dist (T x) center ≤ dist (T x) (T center) + dist (T center) center := dist_triangle _ _ _
    _ ≤ (K : ℝ) * dist x center + dist (T center) center :=
      by
        have h := hlip x hx center hc
        linarith
    _ ≤ (K : ℝ) * radius + dist (T center) center :=
      by
        have hmul := mul_le_mul_of_nonneg_left hxc K.coe_nonneg
        linarith
    _ ≤ radius := by linarith

theorem exists_unique_zero_of_closedBall_contraction
    (f A : E → E) (center : E) (radius : ℝ) (K : NNReal)
    (hr : 0 ≤ radius) (hK : K < 1)
    (hA : Function.Injective A) (hA0 : A 0 = 0)
    (hlip : ∀ x ∈ closedBall center radius, ∀ y ∈ closedBall center radius,
      dist (x - A (f x)) (y - A (f y)) ≤ (K : ℝ) * dist x y)
    (hres : dist (center - A (f center)) center + (K : ℝ) * radius ≤ radius) :
    ∃! x : E, x ∈ closedBall center radius ∧ f x = 0 := by
  let T : E → E := fun x => x - A (f x)
  have hmap : MapsTo T (closedBall center radius) (closedBall center radius) :=
    mapsTo_closedBall_of_residual T center radius K hr hlip hres
  have hcontract : ContractingWith K (hmap.restrict T _ _) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact hlip x x.property y y.property
  obtain ⟨y, hy, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hcontract (mem_closedBall_self hr)
    (edist_ne_top center (T center))
  have hAy : A (f y) = 0 := sub_eq_self.mp hfix
  have hfy : f y = 0 := hA (hAy.trans hA0.symm)
  refine ⟨y, ⟨hy, hfy⟩, ?_⟩
  intro x hx
  have hd : dist x y ≤ (K : ℝ) * dist x y := by
    simpa only [hx.2, hfy, hA0, sub_zero] using hlip x hx.1 y hy
  have hKreal : (K : ℝ) < 1 := hK
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := x) (y := y)]

variable [NormedSpace ℝ E]

omit [CompleteSpace E] in
theorem injective_preconditioner_of_residual [FiniteDimensional ℝ E]
    (A J : E →ₗ[ℝ] E) (q : ℝ) (hq : q < 1)
    (hbound : ∀ x, ‖x - A (J x)‖ ≤ q * ‖x‖) : Function.Injective A := by
  have hcomp : Function.Injective (A.comp J) := by
    intro x y hxy
    have hz : A (J (x - y)) = 0 := by
      simp only [map_sub]
      exact sub_eq_zero.mpr hxy
    have hnorm := hbound (x - y)
    rw [hz, sub_zero] at hnorm
    have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hJ : Function.Injective J := Function.Injective.of_comp hcomp
  have hsurj : Function.Surjective J := LinearMap.injective_iff_surjective.mp hJ
  intro x y hxy
  obtain ⟨u, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  exact congrArg J (hcomp hxy)

theorem exists_unique_zero_of_derivative_certificate
    (f : E → E) (A : E →L[ℝ] E) (Df : E → E →L[ℝ] E)
    (center : E) (radius : ℝ) (K : NNReal)
    (hr : 0 ≤ radius) (hK : K < 1) (hA : Function.Injective A)
    (hderiv : ∀ x ∈ closedBall center radius, HasFDerivAt f (Df x) x)
    (hbound : ∀ x ∈ closedBall center radius,
      ‖ContinuousLinearMap.id ℝ E - A.comp (Df x)‖ ≤ (K : ℝ))
    (hres : ‖A (f center)‖ + (K : ℝ) * radius ≤ radius) :
    ∃! x : E, x ∈ closedBall center radius ∧ f x = 0 := by
  have hT : ∀ x ∈ closedBall center radius,
      HasFDerivWithinAt (fun y => y - A (f y))
        (ContinuousLinearMap.id ℝ E - A.comp (Df x)) (closedBall center radius) x := by
    intro x hx
    exact ((hasFDerivAt_id x).sub (A.hasFDerivAt.comp x (hderiv x hx))).hasFDerivWithinAt
  apply exists_unique_zero_of_closedBall_contraction f A center radius K hr hK hA A.map_zero
  · intro x hx y hy
    have h := (convex_closedBall center radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hT hbound hy hx
    simpa only [dist_eq_norm] using h
  · simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hres

#print axioms injective_preconditioner_of_residual
#print axioms exists_unique_zero_of_derivative_certificate

end DDT
