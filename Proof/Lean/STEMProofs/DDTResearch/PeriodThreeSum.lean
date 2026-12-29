-- Module STEMProofs.DDTResearch.PeriodThreeSum, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainIndependence
import STEMProofs.DDTResearch.DensityLimit
import Mathlib.Algebra.BigOperators.Fin

/-! Exact finite boundary error for a period-three sum. -/

namespace DDT

open Matrix

theorem periodThree_sum_mul (f : Fin 3 → ℝ) (m : Nat) :
    (∑ k ∈ Finset.range (3*m), f (chainPhase k)) = (m : ℝ) * (∑ i : Fin 3, f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 3*(m+1) = 3*m+1+1+1 by omega]
      simp only [Finset.sum_range_succ]
      rw [ih]
      norm_num [chainPhase, Nat.add_mod, Fin.sum_univ_succ]
      have htwo : ∀ h : 2 < 3, f (⟨2, h⟩ : Fin 3) = f 2 := fun _ => rfl
      simp only [htwo]
      ring

noncomputable def periodThreeBoundary (f : Fin 3 → ℝ) : ℝ :=
  |f 0 - (∑ i : Fin 3, f i) / 3| + |f 0 + f 1 - 2 * (∑ i : Fin 3, f i) / 3|

theorem periodThree_sum_boundary (f : Fin 3 → ℝ) (n : Nat) :
    |(∑ k ∈ Finset.range n, f (chainPhase k)) - ((∑ i : Fin 3, f i) / 3) * (n : ℝ)| ≤
      periodThreeBoundary f := by
  let m := n / 3
  have hcases : n = 3*m ∨ n = 3*m+1 ∨ n = 3*m+1+1 := by
    dsimp [m]
    omega
  have h0 := abs_nonneg (f 0 - (∑ i : Fin 3, f i) / 3)
  have h1 := abs_nonneg (f 0 + f 1 - 2 * (∑ i : Fin 3, f i) / 3)
  rcases hcases with hn | hn | hn
  · have he : (∑ k ∈ Finset.range n, f (chainPhase k)) -
        ((∑ i : Fin 3, f i) / 3) * (n : ℝ) = 0 := by
      rw [hn, periodThree_sum_mul]
      push_cast
      ring
    rw [he, abs_zero]
    exact add_nonneg h0 h1
  · have he : (∑ k ∈ Finset.range n, f (chainPhase k)) -
        ((∑ i : Fin 3, f i) / 3) * (n : ℝ) = f 0 - (∑ i : Fin 3, f i) / 3 := by
      rw [hn, Finset.sum_range_succ, periodThree_sum_mul]
      norm_num [chainPhase]
      ring
    rw [he]
    exact le_add_of_nonneg_right h1
  · have he : (∑ k ∈ Finset.range n, f (chainPhase k)) -
        ((∑ i : Fin 3, f i) / 3) * (n : ℝ) = f 0 + f 1 - 2 * (∑ i : Fin 3, f i) / 3 := by
      rw [hn, Finset.sum_range_succ, Finset.sum_range_succ, periodThree_sum_mul]
      norm_num [chainPhase, Nat.add_mod]
      ring
    rw [he]
    exact le_add_of_nonneg_left h0

theorem periodThree_sum_density (f : Fin 3 → ℝ) :
    Filter.Tendsto (fun n : Nat => (∑ k ∈ Finset.range n, f (chainPhase k)) / (n : ℝ))
      Filter.atTop (nhds ((∑ i : Fin 3, f i) / 3)) :=
  density_limit_of_boundary_bound _ _ (periodThreeBoundary f) (periodThree_sum_boundary f)

#print axioms periodThree_sum_boundary
#print axioms periodThree_sum_density

end DDT
