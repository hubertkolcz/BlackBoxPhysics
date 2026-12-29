-- Module STEMProofs.DDTResearch.DensityLimit, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A fixed boundary error disappears after division by chain length. -/

namespace DDT

open Filter

theorem density_limit_of_boundary_bound (a : ℕ → ℝ) (g C : ℝ)
    (h : ∀ n : ℕ, |a n - g * (n : ℝ)| ≤ C) :
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (nhds g) := by
  have hlim : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply (tendsto_iff_norm_sub_tendsto_zero
    (f := fun n : ℕ => a n / (n : ℝ)) (b := g)).mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : a n / (n : ℝ) - g = (a n - g * (n : ℝ)) / (n : ℝ) := by
    field_simp [ne_of_gt hnpos]
  rw [he, Real.norm_eq_abs, abs_div, abs_of_pos hnpos]
  exact div_le_div_of_nonneg_right (h n) (le_of_lt hnpos)

#print axioms density_limit_of_boundary_bound

end DDT
