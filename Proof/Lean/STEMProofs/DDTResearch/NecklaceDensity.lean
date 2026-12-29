-- Module STEMProofs.DDTResearch.NecklaceDensity, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.Necklace
import STEMProofs.DDTResearch.ConciseStability

/-!
The global ddt theorem for cyclic pentagon necklaces.

`Necklace.gap_close` shows that the necklace of the cyclic word
`W 0, ..., W (N - 1)` and the open chain of the same `N` letters have gaps
within `6` of each other. With `DDT.Concise.complete` and
`DDT.Stability.complete` this gives, for necklaces: the finite bound with the
constant `globalBoundary + 6`, the same stability term, one length threshold
for every cyclic word, convergence of the ddt necklace densities to the
optimal value, and zero density of non-ddt steps for every word whose necklace
densities converge to the optimum. The step count `defectCount W N` reads `W`
linearly; its windows at the last two steps use `W (N - 1)` and `W N`.
-/

namespace DDT.NecklaceDensity

open DDT Global Necklace

theorem necklace_stability (N : ℕ) (hN : 0 < N) (W : Word) :
    necklaceGap N W ≤ (N : ℝ) * optimalGap - (Stability.defectCount W N : ℝ) / 200000 +
      (globalBoundary + 6) := by
  have h1 := (abs_le.mp (gap_close N hN W)).2
  have h2 := Stability.defect_bound W N
  linarith

theorem necklace_bound (N : ℕ) (hN : 0 < N) (W : Word) :
    necklaceGap N W ≤ (N : ℝ) * optimalGap + (globalBoundary + 6) := by
  have h := necklace_stability N hN W
  have hd : (0 : ℝ) ≤ (Stability.defectCount W N : ℝ) / 200000 := by positivity
  linarith

/-- One length threshold works for every cyclic word. -/
theorem necklace_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ (W : Word) (N : ℕ), N0 ≤ N → 0 < N →
      necklaceGap N W / (N : ℝ) ≤ optimalGap + ε := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((globalBoundary + 6) / ε)
  refine ⟨N0, fun W N hN hpos => ?_⟩
  have hb := necklace_bound N hpos W
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  have hNle : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hC : (globalBoundary + 6) / ε < N := lt_of_lt_of_le hN0 hNle
  have hC' : globalBoundary + 6 < N * ε := (div_lt_iff₀ hε).mp hC
  rw [div_le_iff₀ hn]
  nlinarith

theorem gap_difference_tendsto (W : Word) :
    Filter.Tendsto (fun N : ℕ => (necklaceGap N W - chainGap N W) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ))
  refine Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩
  have hpos : 0 < N := hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (gap_close N hpos W) hn.le

/-- The ddt necklaces attain the optimal density. -/
theorem necklace_ddt_attainment :
    Filter.Tendsto (fun N : ℕ => necklaceGap N ddtWord / (N : ℝ))
      Filter.atTop (nhds optimalGap) := by
  have h := Concise.attainment.add (gap_difference_tendsto ddtWord)
  rw [add_zero] at h
  refine h.congr (fun N => ?_)
  simp only [chainGapDensity]
  rw [← add_div]
  ring_nf

/-- A word whose necklace densities converge to the optimum has non-ddt steps
of density zero. -/
theorem necklace_defect_density (W : Word)
    (h : Filter.Tendsto (fun N : ℕ => necklaceGap N W / (N : ℝ))
      Filter.atTop (nhds optimalGap)) :
    Filter.Tendsto (fun N : ℕ => (Stability.defectCount W N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto
      (fun N : ℕ => 200000 * (optimalGap - necklaceGap N W / (N : ℝ) +
        (globalBoundary + 6) / (N : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := optimalGap)).sub h).add
      (tendsto_const_div_atTop_nhds_zero_nat (globalBoundary + 6))
    have h2 := h1.const_mul (200000 : ℝ)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Filter.Eventually.of_forall
      (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · refine Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩
    have hpos : 0 < N := hN
    have hn : (0 : ℝ) < N := by exact_mod_cast hpos
    have hs := necklace_stability N hpos W
    rw [div_le_iff₀ hn]
    have e1 : 200000 * (optimalGap - necklaceGap N W / N + (globalBoundary + 6) / N) * N =
        200000 * (N * optimalGap - necklaceGap N W + (globalBoundary + 6)) := by
      field_simp
    rw [e1]
    linarith

/-- The bundled necklace statement. -/
theorem complete :
    (∀ (N : ℕ), 0 < N → ∀ W : Word, |necklaceGap N W - chainGap N W| ≤ 6) ∧
    (∀ (N : ℕ), 0 < N → ∀ W : Word,
      necklaceGap N W ≤ (N : ℝ) * optimalGap - (Stability.defectCount W N : ℝ) / 200000 +
        (globalBoundary + 6)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (W : Word) (N : ℕ), N0 ≤ N → 0 < N →
      necklaceGap N W / (N : ℝ) ≤ optimalGap + ε) ∧
    Filter.Tendsto (fun N : ℕ => necklaceGap N ddtWord / (N : ℝ))
      Filter.atTop (nhds optimalGap) ∧
    (∀ W : Word,
      Filter.Tendsto (fun N : ℕ => necklaceGap N W / (N : ℝ)) Filter.atTop (nhds optimalGap) →
      Filter.Tendsto (fun N : ℕ => (Stability.defectCount W N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0)) :=
  ⟨fun N hN W => gap_close N hN W, fun N hN W => necklace_stability N hN W,
    necklace_uniform, necklace_ddt_attainment, necklace_defect_density⟩

#print axioms necklace_stability
#print axioms necklace_uniform
#print axioms necklace_ddt_attainment
#print axioms necklace_defect_density
#print axioms complete

end DDT.NecklaceDensity
