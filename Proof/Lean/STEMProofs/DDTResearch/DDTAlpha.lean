-- Module STEMProofs.DDTResearch.DDTAlpha, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainIndependence
import STEMProofs.DDTResearch.ChainCounting
import STEMProofs.DDTResearch.DensityLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-! Boundary-uniform independence-number estimates for the literal ddt chain. -/

namespace DDT

open Alpha

theorem seed_weight_le_one : ∀ a b : Bool,
    NotBoth a b → bitWeight a + bitWeight b ≤ 1 := by decide

theorem ddt_selected_upper (n : ℕ) (f : ℕ → Bool)
    (h : LocalIndependent n ddtWord f) :
    3 * ((selectedVertices n f).card : ℤ) ≤ 4 * (n : ℤ) + 7 := by
  rw [selected_card_blocks]
  have hw := ddt_local_weight_upper n f h
  have hs := seed_weight_le_one (f 0) (f 1) h.1
  linarith

theorem ddt_indepNum_upper (n : ℕ) :
    3 * ((chainGraph n ddtWord).indepNum : ℤ) ≤ 4 * (n : ℤ) + 7 := by
  obtain ⟨s, hs⟩ := (chainGraph n ddtWord).exists_isNIndepSet_indepNum
  have hlocal : LocalIndependent n ddtWord (labelOfFinset n s) := by
    apply (independent_iff_local n ddtWord (labelOfFinset n s)).mp
    have he : {i : ChainVertex n | labelOfFinset n s i = true} = (s : Set (ChainVertex n)) := by
      ext i
      simp
    rw [he]
    exact hs.isIndepSet
  have h := ddt_selected_upper n (labelOfFinset n s) hlocal
  rw [selected_labelOfFinset, hs.card_eq] at h
  exact h

def attainingLabel (v : ℕ) : Bool :=
  if v < 2 then false else
    if (v - 2) % 3 = 0 then decide ((v - 2) / 3 % 3 = 0)
    else decide ((v - 2) % 3 = 2)

@[simp] theorem attaining_seed_zero : attainingLabel 0 = false := by decide
@[simp] theorem attaining_seed_one : attainingLabel 1 = false := by decide

@[simp] theorem attaining_newA (k : ℕ) :
    attainingLabel (3 * k + 2) = decide (k % 3 = 0) := by
  have hv : ¬3 * k + 2 < 2 := by omega
  have hsub : 3 * k + 2 - 2 = 3 * k := by omega
  have hdiv : (3 * k) / 3 = k := by omega
  simp [attainingLabel, hv, hsub, hdiv]

@[simp] theorem attaining_newB (k : ℕ) : attainingLabel (3 * k + 3) = false := by
  have hv : ¬3 * k + 3 < 2 := by omega
  have hsub : 3 * k + 3 - 2 = 3 * k + 1 := by omega
  simp [attainingLabel, hv, hsub, Nat.add_mod]

@[simp] theorem attaining_newX (k : ℕ) : attainingLabel (3 * k + 4) = true := by
  have hv : ¬3 * k + 4 < 2 := by omega
  have hsub : 3 * k + 4 - 2 = 3 * k + 2 := by omega
  simp [attainingLabel, hv, hsub, Nat.add_mod]

theorem attaining_local_independent (n : ℕ) : LocalIndependent n ddtWord attainingLabel := by
  refine ⟨by simp [NotBoth], ?_⟩
  intro k _
  cases k with
  | zero => simp [inputU, inputV, previousA, previousB, NotBoth, attainingLabel]
  | succ k =>
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;>
      simp [inputU_succ, inputV_succ, ddtWord, hr, Nat.add_mod, NotBoth]

theorem finite_path_equality (weight phi : ℕ → ℤ) (n : ℕ)
    (hstep : ∀ j < n, 3 * weight j + phi (j + 1) - phi j = 4) :
    3 * (∑ j ∈ Finset.range n, weight j) + phi n - phi 0 = 4 * (n : ℤ) := by
  have h : ∀ m ≤ n,
      3 * (∑ j ∈ Finset.range m, weight j) + phi m - phi 0 = 4 * (m : ℤ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hp := ih (Nat.le_of_succ_le hm)
      have hs := hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith
  exact h n le_rfl

theorem attaining_gain (k : ℕ) :
    gain (attainingLabel (3 * k + 2)) (attainingLabel (3 * k + 3))
      (attainingLabel (3 * k + 4)) = gain (loopA (chainPhase k)) false true := by
  simp [loopA, chainPhase, Fin.ext_iff]

theorem attaining_card_lower (n : ℕ) :
    4 * (n : ℤ) - 4 ≤ 3 * ((selectedVertices n attainingLabel).card : ℤ) := by
  let weight : ℕ → ℤ := fun k => gain (loopA (chainPhase k)) false true
  let phi : ℕ → ℤ := fun k => potential (chainPhase k) (loopState (chainPhase k))
  have h := finite_path_equality weight phi n (by
    intro k _
    have hs := (attaining_loop (chainPhase k)).2.2
    rw [chainPhase_next] at hs
    exact hs)
  have hn := (potential_bounds (chainPhase n) (loopState (chainPhase n))).2
  have hz := (potential_bounds (chainPhase 0) (loopState (chainPhase 0))).1
  rw [selected_card_blocks]
  simp only [attaining_seed_zero, attaining_seed_one, bitWeight, Bool.false_eq_true,
    ↓reduceIte, zero_add, attaining_gain]
  dsimp [phi, weight] at h
  linarith

theorem ddt_indepNum_lower (n : ℕ) :
    4 * (n : ℤ) - 4 ≤ 3 * ((chainGraph n ddtWord).indepNum : ℤ) := by
  have hind : (chainGraph n ddtWord).IsIndepSet (selectedVertices n attainingLabel) := by
    have h := (independent_iff_local n ddtWord attainingLabel).mpr (attaining_local_independent n)
    simpa [selectedVertices] using h
  have hcard : ((selectedVertices n attainingLabel).card : ℤ) ≤
      ((chainGraph n ddtWord).indepNum : ℤ) := by
    exact_mod_cast hind.card_le_indepNum
  have hlo := attaining_card_lower n
  linarith

theorem ddt_alpha_density :
    Filter.Tendsto (fun n : ℕ => ((chainGraph n ddtWord).indepNum : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((4 : ℝ) / 3)) := by
  apply density_limit_of_boundary_bound _ ((4 : ℝ) / 3) 7
  intro n
  have hu : 3 * ((chainGraph n ddtWord).indepNum : ℝ) ≤ 4 * (n : ℝ) + 7 := by
    exact_mod_cast ddt_indepNum_upper n
  have hl : 4 * (n : ℝ) - 4 ≤ 3 * ((chainGraph n ddtWord).indepNum : ℝ) := by
    exact_mod_cast ddt_indepNum_lower n
  rw [abs_le]
  constructor <;> linarith

#print axioms ddt_indepNum_upper
#print axioms ddt_indepNum_lower
#print axioms ddt_alpha_density

end DDT
