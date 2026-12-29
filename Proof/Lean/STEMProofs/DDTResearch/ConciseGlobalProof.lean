-- Module STEMProofs.DDTResearch.ConciseGlobalProof, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GraphSemanticIdentity


/-!
The main theorem `complete`, put together from the results of the other modules.
The number tables are in generated modules such as `RootNumerics` and `GlobalNumericData`.
`optimalGap` is the gap per pentagon g, and `globalBoundary` is the constant C.
-/

namespace DDT.Concise

open scoped BigOperators
open Global GraphSemanticIdentity

theorem root_specification :
    (∀ i, |Transfer.isolatedRoot i - RootNumeric.center i| ≤ (1 : ℝ) / 10^30) ∧
      RootNumeric.polynomialSystem Transfer.isolatedRoot = 0 :=
  ⟨Transfer.isolatedRoot_coordinate_bound, Transfer.isolatedRoot_polynomial_zero⟩

theorem root_unique :
    ∃! x : Fin 66 → ℝ,
      (∀ i, |x i - RootNumeric.center i| ≤ (1 : ℝ) / 10^30) ∧
        RootNumeric.polynomialSystem x = 0 :=
  polynomial_zero_unique_in_box

theorem local_certificate :
    (∀ u c, Policy.d (shift u c) + Policy.psi (shift u c) - Policy.psi u -
      Policy.rate u c ≤ optimalGap) ∧
    (∀ u c s,
      Alpha.allowed s (Policy.a u c s) (Policy.b u c s) (Policy.x u c s) = true ∧
      Policy.rate u c ≤ (Alpha.gain (Policy.a u c s) (Policy.b u c s)
        (Policy.x u c s) : ℝ) +
        Policy.phi (shift u c) (Alpha.output (letter u) (Policy.a u c s)
          (Policy.b u c s)) - Policy.phi u s) :=
  ⟨Policy.local_bound, Policy.policy_bound⟩

theorem theta_certificate (w : Word) (n : ℕ) :
    lovaszTheta (chainGraph n w) ≤ Policy.d 0 +
      (∑ k ∈ Finset.range n, Policy.d (path w k)) + Policy.d (path w n) :=
  actual_theta_upper w n

theorem boundary_nonnegative : 0 ≤ globalBoundary := by
  unfold globalBoundary finiteMemoryBoundary
  positivity


theorem finite_bound (w : Word) (n : ℕ) :
    chainGap n w ≤ (n : ℝ) * optimalGap + globalBoundary := by
  exact finite_memory_gap_bound Policy.d Policy.psi Policy.phi Policy.rate
    Policy.a Policy.b Policy.x optimalGap (Policy.d 0)
    local_certificate.1 local_certificate.2 theta_certificate w n

theorem theta_density :
    Filter.Tendsto (fun n : ℕ => lovaszTheta (chainGraph n ddtWord) / (n : ℝ))
      Filter.atTop (nhds (Transfer.dualObjective Transfer.isolatedRoot / 3)) :=
  Transfer.ddt_theta_density

theorem independence_density :
    Filter.Tendsto (fun n : ℕ => ((chainGraph n ddtWord).indepNum : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((4 : ℝ) / 3)) :=
  ddt_alpha_density

theorem attainment :
    Filter.Tendsto (fun n => chainGapDensity n ddtWord)
      Filter.atTop (nhds optimalGap) := by
  simpa only [chainGapDensity, chainGap, sub_div, optimalGap] using
    theta_density.sub independence_density

theorem uniform_bound :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ,
      ∀ (w : Word) (n : ℕ), N ≤ n → 0 < n →
        chainGapDensity n w ≤ optimalGap + epsilon := by
  intro epsilon he
  obtain ⟨N, hN⟩ := eventual_density_bound
    (fun n => (n : ℝ) * optimalGap + globalBoundary) optimalGap globalBoundary
    (fun _ _ => le_rfl) epsilon he
  refine ⟨N, ?_⟩
  intro w n hn hpos
  change chainGap n w / (n : ℝ) ≤ optimalGap + epsilon
  exact (div_le_div_of_nonneg_right (finite_bound w n) (Nat.cast_nonneg n)).trans
    (hN n hn hpos)


theorem value_interval :
    (69897535903 : ℝ) / 10^12 ≤ optimalGap ∧
      optimalGap ≤ (69897535907 : ℝ) / 10^12 :=
  optimalGap_enclosure

/-- All conclusions, with the same graph, root, boundary and uniform word quantifier. -/
theorem complete :
    0 ≤ globalBoundary ∧
    (∀ (w : Word) (n : ℕ), chainGap n w ≤ (n : ℝ) * optimalGap + globalBoundary) ∧
    (∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ,
      ∀ (w : Word) (n : ℕ), N ≤ n → 0 < n →
        chainGapDensity n w ≤ optimalGap + epsilon) ∧
    Filter.Tendsto (fun n => chainGapDensity n ddtWord)
      Filter.atTop (nhds optimalGap) ∧
    (69897535903 : ℝ) / 10^12 ≤ optimalGap ∧
      optimalGap ≤ (69897535907 : ℝ) / 10^12 :=
  ⟨boundary_nonnegative, finite_bound, uniform_bound, attainment, value_interval⟩

#print axioms root_specification
#print axioms root_unique
#print axioms local_certificate
#print axioms theta_certificate
#print axioms boundary_nonnegative
#print axioms finite_bound
#print axioms theta_density
#print axioms independence_density
#print axioms attainment
#print axioms uniform_bound
#print axioms value_interval
#print axioms complete

end DDT.Concise
