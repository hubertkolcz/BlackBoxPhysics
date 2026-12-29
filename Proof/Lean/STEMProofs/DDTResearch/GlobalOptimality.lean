-- Module STEMProofs.DDTResearch.GlobalOptimality, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalMatrixPositive
import STEMProofs.DDTResearch.GlobalMatrixAssembly
import STEMProofs.DDTResearch.GlobalPolicyAssignment
import STEMProofs.DDTResearch.GlobalChainBound
import STEMProofs.DDTResearch.DDTTheta

/-! The statement about all words, assembled from the concrete finite certificate.
`ConciseGlobalProof` collects the results in one theorem. -/

namespace DDT.Global

noncomputable def optimalGap : ℝ := Transfer.dualObjective Transfer.isolatedRoot / 3 - 4 / 3

noncomputable def globalBoundary : ℝ :=
  finiteMemoryBoundary Policy.d Policy.psi Policy.phi (Policy.d 0)

theorem actual_theta_upper (w : Word) (n : Nat) :
    lovaszTheta (chainGraph n w) ≤ Policy.d 0 +
      (∑ k ∈ Finset.range n, Policy.d (path w k)) + Policy.d (path w n) := by
  have h := theta_upper_of_global_psd Q_psd R_psd w n
  simpa only [Policy.apex_eq, Fin.val_zero] using h

theorem global_finite_gap_bound (w : Word) (n : Nat) :
    chainGap n w ≤ (n : ℝ) * optimalGap + globalBoundary := by
  exact finite_memory_gap_bound Policy.d Policy.psi Policy.phi Policy.rate Policy.a Policy.b Policy.x
    optimalGap (Policy.d 0) Policy.local_bound Policy.policy_bound actual_theta_upper w n

theorem global_asymptotic_gap_bound (w : Word) :
    AsymptoticUpperBound (fun n => chainGapDensity n w) optimalGap := by
  exact eventual_density_bound (fun n => chainGap n w) optimalGap globalBoundary
    (fun n _ => global_finite_gap_bound w n)

theorem global_ddt_optimality : GlobalDDTOptimality optimalGap := by
  exact ⟨Transfer.ddt_gap_density, global_asymptotic_gap_bound⟩

theorem optimalGap_enclosure :
    (69897535903 : ℝ) / 10^12 ≤ optimalGap ∧
      optimalGap ≤ (69897535907 : ℝ) / 10^12 := by
  have h0 := abs_le.mp (Transfer.isolatedRoot_anchor_enclosure 0 4)
  have h1 := abs_le.mp (Transfer.isolatedRoot_anchor_enclosure 1 4)
  have h2 := abs_le.mp (Transfer.isolatedRoot_anchor_enclosure 2 4)
  norm_num [GlobalAnchorNumeric.anchorInteger, GlobalAnchorNumeric.anchorIntegers,
    GlobalAnchorNumeric.scale] at h0 h1 h2
  unfold optimalGap
  rw [Transfer.dual_objective_eq_global_anchors]
  constructor <;> linarith

#print axioms actual_theta_upper
#print axioms global_finite_gap_bound
#print axioms global_asymptotic_gap_bound
#print axioms global_ddt_optimality
#print axioms optimalGap_enclosure

end DDT.Global
