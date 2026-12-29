-- Module STEMProofs.DDTResearch.DDTTheta, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.TransferWitness
import STEMProofs.DDTResearch.TransferUpper
import STEMProofs.DDTResearch.PrimalChain
import STEMProofs.DDTResearch.PeriodThreeSum
import STEMProofs.DDTResearch.DDTAlpha

/-! Attainment of the exact period-three theta and gap densities on the literal ddt chain. -/

namespace DDT.Transfer

open Matrix

def separatorFlip (k i : Fin 3) : Fin 3 :=
  if i = 2 then 2 else if k = 2 then (if i = 0 then 1 else 0) else i

theorem phase_outgoing_index (k i : Fin 3) :
    primalQIndex (outgoing (separatorFlip k i)) = primalOutgoingIndex (Alpha.phaseLetter k) i := by
  fin_cases k <;> fin_cases i <;>
    norm_num [primalQIndex, outgoing, separatorFlip, primalOutgoingIndex, Alpha.phaseLetter, Fin.ext_iff] <;> rfl

theorem phase_incoming_index (k i : Fin 3) :
    primalQIndex (incoming k (separatorFlip k i)) = primalIncomingIndex i := by
  fin_cases k <;> fin_cases i <;>
    norm_num [primalQIndex, incoming, separatorFlip, primalIncomingIndex, Fin.ext_iff] <;> rfl

theorem phaseTile_oriented_overlap (k i j : Fin 3) :
    phaseTile k (primalOutgoingIndex (Alpha.phaseLetter k) i)
      (primalOutgoingIndex (Alpha.phaseLetter k) j) =
    phaseTile (slackNext k) (primalIncomingIndex i) (primalIncomingIndex j) := by
  have h := phaseTile_overlap k (separatorFlip k i) (separatorFlip k j)
  rw [phase_outgoing_index, phase_outgoing_index, phase_incoming_index, phase_incoming_index] at h
  exact h

noncomputable def ddtSeedLower : ℝ := primalChainObjective 0 (primalSeed (phaseTile 0))

theorem ddt_theta_lower (n : Nat) :
    ddtSeedLower + (∑ k ∈ Finset.range n, phaseCost (chainPhase k)) ≤
      lovaszTheta (chainGraph n ddtWord) := by
  have ho : ∀ k i j,
      phaseTile (chainPhase k) (primalOutgoingIndex (ddtWord k) i)
        (primalOutgoingIndex (ddtWord k) j) =
      phaseTile (chainPhase (k+1)) (primalIncomingIndex i) (primalIncomingIndex j) := by
    intro k i j
    have h := phaseTile_oriented_overlap (chainPhase k) i j
    have hn : slackNext (chainPhase k) = chainPhase (k+1) := chainPhase_next k
    rw [chainPhase_letter, hn] at h
    exact h
  exact primal_chain_lower ddtWord (fun k => phaseTile (chainPhase k))
    (fun k => phaseTile_psd (chainPhase k)) (fun k => phaseTile_edges (chainPhase k))
    (fun k => phaseTile_handle (chainPhase k)) (fun k => phaseTile_input_posDef (chainPhase k)) ho n

noncomputable def ddtApex (k : Fin 3) : ℝ := Q isolatedRoot k 4 4 + R isolatedRoot k 3 3

theorem ddtApex_sum : (∑ k : Fin 3, ddtApex k) = dualObjective isolatedRoot :=
  (dual_objective_eq_apex isolatedRoot).symm

noncomputable def ddtThetaBoundary : ℝ :=
  |ddtSeedLower| + periodThreeBoundary phaseCost + periodThreeBoundary ddtApex +
    2 * ∑ k : Fin 3, |ddtApex k|

theorem ddt_theta_boundary (n : Nat) :
    |lovaszTheta (chainGraph n ddtWord) - (dualObjective isolatedRoot / 3) * (n : ℝ)| ≤
      ddtThetaBoundary := by
  have hlow := ddt_theta_lower n
  have hupp := ddt_theta_upper n
  change lovaszTheta (chainGraph n ddtWord) ≤ ddtApex 2 +
    (∑ k ∈ Finset.range n, ddtApex (chainPhase k)) + ddtApex (chainPhase n) at hupp
  have hls := (abs_le.mp (periodThree_sum_boundary phaseCost n)).1
  have hus := (abs_le.mp (periodThree_sum_boundary ddtApex n)).2
  rw [phaseCost_sum] at hls
  rw [ddtApex_sum] at hus
  have hA (k : Fin 3) : ddtApex k ≤ ∑ i : Fin 3, |ddtApex i| := by
    exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (ddtApex i)) (Finset.mem_univ k))
  have hAn : 0 ≤ ∑ i : Fin 3, |ddtApex i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hBn : 0 ≤ periodThreeBoundary phaseCost := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hCn : 0 ≤ periodThreeBoundary ddtApex := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hseed := neg_abs_le ddtSeedLower
  have hseedn := abs_nonneg ddtSeedLower
  have ha0 := hA 2
  have han := hA (chainPhase n)
  rw [abs_le]
  dsimp only [ddtThetaBoundary]
  constructor <;> linarith

theorem ddt_theta_density :
    Filter.Tendsto (fun n : Nat => lovaszTheta (chainGraph n ddtWord) / (n : ℝ))
      Filter.atTop (nhds (dualObjective isolatedRoot / 3)) :=
  density_limit_of_boundary_bound _ _ ddtThetaBoundary ddt_theta_boundary

theorem ddt_gap_density :
    Filter.Tendsto (fun n : Nat => chainGapDensity n ddtWord)
      Filter.atTop (nhds (dualObjective isolatedRoot / 3 - (4 : ℝ) / 3)) := by
  have h := ddt_theta_density.sub DDT.ddt_alpha_density
  simpa only [chainGapDensity, chainGap, sub_div] using h

#print axioms ddt_theta_lower
#print axioms ddt_theta_boundary
#print axioms ddt_theta_density
#print axioms ddt_gap_density

end DDT.Transfer
