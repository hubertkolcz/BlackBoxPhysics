-- Module STEMProofs.DDTResearch.TransferWitness, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.TransferPSD
import STEMProofs.DDTResearch.TransferRoot
import STEMProofs.DDTResearch.TransferObjective
import STEMProofs.DDTResearch.PrimalTile
import STEMProofs.DDTResearch.ChainAppend

/-! The three exact primal pentagon witnesses, with no external witness assumptions. -/

namespace DDT.Transfer

open Matrix

theorem exists_primal_phase (k : Fin 3) :
    ∃ H : Matrix (Fin 6) (Fin 6) ℝ, H.PosSemidef ∧
      (∀ i j, H (primalQIndex i) (primalQIndex j) = qSlack isolatedRoot k i j) ∧
      (∀ i j, H (primalRIndex i) (primalRIndex j) = rSlack isolatedRoot k i j) := by
  apply exists_primal_tile (qSlack isolatedRoot k) (rSlack isolatedRoot k)
    (qSlack_posSemidef isolatedRoot isolatedRoot_mem_ball isolatedRoot_polynomial_zero k)
    (rSlack_posSemidef isolatedRoot isolatedRoot_mem_ball isolatedRoot_polynomial_zero k)
  · have hindex : qChartIndex 1 = qrLeft := by funext i; rfl
    have hc := q_chart_posDef isolatedRoot isolatedRoot_mem_ball k 1
    rw [qChart, hindex] at hc
    exact hc
  · exact qr_overlap isolatedRoot k

noncomputable def phaseTile (k : Fin 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  (exists_primal_phase k).choose

theorem phaseTile_psd (k : Fin 3) : (phaseTile k).PosSemidef :=
  (exists_primal_phase k).choose_spec.1

theorem phaseTile_q (k : Fin 3) (i j : Fin 5) :
    phaseTile k (primalQIndex i) (primalQIndex j) = qSlack isolatedRoot k i j :=
  (exists_primal_phase k).choose_spec.2.1 i j

theorem phaseTile_r (k : Fin 3) (i j : Fin 4) :
    phaseTile k (primalRIndex i) (primalRIndex j) = rSlack isolatedRoot k i j :=
  (exists_primal_phase k).choose_spec.2.2 i j

theorem phaseTile_handle (k : Fin 3) : phaseTile k 5 5 = 1 := by
  simpa [primalQIndex, qSlack, qSlackUpper] using phaseTile_q k 4 4

theorem phaseTile_edges (k : Fin 3) :
    phaseTile k 0 1 = 0 ∧ phaseTile k 0 2 = 0 ∧ phaseTile k 2 3 = 0 ∧
      phaseTile k 3 4 = 0 ∧ phaseTile k 4 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [primalQIndex, qSlack, qSlackUpper, Fin.ext_iff] using phaseTile_q k 0 1
  · simpa [primalQIndex, qSlack, qSlackUpper, Fin.ext_iff] using phaseTile_q k 0 2
  · simpa [primalQIndex, qSlack, qSlackUpper, Fin.ext_iff] using phaseTile_q k 2 3
  · simpa [primalRIndex, rSlack, rSlackUpper] using phaseTile_r k 1 2
  · simpa [primalRIndex, rSlack, rSlackUpper] using phaseTile_r k 2 0

theorem phaseTile_input_posDef (k : Fin 3) :
    ((phaseTile k).submatrix primalIncomingIndex primalIncomingIndex).PosDef := by
  have hm (i : Fin 3) : primalIncomingIndex i = primalQIndex (qChartIndex 0 i) := by
    fin_cases i <;> norm_num [primalIncomingIndex, primalQIndex, qChartIndex, Fin.ext_iff] <;> rfl
  have heq : (phaseTile k).submatrix primalIncomingIndex primalIncomingIndex =
      qChart isolatedRoot k 0 := by
    ext i j
    change phaseTile k (primalIncomingIndex i) (primalIncomingIndex j) =
      qSlack isolatedRoot k (qChartIndex 0 i) (qChartIndex 0 j)
    rw [hm, hm, phaseTile_q]
  rw [heq]
  exact q_chart_posDef isolatedRoot isolatedRoot_mem_ball k 0

noncomputable def phaseCost (k : Fin 3) : ℝ :=
  -phaseTile k 2 2 - phaseTile k 3 3 - phaseTile k 4 4 -
    2 * (phaseTile k 2 5 + phaseTile k 3 5 + phaseTile k 4 5)

theorem phaseCost_eq_primalCost (k : Fin 3) : phaseCost k = primalCost isolatedRoot k := by
  change -phaseTile k (primalQIndex 2) (primalQIndex 2) -
    phaseTile k (primalQIndex 3) (primalQIndex 3) -
    phaseTile k (primalRIndex 2) (primalRIndex 2) -
    2 * (phaseTile k (primalQIndex 2) (primalQIndex 4) +
      phaseTile k (primalQIndex 3) (primalQIndex 4) +
      phaseTile k (primalRIndex 2) (primalRIndex 3)) = primalCost isolatedRoot k
  simp only [phaseTile_q, phaseTile_r, primalCost]

theorem phaseTile_overlap (k : Fin 3) (i j : Fin 3) :
    phaseTile k (primalQIndex (outgoing i)) (primalQIndex (outgoing j)) =
      phaseTile (slackNext k) (primalQIndex (incoming k i)) (primalQIndex (incoming k j)) := by
  rw [phaseTile_q, phaseTile_q]
  exact consecutive_overlap isolatedRoot k i j

theorem phaseCost_sum : (∑ k : Fin 3, phaseCost k) = dualObjective isolatedRoot := by
  simp_rw [phaseCost_eq_primalCost]
  exact (objective_equality isolatedRoot isolatedRoot_polynomial_zero).symm

#print axioms exists_primal_phase
#print axioms phaseTile_input_posDef
#print axioms phaseTile_overlap
#print axioms phaseCost_sum

end DDT.Transfer
