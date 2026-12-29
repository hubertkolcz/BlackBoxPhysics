-- Module STEMProofs.DDTResearch.GlobalMatrixPositive, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalMatrixData
import STEMProofs.DDTResearch.GlobalNumericChecks
import STEMProofs.DDTResearch.MatrixPerturbation

/-! Positive semidefiniteness of every matrix in the global assignment. -/

namespace DDT.Global

open Matrix
open Transfer

noncomputable def qCenter (node : Nat) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (GlobalAnchorNumeric.variableQEntry node i.val j.val : ℝ) /
    (GlobalAnchorNumeric.scale : ℝ)

theorem qCenter_hermitian (node : Nat) : (qCenter node).IsHermitian := by
  ext i j
  change (GlobalAnchorNumeric.variableQEntry node j.val i.val : ℝ) /
      (GlobalAnchorNumeric.scale : ℝ) =
    (GlobalAnchorNumeric.variableQEntry node i.val j.val : ℝ) /
      (GlobalAnchorNumeric.scale : ℝ)
  simp only [GlobalAnchorNumeric.variableQEntry, min_comm, max_comm]

theorem safeQ_certificate (node : Nat) (hv : GlobalNumeric.variableQNode node = true) :
    GlobalAnchorNumeric.safeQOK node = true := by
  simp only [GlobalNumeric.variableQNode, decide_eq_true_eq] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact GlobalAnchorNumeric.safe_q_certificate_292
  · exact GlobalAnchorNumeric.safe_q_certificate_584
  · exact GlobalAnchorNumeric.safe_q_certificate_1171
  · exact GlobalAnchorNumeric.safe_q_certificate_2341
  · exact GlobalAnchorNumeric.safe_q_certificate_2633
  · exact GlobalAnchorNumeric.safe_q_certificate_3218

theorem qCenter_safe_posDef (node : Nat) (hv : GlobalNumeric.variableQNode node = true) :
    (qCenter node - Matrix.diagonal (fun _ : Fin 5 =>
      (100 : ℝ) / (GlobalAnchorNumeric.scale : ℝ))).PosDef := by
  have hs (i j : Nat) : GlobalAnchorNumeric.safeQEntry node i j =
      GlobalAnchorNumeric.safeQEntry node j i := by
    simp only [GlobalAnchorNumeric.safeQEntry, GlobalAnchorNumeric.variableQEntry,
      min_comm i j, max_comm i j, eq_comm]
  have hp := GlobalNumeric.integer_minors_posDef (GlobalAnchorNumeric.safeQEntry node) 5
    hs (safeQ_certificate node hv)
  have hd : 0 < (GlobalAnchorNumeric.scale : ℝ)⁻¹ := by
    norm_num [GlobalAnchorNumeric.scale]
  have hscaled := hp.smul hd
  convert hscaled using 1
  ext i j
  change (qCenter node - Matrix.diagonal (fun _ : Fin 5 =>
      (100 : ℝ) / (GlobalAnchorNumeric.scale : ℝ))) i j =
    (GlobalAnchorNumeric.scale : ℝ)⁻¹ * (GlobalAnchorNumeric.safeQEntry node i.val j.val : ℝ)
  by_cases hij : i = j
  · subst j
    simp [qCenter, GlobalAnchorNumeric.safeQEntry, div_eq_mul_inv, mul_sub, mul_comm]
  · have hvij : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [qCenter, GlobalAnchorNumeric.safeQEntry, hij, hvij, div_eq_mul_inv, mul_comm]

theorem qConstruct_entry_error (node : Nat) (i j : Fin 5) :
    |qConstruct isolatedRoot node i j - qCenter node i j| ≤
      (2 : ℝ) / (GlobalAnchorNumeric.scale : ℝ) := by
  obtain ⟨hi0l, hi0u⟩ := abs_le.mp (interface_error (node / 2) 0)
  obtain ⟨hi1l, hi1u⟩ := abs_le.mp (interface_error (node / 2) 1)
  obtain ⟨hi2l, hi2u⟩ := abs_le.mp (interface_error (node / 2) 2)
  obtain ⟨hi3l, hi3u⟩ := abs_le.mp (interface_error (node / 2) 3)
  obtain ⟨ho0l, ho0u⟩ := abs_le.mp (interface_error (node % 2048) 0)
  obtain ⟨ho1l, ho1u⟩ := abs_le.mp (interface_error (node % 2048) 1)
  obtain ⟨ho2l, ho2u⟩ := abs_le.mp (interface_error (node % 2048) 2)
  obtain ⟨ho3l, ho3u⟩ := abs_le.mp (interface_error (node % 2048) 3)
  norm_num [GlobalAnchorNumeric.scale] at *
  fin_cases i <;> fin_cases j <;>
    norm_num [qConstruct, qUpper, qCenter, GlobalAnchorNumeric.variableQEntry,
      GlobalAnchorNumeric.variableQUpper, GlobalAnchorNumeric.scale,
      GlobalNumeric.denominator, Int.cast_sub, Int.cast_neg] <;>
    (try split_ifs) <;> norm_num <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem qConstruct_posDef_of_variable (node : Nat)
    (hv : GlobalNumeric.variableQNode node = true) : (qConstruct isolatedRoot node).PosDef := by
  apply DDT.posDef_of_row_error (qConstruct isolatedRoot node) (qCenter node)
    (qConstruct_hermitian isolatedRoot node) (qCenter_hermitian node)
    ((100 : ℝ) / (GlobalAnchorNumeric.scale : ℝ))
  · norm_num [GlobalAnchorNumeric.scale]
  · intro i
    calc
      ∑ j, |(qConstruct isolatedRoot node - qCenter node) i j| ≤
          ∑ _j : Fin 5, (2 : ℝ) / (GlobalAnchorNumeric.scale : ℝ) :=
        Finset.sum_le_sum fun j _ => qConstruct_entry_error node i j
      _ ≤ (100 : ℝ) / (GlobalAnchorNumeric.scale : ℝ) := by
        norm_num [GlobalAnchorNumeric.scale]
  · exact qCenter_safe_posDef node hv

theorem Q_psd (node : Nat) (hn : node < 4096) : (Q isolatedRoot node).PosSemidef := by
  by_cases h2 : node = 585
  · subst node
    simpa [Q] using Transfer.Q_psd isolatedRoot 2
  by_cases h0 : node = 1170
  · subst node
    simpa [Q] using Transfer.Q_psd isolatedRoot 0
  by_cases h1 : node = 2340
  · subst node
    simpa [Q] using Transfer.Q_psd isolatedRoot 1
  simp only [Q, h2, h0, h1, if_false]
  have hc : GlobalNumeric.cycleNode node = false := by
    simp [GlobalNumeric.cycleNode, h2, h0, h1]
  cases hv : GlobalNumeric.variableQNode node with
  | false => exact (qConstruct_posDef_of_nonexceptional isolatedRoot node hn hc hv
      (GlobalNumeric.row_certificate node hn)).posSemidef
  | true => exact (qConstruct_posDef_of_variable node hv).posSemidef

theorem R_psd (node : Nat) (hn : node < 4096) : (R isolatedRoot node).PosSemidef := by
  by_cases h2 : node = 585
  · subst node
    simpa [R] using Transfer.R_psd isolatedRoot 2
  by_cases h0 : node = 1170
  · subst node
    simpa [R] using Transfer.R_psd isolatedRoot 0
  by_cases h1 : node = 2340
  · subst node
    simpa [R] using Transfer.R_psd isolatedRoot 1
  have hc : GlobalNumeric.cycleNode node = false := by
    simp [GlobalNumeric.cycleNode, h2, h0, h1]
  exact (noncycle_R_posDef isolatedRoot node hc
    (GlobalNumeric.row_certificate node hn)).posSemidef

#print axioms qConstruct_entry_error
#print axioms qConstruct_posDef_of_variable
#print axioms Q_psd
#print axioms R_psd

end DDT.Global
