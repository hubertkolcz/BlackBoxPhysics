-- Module STEMProofs.DDTResearch.GlobalNumericSemantics, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData
import STEMProofs.DDTResearch.PositiveExtension

/-! Real interpretation of the literal constant-block integer checks.
The theorem hypotheses refer to rowOK, not to assumed matrix positivity.
The complete finite replay is supplied separately by GlobalNumericChecks.
-/

namespace DDT.GlobalNumeric

open Matrix

private def squareEntry {R : Type*} (entry : Nat → Nat → R) (n : Nat) :
    Matrix (Fin n) (Fin n) R := Matrix.of (fun i j => entry i.val j.val)

private theorem posDef_of_leading (n : Nat) (entry : Nat → Nat → ℝ)
    (hs : ∀ i j, entry i j = entry j i)
    (hd : ∀ k, 0 < k → k ≤ n → 0 < (squareEntry entry k).det) :
    (squareEntry entry n).PosDef := by
  induction n with
  | zero =>
      have he : squareEntry entry 0 = Matrix.diagonal (fun _ : Fin 0 => (1 : ℝ)) := by
        ext i j
        exact Fin.elim0 i
      rw [he]
      exact Matrix.PosDef.diagonal (by simp)
  | succ n ih =>
      apply posDef_of_prefix_and_det n
      · ext i j
        change entry j.val i.val = entry i.val j.val
        exact hs j.val i.val
      · convert ih (fun k hk hkn => hd k hk (by omega)) using 1
        ext i j
        rfl
      · exact hd (n+1) (by omega) le_rfl

theorem integer_minors_posDef (entry : Nat → Nat → Int) (n : Nat)
    (hs : ∀ i j, entry i j = entry j i) (h : minorsOK entry n = true) :
    (squareEntry (fun i j => (entry i j : ℝ)) n).PosDef := by
  apply posDef_of_leading n (fun i j => (entry i j : ℝ))
  · intro i j
    rw [hs i j]
  · intro k hk hkn
    have hm := List.all_eq_true.mp h (k-1) (List.mem_range.mpr (by omega))
    change decide (0 < minor entry (k-1+1)) = true at hm
    have hi := of_decide_eq_true hm
    have he : k - 1 + 1 = k := by omega
    rw [he] at hi
    change 0 < recursiveDet k (squareEntry entry k) at hi
    rw [recursiveDet_eq_det] at hi
    have hr : (0 : ℝ) < ((squareEntry entry k).det : ℝ) := by exact_mod_cast hi
    rw [Int.cast_det] at hr
    have hmapped : (squareEntry entry k).map (fun x => (x : ℝ)) =
        squareEntry (fun i j => (entry i j : ℝ)) k := rfl
    rw [hmapped] at hr
    exact hr

noncomputable def realQ (node : Nat) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (qEntry node i.val j.val : ℝ) / (denominator : ℝ)

noncomputable def realR (node : Nat) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (rEntry node i.val j.val : ℝ) / (denominator : ℝ)

theorem realQ_posDef_of_row (node : Nat) (hc : cycleNode node = false)
    (hv : variableQNode node = false) (hr : rowOK node = true) : (realQ node).PosDef := by
  have hm : minorsOK (qEntry node) 5 = true := by
    have hh := hr
    simp only [rowOK, hc, hv, Bool.false_eq_true, if_false, Bool.and_eq_true_iff] at hh
    exact hh.2
  have hp := integer_minors_posDef (qEntry node) 5
    (fun i j => by simp only [qEntry, min_comm i j, max_comm i j]) hm
  have hd : 0 < (denominator : ℝ)⁻¹ := by norm_num [denominator]
  have hscaled := hp.smul hd
  convert hscaled using 1
  ext i j
  change (qEntry node i.val j.val : ℝ) / (denominator : ℝ) =
    (denominator : ℝ)⁻¹ * (qEntry node i.val j.val : ℝ)
  rw [div_eq_mul_inv, mul_comm]

theorem realR_posDef_of_row (node : Nat) (hc : cycleNode node = false)
    (hr : rowOK node = true) : (realR node).PosDef := by
  have hm : minorsOK (rEntry node) 4 = true := by
    have hh := hr
    simp only [rowOK, hc, Bool.false_eq_true, if_false, Bool.and_eq_true_iff] at hh
    exact hh.1
  have hp := integer_minors_posDef (rEntry node) 4
    (fun i j => by simp only [rEntry, min_comm i j, max_comm i j]) hm
  have hd : 0 < (denominator : ℝ)⁻¹ := by norm_num [denominator]
  have hscaled := hp.smul hd
  convert hscaled using 1
  ext i j
  change (rEntry node i.val j.val : ℝ) / (denominator : ℝ) =
    (denominator : ℝ)⁻¹ * (rEntry node i.val j.val : ℝ)
  rw [div_eq_mul_inv, mul_comm]

#print axioms realQ_posDef_of_row
#print axioms realR_posDef_of_row

end DDT.GlobalNumeric
