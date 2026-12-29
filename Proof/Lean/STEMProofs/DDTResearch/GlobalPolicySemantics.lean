-- Module STEMProofs.DDTResearch.GlobalPolicySemantics, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalPolicyData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Real meanings of the integer policy and interval checks. -/

namespace DDT.GlobalPolicyNumeric

theorem denominator_pos : (0 : ℝ) < (denominator : ℝ) := by norm_num [denominator]
theorem parameterScale_pos : (0 : ℝ) < (parameterScale : ℝ) := by norm_num [parameterScale]

noncomputable def realRate (node letter : Nat) : ℝ :=
  (rateInteger node letter : ℝ) / (denominator : ℝ)

noncomputable def realPhi (node state : Nat) : ℝ :=
  (phiInteger node state : ℝ) / (denominator : ℝ)

theorem choice_of_row (node : Nat) (letter : Fin 2) (state : Fin 3)
    (h : rowOK node = true) :
    Alpha.allowed state (moveA node letter.val state.val) (moveB node letter.val state.val)
      (moveX node letter.val state.val) = true ∧
    realRate node letter.val ≤ (moveGain node letter.val state.val : ℝ) +
      realPhi (nextNode node letter.val) (moveTarget node letter.val state.val).val - realPhi node state.val := by
  have hl := List.all_eq_true.mp h letter.val (List.mem_range.mpr letter.isLt)
  have hc := (Bool.and_eq_true_iff.mp hl).2
  have hs := List.all_eq_true.mp hc state (by simp)
  obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp hs
  refine ⟨ha, ?_⟩
  have hi := of_decide_eq_true hr
  have hh : (rateInteger node letter.val : ℝ) ≤ (moveGain node letter.val state.val : ℝ) * denominator +
      (phiInteger (nextNode node letter.val) (moveTarget node letter.val state.val).val : ℝ) -
      (phiInteger node state.val : ℝ) := by exact_mod_cast hi
  have hd := div_le_div_of_nonneg_right hh denominator_pos.le
  dsimp only [realRate, realPhi]
  calc
    _ ≤ ((moveGain node letter.val state.val : ℝ) * denominator +
      (phiInteger (nextNode node letter.val) (moveTarget node letter.val state.val).val : ℝ) -
      (phiInteger node state.val : ℝ)) / (denominator : ℝ) := hd
    _ = _ := by field_simp [denominator_pos.ne'] <;> ring

noncomputable def affineValue (z : Fin 5 → ℝ) (c : Affine) : ℝ :=
  (∑ i : Fin 5, (c i : ℝ) * z i) / (denominator : ℝ)

theorem affineValue_add (z : Fin 5 → ℝ) (c d : Affine) :
    affineValue z (c+d) = affineValue z c + affineValue z d := by
  simp only [affineValue, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, add_div]

theorem affineValue_sub (z : Fin 5 → ℝ) (c d : Affine) :
    affineValue z (c-d) = affineValue z c - affineValue z d := by
  simp only [affineValue, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem affineValue_scalar (z : Fin 5 → ℝ) (hz : z 0 = 1) (c : Int) :
    affineValue z (scalar c) = (c : ℝ) / (denominator : ℝ) := by
  simp [affineValue, scalar, hz]

theorem affineValue_variable (z : Fin 5 → ℝ) (j : Fin 5) : affineValue z (affineVariable j) = z j := by
  simp [affineValue, affineVariable, denominator_pos.ne']

theorem affineValue_zero (z : Fin 5 → ℝ) : affineValue z 0 = 0 := by simp [affineValue]

theorem affineValue_nsmul (z : Fin 5 → ℝ) (c : Affine) (n : Nat) :
    affineValue z (n • c) = (n : ℝ) * affineValue z c := by
  simp only [affineValue, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    mul_assoc, ← Finset.mul_sum, mul_div_assoc]

def ParameterBounds (z : Fin 5 → ℝ) : Prop := ∀ i,
  (parameterLower.getD i.val 0 : ℝ) / (parameterScale : ℝ) ≤ z i ∧
  z i ≤ (parameterUpper.getD i.val 0 : ℝ) / (parameterScale : ℝ)

theorem affineValue_le_upper (z : Fin 5 → ℝ) (hz : ParameterBounds z) (c : Affine) :
    affineValue z c ≤ (upperNumerator c : ℝ) / ((denominator : ℝ) * parameterScale) := by
  have hterm (i : Fin 5) : (c i : ℝ) * z i ≤
      (c i : ℝ) * ((if 0 ≤ c i then parameterUpper.getD i.val 0 else parameterLower.getD i.val 0 : Int) : ℝ) /
        (parameterScale : ℝ) := by
    by_cases hc : 0 ≤ c i
    · rw [if_pos hc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hz i).2 (by exact_mod_cast hc)
    · rw [if_neg hc, mul_div_assoc]
      exact mul_le_mul_of_nonpos_left (hz i).1 (by exact_mod_cast (le_of_lt (lt_of_not_ge hc)))
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  have he : (upperNumerator c : ℝ) / (parameterScale : ℝ) =
      ∑ i : Fin 5, (c i : ℝ) *
        ((if 0 ≤ c i then parameterUpper.getD i.val 0 else parameterLower.getD i.val 0 : Int) : ℝ) /
          (parameterScale : ℝ) := by
    unfold upperNumerator
    rw [← List.ofFn_eq_map, Fin.sum_ofFn]
    simp only [Int.cast_sum, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul]
  rw [← he] at hs
  have hd := div_le_div_of_nonneg_right hs denominator_pos.le
  dsimp only [affineValue]
  calc
    _ ≤ (upperNumerator c : ℝ) / (parameterScale : ℝ) / (denominator : ℝ) := hd
    _ = _ := by rw [div_div, mul_comm (parameterScale : ℝ) (denominator : ℝ)]

noncomputable def realApex (z : Fin 5 → ℝ) (node : Nat) : ℝ := affineValue z (apexThree node) / 3
noncomputable def realPotential (z : Fin 5 → ℝ) (node : Nat) : ℝ := affineValue z (potentialThree node) / 3

theorem edgeAffine_value (z : Fin 5 → ℝ) (hz : z 0 = 1) (node letter : Nat) :
    affineValue z (edgeAffine node letter) = 3 *
      (realApex z (nextNode node letter) + realPotential z (nextNode node letter) -
        realPotential z node - realRate node letter - (z 1 / 3 - 4 / 3)) := by
  simp only [edgeAffine, affineValue_add, affineValue_sub, affineValue_scalar z hz, affineValue_variable,
    realApex, realPotential, realRate, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  field_simp [denominator_pos.ne'] <;> ring

theorem offcycle_bound_of_row (z : Fin 5 → ℝ) (hz0 : z 0 = 1) (hz : ParameterBounds z)
    (node : Nat) (letter : Fin 2) (hc : cycleEdge node letter.val = false) (h : rowOK node = true) :
    realApex z (nextNode node letter.val) + realPotential z (nextNode node letter.val) -
      realPotential z node - realRate node letter.val ≤ z 1 / 3 - 4 / 3 - 1 / 200000 := by
  have hl := List.all_eq_true.mp h letter.val (List.mem_range.mpr letter.isLt)
  have hs := (Bool.and_eq_true_iff.mp hl).1
  simp only [scalarOK, hc, Bool.false_eq_true, if_false] at hs
  have hi := of_decide_eq_true hs
  have hr : (200000 : ℝ) * (upperNumerator (edgeAffine node letter.val) : ℝ) +
      3 * (denominator : ℝ) * parameterScale ≤ 0 := by exact_mod_cast hi
  have hu := affineValue_le_upper z hz (edgeAffine node letter.val)
  rw [edgeAffine_value z hz0] at hu
  norm_num only [denominator, parameterScale, Int.cast_ofNat] at hr hu
  linarith

theorem cycle_first_affine : edgeAffine 585 0 = 0 := by
  ext i
  fin_cases i <;>
    norm_num [edgeAffine, nextNode, apexThree, potentialThree, scalar, affineVariable, denominator,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] <;> ring

theorem cycle_second_affine : edgeAffine 1170 0 = 0 := by
  ext i
  fin_cases i <;>
    norm_num [edgeAffine, nextNode, apexThree, potentialThree, scalar, affineVariable, denominator,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] <;> ring

theorem cycle_third_affine
    (hs : rateInteger 585 0 + rateInteger 1170 0 + rateInteger 2340 1 = 4*denominator) :
    edgeAffine 2340 1 = 3 • affineVariable 2 + 3 • affineVariable 3 + 3 • affineVariable 4 - 3 • affineVariable 1 := by
  norm_num only [denominator] at hs
  ext i
  fin_cases i <;>
    norm_num [edgeAffine, nextNode, apexThree, potentialThree, scalar, affineVariable, denominator,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] <;> omega

theorem cycle_bound (z : Fin 5 → ℝ) (hz0 : z 0 = 1) (hzsum : z 1 = z 2 + z 3 + z 4)
    (hs : rateInteger 585 0 + rateInteger 1170 0 + rateInteger 2340 1 = 4*denominator)
    (node letter : Nat) (hc : cycleEdge node letter = true) :
    realApex z (nextNode node letter) + realPotential z (nextNode node letter) -
      realPotential z node - realRate node letter = z 1 / 3 - 4 / 3 := by
  have hcases := of_decide_eq_true hc
  change (node = 585 ∧ letter = 0) ∨ (node = 1170 ∧ letter = 0) ∨ (node = 2340 ∧ letter = 1) at hcases
  have he : affineValue z (edgeAffine node letter) = 0 := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [cycle_first_affine, affineValue_zero]
    · rw [cycle_second_affine, affineValue_zero]
    · rw [cycle_third_affine hs]
      simp only [affineValue_add, affineValue_sub, affineValue_nsmul, affineValue_variable, Nat.cast_ofNat]
      linarith
  rw [edgeAffine_value z hz0] at he
  linarith

theorem local_bound_of_row (z : Fin 5 → ℝ) (hz0 : z 0 = 1) (hz : ParameterBounds z)
    (hzsum : z 1 = z 2 + z 3 + z 4)
    (hs : rateInteger 585 0 + rateInteger 1170 0 + rateInteger 2340 1 = 4*denominator)
    (node : Nat) (letter : Fin 2) (h : rowOK node = true) :
    realApex z (nextNode node letter.val) + realPotential z (nextNode node letter.val) -
      realPotential z node - realRate node letter.val ≤ z 1 / 3 - 4 / 3 := by
  cases hc : cycleEdge node letter.val with
  | false => have hb := offcycle_bound_of_row z hz0 hz node letter hc h; linarith
  | true => exact (cycle_bound z hz0 hzsum hs node letter.val hc).le

#print axioms choice_of_row
#print axioms affineValue_le_upper
#print axioms offcycle_bound_of_row
#print axioms local_bound_of_row

end DDT.GlobalPolicyNumeric
