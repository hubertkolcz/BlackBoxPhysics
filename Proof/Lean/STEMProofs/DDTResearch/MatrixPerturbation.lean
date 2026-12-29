-- Module STEMProofs.DDTResearch.MatrixPerturbation, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A row-sum perturbation bound for real symmetric matrices. -/

namespace DDT

open Matrix

theorem quadratic_term_lower (c a b : ℝ) :
    -|c| * (a^2 + b^2) ≤ 2 * (a * c * b) := by
  have hprod : 2 * |a * b| ≤ a^2 + b^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hscaled := mul_le_mul_of_nonneg_left hprod (abs_nonneg c)
  have hneg := neg_abs_le (a * c * b)
  rw [abs_mul, abs_mul] at hneg
  rw [abs_mul] at hscaled
  nlinarith

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem symmetric_quadratic_lower (E : Matrix I I ℝ)
    (hsym : ∀ i j, E j i = E i j) (r : ℝ)
    (hrow : ∀ i, ∑ j, |E i j| ≤ r) (z : I → ℝ) :
    -r * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, z i * E i j * z j := by
  have hswap : (∑ i, ∑ j, |E i j| * z j ^ 2) =
      ∑ i, (∑ j, |E i j|) * z i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym i j]
  have hweight : (∑ i, ∑ j, |E i j| * (z i ^ 2 + z j ^ 2)) =
      2 * ∑ i, (∑ j, |E i j|) * z i ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hswap]
    simp only [Finset.sum_mul]
    ring
  have hterm := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => quadratic_term_lower (E i j) (z i) (z j)))
  have hleft : (∑ i, ∑ j, -|E i j| * (z i ^ 2 + z j ^ 2)) =
      -2 * ∑ i, (∑ j, |E i j|) * z i ^ 2 := by
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [hweight]
  have hright : (∑ i, ∑ j, 2 * (z i * E i j * z j)) =
      2 * ∑ i, ∑ j, z i * E i j * z j := by simp only [Finset.mul_sum]
  rw [hleft, hright] at hterm
  have hbound : (∑ i, (∑ j, |E i j|) * z i ^ 2) ≤ r * ∑ i, z i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (z i))
  linarith

theorem perturbation_psd (E : Matrix I I ℝ) (hE : E.IsHermitian)
    (r : ℝ) (hr : 0 ≤ r) (hrow : ∀ i, ∑ j, |E i j| ≤ r) :
    (E + Matrix.diagonal (fun _ : I => r)).PosSemidef := by
  have hD : (Matrix.diagonal (fun _ : I => r)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun _ => hr)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hE.add hD.isHermitian)
  intro z
  have hs : ∀ i j, E j i = E i j := fun i j => by simpa using hE.apply i j
  have h := symmetric_quadratic_lower E hs r hrow z
  have hform : z ⬝ᵥ ((E + Matrix.diagonal (fun _ : I => r)) *ᵥ z) =
      (∑ i, ∑ j, z i * E i j * z j) + r * ∑ i, z i ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.diagonal_const_mulVec]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_comm,
      mul_left_comm, pow_two]
  simp only [star_trivial]
  rw [hform]
  linarith

theorem posDef_of_row_error (M C : Matrix I I ℝ)
    (hM : M.IsHermitian) (hC : C.IsHermitian) (r : ℝ) (hr : 0 ≤ r)
    (hrow : ∀ i, ∑ j, |(M - C) i j| ≤ r)
    (hsafe : (C - Matrix.diagonal (fun _ : I => r)).PosDef) : M.PosDef := by
  have hp := perturbation_psd (M - C) (hM.sub hC) r hr hrow
  have h := hsafe.add_posSemidef hp
  have heq : (C - Matrix.diagonal (fun _ : I => r)) +
      ((M - C) + Matrix.diagonal (fun _ : I => r)) = M := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  rw [heq] at h
  exact h

#print axioms symmetric_quadratic_lower
#print axioms perturbation_psd
#print axioms posDef_of_row_error

end DDT
