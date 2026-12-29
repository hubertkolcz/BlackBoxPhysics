-- Module STEMProofs.DDTResearch.PositiveThree, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positive definiteness of a real symmetric 3 by 3 matrix from its leading minors. -/

namespace DDT

open Matrix

def symmetricThree (a b c d e f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  match i.val, j.val with
  | 0, 0 => a
  | 0, 1 => b
  | 0, _ => c
  | 1, 0 => b
  | 1, 1 => d
  | 1, _ => e
  | _, 0 => c
  | _, 1 => e
  | _, _ => f

def determinantThree (a b c d e f : ℝ) : ℝ :=
  a * d * f + 2 * b * c * e - a * e^2 - d * c^2 - f * b^2

theorem symmetricThree_det (a b c d e f : ℝ) :
    (symmetricThree a b c d e f).det = determinantThree a b c d e f := by
  rw [Matrix.det_fin_three]
  norm_num [symmetricThree, determinantThree]
  ring

noncomputable def lowerThree (a b c q e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => b / a
  | 1, 1 => 1
  | 2, 0 => c / a
  | 2, 1 => (a * e - b * c) / q
  | 2, 2 => 1
  | _, _ => 0

theorem symmetricThree_posDef (a b c d e f : ℝ)
    (ha : 0 < a) (hq : 0 < a * d - b^2) (hr : 0 < determinantThree a b c d e f) :
    (symmetricThree a b c d e f).PosDef := by
  let q := a * d - b^2
  let r := determinantThree a b c d e f
  let diag : Fin 3 → ℝ := fun i => if i.val = 0 then a else if i.val = 1 then q / a else r / q
  let D := Matrix.diagonal diag
  let L := lowerThree a b c q e
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (by
    intro i
    fin_cases i
    · exact ha.le
    · exact (div_pos hq ha).le
    · exact (div_pos hr hq).le)
  have hdecomp : L * D * Lᵀ = symmetricThree a b c d e f := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [L, D, diag, lowerThree, symmetricThree, Matrix.diagonal_apply, Fin.sum_univ_succ] <;>
      (try dsimp [q, r, determinantThree]) <;>
      field_simp [ha.ne', hq.ne'] <;> ring
  have hPSD : (symmetricThree a b c d e f).PosSemidef := by
    have h := hD.mul_mul_conjTranspose_same L
    simpa only [conjTranspose_eq_transpose_of_trivial, hdecomp] using h
  apply hPSD.posDef_iff_det_ne_zero.mpr
  rw [symmetricThree_det]
  exact hr.ne'

theorem posDef_three_of_minors (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian)
    (h1 : 0 < M 0 0) (h2 : 0 < M 0 0 * M 1 1 - (M 0 1)^2) (h3 : 0 < M.det) :
    M.PosDef := by
  have hs : ∀ i j, M j i = M i j := fun i j => by simpa using hM.apply i j
  have heq : M = symmetricThree (M 0 0) (M 0 1) (M 0 2) (M 1 1) (M 1 2) (M 2 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [symmetricThree]
    all_goals first | rfl | exact hs _ _
  have hd : 0 < determinantThree (M 0 0) (M 0 1) (M 0 2) (M 1 1) (M 1 2) (M 2 2) := by
    rw [← symmetricThree_det, ← heq]
    exact h3
  rw [heq]
  exact symmetricThree_posDef _ _ _ _ _ _ h1 h2 hd

#print axioms symmetricThree_posDef
#print axioms posDef_three_of_minors

end DDT
