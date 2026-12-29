-- Module STEMProofs.DDTResearch.ExactDeterminant, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A directly reducible determinant evaluator for small integer certificate matrices. -/

namespace DDT

open Matrix

def recursiveDet {R : Type*} [CommRing R] : (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n+1, M => ∑ j : Fin (n+1), (-1 : R)^j.val * M 0 j *
      recursiveDet n (M.submatrix Fin.succ j.succAbove)

theorem recursiveDet_eq_det {R : Type*} [CommRing R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    recursiveDet n M = M.det := by
  induction n with
  | zero => simp [recursiveDet]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    simp only [recursiveDet, ih]

#print axioms recursiveDet_eq_det

end DDT
