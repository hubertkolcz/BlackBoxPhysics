-- Module STEMProofs.DDTResearch.SparseMatrixIdentity, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Sparse columns represent the same finite matrix multiplication. -/

namespace DDT

theorem sparse_column_mul_sum {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (f : n → R) (column : List (n × R)) :
    (∑ k, f k * (column.map fun t => if t.1 = k then t.2 else 0).sum) =
      (column.map fun t => f t.1 * t.2).sum := by
  induction column with
  | nil => simp
  | cons t column ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih]
    congr 1
    simp only [mul_ite, mul_zero]
    simp [eq_comm]

#print axioms sparse_column_mul_sum

end DDT
