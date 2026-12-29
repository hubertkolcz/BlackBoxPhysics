-- Module STEMProofs.DDTResearch.TransferFeasibility, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.RootNumerics
import STEMProofs.DDTResearch.PentagonTile
import Mathlib.Tactic.Ring

/-! Factor matrices and literal identification of the 27 transfer constraints. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DDT.Transfer

open Matrix

abbrev Point := Fin 66 → ℝ

def coordinate (x : Point) (k : Fin 3) (i : Fin 13) : ℝ :=
  x ⟨13 * k.val + i.val, by omega⟩

def qFactor (x : Point) (k : Fin 3) : Matrix (Fin 5) (Fin 2) ℝ :=
  fun i j => if i = 0 then (if j = 0 then coordinate x k 0 else 0)
    else coordinate x k ⟨2 * i.val + j.val - 1, by omega⟩

def rFactor (x : Point) (k : Fin 3) : Matrix (Fin 4) Unit ℝ :=
  fun i _ => coordinate x k ⟨9 + i.val, by omega⟩

def Q (x : Point) (k : Fin 3) : Matrix (Fin 5) (Fin 5) ℝ := qFactor x k * (qFactor x k)ᵀ
def R (x : Point) (k : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ := rFactor x k * (rFactor x k)ᵀ

theorem Q_psd (x : Point) (k : Fin 3) : (Q x k).PosSemidef := by
  simpa only [Q, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (qFactor x k)

theorem R_psd (x : Point) (k : Fin 3) : (R x k).PosSemidef := by
  simpa only [R, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (rFactor x k)

def next (k : Fin 3) : Fin 3 := ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
def targetA (k : Fin 3) : Fin 5 := if k = 2 then 1 else 0
def targetB (k : Fin 3) : Fin 5 := if k = 2 then 0 else 1

def constraint (x : Point) (k : Fin 3) (j : Fin 9) : ℝ :=
  match j.val with
  | 0 => R x k 2 2 - 1
  | 1 => R x k 2 3 - 1
  | 2 => Q x k 1 2
  | 3 => Q x k 0 3
  | 4 => Q x k 1 3 + R x k 0 1
  | 5 => Q x k 2 2 + Q x (next k) (targetA k) (targetA k) +
      (if k = 2 then R x (next k) 0 0 else 0) - 1
  | 6 => Q x k 3 3 + R x k 1 1 + Q x (next k) (targetB k) (targetB k) +
      (if k = 2 then 0 else R x (next k) 0 0) - 1
  | 7 => Q x k 2 4 + Q x (next k) (targetA k) 4 +
      (if k = 2 then R x (next k) 0 3 else 0) - 1
  | _ => Q x k 3 4 + R x k 1 3 + Q x (next k) (targetB k) 4 +
      (if k = 2 then 0 else R x (next k) 0 3) - 1

def extendedVariable (x : Point) (i : ℕ) : ℝ := if h : i < 66 then x ⟨i, h⟩ else 1

noncomputable def rawPolynomial (x : Point) (i : Fin 66) : ℝ :=
  ((RootNumeric.polynomialTerms.getD i #[]).toList.map fun t =>
    (t.1 : ℝ) / 2 * extendedVariable x t.2.1 * extendedVariable x t.2.2).sum

def constraintIndex (k : Fin 3) (j : Fin 9) : Fin 66 := ⟨9 * k.val + j.val, by omega⟩

theorem constraint_identity (x : Point) (k : Fin 3) (j : Fin 9) :
    constraint x k j = rawPolynomial x (constraintIndex k j) := by
  have htwo : ∀ h : 2 < 66, x (⟨2, h⟩ : Fin 66) = x 2 := fun _ => rfl
  simp only [constraint, Q, R, Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases k <;> fin_cases j <;>
    norm_num [constraint, Q, R, qFactor, rFactor, coordinate, next, targetA, targetB,
      tileDiagonal, tileHandle, Matrix.mul_apply, Matrix.transpose_apply,
      rawPolynomial, extendedVariable, constraintIndex, RootNumeric.polynomialTerms,
      Fin.sum_univ_succ] <;>
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.succ] <;>
    norm_num [Fin.ext_iff] <;>
    (try simp only [htwo]) <;> ring

theorem feasible_of_polynomial_zero (x : Point) (hx : rawPolynomial x = 0) :
    ∀ k j, constraint x k j = 0 := by
  intro k j
  rw [constraint_identity, hx]
  rfl

#print axioms Q_psd
#print axioms R_psd
#print axioms constraint_identity
#print axioms feasible_of_polynomial_zero

end DDT.Transfer
