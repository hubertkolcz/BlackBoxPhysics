-- Module STEMProofs.DDTResearch.TransferSlack, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Explicit affine primal blocks and their exact separator identifications. -/

namespace DDT.Transfer

open Matrix

def multiplier (x : Fin 66 → ℝ) (k : Fin 3) (j : Fin 9) : ℝ :=
  x ⟨39 + 9 * k.val + j.val, by omega⟩

def previous (k : Fin 3) : Fin 3 := ⟨(k.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
def slackNext (k : Fin 3) : Fin 3 := ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def inputDiagA (x : Fin 66 → ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then multiplier x (previous k) 6 else multiplier x (previous k) 5
def inputDiagB (x : Fin 66 → ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then multiplier x (previous k) 5 else multiplier x (previous k) 6
def inputHandleA (x : Fin 66 → ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then multiplier x (previous k) 8 else multiplier x (previous k) 7
def inputHandleB (x : Fin 66 → ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then multiplier x (previous k) 7 else multiplier x (previous k) 8

noncomputable def qSlackUpper (x : Fin 66 → ℝ) (k : Fin 3) : ℕ → ℕ → ℝ
  | 0, 0 => -inputDiagA x k
  | 0, 3 => -multiplier x k 3 / 2
  | 0, 4 => -inputHandleA x k / 2
  | 1, 1 => -inputDiagB x k
  | 1, 2 => -multiplier x k 2 / 2
  | 1, 3 => -multiplier x k 4 / 2
  | 1, 4 => -inputHandleB x k / 2
  | 2, 2 => -multiplier x k 5
  | 2, 4 => -multiplier x k 7 / 2
  | 3, 3 => -multiplier x k 6
  | 3, 4 => -multiplier x k 8 / 2
  | 4, 4 => 1
  | _, _ => 0

noncomputable def rSlackUpper (x : Fin 66 → ℝ) (k : Fin 3) : ℕ → ℕ → ℝ
  | 0, 0 => -inputDiagB x k
  | 0, 1 => -multiplier x k 4 / 2
  | 0, 3 => -inputHandleB x k / 2
  | 1, 1 => -multiplier x k 6
  | 1, 3 => -multiplier x k 8 / 2
  | 2, 2 => -multiplier x k 0
  | 2, 3 => -multiplier x k 1 / 2
  | 3, 3 => 1
  | _, _ => 0

noncomputable def qSlack (x : Fin 66 → ℝ) (k : Fin 3) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => qSlackUpper x k (min i.val j.val) (max i.val j.val)

noncomputable def rSlack (x : Fin 66 → ℝ) (k : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => rSlackUpper x k (min i.val j.val) (max i.val j.val)

theorem qSlack_symmetric (x : Fin 66 → ℝ) (k : Fin 3) : (qSlack x k)ᵀ = qSlack x k := by
  ext i j
  simp [qSlack, Matrix.transpose_apply, min_comm, max_comm]

theorem rSlack_symmetric (x : Fin 66 → ℝ) (k : Fin 3) : (rSlack x k)ᵀ = rSlack x k := by
  ext i j
  simp [rSlack, Matrix.transpose_apply, min_comm, max_comm]

def qrLeft (i : Fin 3) : Fin 5 := if i = 0 then 1 else if i = 1 then 3 else 4
def qrRight (i : Fin 3) : Fin 4 := if i = 0 then 0 else if i = 1 then 1 else 3
def outgoing (i : Fin 3) : Fin 5 := if i = 0 then 2 else if i = 1 then 3 else 4
def incoming (k : Fin 3) (i : Fin 3) : Fin 5 :=
  if i = 2 then 4 else if k = 2 then (if i = 0 then 1 else 0) else (if i = 0 then 0 else 1)

theorem qr_overlap (x : Fin 66 → ℝ) (k : Fin 3) (i j : Fin 3) :
    qSlack x k (qrLeft i) (qrLeft j) = rSlack x k (qrRight i) (qrRight j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [qSlack, rSlack, qSlackUpper, rSlackUpper, qrLeft, qrRight]

theorem consecutive_overlap (x : Fin 66 → ℝ) (k : Fin 3) (i j : Fin 3) :
    qSlack x k (outgoing i) (outgoing j) =
      qSlack x (slackNext k) (incoming k i) (incoming k j) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [qSlack, qSlackUpper, outgoing, incoming, slackNext, previous,
      inputDiagA, inputDiagB, inputHandleA, inputHandleB, multiplier] <;> rfl

theorem slack_handle (x : Fin 66 → ℝ) (k : Fin 3) :
    qSlack x k 4 4 = 1 ∧ rSlack x k 3 3 = 1 := ⟨rfl, rfl⟩

theorem slack_edge_zeros (x : Fin 66 → ℝ) (k : Fin 3) :
    qSlack x k 0 1 = 0 ∧ qSlack x k 0 2 = 0 ∧ qSlack x k 2 3 = 0 ∧
    rSlack x k 0 2 = 0 ∧ rSlack x k 1 2 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

noncomputable def primalCost (x : Fin 66 → ℝ) (k : Fin 3) : ℝ :=
  -qSlack x k 2 2 - qSlack x k 3 3 - rSlack x k 2 2 -
    2 * (qSlack x k 2 4 + qSlack x k 3 4 + rSlack x k 2 3)

theorem primal_cost_identity (x : Fin 66 → ℝ) (k : Fin 3) :
    primalCost x k = multiplier x k 0 + multiplier x k 1 + multiplier x k 5 +
      multiplier x k 6 + multiplier x k 7 + multiplier x k 8 := by
  norm_num [primalCost, qSlack, rSlack, qSlackUpper, rSlackUpper]
  ring

#print axioms qr_overlap
#print axioms consecutive_overlap
#print axioms slack_edge_zeros
#print axioms primal_cost_identity

end DDT.Transfer
