-- Module STEMProofs.DDTResearch.AlphaDDT, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Exact local independence-set transition bounds. The link between paths and the
graph is proved in `LegalPathIndependence` and `ChainIndependence`.
-/

namespace DDT.Alpha

inductive Letter | d | t deriving DecidableEq

def bits (state : Fin 3) : Bool × Bool :=
  ![(false, false), (true, false), (false, true)] state

def output (letter : Letter) (a b : Bool) : Fin 3 :=
  if a then (if letter = .d then 1 else 2)
  else if b then (if letter = .d then 2 else 1) else 0

def allowed (state : Fin 3) (a b x : Bool) : Bool :=
  (!(bits state).1 || !a) && (!a || !b) && (!b || !x) && (!x || !(bits state).2)

def gain (a b x : Bool) : ℤ :=
  (if a then 1 else 0) + (if b then 1 else 0) + (if x then 1 else 0)

def phaseLetter (phase : Fin 3) : Letter := if phase = 2 then .t else .d

def nextPhase (phase : Fin 3) : Fin 3 := ⟨(phase.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def potential (phase state : Fin 3) : ℤ :=
  ![![3, 3, 0], ![4, 1, 1], ![2, 2, 2]] phase state

theorem local_upper : ∀ (phase state : Fin 3) (a b x : Bool),
    allowed state a b x = true →
    3 * gain a b x + potential (nextPhase phase) (output (phaseLetter phase) a b) -
      potential phase state ≤ 4 := by
  decide

theorem potential_bounds : ∀ phase state : Fin 3,
    0 ≤ potential phase state ∧ potential phase state ≤ 4 := by decide

def loopState (phase : Fin 3) : Fin 3 := ![0, 1, 0] phase
def loopA (phase : Fin 3) : Bool := decide (phase = 0)

theorem attaining_loop : ∀ phase : Fin 3,
    allowed (loopState phase) (loopA phase) false true = true ∧
    output (phaseLetter phase) (loopA phase) false = loopState (nextPhase phase) ∧
    3 * gain (loopA phase) false true +
      potential (nextPhase phase) (loopState (nextPhase phase)) -
      potential phase (loopState phase) = 4 := by decide

theorem loop_three_gain :
    gain (loopA 0) false true + gain (loopA 1) false true + gain (loopA 2) false true = 4 := by
  decide

theorem finite_path_upper (weight phi : ℕ → ℤ) (n : ℕ)
    (hstep : ∀ j < n, 3 * weight j + phi (j + 1) - phi j ≤ 4) :
    3 * (∑ j ∈ Finset.range n, weight j) + phi n - phi 0 ≤ 4 * (n : ℤ) := by
  have h : ∀ m ≤ n,
      3 * (∑ j ∈ Finset.range m, weight j) + phi m - phi 0 ≤ 4 * (m : ℤ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hp := ih (Nat.le_of_succ_le hm)
      have hs := hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith
  exact h n le_rfl

#print axioms local_upper
#print axioms attaining_loop
#print axioms finite_path_upper

end DDT.Alpha
