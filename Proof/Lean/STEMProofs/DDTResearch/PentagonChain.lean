-- Module STEMProofs.DDTResearch.PentagonChain, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.AlphaDDT
import STEMProofs.DDTResearch.ThetaSDP
import Mathlib.Topology.Instances.Real.Lemmas

/-!
The graph of a pentagon chain, its gap, and the statement about all words.
The statement is proved in `GlobalOptimality`.
-/

namespace DDT

open Alpha

abbrev Word := ℕ → Letter
abbrev ChainVertex (n : ℕ) := Fin (3 * n + 2)

def previousA (k : ℕ) : ℕ := if k = 0 then 0 else 3 * k - 1
def previousB (k : ℕ) : ℕ := if k = 0 then 1 else 3 * k

def inputU (w : Word) (k : ℕ) : ℕ :=
  if k = 0 ∨ w (k - 1) = .d then previousA k else previousB k

def inputV (w : Word) (k : ℕ) : ℕ :=
  if k = 0 ∨ w (k - 1) = .d then previousB k else previousA k

def orientedChainEdge (n : ℕ) (w : Word) (i j : ChainVertex n) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ ∃ k : Fin n,
    (i.val = inputU w k ∧ j.val = 3 * k.val + 2) ∨
    (i.val = 3 * k.val + 2 ∧ j.val = 3 * k.val + 3) ∨
    (i.val = 3 * k.val + 3 ∧ j.val = 3 * k.val + 4) ∨
    (i.val = 3 * k.val + 4 ∧ j.val = inputV w k)

def chainGraph (n : ℕ) (w : Word) : SimpleGraph (ChainVertex n) :=
  SimpleGraph.fromRel (orientedChainEdge n w)

def ddtWord (k : ℕ) : Letter := if k % 3 = 2 then .t else .d

noncomputable def chainGap (n : ℕ) (w : Word) : ℝ :=
  lovaszTheta (chainGraph n w) - ((chainGraph n w).indepNum : ℝ)

noncomputable def chainGapDensity (n : ℕ) (w : Word) : ℝ := chainGap n w / (n : ℝ)

/-- Epsilon formulation of a limiting upper bound, without assuming convergence. -/
def AsymptoticUpperBound (f : ℕ → ℝ) (g : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → 0 < n → f n ≤ g + epsilon

/-- The full statement, including an attained reference value and all words. -/
def GlobalDDTOptimality (g : ℝ) : Prop :=
  Filter.Tendsto (fun n => chainGapDensity n ddtWord) Filter.atTop (nhds g) ∧
  ∀ w : Word, AsymptoticUpperBound (fun n => chainGapDensity n w) g

theorem ddtWord_phase_zero (m : ℕ) : ddtWord (3 * m) = .d := by simp [ddtWord]
theorem ddtWord_phase_one (m : ℕ) : ddtWord (3 * m + 1) = .d := by
  simp [ddtWord, Nat.add_mod]
theorem ddtWord_phase_two (m : ℕ) : ddtWord (3 * m + 2) = .t := by
  simp [ddtWord, Nat.add_mod]

end DDT
