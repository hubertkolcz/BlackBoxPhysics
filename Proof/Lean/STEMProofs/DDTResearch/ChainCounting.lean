-- Module STEMProofs.DDTResearch.ChainCounting, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.PentagonChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Counting selected vertices in the literal seeded chain. -/

namespace DDT

def bitWeight (b : Bool) : ℤ := if b then 1 else 0

def selectedVertices (n : ℕ) (f : ℕ → Bool) : Finset (ChainVertex n) :=
  Finset.univ.filter fun i => f i.val = true

theorem selected_card_sum (n : ℕ) (f : ℕ → Bool) :
    ((selectedVertices n f).card : ℤ) = ∑ j ∈ Finset.range (3 * n + 2), bitWeight (f j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [selectedVertices, bitWeight, Finset.sum_boole]

theorem sum_chain_blocks (n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range (3 * n + 2), f i) = f 0 + f 1 +
      ∑ k ∈ Finset.range n, (f (3 * k + 2) + f (3 * k + 3) + f (3 * k + 4)) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    have hn : 3 * (n + 1) + 2 = (3 * n + 2) + 1 + 1 + 1 := by omega
    rw [hn, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have h3 : 3 * n + 2 + 1 = 3 * n + 3 := by omega
    have h4 : 3 * n + 2 + 1 + 1 = 3 * n + 4 := by omega
    rw [h3, h4]
    ring

theorem selected_card_blocks (n : ℕ) (f : ℕ → Bool) :
    ((selectedVertices n f).card : ℤ) = bitWeight (f 0) + bitWeight (f 1) +
      ∑ k ∈ Finset.range n, Alpha.gain (f (3 * k + 2)) (f (3 * k + 3)) (f (3 * k + 4)) := by
  rw [selected_card_sum, sum_chain_blocks]
  rfl

def labelOfFinset (n : ℕ) (s : Finset (ChainVertex n)) (i : ℕ) : Bool :=
  if h : i < 3 * n + 2 then decide ((⟨i, h⟩ : ChainVertex n) ∈ s) else false

@[simp] theorem labelOfFinset_fin (n : ℕ) (s : Finset (ChainVertex n)) (i : ChainVertex n) :
    labelOfFinset n s i = decide (i ∈ s) := by
  simp [labelOfFinset, i.isLt]

theorem selected_labelOfFinset (n : ℕ) (s : Finset (ChainVertex n)) :
    selectedVertices n (labelOfFinset n s) = s := by
  ext i
  simp [selectedVertices]

#print axioms selected_card_blocks
#print axioms selected_labelOfFinset

end DDT
