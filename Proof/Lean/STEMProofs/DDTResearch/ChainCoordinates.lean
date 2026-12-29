-- Module STEMProofs.DDTResearch.ChainCoordinates, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainIndependence
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Literal coordinates and edges for a pentagon placed in a seeded chain. -/

namespace DDT

open Matrix

theorem previous_pair_ne (k : ℕ) : previousA k ≠ previousB k := by
  unfold previousA previousB
  split_ifs <;> omega

theorem input_pair_ne (w : Word) (k : ℕ) : inputU w k ≠ inputV w k := by
  unfold inputU inputV
  split_ifs
  · exact previous_pair_ne k
  · exact (previous_pair_ne k).symm

def chainU (n : ℕ) (w : Word) (k : ℕ) (hk : k ≤ n) : ChainVertex n :=
  ⟨inputU w k, lt_of_lt_of_le (inputU_lt_newA w k) (by omega)⟩

def chainV (n : ℕ) (w : Word) (k : ℕ) (hk : k ≤ n) : ChainVertex n :=
  ⟨inputV w k, lt_of_lt_of_le (inputV_lt_newA w k) (by omega)⟩

def chainA (n : ℕ) (k : Fin n) : ChainVertex n := ⟨3 * k.val + 2, by omega⟩
def chainB (n : ℕ) (k : Fin n) : ChainVertex n := ⟨3 * k.val + 3, by omega⟩
def chainX (n : ℕ) (k : Fin n) : ChainVertex n := ⟨3 * k.val + 4, by omega⟩

def chainCoreVertex (n : ℕ) (w : Word) (k : Fin n) : Fin 5 → ChainVertex n :=
  ![chainU n w k (Nat.le_of_lt k.isLt), chainV n w k (Nat.le_of_lt k.isLt),
    chainA n k, chainB n k, chainX n k]

theorem chainCoreVertex_injective (n : ℕ) (w : Word) (k : Fin n) :
    Function.Injective (chainCoreVertex n w k) := by
  intro i j hij
  have hu := inputU_lt_newA w k
  have hv := inputV_lt_newA w k
  have huv := input_pair_ne w k
  fin_cases i <;> fin_cases j <;>
    simp_all [chainCoreVertex, chainU, chainV, chainA, chainB, chainX, Fin.ext_iff] <;>
    omega

theorem chain_input_adj (n : ℕ) (w : Word) (k : ℕ) (hk : k ≤ n) :
    (chainGraph n w).Adj (chainU n w k hk) (chainV n w k hk) := by
  let a : ChainVertex n := ⟨previousA k,
    lt_of_lt_of_le (previousA_lt_newA k) (by omega)⟩
  let b : ChainVertex n := ⟨previousB k,
    lt_of_lt_of_le (previousB_lt_newA k) (by omega)⟩
  have hab : (chainGraph n w).Adj a b := by
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    refine ⟨?_, Or.inl ?_⟩
    · intro h
      exact previous_pair_ne k (congrArg Fin.val h)
    · by_cases hk0 : k = 0
      · subst k
        exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨⟨k - 1, by omega⟩, Or.inr (Or.inl ?_)⟩
        dsimp [a, b]
        simp only [previousA, previousB, if_neg hk0]
        constructor <;> omega
  by_cases hd : k = 0 ∨ w (k - 1) = .d
  · simpa [chainU, chainV, inputU, inputV, hd, a, b] using hab
  · simpa [chainU, chainV, inputU, inputV, hd, a, b] using hab.symm

theorem chain_core_edges (n : ℕ) (w : Word) (k : Fin n) :
    (chainGraph n w).Adj (chainCoreVertex n w k 0) (chainCoreVertex n w k 2) ∧
    (chainGraph n w).Adj (chainCoreVertex n w k 2) (chainCoreVertex n w k 3) ∧
    (chainGraph n w).Adj (chainCoreVertex n w k 3) (chainCoreVertex n w k 4) ∧
    (chainGraph n w).Adj (chainCoreVertex n w k 4) (chainCoreVertex n w k 1) := by
  have hu := inputU_lt_newA w k
  have hv := inputV_lt_newA w k
  have make : ∀ i j : Fin 5, i ≠ j →
      orientedChainEdge n w (chainCoreVertex n w k i) (chainCoreVertex n w k j) →
      (chainGraph n w).Adj (chainCoreVertex n w k i) (chainCoreVertex n w k j) := by
    intro i j hij he
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h => hij (chainCoreVertex_injective n w k h), Or.inl he⟩
  refine ⟨make 0 2 (by decide) ?_, make 2 3 (by decide) ?_,
    make 3 4 (by decide) ?_, make 4 1 (by decide) ?_⟩
  · exact Or.inr ⟨k, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨k, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact Or.inr ⟨k, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact Or.inr ⟨k, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

#print axioms chainCoreVertex_injective
#print axioms chain_input_adj
#print axioms chain_core_edges

end DDT
