-- Module STEMProofs.DDTResearch.ChainTileMaps, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainCoordinates
import STEMProofs.DDTResearch.PentagonTile
import STEMProofs.DDTResearch.PartialMatrixPush

/-! Partial graph embeddings for interior pentagons and both boundary buffers. -/

namespace DDT

open Matrix

def seedMap (n : ℕ) (i : Fin 5) : Option (ChainVertex n) :=
  if i = 2 then some ⟨0, by omega⟩ else if i = 3 then some ⟨1, by omega⟩ else none

def tailMap (n : ℕ) (w : Word) (i : Fin 5) : Option (ChainVertex n) :=
  if i = 0 then some (chainU n w n le_rfl) else
  if i = 1 then some (chainV n w n le_rfl) else none

def coreMap (n : ℕ) (w : Word) (k : Fin n) : Fin 5 → Option (ChainVertex n) :=
  fun i => some (chainCoreVertex n w k i)

abbrev ChainTileIndex (n : ℕ) := Unit ⊕ (Fin n ⊕ Unit)

def chainTileMap (n : ℕ) (w : Word) : ChainTileIndex n → Fin 5 → Option (ChainVertex n)
  | .inl _ => seedMap n
  | .inr (.inl k) => coreMap n w k
  | .inr (.inr _) => tailMap n w

theorem seedMap_injective (n : ℕ) : PartialInjective (seedMap n) := by
  intro i j v hi hj
  fin_cases i <;> fin_cases j <;> simp [seedMap, Fin.ext_iff] at hi hj ⊢ <;> omega

theorem tailMap_injective (n : ℕ) (w : Word) : PartialInjective (tailMap n w) := by
  intro i j v hi hj
  have huv := input_pair_ne w n
  fin_cases i <;> fin_cases j <;>
    simp_all [tailMap, chainU, chainV, Fin.ext_iff]

theorem coreMap_injective (n : ℕ) (w : Word) (k : Fin n) :
    PartialInjective (coreMap n w k) := by
  intro i j v hi hj
  apply chainCoreVertex_injective n w k
  exact Option.some.inj (hi.trans hj.symm)

theorem chainTileMap_injective (n : ℕ) (w : Word) (t : ChainTileIndex n) :
    PartialInjective (chainTileMap n w t) := by
  cases t with
  | inl u => exact seedMap_injective n
  | inr t =>
    cases t with
    | inl k => exact coreMap_injective n w k
    | inr u => exact tailMap_injective n w

theorem chainCoreVertex_edge (n : ℕ) (w : Word) (k : Fin n) (i j : Fin 5)
    (h : pentagonEdge i j) :
    (chainGraph n w).Adj (chainCoreVertex n w k i) (chainCoreVertex n w k j) := by
  have huv := chain_input_adj n w k (Nat.le_of_lt k.isLt)
  have hnew := chain_core_edges n w k
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv
  · exact huv.symm
  · exact hnew.1
  · exact hnew.1.symm
  · exact hnew.2.1
  · exact hnew.2.1.symm
  · exact hnew.2.2.1
  · exact hnew.2.2.1.symm
  · exact hnew.2.2.2
  · exact hnew.2.2.2.symm

theorem seedMap_edge (n : ℕ) (w : Word) (i j : Fin 5) (v z : ChainVertex n)
    (hi : seedMap n i = some v) (hj : seedMap n j = some z)
    (hedge : pentagonEdge i j) : (chainGraph n w).Adj v z := by
  have hseed : (chainGraph n w).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp [Fin.ext_iff], Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp [seedMap] at hi hj
  all_goals subst v; subst z
  all_goals first | exact hseed | exact hseed.symm

theorem tailMap_edge (n : ℕ) (w : Word) (i j : Fin 5) (v z : ChainVertex n)
    (hi : tailMap n w i = some v) (hj : tailMap n w j = some z)
    (hedge : pentagonEdge i j) : (chainGraph n w).Adj v z := by
  have huv := chain_input_adj n w n le_rfl
  rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp [tailMap] at hi hj
  all_goals subst v; subst z
  all_goals first | exact huv | exact huv.symm

theorem chainTileMap_edge (n : ℕ) (w : Word) (t : ChainTileIndex n)
    (i j : Fin 5) (v z : ChainVertex n)
    (hi : chainTileMap n w t i = some v) (hj : chainTileMap n w t j = some z)
    (hedge : pentagonEdge i j) : (chainGraph n w).Adj v z := by
  cases t with
  | inl u => exact seedMap_edge n w i j v z hi hj hedge
  | inr t =>
    cases t with
    | inr u => exact tailMap_edge n w i j v z hi hj hedge
    | inl k =>
      have hiv : chainCoreVertex n w k i = v := Option.some.inj hi
      have hjz : chainCoreVertex n w k j = z := Option.some.inj hj
      rw [← hiv, ← hjz]
      exact chainCoreVertex_edge n w k i j hedge

def placedWeight (e : Fin 5 → Option (ChainVertex n)) (f : Fin 5 → ℝ)
    (v : ChainVertex n) : ℝ := ∑ i, if e i = some v then f i else 0

theorem seedMap_weight (n : ℕ) (f : Fin 5 → ℝ) (v : ChainVertex n) :
    placedWeight (seedMap n) f v =
      (if 0 = v.val then f 2 else 0) + (if 1 = v.val then f 3 else 0) := by
  have he : seedMap n = ![none, none, some ⟨0, by omega⟩, some ⟨1, by omega⟩, none] := by
    funext i
    fin_cases i <;> rfl
  rw [placedWeight, he]
  simp [Fin.sum_univ_succ, Fin.ext_iff]

theorem tailMap_weight (n : ℕ) (w : Word) (f : Fin 5 → ℝ) (v : ChainVertex n) :
    placedWeight (tailMap n w) f v =
      (if inputU w n = v.val then f 0 else 0) + (if inputV w n = v.val then f 1 else 0) := by
  have he : tailMap n w = ![some (chainU n w n le_rfl),
      some (chainV n w n le_rfl), none, none, none] := by
    funext i
    fin_cases i <;> rfl
  rw [placedWeight, he]
  simp [chainU, chainV, Fin.sum_univ_succ, Fin.ext_iff]

theorem coreMap_weight (n : ℕ) (w : Word) (k : Fin n) (f : Fin 5 → ℝ) (v : ChainVertex n) :
    placedWeight (coreMap n w k) f v =
      (if inputU w k = v.val then f 0 else 0) + (if inputV w k = v.val then f 1 else 0) +
      (if 3 * k.val + 2 = v.val then f 2 else 0) +
      (if 3 * k.val + 3 = v.val then f 3 else 0) +
      (if 3 * k.val + 4 = v.val then f 4 else 0) := by
  simp only [placedWeight, coreMap, Fin.sum_univ_succ]
  norm_num [chainCoreVertex, chainU, chainV, chainA, chainB, chainX, Fin.ext_iff]
  simp only [add_assoc] <;> rfl

#print axioms chainTileMap_injective
#print axioms chainTileMap_edge
#print axioms coreMap_weight

end DDT
