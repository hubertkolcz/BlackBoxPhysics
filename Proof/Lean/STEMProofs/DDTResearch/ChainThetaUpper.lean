-- Module STEMProofs.DDTResearch.ChainThetaUpper, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainTileMaps
import STEMProofs.DDTResearch.ChainVertexMass
import STEMProofs.DDTResearch.ThetaTileSum

/-! The upper theta assembly for every literal seeded chain, including both buffers. -/

namespace DDT

open Matrix

def chainTileData {B : Type*} (n : ℕ) (seed : B) (f : ℕ → B) : ChainTileIndex n → B
  | .inl _ => seed
  | .inr (.inl k) => f k
  | .inr (.inr _) => f n

def VertexMassCompatible (w : Word) (seed : Fin 5 → ℝ) (f : ℕ → Fin 5 → ℝ) : Prop :=
  seed 2 + f 0 0 = 1 ∧ seed 3 + f 0 1 = 1 ∧
  (∀ k, f k 2 + (if w k = .d then f (k + 1) 0 else f (k + 1) 1) = 1) ∧
  (∀ k, f k 3 + (if w k = .d then f (k + 1) 1 else f (k + 1) 0) = 1) ∧
  (∀ k, f k 4 = 1)

theorem chainTile_weight_sum (n : ℕ) (w : Word) (seed : Fin 5 → ℝ)
    (f : ℕ → Fin 5 → ℝ) (v : ChainVertex n) :
    (∑ t, placedWeight (chainTileMap n w t) (chainTileData n seed f t) v) =
      coveredVertexMass n w (fun k => f k 0) (fun k => f k 1)
        (fun k => f k 2) (fun k => f k 3) (fun k => f k 4) (seed 2) (seed 3) v := by
  have hcore : (∑ k : Fin n, placedWeight (coreMap n w k) (f k) v) =
      ∑ k ∈ Finset.range n, coreVertexMass w (fun k => f k 0) (fun k => f k 1)
        (fun k => f k 2) (fun k => f k 3) (fun k => f k 4) k v := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [coreMap_weight]
    simp only [coreVertexMass, inputMass, pairMass_succ, pointMass]
    ring
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, chainTileMap, chainTileData]
  rw [hcore, seedMap_weight, tailMap_weight]
  simp only [coveredVertexMass, pairMass, previousA, previousB, inputMass, pointMass,
    ite_true]
  ring

theorem chainTile_mass_one (n : ℕ) (w : Word) (seed : Fin 5 → ℝ)
    (f : ℕ → Fin 5 → ℝ) (h : VertexMassCompatible w seed f) (v : ChainVertex n) :
    (∑ t, placedWeight (chainTileMap n w t) (chainTileData n seed f t) v) = 1 := by
  rw [chainTile_weight_sum]
  exact covered_mass_one n w _ _ _ _ _ (seed 2) (seed 3)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 v

theorem chain_theta_upper (n : ℕ) (w : Word)
    (Qseed : Matrix (Fin 5) (Fin 5) ℝ) (Rseed : Matrix (Fin 4) (Fin 4) ℝ)
    (Q : ℕ → Matrix (Fin 5) (Fin 5) ℝ) (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hQseed : Qseed.PosSemidef) (hRseed : Rseed.PosSemidef)
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosSemidef)
    (hzeroSeed : Qseed 1 2 = 0 ∧ Qseed 0 3 = 0 ∧ Qseed 1 3 + Rseed 0 1 = 0)
    (hzero : ∀ k, Q k 1 2 = 0 ∧ Q k 0 3 = 0 ∧ Q k 1 3 + R k 0 1 = 0)
    (hdiag : VertexMassCompatible w (tileDiagonal Qseed Rseed)
      (fun k => tileDiagonal (Q k) (R k)))
    (hhandle : VertexMassCompatible w (tileHandle Qseed Rseed)
      (fun k => tileHandle (Q k) (R k))) :
    lovaszTheta (chainGraph n w) ≤ Qseed 4 4 + Rseed 3 3 +
      (∑ k ∈ Finset.range n, (Q k 4 4 + R k 3 3)) + (Q n 4 4 + R n 3 3) := by
  let qt := chainTileData n Qseed Q
  let rt := chainTileData n Rseed R
  have hqt : ∀ t, (qt t).PosSemidef := by
    intro t
    rcases t with u | (k | u)
    · exact hQseed
    · exact hQ k
    · exact hQ n
  have hrt : ∀ t, (rt t).PosSemidef := by
    intro t
    rcases t with u | (k | u)
    · exact hRseed
    · exact hR k
    · exact hR n
  have hzt : ∀ t, qt t 1 2 = 0 ∧ qt t 0 3 = 0 ∧ qt t 1 3 + rt t 0 1 = 0 := by
    intro t
    rcases t with u | (k | u)
    · exact hzeroSeed
    · exact hzero k
    · exact hzero n
  have hddata : ∀ t, tileDiagonal (qt t) (rt t) =
      chainTileData n (tileDiagonal Qseed Rseed) (fun k => tileDiagonal (Q k) (R k)) t := by
    intro t
    rcases t with u | (k | u) <;> rfl
  have hhdata : ∀ t, tileHandle (qt t) (rt t) =
      chainTileData n (tileHandle Qseed Rseed) (fun k => tileHandle (Q k) (R k)) t := by
    intro t
    rcases t with u | (k | u) <;> rfl
  have ht := theta_le_tile_sum (chainGraph n w) (chainTileMap n w) qt rt hqt hrt
    (chainTileMap_injective n w) (chainTileMap_edge n w) hzt
    (by
      intro v
      simp_rw [hddata]
      exact chainTile_mass_one n w _ _ hdiag v)
    (by
      intro v
      simp_rw [hhdata]
      exact chainTile_mass_one n w _ _ hhandle v)
  have hsum := Fin.sum_univ_eq_sum_range (fun k => Q k 4 4 + R k 3 3) n
  simpa [qt, rt, chainTileData, Fintype.sum_sum_type, hsum, add_assoc] using ht

#print axioms chainTile_mass_one
#print axioms chain_theta_upper

end DDT
