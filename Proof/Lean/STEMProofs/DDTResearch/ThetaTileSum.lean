-- Module STEMProofs.DDTResearch.ThetaTileSum, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.PentagonTile
import STEMProofs.DDTResearch.AugmentedPush
import STEMProofs.DDTResearch.AugmentedThetaBound

/-! Summing local pentagon dual matrices under partial graph embeddings. -/

namespace DDT

open Matrix

def tileCoordinate : Fin 5 ⊕ Unit → Fin 6
  | .inl i => i.castSucc
  | .inr _ => 5

def tileOnSum (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 5 ⊕ Unit) (Fin 5 ⊕ Unit) ℝ :=
  (tileMatrix Q R).submatrix tileCoordinate tileCoordinate

variable {V : Type*} [Fintype V] [DecidableEq V]

def placedTile (e : Fin 5 → Option V)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (V ⊕ Unit) (V ⊕ Unit) ℝ := pushMatrix (augmentedMap e) (tileOnSum Q R)

theorem placedTile_psd (e : Fin 5 → Option V)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) : (placedTile e Q R).PosSemidef :=
  push_psd _ _ ((tile_psd Q R hQ hR).submatrix tileCoordinate)

theorem placedTile_diagonal (e : Fin 5 → Option V)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (he : PartialInjective e) (v : V) :
    placedTile e Q R (.inl v) (.inl v) =
      ∑ i, if e i = some v then tileDiagonal Q R i else 0 := by
  rw [placedTile, augmented_push_diagonal _ _ he]
  simp only [tileOnSum, Matrix.submatrix_apply, tileCoordinate, tile_diagonal]

theorem placedTile_handle (e : Fin 5 → Option V)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) (v : V) :
    placedTile e Q R (.inl v) (.inr ()) =
      ∑ i, if e i = some v then tileHandle Q R i else 0 := by
  rw [placedTile, augmented_push_handle]
  simp only [tileOnSum, Matrix.submatrix_apply, tileCoordinate, tile_handle]

theorem placedTile_apex (e : Fin 5 → Option V)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    placedTile e Q R (.inr ()) (.inr ()) = Q 4 4 + R 3 3 := by
  rw [placedTile, augmented_push_apex]
  exact tile_apex Q R

theorem placedTile_supported (G : SimpleGraph V) (e : Fin 5 → Option V)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (hVA : Q 1 2 = 0) (hUB : Q 0 3 = 0) (hVB : Q 1 3 + R 0 1 = 0)
    (he : ∀ i j v w, e i = some v → e j = some w → pentagonEdge i j → G.Adj v w)
    (v w : V) (hne : v ≠ w) (hnot : ¬G.Adj v w) :
    placedTile e Q R (.inl v) (.inl w) = 0 := by
  apply augmented_push_supported _ _ pentagonEdge G.Adj _ he v w hne hnot
  intro i j hij hnot
  exact tile_supported Q R hQ hR hVA hUB hVB i j hij hnot

theorem theta_le_tile_sum {T : Type*} [Fintype T] [Nonempty V]
    (G : SimpleGraph V) (e : T → Fin 5 → Option V)
    (Q : T → Matrix (Fin 5) (Fin 5) ℝ) (R : T → Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (hinj : ∀ t, PartialInjective (e t))
    (hedge : ∀ t i j v w, e t i = some v → e t j = some w →
      pentagonEdge i j → G.Adj v w)
    (hzero : ∀ t, Q t 1 2 = 0 ∧ Q t 0 3 = 0 ∧ Q t 1 3 + R t 0 1 = 0)
    (hdiag : ∀ v, (∑ t, ∑ i, if e t i = some v then tileDiagonal (Q t) (R t) i else 0) = 1)
    (hhandle : ∀ v, (∑ t, ∑ i, if e t i = some v then tileHandle (Q t) (R t) i else 0) = 1) :
    lovaszTheta G ≤ ∑ t, (Q t 4 4 + R t 3 3) := by
  classical
  let M : Matrix (V ⊕ Unit) (V ⊕ Unit) ℝ := ∑ t, placedTile (e t) (Q t) (R t)
  have hM : M.PosSemidef := Matrix.posSemidef_sum _ (fun t _ =>
    placedTile_psd (e t) (Q t) (R t) (hQ t) (hR t))
  have hd : ∀ v, M (.inl v) (.inl v) = 1 := by
    intro v
    simpa [M, Matrix.sum_apply, placedTile_diagonal _ _ _ (hinj _)] using hdiag v
  have hh : ∀ v, M (.inl v) (.inr ()) = 1 := by
    intro v
    simpa [M, Matrix.sum_apply, placedTile_handle] using hhandle v
  have hz : ∀ v w, v ≠ w → ¬G.Adj v w → M (.inl v) (.inl w) = 0 := by
    intro v w hvw hnot
    simp only [M, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    exact placedTile_supported G (e t) (Q t) (R t) (hQ t).isHermitian (hR t).isHermitian
      (hzero t).1 (hzero t).2.1 (hzero t).2.2 (hedge t) v w hvw hnot
  have h := lovaszTheta_le_augmented_entries G M hM hd hh hz
  simpa [M, Matrix.sum_apply, placedTile_apex] using h

#print axioms theta_le_tile_sum

end DDT
