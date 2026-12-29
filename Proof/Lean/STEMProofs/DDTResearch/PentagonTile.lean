-- Module STEMProofs.DDTResearch.PentagonTile, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! One PSD dual tile in coordinates (U,V,A,B,X,P). -/

namespace DDT

open Matrix

def qEmbedding : Matrix (Fin 6) (Fin 5) ℝ :=
  ![![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0],
    ![0,0,0,1,0], ![0,0,0,0,0], ![0,0,0,0,1]]

def rEmbedding : Matrix (Fin 6) (Fin 4) ℝ :=
  ![![0,0,0,0], ![1,0,0,0], ![0,0,0,0],
    ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]

def tileMatrix (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  qEmbedding * Q * qEmbeddingᵀ + rEmbedding * R * rEmbeddingᵀ

def tileDiagonal (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    Fin 5 → ℝ := ![Q 0 0, Q 1 1 + R 0 0, Q 2 2, Q 3 3 + R 1 1, R 2 2]

def tileHandle (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    Fin 5 → ℝ := ![Q 0 4, Q 1 4 + R 0 3, Q 2 4, Q 3 4 + R 1 3, R 2 3]

def pentagonEdge (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
  (i = 4 ∧ j = 1) ∨ (i = 1 ∧ j = 4)

theorem tile_psd (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) : (tileMatrix Q R).PosSemidef := by
  have hq := hQ.mul_mul_conjTranspose_same qEmbedding
  have hr := hR.mul_mul_conjTranspose_same rEmbedding
  simpa only [tileMatrix, conjTranspose_eq_transpose_of_trivial] using hq.add hr

theorem tile_entry (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    tileMatrix Q R =
      ![![Q 0 0, Q 0 1, Q 0 2, Q 0 3, 0, Q 0 4],
        ![Q 1 0, Q 1 1 + R 0 0, Q 1 2, Q 1 3 + R 0 1, R 0 2, Q 1 4 + R 0 3],
        ![Q 2 0, Q 2 1, Q 2 2, Q 2 3, 0, Q 2 4],
        ![Q 3 0, Q 3 1 + R 1 0, Q 3 2, Q 3 3 + R 1 1, R 1 2, Q 3 4 + R 1 3],
        ![0, R 2 0, 0, R 2 1, R 2 2, R 2 3],
        ![Q 4 0, Q 4 1 + R 3 0, Q 4 2, Q 4 3 + R 3 1, R 3 2, Q 4 4 + R 3 3]] := by
  ext i j
  simp only [tileMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [qEmbedding, rEmbedding, Fin.sum_univ_succ] <;> rfl

theorem tile_diagonal (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 5) : tileMatrix Q R i.castSucc i.castSucc = tileDiagonal Q R i := by
  rw [tile_entry]
  fin_cases i <;> norm_num [tileDiagonal, Fin.castSucc, Fin.castAdd, Fin.castLE]

theorem tile_handle (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 5) : tileMatrix Q R i.castSucc 5 = tileHandle Q R i := by
  rw [tile_entry]
  fin_cases i <;> norm_num [tileHandle, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> rfl

theorem tile_apex (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    tileMatrix Q R 5 5 = Q 4 4 + R 3 3 := by
  rw [tile_entry]
  rfl

theorem tile_supported (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (hVA : Q 1 2 = 0) (hUB : Q 0 3 = 0) (hVB : Q 1 3 + R 0 1 = 0)
    (i j : Fin 5) (hne : i ≠ j) (hnot : ¬pentagonEdge i j) :
    tileMatrix Q R i.castSucc j.castSucc = 0 := by
  have hq : ∀ i j, Q j i = Q i j := fun i j => by simpa using hQ.apply i j
  have hr : ∀ i j, R j i = R i j := fun i j => by simpa using hR.apply i j
  have hAV : Q 2 1 = 0 := by rw [hq 1 2, hVA]
  have hBU : Q 3 0 = 0 := by rw [hq 0 3, hUB]
  have hBV : Q 3 1 + R 1 0 = 0 := by rw [hq 1 3, hr 0 1, hVB]
  rw [tile_entry]
  clear hq hr hQ hR
  fin_cases i <;> fin_cases j <;>
    simp_all [pentagonEdge, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.ext_iff]

#print axioms tile_psd
#print axioms tile_supported

end DDT
