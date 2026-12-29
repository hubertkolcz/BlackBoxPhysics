-- Module STEMProofs.DDTResearch.KernelSubmatrix, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.KernelPSD

/-! Reindexed kernel criterion for positive semidefiniteness. -/

namespace DDT

open Matrix

variable {a b n : Type*} [Fintype a] [Fintype b] [Fintype n]
  [DecidableEq a] [DecidableEq b]

theorem kernel_submatrix_psd (M : Matrix n n ℝ) (K : Matrix n a ℝ)
    (e : (a ⊕ b) ≃ n) (hM : Mᵀ = M) (hK : M * K = 0)
    (hD : (M.submatrix (fun i => e (.inr i)) (fun j => e (.inr j))).PosSemidef)
    (hU : IsUnit (K.submatrix (fun i => e (.inl i)) id).det) :
    M.PosSemidef := by
  let A := M.submatrix (fun i => e (.inl i)) (fun j => e (.inl j))
  let B := M.submatrix (fun i => e (.inl i)) (fun j => e (.inr j))
  let D := M.submatrix (fun i => e (.inr i)) (fun j => e (.inr j))
  let U := K.submatrix (fun i => e (.inl i)) id
  let L := K.submatrix (fun i => e (.inr i)) id
  have hs (i j : n) : M j i = M i j := congrFun (congrFun hM i) j
  have hblocks : fromBlocks A B Bᵀ D = M.submatrix e e := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hs _ _
    · rfl
  have hfactor : fromRows U L = K.submatrix e id := by
    ext (i | i) j <;> rfl
  have hz : fromBlocks A B Bᵀ D * fromRows U L = 0 := by
    rw [hblocks, hfactor, Matrix.submatrix_mul_equiv, hK]
    rfl
  have ht : A * U + B * L = 0 := by
    ext i j
    have h := congrFun (congrFun hz (.inl i)) j
    simpa [Matrix.fromBlocks_mul_fromRows] using h
  have hb : Bᵀ * U + D * L = 0 := by
    ext i j
    have h := congrFun (congrFun hz (.inr i)) j
    simpa [Matrix.fromBlocks_mul_fromRows] using h
  have hp := kernel_pivot_psd A B D U L hD hU hb ht
  rw [hblocks] at hp
  have hf := hp.submatrix e.symm
  convert hf using 1
  ext i j
  simp [Matrix.submatrix]

#print axioms kernel_submatrix_psd

end DDT
