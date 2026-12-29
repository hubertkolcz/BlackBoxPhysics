-- Module STEMProofs.DDTResearch.TransferUpper, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.TransferRoot
import STEMProofs.DDTResearch.ChainThetaUpper

/-! Direct finite upper bound for ddt, with the required swapped seed buffer. -/

namespace DDT.Transfer

open Matrix

private theorem letter_t_ne_d : Alpha.Letter.t ≠ Alpha.Letter.d := by decide

def seedEmbedding : Matrix (Fin 5) (Fin 6) ℝ :=
  ![![0,0,0,0,0,0], ![0,0,0,0,0,0], ![0,0,0,1,0,0],
    ![0,0,1,0,0,0], ![0,0,0,0,0,1]]

def seedBlock (M : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  seedEmbedding * M * seedEmbeddingᵀ

theorem seedBlock_psd (M : Matrix (Fin 6) (Fin 6) ℝ) (hM : M.PosSemidef) :
    (seedBlock M).PosSemidef := by
  simpa only [seedBlock, conjTranspose_eq_transpose_of_trivial] using
    hM.mul_mul_conjTranspose_same seedEmbedding

theorem seedBlock_entry (M : Matrix (Fin 6) (Fin 6) ℝ) : seedBlock M =
    ![![0,0,0,0,0], ![0,0,0,0,0], ![0,0,M 3 3,M 3 2,M 3 5],
      ![0,0,M 2 3,M 2 2,M 2 5], ![0,0,M 5 3,M 5 2,M 5 5]] := by
  ext i j
  simp only [seedBlock, Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [seedEmbedding, Fin.sum_univ_succ] <;> rfl

def periodicSeed (x : Point) : Matrix (Fin 5) (Fin 5) ℝ :=
  seedBlock (tileMatrix (Q x 2) (R x 2))

theorem periodicSeed_psd (x : Point) : (periodicSeed x).PosSemidef :=
  seedBlock_psd _ (tile_psd _ _ (Q_psd x 2) (R_psd x 2))

theorem periodicSeed_zero (x : Point) :
    periodicSeed x 1 2 = 0 ∧ periodicSeed x 0 3 = 0 ∧ periodicSeed x 1 3 = 0 := by
  rw [periodicSeed, seedBlock_entry]
  exact ⟨rfl, rfl, rfl⟩

theorem periodicSeed_apex (x : Point) : periodicSeed x 4 4 = Q x 2 4 4 + R x 2 3 3 := by
  rw [periodicSeed, seedBlock_entry]
  exact tile_apex _ _

theorem periodicSeed_diagonal (x : Point) :
    tileDiagonal (periodicSeed x) 0 = ![0, 0, Q x 2 3 3 + R x 2 1 1, Q x 2 2 2, 0] := by
  rw [periodicSeed, seedBlock_entry, tile_entry]
  ext i
  fin_cases i <;> simp [tileDiagonal]

theorem periodicSeed_handle (x : Point) :
    tileHandle (periodicSeed x) 0 = ![0, 0, Q x 2 3 4 + R x 2 1 3, Q x 2 2 4, 0] := by
  rw [periodicSeed, seedBlock_entry, tile_entry]
  ext i
  fin_cases i <;> simp [tileHandle]

theorem phase_diagonal_A (x : Point) (hx : ∀ k j, constraint x k j = 0) (k : Fin 3) :
    tileDiagonal (Q x k) (R x k) 2 +
      (if Alpha.phaseLetter k = .d then tileDiagonal (Q x (next k)) (R x (next k)) 0
      else tileDiagonal (Q x (next k)) (R x (next k)) 1) = 1 := by
  have h := hx k 5
  fin_cases k <;> norm_num [constraint, targetA, next, Alpha.phaseLetter, tileDiagonal,
    Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, letter_t_ne_d] at h ⊢ <;> linarith

theorem phase_diagonal_B (x : Point) (hx : ∀ k j, constraint x k j = 0) (k : Fin 3) :
    tileDiagonal (Q x k) (R x k) 3 +
      (if Alpha.phaseLetter k = .d then tileDiagonal (Q x (next k)) (R x (next k)) 1
      else tileDiagonal (Q x (next k)) (R x (next k)) 0) = 1 := by
  have h := hx k 6
  fin_cases k <;> norm_num [constraint, targetB, next, Alpha.phaseLetter, tileDiagonal,
    Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, letter_t_ne_d] at h ⊢ <;> linarith

theorem phase_handle_A (x : Point) (hx : ∀ k j, constraint x k j = 0) (k : Fin 3) :
    tileHandle (Q x k) (R x k) 2 +
      (if Alpha.phaseLetter k = .d then tileHandle (Q x (next k)) (R x (next k)) 0
      else tileHandle (Q x (next k)) (R x (next k)) 1) = 1 := by
  have h := hx k 7
  fin_cases k <;> norm_num [constraint, targetA, next, Alpha.phaseLetter, tileHandle,
    Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, letter_t_ne_d] at h ⊢ <;> linarith

theorem phase_handle_B (x : Point) (hx : ∀ k j, constraint x k j = 0) (k : Fin 3) :
    tileHandle (Q x k) (R x k) 3 +
      (if Alpha.phaseLetter k = .d then tileHandle (Q x (next k)) (R x (next k)) 1
      else tileHandle (Q x (next k)) (R x (next k)) 0) = 1 := by
  have h := hx k 8
  fin_cases k <;> norm_num [constraint, targetB, next, Alpha.phaseLetter, tileHandle,
    Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, letter_t_ne_d] at h ⊢ <;> linarith

theorem phase_next (k : Nat) : next (chainPhase k) = chainPhase (k+1) := chainPhase_next k

theorem periodic_diagonal_compatible (x : Point) (hx : ∀ k j, constraint x k j = 0) :
    VertexMassCompatible ddtWord (tileDiagonal (periodicSeed x) 0)
      (fun k => tileDiagonal (Q x (chainPhase k)) (R x (chainPhase k))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [periodicSeed_diagonal]
    have h := hx 2 6
    norm_num [constraint, targetB, next, chainPhase, tileDiagonal, Matrix.cons_val_two] at h ⊢
    linarith
  · rw [periodicSeed_diagonal]
    have h := hx 2 5
    norm_num [constraint, targetA, next, chainPhase, tileDiagonal, Matrix.cons_val_three] at h ⊢
    linarith
  · intro k
    dsimp only
    rw [← phase_next, ← chainPhase_letter]
    exact phase_diagonal_A x hx (chainPhase k)
  · intro k
    dsimp only
    rw [← phase_next, ← chainPhase_letter]
    exact phase_diagonal_B x hx (chainPhase k)
  · intro k
    exact sub_eq_zero.mp (hx (chainPhase k) 0)

theorem periodic_handle_compatible (x : Point) (hx : ∀ k j, constraint x k j = 0) :
    VertexMassCompatible ddtWord (tileHandle (periodicSeed x) 0)
      (fun k => tileHandle (Q x (chainPhase k)) (R x (chainPhase k))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [periodicSeed_handle]
    have h := hx 2 8
    norm_num [constraint, targetB, next, chainPhase, tileHandle, Matrix.cons_val_two] at h ⊢
    linarith
  · rw [periodicSeed_handle]
    have h := hx 2 7
    norm_num [constraint, targetA, next, chainPhase, tileHandle, Matrix.cons_val_three] at h ⊢
    linarith
  · intro k
    dsimp only
    rw [← phase_next, ← chainPhase_letter]
    exact phase_handle_A x hx (chainPhase k)
  · intro k
    dsimp only
    rw [← phase_next, ← chainPhase_letter]
    exact phase_handle_B x hx (chainPhase k)
  · intro k
    exact sub_eq_zero.mp (hx (chainPhase k) 1)

theorem transfer_theta_upper (x : Point) (hx : ∀ k j, constraint x k j = 0) (n : Nat) :
    lovaszTheta (chainGraph n ddtWord) ≤ Q x 2 4 4 + R x 2 3 3 +
      (∑ k ∈ Finset.range n, (Q x (chainPhase k) 4 4 + R x (chainPhase k) 3 3)) +
      (Q x (chainPhase n) 4 4 + R x (chainPhase n) 3 3) := by
  have hz := periodicSeed_zero x
  have hs : periodicSeed x 1 2 = 0 ∧ periodicSeed x 0 3 = 0 ∧
      periodicSeed x 1 3 + (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 = 0 := by
    simpa using hz
  have ht := chain_theta_upper n ddtWord (periodicSeed x) 0
    (fun k => Q x (chainPhase k)) (fun k => R x (chainPhase k))
    (periodicSeed_psd x) Matrix.PosSemidef.zero (fun k => Q_psd x (chainPhase k))
    (fun k => R_psd x (chainPhase k)) hs
    (fun k => ⟨hx (chainPhase k) 2, hx (chainPhase k) 3, hx (chainPhase k) 4⟩)
    (periodic_diagonal_compatible x hx) (periodic_handle_compatible x hx)
  simpa only [periodicSeed_apex, Matrix.zero_apply, add_zero] using ht

theorem ddt_theta_upper (n : Nat) :
    lovaszTheta (chainGraph n ddtWord) ≤ Q isolatedRoot 2 4 4 + R isolatedRoot 2 3 3 +
      (∑ k ∈ Finset.range n, (Q isolatedRoot (chainPhase k) 4 4 + R isolatedRoot (chainPhase k) 3 3)) +
      (Q isolatedRoot (chainPhase n) 4 4 + R isolatedRoot (chainPhase n) 3 3) :=
  transfer_theta_upper isolatedRoot isolatedRoot_feasible n

#print axioms transfer_theta_upper
#print axioms ddt_theta_upper

end DDT.Transfer
