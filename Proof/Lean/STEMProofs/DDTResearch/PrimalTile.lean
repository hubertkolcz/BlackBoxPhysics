-- Module STEMProofs.DDTResearch.PrimalTile, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.PSDAppend
import STEMProofs.DDTResearch.TransferSlack

/-! A primal pentagon matrix obtained by gluing the Q and R principal blocks. -/

namespace DDT.Transfer

open Matrix

def primalQIndex (i : Fin 5) : Fin 6 := if i = 4 then 5 else ⟨i.val, by omega⟩

def primalRIndex (i : Fin 4) : Fin 6 :=
  match i.val with | 0 => 1 | 1 => 3 | 2 => 4 | _ => 5

def primalRJoin : Fin 3 ⊕ Unit → Fin 4
  | .inl i => qrRight i
  | .inr _ => 2

def primalRUnjoin (i : Fin 4) : Fin 3 ⊕ Unit :=
  if i = 0 then .inl 0 else if i = 1 then .inl 1 else if i = 2 then .inr () else .inl 2

def primalTileDecode (i : Fin 6) : Fin 5 ⊕ Unit :=
  if h : i.val < 4 then .inl ⟨i.val, by omega⟩ else
    if i = 4 then .inr () else .inl 4

theorem primal_decode_q (i : Fin 5) : primalTileDecode (primalQIndex i) = .inl i := by
  fin_cases i <;> norm_num [primalTileDecode, primalQIndex, Fin.ext_iff] <;> rfl

theorem primal_decode_r (i : Fin 4) :
    primalTileDecode (primalRIndex i) = Sum.map qrLeft id (primalRUnjoin i) := by
  fin_cases i <;> norm_num [primalTileDecode, primalRIndex, primalRUnjoin, qrLeft, Fin.ext_iff] <;> rfl

theorem primal_r_join_unjoin (i : Fin 4) : primalRJoin (primalRUnjoin i) = i := by
  fin_cases i <;> norm_num [primalRJoin, primalRUnjoin, qrRight, Fin.ext_iff] <;> rfl

theorem exists_primal_tile (S : Matrix (Fin 5) (Fin 5) ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hsep : (S.submatrix qrLeft qrLeft).PosDef)
    (hmatch : ∀ i j, S (qrLeft i) (qrLeft j) = T (qrRight i) (qrRight j)) :
    ∃ H : Matrix (Fin 6) (Fin 6) ℝ, H.PosSemidef ∧
      (∀ i j, H (primalQIndex i) (primalQIndex j) = S i j) ∧
      (∀ i j, H (primalRIndex i) (primalRIndex j) = T i j) := by
  let N := T.submatrix primalRJoin primalRJoin
  have hN : N.PosSemidef := hT.submatrix primalRJoin
  have heq : N.submatrix (Sum.inl : Fin 3 → Fin 3 ⊕ Unit) Sum.inl =
      S.submatrix qrLeft qrLeft := by
    ext i j
    exact (hmatch i j).symm
  have hC : (N.submatrix (Sum.inl : Fin 3 → Fin 3 ⊕ Unit) Sum.inl).PosDef := heq.symm ▸ hsep
  obtain ⟨P, hP, hOld, hNew⟩ := exists_psd_append S N qrLeft hS hN hC
    (fun i j => (hmatch i j).symm)
  refine ⟨P.submatrix primalTileDecode primalTileDecode, hP.submatrix primalTileDecode, ?_, ?_⟩
  · intro i j
    change P (primalTileDecode (primalQIndex i)) (primalTileDecode (primalQIndex j)) = S i j
    rw [primal_decode_q, primal_decode_q]
    exact hOld i j
  · intro i j
    change P (primalTileDecode (primalRIndex i)) (primalTileDecode (primalRIndex j)) = T i j
    rw [primal_decode_r, primal_decode_r, hNew]
    change T (primalRJoin (primalRUnjoin i)) (primalRJoin (primalRUnjoin j)) = T i j
    rw [primal_r_join_unjoin, primal_r_join_unjoin]

#print axioms exists_primal_tile

end DDT.Transfer
