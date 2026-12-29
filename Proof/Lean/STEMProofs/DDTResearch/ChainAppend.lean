-- Module STEMProofs.DDTResearch.ChainAppend, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainCoordinates
import STEMProofs.DDTResearch.PSDAppend
import Mathlib.Algebra.BigOperators.Fin

/-! One primal PSD extension step in the literal seeded-chain coordinates. -/

namespace DDT

open Matrix

abbrev AugmentedChainVertex (n : ℕ) := ChainVertex n ⊕ Unit

def chainVertexJoin (n : ℕ) : ChainVertex n ⊕ Fin 3 ≃ ChainVertex (n+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

def chainOld (n : ℕ) (v : ChainVertex n) : ChainVertex (n+1) := chainVertexJoin n (.inl v)
def chainNew (n : ℕ) (i : Fin 3) : ChainVertex (n+1) := chainVertexJoin n (.inr i)

theorem chainOld_val (n : ℕ) (v : ChainVertex n) : (chainOld n v).val = v.val := rfl
theorem chainNew_val (n : ℕ) (i : Fin 3) : (chainNew n i).val = 3*n+2+i.val := rfl

def chainAugmentJoin (n : ℕ) : AugmentedChainVertex n ⊕ Fin 3 ≃ AugmentedChainVertex (n+1) :=
  (Equiv.sumAssoc (ChainVertex n) Unit (Fin 3)).trans
    ((Equiv.sumCongr (Equiv.refl (ChainVertex n)) (Equiv.sumComm Unit (Fin 3))).trans
      ((Equiv.sumAssoc (ChainVertex n) (Fin 3) Unit).symm.trans
        (Equiv.sumCongr (chainVertexJoin n) (Equiv.refl Unit))))

def chainAugmentedOld (n : ℕ) (v : AugmentedChainVertex n) : AugmentedChainVertex (n+1) :=
  chainAugmentJoin n (.inl v)

def chainInputSeparator (n : ℕ) (w : Word) (i : Fin 3) : AugmentedChainVertex n :=
  if i = 0 then .inl (chainU n w n (by omega)) else
    if i = 1 then .inl (chainV n w n (by omega)) else .inr ()

def primalIncomingIndex (i : Fin 3) : Fin 6 := if i = 0 then 0 else if i = 1 then 1 else 5
def primalAddedIndex (i : Fin 3) : Fin 6 := ⟨i.val+2, by omega⟩

def primalTileJoin : Fin 3 ⊕ Fin 3 → Fin 6 := Sum.elim primalIncomingIndex primalAddedIndex

def primalTileSplit (i : Fin 6) : Fin 3 ⊕ Fin 3 :=
  if i = 0 then .inl 0 else if i = 1 then .inl 1 else if h5 : i = 5 then .inl 2
    else .inr ⟨i.val-2, by
      have hv : i.val ≠ 5 := by simpa [Fin.ext_iff] using h5
      omega⟩

theorem primalTileJoin_split (i : Fin 6) : primalTileJoin (primalTileSplit i) = i := by
  fin_cases i <;>
    norm_num [primalTileJoin, primalTileSplit, primalIncomingIndex, primalAddedIndex, Fin.ext_iff] <;> rfl

def chainPrimalTile (n : ℕ) (w : Word) (i : Fin 6) : AugmentedChainVertex (n+1) :=
  chainAugmentJoin n (Sum.map (chainInputSeparator n w) id (primalTileSplit i))

theorem chainAugmentedOld_vertex (n : ℕ) (v : ChainVertex n) :
    chainAugmentedOld n (.inl v) = .inl (chainOld n v) := rfl

theorem chainAugmentedOld_handle (n : ℕ) : chainAugmentedOld n (.inr ()) = .inr () := rfl

theorem chainPrimalTile_handle (n : ℕ) (w : Word) : chainPrimalTile n w 5 = .inr () := rfl

theorem chainPrimalTile_new (n : ℕ) (w : Word) (i : Fin 3) :
    chainPrimalTile n w (primalAddedIndex i) = .inl (chainNew n i) := by
  fin_cases i <;> norm_num [chainPrimalTile, primalAddedIndex, primalTileSplit, Fin.ext_iff] <;> rfl

theorem chainPrimalTile_incoming (n : ℕ) (w : Word) (i : Fin 3) :
    chainPrimalTile n w (primalIncomingIndex i) = chainAugmentedOld n (chainInputSeparator n w i) := by
  fin_cases i <;> norm_num [chainPrimalTile, primalIncomingIndex, primalTileSplit, Fin.ext_iff] <;> rfl

theorem sum_chain_extend (n : ℕ) (f : ChainVertex (n+1) → ℝ) :
    (∑ v, f v) = (∑ v : ChainVertex n, f (chainOld n v)) + ∑ i : Fin 3, f (chainNew n i) := by
  calc
    _ = ∑ z : ChainVertex n ⊕ Fin 3, f (chainVertexJoin n z) :=
      (Equiv.sum_comp (chainVertexJoin n) f).symm
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

theorem exists_chain_primal_append (n : ℕ) (w : Word)
    (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ)
    (H : Matrix (Fin 6) (Fin 6) ℝ)
    (hM : M.PosSemidef) (hH : H.PosSemidef)
    (hsep : (H.submatrix primalIncomingIndex primalIncomingIndex).PosDef)
    (hmatch : ∀ i j, H (primalIncomingIndex i) (primalIncomingIndex j) =
      M (chainInputSeparator n w i) (chainInputSeparator n w j)) :
    ∃ P : Matrix (AugmentedChainVertex (n+1)) (AugmentedChainVertex (n+1)) ℝ,
      P.PosSemidef ∧
      (∀ i j, P (chainAugmentedOld n i) (chainAugmentedOld n j) = M i j) ∧
      (∀ i j, P (chainPrimalTile n w i) (chainPrimalTile n w j) = H i j) := by
  let N := H.submatrix primalTileJoin primalTileJoin
  have hN : N.PosSemidef := hH.submatrix primalTileJoin
  have hC : (N.submatrix (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) Sum.inl).PosDef := hsep
  obtain ⟨B, hB, hOld, hNew⟩ := exists_psd_append M N (chainInputSeparator n w)
    hM hN hC hmatch
  let e := (chainAugmentJoin n).symm
  refine ⟨B.submatrix e e, hB.submatrix e, ?_, ?_⟩
  · intro i j
    change B (e (chainAugmentedOld n i)) (e (chainAugmentedOld n j)) = M i j
    simpa only [e, chainAugmentedOld, Equiv.symm_apply_apply] using hOld i j
  · intro i j
    change B (e (chainPrimalTile n w i)) (e (chainPrimalTile n w j)) = H i j
    simp only [e, chainPrimalTile, Equiv.symm_apply_apply, hNew]
    change H (primalTileJoin (primalTileSplit i)) (primalTileJoin (primalTileSplit j)) = H i j
    rw [primalTileJoin_split, primalTileJoin_split]

#print axioms sum_chain_extend
#print axioms exists_chain_primal_append

end DDT
