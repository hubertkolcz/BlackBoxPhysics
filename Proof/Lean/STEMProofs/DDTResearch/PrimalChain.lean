-- Module STEMProofs.DDTResearch.PrimalChain, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainAppend
import STEMProofs.DDTResearch.ThetaFinite

/-! Primal witnesses on every finite literal chain, including both seed vertices. -/

namespace DDT

open Matrix Alpha

def primalOutgoingIndex (letter : Letter) (i : Fin 3) : Fin 6 :=
  if i = 0 then (if letter = .d then 2 else 3) else
    if i = 1 then (if letter = .d then 3 else 2) else 5

def PrimalTileEdges (H : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  H 0 1 = 0 ∧ H 0 2 = 0 ∧ H 2 3 = 0 ∧ H 3 4 = 0 ∧ H 4 1 = 0

def LocalPrimalEdges (n : Nat) (w : Word)
    (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ) (k : Fin n) : Prop :=
  M (.inl (chainU n w k (Nat.le_of_lt k.isLt))) (.inl (chainA n k)) = 0 ∧
  M (.inl (chainA n k)) (.inl (chainB n k)) = 0 ∧
  M (.inl (chainB n k)) (.inl (chainX n k)) = 0 ∧
  M (.inl (chainX n k)) (.inl (chainV n w k (Nat.le_of_lt k.isLt))) = 0

def PrimalChainZeros (n : Nat) (w : Word)
    (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ) : Prop :=
  M (.inl 0) (.inl 1) = 0 ∧ ∀ k : Fin n, LocalPrimalEdges n w M k

noncomputable def primalChainObjective (n : Nat)
    (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ) : ℝ :=
  -(∑ v : ChainVertex n, M (.inl v) (.inl v)) -
    2 * ∑ v : ChainVertex n, M (.inl v) (.inr ())

noncomputable def primalTileCost (H : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  -H 2 2 - H 3 3 - H 4 4 - 2 * (H 2 5 + H 3 5 + H 4 5)

def primalSeedMap : AugmentedChainVertex 0 → Fin 6
  | .inl v => ⟨v.val, by have hv := v.isLt; dsimp [ChainVertex] at hv; omega⟩
  | .inr _ => 5

noncomputable def primalSeed (H : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix (AugmentedChainVertex 0) (AugmentedChainVertex 0) ℝ :=
  H.submatrix primalSeedMap primalSeedMap

theorem next_separator_is_outgoing (n : Nat) (w : Word) (i : Fin 3) :
    chainInputSeparator (n+1) w i = chainPrimalTile n w (primalOutgoingIndex (w n) i) := by
  fin_cases i
  · by_cases hd : w n = .d
    · change Sum.inl (chainU (n+1) w (n+1) (by omega)) =
        chainPrimalTile n w (if w n = .d then 2 else 3)
      rw [if_pos hd, show (2 : Fin 6) = primalAddedIndex 0 from rfl, chainPrimalTile_new]
      congr 1
      apply Fin.ext
      simp [chainU, chainNew_val, inputU_succ, hd]
    · change Sum.inl (chainU (n+1) w (n+1) (by omega)) =
        chainPrimalTile n w (if w n = .d then 2 else 3)
      rw [if_neg hd, show (3 : Fin 6) = primalAddedIndex 1 from rfl, chainPrimalTile_new]
      congr 1
      apply Fin.ext
      simp [chainU, chainNew_val, inputU_succ, hd]
  · by_cases hd : w n = .d
    · change Sum.inl (chainV (n+1) w (n+1) (by omega)) =
        chainPrimalTile n w (if w n = .d then 3 else 2)
      rw [if_pos hd, show (3 : Fin 6) = primalAddedIndex 1 from rfl, chainPrimalTile_new]
      congr 1
      apply Fin.ext
      simp [chainV, chainNew_val, inputV_succ, hd]
    · change Sum.inl (chainV (n+1) w (n+1) (by omega)) =
        chainPrimalTile n w (if w n = .d then 3 else 2)
      rw [if_neg hd, show (2 : Fin 6) = primalAddedIndex 0 from rfl, chainPrimalTile_new]
      congr 1
      apply Fin.ext
      simp [chainV, chainNew_val, inputV_succ, hd]
  · rfl

theorem primalChainZeros_append (n : Nat) (w : Word)
    (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ)
    (P : Matrix (AugmentedChainVertex (n+1)) (AugmentedChainVertex (n+1)) ℝ)
    (H : Matrix (Fin 6) (Fin 6) ℝ)
    (hOld : ∀ i j, P (chainAugmentedOld n i) (chainAugmentedOld n j) = M i j)
    (hNew : ∀ i j, P (chainPrimalTile n w i) (chainPrimalTile n w j) = H i j)
    (hM : PrimalChainZeros n w M) (hH : PrimalTileEdges H) : PrimalChainZeros (n+1) w P := by
  constructor
  · have h := hM.1
    rw [← hOld] at h
    exact h
  · intro k
    by_cases hk : k.val < n
    · have h := hM.2 ⟨k.val, hk⟩
      dsimp only [LocalPrimalEdges] at h ⊢
      simp only [← hOld] at h
      exact h
    · have he : k = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        change k.val = n
        have hl := k.isLt
        omega
      subst k
      have h := hH.2
      simp only [← hNew] at h
      exact h

theorem primalChainZeros_graph (n : Nat) (w : Word)
    (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ)
    (hM : M.PosSemidef) (hz : PrimalChainZeros n w M) :
    ∀ i j, (chainGraph n w).Adj i j → M (.inl i) (.inl j) = 0 := by
  have hor : ∀ i j, orientedChainEdge n w i j → M (.inl i) (.inl j) = 0 := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨k, h | h | h | h⟩
    · have hi' : i = 0 := Fin.ext hi
      have hj' : j = 1 := Fin.ext hj
      subst i
      subst j
      exact hz.1
    · have hi : i = chainU n w k (Nat.le_of_lt k.isLt) := Fin.ext h.1
      have hj : j = chainA n k := Fin.ext h.2
      rw [hi, hj]
      exact (hz.2 k).1
    · have hi : i = chainA n k := Fin.ext h.1
      have hj : j = chainB n k := Fin.ext h.2
      rw [hi, hj]
      exact (hz.2 k).2.1
    · have hi : i = chainB n k := Fin.ext h.1
      have hj : j = chainX n k := Fin.ext h.2
      rw [hi, hj]
      exact (hz.2 k).2.2.1
    · have hi : i = chainX n k := Fin.ext h.1
      have hj : j = chainV n w k (Nat.le_of_lt k.isLt) := Fin.ext h.2
      rw [hi, hj]
      exact (hz.2 k).2.2.2
  intro i j hij
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp hij).2 with h | h
  · exact hor i j h
  · have hs : M (.inl j) (.inl i) = M (.inl i) (.inl j) := by
      simpa using hM.isHermitian.apply (.inl i) (.inl j)
    rw [← hs]
    exact hor j i h

theorem primalChainObjective_append (n : Nat) (w : Word)
    (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ)
    (P : Matrix (AugmentedChainVertex (n+1)) (AugmentedChainVertex (n+1)) ℝ)
    (H : Matrix (Fin 6) (Fin 6) ℝ)
    (hOld : ∀ i j, P (chainAugmentedOld n i) (chainAugmentedOld n j) = M i j)
    (hNew : ∀ i j, P (chainPrimalTile n w i) (chainPrimalTile n w j) = H i j) :
    primalChainObjective (n+1) P = primalChainObjective n M + primalTileCost H := by
  have hd (v : ChainVertex n) : P (.inl (chainOld n v)) (.inl (chainOld n v)) = M (.inl v) (.inl v) :=
    hOld (.inl v) (.inl v)
  have hh (v : ChainVertex n) : P (.inl (chainOld n v)) (.inr ()) = M (.inl v) (.inr ()) :=
    hOld (.inl v) (.inr ())
  have hnd (i : Fin 3) : P (.inl (chainNew n i)) (.inl (chainNew n i)) =
      H (primalAddedIndex i) (primalAddedIndex i) := by
    rw [← chainPrimalTile_new n w i]
    exact hNew _ _
  have hnh (i : Fin 3) : P (.inl (chainNew n i)) (.inr ()) = H (primalAddedIndex i) 5 := by
    rw [← chainPrimalTile_new n w i, ← chainPrimalTile_handle n w]
    exact hNew _ _
  unfold primalChainObjective
  rw [sum_chain_extend, sum_chain_extend]
  simp only [hd, hh, hnd, hnh]
  simp [Fin.sum_univ_succ, primalAddedIndex, primalTileCost]
  ring

structure PrimalChainWitness (w : Word) (H : Nat → Matrix (Fin 6) (Fin 6) ℝ)
    (n : Nat) (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ) : Prop where
  psd : M.PosSemidef
  zeros : PrimalChainZeros n w M
  handle : M (.inr ()) (.inr ()) = 1
  seedDiag : M (.inl 0) (.inl 0) = H 0 0 0
  separator : ∀ i j, M (chainInputSeparator n w i) (chainInputSeparator n w j) =
    H n (primalIncomingIndex i) (primalIncomingIndex j)
  objective : primalChainObjective n M = primalChainObjective 0 (primalSeed (H 0)) +
    ∑ k ∈ Finset.range n, primalTileCost (H k)

theorem exists_primal_chain (w : Word) (H : Nat → Matrix (Fin 6) (Fin 6) ℝ)
    (hPSD : ∀ k, (H k).PosSemidef) (hEdges : ∀ k, PrimalTileEdges (H k))
    (hHandle : ∀ k, H k 5 5 = 1)
    (hInput : ∀ k, ((H k).submatrix primalIncomingIndex primalIncomingIndex).PosDef)
    (hOverlap : ∀ k i j,
      H k (primalOutgoingIndex (w k) i) (primalOutgoingIndex (w k) j) =
      H (k+1) (primalIncomingIndex i) (primalIncomingIndex j))
    (n : Nat) : ∃ M, PrimalChainWitness w H n M := by
  induction n with
  | zero =>
      refine ⟨primalSeed (H 0), ?_⟩
      constructor
      · exact (hPSD 0).submatrix primalSeedMap
      · exact ⟨(hEdges 0).1, fun k => Fin.elim0 k⟩
      · exact hHandle 0
      · rfl
      · intro i j
        fin_cases i <;> fin_cases j <;> rfl
      · simp
  | succ n ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨P, hP, hOld, hNew⟩ := exists_chain_primal_append n w M (H n)
        hM.psd (hPSD n) (hInput n) (fun i j => (hM.separator i j).symm)
      refine ⟨P, hP, primalChainZeros_append n w M P (H n) hOld hNew hM.zeros (hEdges n), ?_, ?_, ?_, ?_⟩
      · exact (hOld (.inr ()) (.inr ())).trans hM.handle
      · exact (hOld (.inl 0) (.inl 0)).trans hM.seedDiag
      · intro i j
        rw [next_separator_is_outgoing, next_separator_is_outgoing, hNew]
        exact hOverlap n i j
      · rw [primalChainObjective_append n w M P (H n) hOld hNew, hM.objective,
          Finset.sum_range_succ]
        ring

theorem primal_chain_objective_lower (n : Nat) (w : Word)
    (M : Matrix (AugmentedChainVertex n) (AugmentedChainVertex n) ℝ)
    (hM : M.PosSemidef) (hz : PrimalChainZeros n w M)
    (hh : M (.inr ()) (.inr ()) = 1) (hseed : 0 < M (.inl 0) (.inl 0)) :
    primalChainObjective n M ≤ lovaszTheta (chainGraph n w) := by
  let B := M.submatrix (Sum.inl : ChainVertex n → AugmentedChainVertex n) Sum.inl
  let b : Matrix (ChainVertex n) Unit ℝ := fun i _ => M (.inl i) (.inr ())
  have hT : 0 < B.trace := by
    apply Finset.sum_pos'
    · intro i _
      exact hM.diag_nonneg
    · exact ⟨0, Finset.mem_univ _, hseed⟩
  have heq : fromBlocks B b bᵀ (1 : Matrix Unit Unit ℝ) = M := by
    ext (i | i) (j | j)
    · rfl
    · cases j; rfl
    · cases i
      simpa using hM.isHermitian.apply (.inr ()) (.inl j)
    · cases i
      cases j
      simpa using hh.symm
  have hp : (fromBlocks B b bᵀ (1 : Matrix Unit Unit ℝ)).PosSemidef := heq.symm ▸ hM
  exact augmented_primal_lower (chainGraph n w) B b hT hp
    (primalChainZeros_graph n w M hM hz) (thetaValues_bddAbove _)

theorem primal_chain_lower (w : Word) (H : Nat → Matrix (Fin 6) (Fin 6) ℝ)
    (hPSD : ∀ k, (H k).PosSemidef) (hEdges : ∀ k, PrimalTileEdges (H k))
    (hHandle : ∀ k, H k 5 5 = 1)
    (hInput : ∀ k, ((H k).submatrix primalIncomingIndex primalIncomingIndex).PosDef)
    (hOverlap : ∀ k i j,
      H k (primalOutgoingIndex (w k) i) (primalOutgoingIndex (w k) j) =
      H (k+1) (primalIncomingIndex i) (primalIncomingIndex j))
    (n : Nat) :
    primalChainObjective 0 (primalSeed (H 0)) +
      (∑ k ∈ Finset.range n, primalTileCost (H k)) ≤ lovaszTheta (chainGraph n w) := by
  obtain ⟨M, hM⟩ := exists_primal_chain w H hPSD hEdges hHandle hInput hOverlap n
  have hseed : 0 < M (.inl 0) (.inl 0) := by
    rw [hM.seedDiag]
    exact (hInput 0).diag_pos (i := 0)
  have hl := primal_chain_objective_lower n w M hM.psd hM.zeros hM.handle hseed
  rw [hM.objective] at hl
  exact hl

#print axioms exists_primal_chain
#print axioms primal_chain_objective_lower
#print axioms primal_chain_lower

end DDT
