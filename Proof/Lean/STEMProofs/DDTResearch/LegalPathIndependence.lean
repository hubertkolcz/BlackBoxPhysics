-- Module STEMProofs.DDTResearch.LegalPathIndependence, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainIndependence
import STEMProofs.DDTResearch.ChainCounting

/-! Every legal finite-state path constructs independent sets in the literal chain. -/

namespace DDT

open Alpha

theorem bits_not_both : ∀ s : Fin 3, NotBoth (bits s).1 (bits s).2 := by decide

theorem bits_output : ∀ (l : Letter) (a b : Bool), NotBoth a b →
    bits (output l a b) = (if l = .d then a else b, if l = .d then b else a) := by
  intro l
  cases l <;> decide

def legalPathLabel (s : ℕ → Fin 3) (a b x : ℕ → Bool) (j : ℕ) : Bool :=
  if j = 0 then (bits (s 0)).1 else if j = 1 then (bits (s 0)).2 else
    if (j - 2) % 3 = 0 then a ((j - 2) / 3) else
    if (j - 2) % 3 = 1 then b ((j - 2) / 3) else x ((j - 2) / 3)

@[simp] theorem legalPathLabel_zero (s : ℕ → Fin 3) (a b x : ℕ → Bool) :
    legalPathLabel s a b x 0 = (bits (s 0)).1 := by simp [legalPathLabel]

@[simp] theorem legalPathLabel_one (s : ℕ → Fin 3) (a b x : ℕ → Bool) :
    legalPathLabel s a b x 1 = (bits (s 0)).2 := by simp [legalPathLabel]

@[simp] theorem legalPathLabel_A (s : ℕ → Fin 3) (a b x : ℕ → Bool) (k : ℕ) :
    legalPathLabel s a b x (3 * k + 2) = a k := by
  have h0 : 3 * k + 2 ≠ 0 := by omega
  have h1 : 3 * k + 2 ≠ 1 := by omega
  have hsub : 3 * k + 2 - 2 = 3 * k := by omega
  have hdiv : (3 * k) / 3 = k := by omega
  simp [legalPathLabel, h0, h1, hsub, hdiv]

@[simp] theorem legalPathLabel_B (s : ℕ → Fin 3) (a b x : ℕ → Bool) (k : ℕ) :
    legalPathLabel s a b x (3 * k + 3) = b k := by
  have h0 : 3 * k + 3 ≠ 0 := by omega
  have h1 : 3 * k + 3 ≠ 1 := by omega
  have hsub : 3 * k + 3 - 2 = 3 * k + 1 := by omega
  have hdiv : (3 * k + 1) / 3 = k := by omega
  simp [legalPathLabel, h0, h1, hsub, hdiv, Nat.add_mod]

@[simp] theorem legalPathLabel_X (s : ℕ → Fin 3) (a b x : ℕ → Bool) (k : ℕ) :
    legalPathLabel s a b x (3 * k + 4) = x k := by
  have h0 : 3 * k + 4 ≠ 0 := by omega
  have h1 : 3 * k + 4 ≠ 1 := by omega
  have hsub : 3 * k + 4 - 2 = 3 * k + 2 := by omega
  have hdiv : (3 * k + 2) / 3 = k := by omega
  simp [legalPathLabel, h0, h1, hsub, hdiv, Nat.add_mod]

theorem legalPathLabel_inputs (w : Word) (s : ℕ → Fin 3) (a b x : ℕ → Bool)
    (hlegal : ∀ k, allowed (s k) (a k) (b k) (x k) = true)
    (hnext : ∀ k, s (k + 1) = output (w k) (a k) (b k)) (k : ℕ) :
    (legalPathLabel s a b x (inputU w k), legalPathLabel s a b x (inputV w k)) = bits (s k) := by
  cases k with
  | zero => simp [inputU, inputV, previousA, previousB]
  | succ k =>
    have hab := ((allowed_iff_edges _ _ _ _).mp (hlegal k)).2.1
    have h := bits_output (w k) (a k) (b k) hab
    rw [← hnext k] at h
    rw [inputU_succ, inputV_succ, h]
    by_cases hd : w k = .d <;> simp [hd]

theorem legalPathLabel_local (n : ℕ) (w : Word) (s : ℕ → Fin 3) (a b x : ℕ → Bool)
    (hlegal : ∀ k, allowed (s k) (a k) (b k) (x k) = true)
    (hnext : ∀ k, s (k + 1) = output (w k) (a k) (b k)) :
    LocalIndependent n w (legalPathLabel s a b x) := by
  refine ⟨?_, ?_⟩
  · simpa using bits_not_both (s 0)
  · intro k _
    have hp := legalPathLabel_inputs w s a b x hlegal hnext k
    have hu := congrArg Prod.fst hp
    have hv := congrArg Prod.snd hp
    dsimp only at hu hv
    simpa only [legalPathLabel_A, legalPathLabel_B, legalPathLabel_X, hu, hv] using
      (allowed_iff_edges _ _ _ _).mp (hlegal k)

theorem indepNum_ge_legal_path (n : ℕ) (w : Word) (s : ℕ → Fin 3) (a b x : ℕ → Bool)
    (hlegal : ∀ k, allowed (s k) (a k) (b k) (x k) = true)
    (hnext : ∀ k, s (k + 1) = output (w k) (a k) (b k)) :
    (∑ k ∈ Finset.range n, gain (a k) (b k) (x k)) ≤ ((chainGraph n w).indepNum : ℤ) := by
  let f := legalPathLabel s a b x
  have hind : (chainGraph n w).IsIndepSet (selectedVertices n f) := by
    have h := (independent_iff_local n w f).mpr (legalPathLabel_local n w s a b x hlegal hnext)
    simpa [selectedVertices] using h
  have hcard : ((selectedVertices n f).card : ℤ) ≤ ((chainGraph n w).indepNum : ℤ) := by
    exact_mod_cast hind.card_le_indepNum
  rw [selected_card_blocks] at hcard
  have hnonneg : ∀ z : Bool, (0 : ℤ) ≤ bitWeight z := by decide
  have h0 := hnonneg (f 0)
  have h1 := hnonneg (f 1)
  simp only [f, legalPathLabel_A, legalPathLabel_B, legalPathLabel_X] at hcard
  linarith

#print axioms legalPathLabel_local
#print axioms indepNum_ge_legal_path

end DDT
