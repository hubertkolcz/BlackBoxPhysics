-- Module STEMProofs.DDTResearch.ChainIndependence, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.PentagonChain
import Lean.Elab.Tactic.Omega

/-! Literal edge semantics for independent sets of the seeded pentagon chain. -/

namespace DDT

open Alpha

def NotBoth (a b : Bool) : Prop := ¬(a = true ∧ b = true)

instance (a b : Bool) : Decidable (NotBoth a b) :=
  inferInstanceAs (Decidable (¬(a = true ∧ b = true)))

def LocalIndependent (n : ℕ) (w : Word) (f : ℕ → Bool) : Prop :=
  NotBoth (f 0) (f 1) ∧ ∀ k < n,
    NotBoth (f (inputU w k)) (f (3 * k + 2)) ∧
    NotBoth (f (3 * k + 2)) (f (3 * k + 3)) ∧
    NotBoth (f (3 * k + 3)) (f (3 * k + 4)) ∧
    NotBoth (f (3 * k + 4)) (f (inputV w k))

theorem previousA_lt_newA (k : ℕ) : previousA k < 3 * k + 2 := by
  unfold previousA
  split <;> omega

theorem previousB_lt_newA (k : ℕ) : previousB k < 3 * k + 2 := by
  unfold previousB
  split <;> omega

theorem inputU_lt_newA (w : Word) (k : ℕ) : inputU w k < 3 * k + 2 := by
  unfold inputU
  split
  · exact previousA_lt_newA k
  · exact previousB_lt_newA k

theorem inputV_lt_newA (w : Word) (k : ℕ) : inputV w k < 3 * k + 2 := by
  unfold inputV
  split
  · exact previousB_lt_newA k
  · exact previousA_lt_newA k

theorem independent_iff_local (n : ℕ) (w : Word) (f : ℕ → Bool) :
    (chainGraph n w).IsIndepSet {i | f i.val = true} ↔ LocalIndependent n w f := by
  constructor
  · intro h
    rw [SimpleGraph.isIndepSet_iff] at h
    have pair : ∀ (i j : ℕ) (hi : i < 3 * n + 2) (hj : j < 3 * n + 2),
        i ≠ j → orientedChainEdge n w ⟨i, hi⟩ ⟨j, hj⟩ → NotBoth (f i) (f j) := by
      intro i j hi hj hne he ⟨hfi, hfj⟩
      have hne' : (⟨i, hi⟩ : ChainVertex n) ≠ ⟨j, hj⟩ := by
        intro heq
        exact hne (congrArg Fin.val heq)
      exact h hfi hfj hne' ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne', Or.inl he⟩)
    refine ⟨?_, ?_⟩
    · exact pair 0 1 (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
    · intro k hk
      have hu := inputU_lt_newA w k
      have hv := inputV_lt_newA w k
      have ha : 3 * k + 2 < 3 * n + 2 := by omega
      have hb : 3 * k + 3 < 3 * n + 2 := by omega
      have hx : 3 * k + 4 < 3 * n + 2 := by omega
      have hub : inputU w k < 3 * n + 2 := by omega
      have hvb : inputV w k < 3 * n + 2 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply pair (inputU w k) (3 * k + 2) hub ha (by omega)
        exact Or.inr ⟨⟨k, hk⟩, Or.inl ⟨rfl, rfl⟩⟩
      · apply pair (3 * k + 2) (3 * k + 3) ha hb (by omega)
        exact Or.inr ⟨⟨k, hk⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · apply pair (3 * k + 3) (3 * k + 4) hb hx (by omega)
        exact Or.inr ⟨⟨k, hk⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · apply pair (3 * k + 4) (inputV w k) hx hvb (by omega)
        exact Or.inr ⟨⟨k, hk⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · intro h
    have hedge : ∀ i j : ChainVertex n, orientedChainEdge n w i j →
        NotBoth (f i.val) (f j.val) := by
      intro i j he
      rcases he with ⟨hi, hj⟩ | ⟨k, he⟩
      · simpa only [hi, hj] using h.1
      · rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · simpa only [hi, hj] using (h.2 k k.isLt).1
        · simpa only [hi, hj] using (h.2 k k.isLt).2.1
        · simpa only [hi, hj] using (h.2 k k.isLt).2.2.1
        · simpa only [hi, hj] using (h.2 k k.isLt).2.2.2
    rw [SimpleGraph.isIndepSet_iff]
    intro i hi j hj _ hadj
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hadj with ⟨_, he | he⟩
    · exact hedge i j he ⟨hi, hj⟩
    · exact hedge j i he ⟨hj, hi⟩

def encodedState (u v : Bool) : Fin 3 := if u then 1 else if v then 2 else 0

theorem encodedState_bits : ∀ u v : Bool,
    NotBoth u v → bits (encodedState u v) = (u, v) := by decide

theorem allowed_iff_edges : ∀ state : Fin 3, ∀ a b x : Bool,
    allowed state a b x = true ↔
      NotBoth (bits state).1 a ∧ NotBoth a b ∧ NotBoth b x ∧ NotBoth x (bits state).2 := by
  decide

theorem local_input_pair (n : ℕ) (w : Word) (f : ℕ → Bool)
    (h : LocalIndependent n w f) (k : ℕ) (hk : k ≤ n) :
    NotBoth (f (inputU w k)) (f (inputV w k)) := by
  by_cases hk0 : k = 0
  · subst k
    simpa [inputU, inputV, previousA, previousB] using h.1
  · have hkpred : k - 1 < n := by omega
    have hp := (h.2 (k - 1) hkpred).2.1
    have ha : previousA k = 3 * (k - 1) + 2 := by simp only [previousA, if_neg hk0]; omega
    have hb : previousB k = 3 * (k - 1) + 3 := by simp only [previousB, if_neg hk0]; omega
    by_cases hd : w (k - 1) = .d
    · simpa [inputU, inputV, hk0, hd, ha, hb] using hp
    · simp only [inputU, inputV, hk0, hd, or_self, if_false, ha, hb]
      intro hpair
      exact hp ⟨hpair.2, hpair.1⟩

theorem local_step_allowed (n : ℕ) (w : Word) (f : ℕ → Bool)
    (h : LocalIndependent n w f) (k : ℕ) (hk : k < n) :
    allowed (encodedState (f (inputU w k)) (f (inputV w k)))
      (f (3 * k + 2)) (f (3 * k + 3)) (f (3 * k + 4)) = true := by
  rw [allowed_iff_edges, encodedState_bits _ _ (local_input_pair n w f h k (Nat.le_of_lt hk))]
  exact h.2 k hk

theorem encoded_output : ∀ (letter : Letter) (a b : Bool), NotBoth a b →
    encodedState (if letter = .d then a else b) (if letter = .d then b else a) =
      output letter a b := by
  intro letter
  cases letter <;> decide

theorem inputU_succ (w : Word) (k : ℕ) :
    inputU w (k + 1) = if w k = .d then 3 * k + 2 else 3 * k + 3 := by
  have ha : previousA (k + 1) = 3 * k + 2 := by
    simp only [previousA, Nat.add_one_ne_zero, if_false]
    omega
  have hb : previousB (k + 1) = 3 * k + 3 := by
    simp [previousB, Nat.mul_add]
  simp only [inputU, Nat.add_one_ne_zero, Nat.add_sub_cancel, false_or, ha, hb]

theorem inputV_succ (w : Word) (k : ℕ) :
    inputV w (k + 1) = if w k = .d then 3 * k + 3 else 3 * k + 2 := by
  have ha : previousA (k + 1) = 3 * k + 2 := by
    simp only [previousA, Nat.add_one_ne_zero, if_false]
    omega
  have hb : previousB (k + 1) = 3 * k + 3 := by
    simp [previousB, Nat.mul_add]
  simp only [inputV, Nat.add_one_ne_zero, Nat.add_sub_cancel, false_or, ha, hb]

def chainState (w : Word) (f : ℕ → Bool) (k : ℕ) : Fin 3 :=
  encodedState (f (inputU w k)) (f (inputV w k))

theorem local_state_next (n : ℕ) (w : Word) (f : ℕ → Bool)
    (h : LocalIndependent n w f) (k : ℕ) (hk : k < n) :
    chainState w f (k + 1) = output (w k) (f (3 * k + 2)) (f (3 * k + 3)) := by
  unfold chainState
  rw [inputU_succ, inputV_succ]
  have he := encoded_output (w k) _ _ (h.2 k hk).2.1
  by_cases hd : w k = .d <;> simpa only [hd, ↓reduceIte] using he

def chainPhase (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by decide)⟩

theorem chainPhase_next (k : ℕ) : nextPhase (chainPhase k) = chainPhase (k + 1) := by
  apply Fin.ext
  simp [nextPhase, chainPhase, Nat.add_mod]

theorem chainPhase_letter (k : ℕ) : phaseLetter (chainPhase k) = ddtWord k := by
  simp [phaseLetter, chainPhase, ddtWord, Fin.ext_iff]

theorem ddt_local_weight_upper (n : ℕ) (f : ℕ → Bool)
    (h : LocalIndependent n ddtWord f) :
    3 * (∑ k ∈ Finset.range n, gain (f (3 * k + 2)) (f (3 * k + 3)) (f (3 * k + 4)))
      ≤ 4 * (n : ℤ) + 4 := by
  let phi : ℕ → ℤ := fun k => potential (chainPhase k) (chainState ddtWord f k)
  have hp := finite_path_upper
    (fun k => gain (f (3 * k + 2)) (f (3 * k + 3)) (f (3 * k + 4))) phi n
    (by
      intro k hk
      have hs := local_upper (chainPhase k) (chainState ddtWord f k)
        (f (3 * k + 2)) (f (3 * k + 3)) (f (3 * k + 4))
        (local_step_allowed n ddtWord f h k hk)
      rw [chainPhase_next, chainPhase_letter, ← local_state_next n ddtWord f h k hk] at hs
      exact hs)
  have hn := (potential_bounds (chainPhase n) (chainState ddtWord f n)).1
  have hzero := (potential_bounds (chainPhase 0) (chainState ddtWord f 0)).2
  dsimp [phi] at hp
  linarith

#print axioms independent_iff_local
#print axioms local_step_allowed
#print axioms ddt_local_weight_upper

end DDT
