-- Module STEMProofs.DDTResearch.Necklace, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.PentagonChain
import STEMProofs.DDTResearch.ThetaStructure

/-!
The cyclic pentagon necklace and its comparison with the open chain.

The necklace `necklaceGraph N W` has `3N` vertices. Pentagon `k < N` consists
of the input pair of vertices `3p, 3p + 1` of pentagon `p = k - 1` (with
`p = N - 1` for `k = 0`) and three new vertices `3k, 3k + 1, 3k + 2`. Its
edges are `U - 3k - (3k + 1) - (3k + 2) - V`, where `(U, V) = (3p, 3p + 1)`
when the joint letter `W p` is `d` and `(3p + 1, 3p)` when it is `t`; the edge
`U - V` belongs to pentagon `p`. These are the conventions of `chainGraph`,
whose labels are shifted by two and whose first pentagon is attached to the
seed edge `{0, 1}` instead of to the last pentagon.

Outside the closing pair `{3N - 3, 3N - 2}` the necklace coincides with the
chain under `x ↦ x + 2`. With the transfer inequalities of `ThetaStructure`
this gives `|theta(necklace) - theta(chain)| ≤ 4` and the same for `alpha`.
-/

namespace DDT.Necklace

open DDT Alpha

abbrev NeckVertex (N : ℕ) := Fin (3 * N)

/-- The pentagon before pentagon `k`, cyclically. -/
def prevIdx (N k : ℕ) : ℕ := if k = 0 then N - 1 else k - 1

/-- The letter of the joint between pentagon `prevIdx N k` and pentagon `k`. -/
def joint (N : ℕ) (W : Word) (k : ℕ) : Letter := W (prevIdx N k)

def neckU (N : ℕ) (W : Word) (k : ℕ) : ℕ :=
  if joint N W k = .d then 3 * prevIdx N k else 3 * prevIdx N k + 1

def neckV (N : ℕ) (W : Word) (k : ℕ) : ℕ :=
  if joint N W k = .d then 3 * prevIdx N k + 1 else 3 * prevIdx N k

def orientedNecklaceEdge (N : ℕ) (W : Word) (i j : NeckVertex N) : Prop :=
  ∃ k : Fin N,
    (i.val = neckU N W k ∧ j.val = 3 * k.val) ∨
    (i.val = 3 * k.val ∧ j.val = 3 * k.val + 1) ∨
    (i.val = 3 * k.val + 1 ∧ j.val = 3 * k.val + 2) ∨
    (i.val = 3 * k.val + 2 ∧ j.val = neckV N W k)

/-- The pentagon necklace of the cyclic word `W 0, ..., W (N - 1)`. -/
def necklaceGraph (N : ℕ) (W : Word) : SimpleGraph (NeckVertex N) :=
  SimpleGraph.fromRel (orientedNecklaceEdge N W)

noncomputable def necklaceGap (N : ℕ) (W : Word) : ℝ :=
  lovaszTheta (necklaceGraph N W) - ((necklaceGraph N W).indepNum : ℝ)

/-- A vertex outside the closing pair `{3N - 3, 3N - 2}`. -/
def Good (N : ℕ) (x : ℕ) : Prop := x ≠ 3 * N - 3 ∧ x ≠ 3 * N - 2

instance (N x : ℕ) : Decidable (Good N x) := by
  unfold Good
  infer_instance

/-- The four oriented edges of necklace pentagon `k`, on vertex labels. -/
def neckPent (N : ℕ) (W : Word) (k x y : ℕ) : Prop :=
  (x = neckU N W k ∧ y = 3 * k) ∨ (x = 3 * k ∧ y = 3 * k + 1) ∨
    (x = 3 * k + 1 ∧ y = 3 * k + 2) ∨ (x = 3 * k + 2 ∧ y = neckV N W k)

/-- The four oriented edges of chain pentagon `k`, on vertex labels. -/
def chainPent (w : Word) (k x y : ℕ) : Prop :=
  (x = inputU w k ∧ y = 3 * k + 2) ∨ (x = 3 * k + 2 ∧ y = 3 * k + 3) ∨
    (x = 3 * k + 3 ∧ y = 3 * k + 4) ∨ (x = 3 * k + 4 ∧ y = inputV w k)

theorem pent_iff (N : ℕ) (W : Word) (k x y : ℕ) (hk : k < N) (hx : x < 3 * N)
    (hy : y < 3 * N) (hi : Good N x) (hj : Good N y) :
    neckPent N W k x y ↔ chainPent W k (x + 2) (y + 2) := by
  unfold neckPent chainPent
  unfold Good at hi hj
  have hil := hx
  have hjl := hy
  by_cases h0 : k = 0
  · -- the first pentagon: both input edges leave the compared vertex sets
    subst h0
    have hp : prevIdx N 0 = N - 1 := by simp [prevIdx]
    have hU : neckU N W 0 = 3 * N - 3 ∨ neckU N W 0 = 3 * N - 2 := by
      unfold neckU
      rw [hp]
      split_ifs <;> omega
    have hV : neckV N W 0 = 3 * N - 3 ∨ neckV N W 0 = 3 * N - 2 := by
      unfold neckV
      rw [hp]
      split_ifs <;> omega
    simp only [inputU, inputV, previousA, previousB, eq_self_iff_true, true_or, ite_true]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · omega
      · right; left; omega
      · right; right; left; omega
      · omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · omega
      · right; left; omega
      · right; right; left; omega
      · omega
  · -- a later pentagon: the same input pair after shifting by two
    have hp : prevIdx N k = k - 1 := by simp [prevIdx, h0]
    have hj' : joint N W k = W (k - 1) := by simp [joint, hp]
    have hne : ¬ (k = 0 ∨ W (k - 1) = .d) ↔ ¬ W (k - 1) = .d := by
      simp [h0]
    by_cases hw : W (k - 1) = .d
    · have hU : neckU N W k = 3 * (k - 1) := by simp [neckU, hj', hw, hp]
      have hV : neckV N W k = 3 * (k - 1) + 1 := by simp [neckV, hj', hw, hp]
      simp only [inputU, inputV, previousA, previousB, h0, hw, eq_self_iff_true, or_true,
        ite_true, false_or, ite_false, hU, hV]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
    · have hU : neckU N W k = 3 * (k - 1) + 1 := by simp [neckU, hj', hw, hp]
      have hV : neckV N W k = 3 * (k - 1) := by simp [neckV, hj', hw, hp]
      simp only [inputU, inputV, previousA, previousB, h0, hw, or_false, ite_false,
        false_or, hU, hV]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega

theorem oriented_iff (N : ℕ) (W : Word) (i j : NeckVertex N)
    (hi : Good N i.val) (hj : Good N j.val) :
    orientedNecklaceEdge N W i j ↔
      orientedChainEdge N W ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ := by
  have key : ∀ k : Fin N, neckPent N W k.val i.val j.val ↔
      chainPent W k.val (i.val + 2) (j.val + 2) :=
    fun k => pent_iff N W k.val i.val j.val k.isLt i.isLt j.isLt hi hj
  unfold orientedNecklaceEdge orientedChainEdge
  constructor
  · rintro ⟨k, hk⟩
    right
    exact ⟨k, (key k).mp hk⟩
  · rintro (⟨h1, _⟩ | ⟨k, hk⟩)
    · simp at h1
    · exact ⟨k, (key k).mpr hk⟩

/-- Outside the closing pair, the necklace is the chain shifted by two. -/
theorem adj_iff (N : ℕ) (W : Word) (i j : NeckVertex N)
    (hi : Good N i.val) (hj : Good N j.val) :
    (necklaceGraph N W).Adj i j ↔
      (chainGraph N W).Adj ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ := by
  unfold necklaceGraph chainGraph
  rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, oriented_iff N W i j hi hj,
    oriented_iff N W j i hj hi]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨fun h' => hne (Fin.ext ?_), h⟩
    have := congrArg Fin.val h'
    simp at this
    omega
  · rintro ⟨hne, h⟩
    refine ⟨fun h' => hne ?_, h⟩
    rw [h']

/-- The closing pair of the necklace. -/
def closingPair (N : ℕ) : Finset (NeckVertex N) :=
  Finset.univ.filter (fun x => ¬ Good N x.val)

/-- The seed pair and the last output pair of the chain. -/
def chainEnds (N : ℕ) : Finset (ChainVertex N) :=
  Finset.univ.filter (fun y => y.val < 2 ∨ y.val = 3 * N - 1 ∨ y.val = 3 * N)

theorem card_filter_val_eq {n : ℕ} (c : ℕ) :
    (Finset.univ.filter (fun x : Fin n => x.val = c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact Fin.ext (ha.trans hb.symm)

theorem closingPair_card (N : ℕ) : (closingPair N).card ≤ 2 := by
  have hsub : closingPair N ⊆ Finset.univ.filter (fun x : NeckVertex N => x.val = 3 * N - 3) ∪
      Finset.univ.filter (fun x : NeckVertex N => x.val = 3 * N - 2) := by
    intro x hx
    simp only [closingPair, Good, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and_or, not_not] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx
  calc (closingPair N).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (card_filter_val_eq _) (card_filter_val_eq _)

theorem chainEnds_card (N : ℕ) : (chainEnds N).card ≤ 4 := by
  have hsub : chainEnds N ⊆
      (Finset.univ.filter (fun y : ChainVertex N => y.val = 0) ∪
        Finset.univ.filter (fun y : ChainVertex N => y.val = 1)) ∪
      (Finset.univ.filter (fun y : ChainVertex N => y.val = 3 * N - 1) ∪
        Finset.univ.filter (fun y : ChainVertex N => y.val = 3 * N)) := by
    intro y hy
    simp only [chainEnds, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  calc (chainEnds N).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (1 + 1) + (1 + 1) := Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (card_filter_val_eq _)
          (card_filter_val_eq _)))
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (card_filter_val_eq _)
          (card_filter_val_eq _)))

/-- Shift a necklace vertex to the chain. -/
def up (N : ℕ) (x : NeckVertex N) : ChainVertex N := ⟨x.val + 2, by omega⟩

/-- Shift a chain vertex back to the necklace (meaningful for labels at least two). -/
def down (N : ℕ) (hN : 0 < N) (y : ChainVertex N) : NeckVertex N :=
  ⟨y.val - 2, by have := y.isLt; omega⟩

theorem theta_necklace_le (N : ℕ) (W : Word) :
    lovaszTheta (necklaceGraph N W) ≤ lovaszTheta (chainGraph N W) + 2 := by
  have h := lovaszTheta_le_of_map (necklaceGraph N W) (chainGraph N W) (closingPair N) (up N)
    (by
      intro a b _ _ hab
      apply Fin.ext
      have := congrArg Fin.val hab
      simp [up] at this
      exact this)
    (by
      intro a b ha hb hadj
      have ha' : Good N a.val := by simpa [closingPair] using ha
      have hb' : Good N b.val := by simpa [closingPair] using hb
      exact (adj_iff N W a b ha' hb').mpr hadj)
  have hc : ((closingPair N).card : ℝ) ≤ 2 := by exact_mod_cast closingPair_card N
  linarith

theorem indep_necklace_le (N : ℕ) (W : Word) :
    ((necklaceGraph N W).indepNum : ℝ) ≤ ((chainGraph N W).indepNum : ℝ) + 2 := by
  have h := indepNum_le_of_map (necklaceGraph N W) (chainGraph N W) (closingPair N) (up N)
    (by
      intro a b _ _ hab
      apply Fin.ext
      have := congrArg Fin.val hab
      simp [up] at this
      exact this)
    (by
      intro a b ha hb hadj
      have ha' : Good N a.val := by simpa [closingPair] using ha
      have hb' : Good N b.val := by simpa [closingPair] using hb
      exact (adj_iff N W a b ha' hb').mpr hadj)
  have hc := closingPair_card N
  have : (necklaceGraph N W).indepNum ≤ (chainGraph N W).indepNum + 2 := by omega
  exact_mod_cast this

theorem down_good (N : ℕ) (hN : 0 < N) (y : ChainVertex N) (hy : y ∉ chainEnds N) :
    Good N (down N hN y).val ∧ up N (down N hN y) = y := by
  simp only [chainEnds, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hy
  have hyl := y.isLt
  refine ⟨?_, ?_⟩
  · simp only [Good, down]
    omega
  · apply Fin.ext
    simp only [up, down]
    omega

theorem theta_chain_le (N : ℕ) (hN : 0 < N) (W : Word) :
    lovaszTheta (chainGraph N W) ≤ lovaszTheta (necklaceGraph N W) + 4 := by
  have h := lovaszTheta_le_of_map (chainGraph N W) (necklaceGraph N W) (chainEnds N)
    (down N hN)
    (by
      intro a b ha hb hab
      rw [← (down_good N hN a ha).2, ← (down_good N hN b hb).2, hab])
    (by
      intro a b ha hb hadj
      have hga := down_good N hN a ha
      have hgb := down_good N hN b hb
      have := (adj_iff N W (down N hN a) (down N hN b) hga.1 hgb.1).mp hadj
      have e1 : (⟨(down N hN a).val + 2, by omega⟩ : ChainVertex N) = a := hga.2
      have e2 : (⟨(down N hN b).val + 2, by omega⟩ : ChainVertex N) = b := hgb.2
      rw [e1, e2] at this
      exact this)
  have hc : ((chainEnds N).card : ℝ) ≤ 4 := by exact_mod_cast chainEnds_card N
  linarith

theorem indep_chain_le (N : ℕ) (hN : 0 < N) (W : Word) :
    ((chainGraph N W).indepNum : ℝ) ≤ ((necklaceGraph N W).indepNum : ℝ) + 4 := by
  have h := indepNum_le_of_map (chainGraph N W) (necklaceGraph N W) (chainEnds N)
    (down N hN)
    (by
      intro a b ha hb hab
      rw [← (down_good N hN a ha).2, ← (down_good N hN b hb).2, hab])
    (by
      intro a b ha hb hadj
      have hga := down_good N hN a ha
      have hgb := down_good N hN b hb
      have := (adj_iff N W (down N hN a) (down N hN b) hga.1 hgb.1).mp hadj
      have e1 : (⟨(down N hN a).val + 2, by omega⟩ : ChainVertex N) = a := hga.2
      have e2 : (⟨(down N hN b).val + 2, by omega⟩ : ChainVertex N) = b := hgb.2
      rw [e1, e2] at this
      exact this)
  have hc := chainEnds_card N
  have : (chainGraph N W).indepNum ≤ (necklaceGraph N W).indepNum + 4 := by omega
  exact_mod_cast this

/-- The necklace gap and the open-chain gap differ by at most six. -/
theorem gap_close (N : ℕ) (hN : 0 < N) (W : Word) :
    |necklaceGap N W - chainGap N W| ≤ 6 := by
  have h1 := theta_necklace_le N W
  have h2 := indep_necklace_le N W
  have h3 := theta_chain_le N hN W
  have h4 := indep_chain_le N hN W
  unfold necklaceGap chainGap
  rw [abs_le]
  constructor <;> linarith

#print axioms adj_iff
#print axioms gap_close

end DDT.Necklace
