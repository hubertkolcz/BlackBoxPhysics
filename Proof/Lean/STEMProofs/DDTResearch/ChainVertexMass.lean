-- Module STEMProofs.DDTResearch.ChainVertexMass, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ChainIndependence
import Mathlib.Tactic.Ring

/-! Scalar assembly on the literal chain, with both boundary buffers. -/

namespace DDT

def pointMass (j : ℕ) (a : ℝ) (v : ℕ) : ℝ := if j = v then a else 0

def pairMass (k : ℕ) (a b : ℝ) (v : ℕ) : ℝ :=
  pointMass (previousA k) a v + pointMass (previousB k) b v

def inputMass (w : Word) (k : ℕ) (a b : ℝ) (v : ℕ) : ℝ :=
  pointMass (inputU w k) a v + pointMass (inputV w k) b v

def coreVertexMass (w : Word) (u v a b x : ℕ → ℝ) (k j : ℕ) : ℝ :=
  inputMass w k (u k) (v k) j + pairMass (k + 1) (a k) (b k) j +
    pointMass (3 * k + 4) (x k) j

def coveredVertexMass (n : ℕ) (w : Word) (u v a b x : ℕ → ℝ)
    (seedA seedB : ℝ) (j : ℕ) : ℝ :=
  pairMass 0 seedA seedB j +
    (∑ k ∈ Finset.range n, coreVertexMass w u v a b x k j) +
    inputMass w n (u n) (v n) j

theorem pointMass_add (i j : ℕ) (a b : ℝ) :
    pointMass i (a + b) j = pointMass i a j + pointMass i b j := by
  by_cases h : i = j <;> simp [pointMass, h]

theorem pairMass_succ (k j : ℕ) (a b : ℝ) :
    pairMass (k + 1) a b j = pointMass (3 * k + 2) a j + pointMass (3 * k + 3) b j := by
  have ha : previousA (k + 1) = 3 * k + 2 := by
    simp only [previousA, Nat.add_one_ne_zero, if_false]
    omega
  simp [pairMass, ha, previousB, Nat.mul_add, Nat.add_assoc]

theorem inputMass_zero (w : Word) (a b : ℝ) (j : ℕ) :
    inputMass w 0 a b j = pointMass 0 a j + pointMass 1 b j := by
  simp [inputMass, inputU, inputV, previousA, previousB]

theorem adjacent_pair_mass (w : Word) (k j : ℕ) (a b u v : ℝ)
    (ha : a + (if w k = .d then u else v) = 1)
    (hb : b + (if w k = .d then v else u) = 1) :
    pairMass (k + 1) a b j + inputMass w (k + 1) u v j =
      pointMass (3 * k + 2) 1 j + pointMass (3 * k + 3) 1 j := by
  rw [pairMass_succ]
  simp only [inputMass, inputU_succ, inputV_succ]
  by_cases hd : w k = .d
  · simp only [hd, if_true] at ha hb ⊢
    calc
      _ = pointMass (3 * k + 2) (a + u) j + pointMass (3 * k + 3) (b + v) j := by
        rw [pointMass_add, pointMass_add]; ring
      _ = _ := by rw [ha, hb]
  · simp only [hd, if_false] at ha hb ⊢
    calc
      _ = pointMass (3 * k + 2) (a + v) j + pointMass (3 * k + 3) (b + u) j := by
        rw [pointMass_add, pointMass_add]; ring
      _ = _ := by rw [ha, hb]

theorem covered_mass_as_sum (n : ℕ) (w : Word) (u v a b x : ℕ → ℝ)
    (seedA seedB : ℝ)
    (hseedA : seedA + u 0 = 1) (hseedB : seedB + v 0 = 1)
    (ha : ∀ k, a k + (if w k = .d then u (k + 1) else v (k + 1)) = 1)
    (hb : ∀ k, b k + (if w k = .d then v (k + 1) else u (k + 1)) = 1)
    (hx : ∀ k, x k = 1) (j : ℕ) :
    coveredVertexMass n w u v a b x seedA seedB j =
      ∑ i ∈ Finset.range (3 * n + 2), pointMass i 1 j := by
  induction n with
  | zero =>
    simp only [coveredVertexMass, Finset.range_zero, Finset.sum_empty,
      add_zero, inputMass_zero]
    norm_num [pairMass, previousA, previousB, Finset.sum_range_succ]
    calc
      _ = pointMass 0 (seedA + u 0) j + pointMass 1 (seedB + v 0) j := by
        rw [pointMass_add, pointMass_add]; ring
      _ = _ := by rw [hseedA, hseedB]
  | succ n ih =>
    have hstep := adjacent_pair_mass w n j (a n) (b n) (u (n + 1)) (v (n + 1))
      (ha n) (hb n)
    have hmass : coveredVertexMass (n + 1) w u v a b x seedA seedB j =
        coveredVertexMass n w u v a b x seedA seedB j +
        pointMass (3 * n + 2) 1 j + pointMass (3 * n + 3) 1 j +
        pointMass (3 * n + 4) 1 j := by
      simp only [coveredVertexMass, Finset.sum_range_succ, coreVertexMass, hx]
      linarith [hstep]
    rw [hmass, ih]
    have hn : 3 * (n + 1) + 2 = (3 * n + 2) + 1 + 1 + 1 := by omega
    conv_rhs =>
      rw [hn, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]


theorem covered_mass_one (n : ℕ) (w : Word) (u v a b x : ℕ → ℝ)
    (seedA seedB : ℝ)
    (hseedA : seedA + u 0 = 1) (hseedB : seedB + v 0 = 1)
    (ha : ∀ k, a k + (if w k = .d then u (k + 1) else v (k + 1)) = 1)
    (hb : ∀ k, b k + (if w k = .d then v (k + 1) else u (k + 1)) = 1)
    (hx : ∀ k, x k = 1) (j : ChainVertex n) :
    coveredVertexMass n w u v a b x seedA seedB j = 1 := by
  rw [covered_mass_as_sum n w u v a b x seedA seedB hseedA hseedB ha hb hx]
  simp [pointMass, j.isLt]

#print axioms covered_mass_one

end DDT
