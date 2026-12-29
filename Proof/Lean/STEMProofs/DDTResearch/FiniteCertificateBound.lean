-- Module STEMProofs.DDTResearch.FiniteCertificateBound, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The finite telescoping bridge, with both endpoint corrections exposed.
`GlobalChainBound` and `GlobalOptimality` apply it to graph theta, to
independent-set gains and to the checked local matrices.
-/

namespace DDT

open Finset

theorem finite_certificate_bound
    (d gain rate psi phi defect : ℕ → ℝ) (gap loss boundary : ℝ)
    (n : ℕ) (theta alpha : ℝ)
    (hlocal : ∀ j < n,
      d (j + 1) + psi (j + 1) - psi j - rate j ≤ gap - loss * defect j)
    (hrate : ∀ j < n, rate j ≤ gain j + phi (j + 1) - phi j)
    (htheta : theta ≤ (∑ j ∈ range n, d j) + boundary)
    (halpha : (∑ j ∈ range n, gain j) ≤ alpha) :
    theta - alpha ≤ (n : ℝ) * gap - loss * (∑ j ∈ range n, defect j) +
      boundary + d 0 - d n + psi 0 - psi n + phi n - phi 0 := by
  have hs : ∀ m ≤ n,
      (∑ j ∈ range m, d (j + 1)) - (∑ j ∈ range m, gain j) +
        psi m - psi 0 - phi m + phi 0 ≤
        (m : ℝ) * gap - loss * (∑ j ∈ range m, defect j) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      have hl := hlocal m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
      have hr := hrate m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
      simp only [sum_range_succ, Nat.cast_add, Nat.cast_one]
      nlinarith
  have hshift : ∀ m : ℕ,
      (∑ j ∈ range m, d j) + d m = d 0 + ∑ j ∈ range m, d (j + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp only [sum_range_succ]; linarith
  have hsum := hs n le_rfl
  have hsh := hshift n
  linarith

theorem uniform_finite_certificate_bound
    (d gain rate psi phi defect : ℕ → ℝ) (gap loss boundary Bd Bpsi Bphi : ℝ)
    (n : ℕ) (theta alpha : ℝ)
    (hlocal : ∀ j < n,
      d (j + 1) + psi (j + 1) - psi j - rate j ≤ gap - loss * defect j)
    (hrate : ∀ j < n, rate j ≤ gain j + phi (j + 1) - phi j)
    (htheta : theta ≤ (∑ j ∈ range n, d j) + boundary)
    (halpha : (∑ j ∈ range n, gain j) ≤ alpha)
    (hd : d 0 - d n ≤ Bd) (hp : psi 0 - psi n ≤ Bpsi)
    (hf : phi n - phi 0 ≤ Bphi) :
    theta - alpha ≤ (n : ℝ) * gap - loss * (∑ j ∈ range n, defect j) +
      (boundary + Bd + Bpsi + Bphi) := by
  have h := finite_certificate_bound d gain rate psi phi defect gap loss boundary n
    theta alpha hlocal hrate htheta halpha
  linarith

theorem head_sum_certificate_bound
    (d gain rate psi phi defect : ℕ → ℝ) (gap loss boundary : ℝ)
    (n : ℕ) (theta alpha : ℝ)
    (hlocal : ∀ j < n,
      d (j + 1) + psi (j + 1) - psi j - rate j ≤ gap - loss * defect j)
    (hrate : ∀ j < n, rate j ≤ gain j + phi (j + 1) - phi j)
    (htheta : theta ≤ (∑ j ∈ range n, d (j + 1)) + boundary)
    (halpha : (∑ j ∈ range n, gain j) ≤ alpha) :
    theta - alpha ≤ (n : ℝ) * gap - loss * (∑ j ∈ range n, defect j) +
      boundary + psi 0 - psi n + phi n - phi 0 := by
  have hshift : ∀ m : ℕ,
      (∑ j ∈ range m, d j) + d m = d 0 + ∑ j ∈ range m, d (j + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp only [sum_range_succ]; linarith
  have ht : theta ≤ (∑ j ∈ range n, d j) + (boundary + d n - d 0) := by
    have h := hshift n
    linarith
  have h := finite_certificate_bound d gain rate psi phi defect gap loss
    (boundary + d n - d 0) n theta alpha hlocal hrate ht halpha
  linarith

theorem eventual_density_bound (F : ℕ → ℝ) (gap boundary : ℝ)
    (hF : ∀ n : ℕ, 0 < n → F n ≤ (n : ℝ) * gap + boundary) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → F n / (n : ℝ) ≤ gap + epsilon := by
  intro epsilon he
  obtain ⟨N, hN⟩ := exists_nat_gt (boundary / epsilon)
  refine ⟨N, ?_⟩
  intro n hn hnpos
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hquot : boundary / epsilon < (n : ℝ) := hN.trans_le hnn
  have hb : boundary < (n : ℝ) * epsilon := (div_lt_iff₀ he).mp hquot
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  apply (div_le_iff₀ hnreal).mpr
  have h := hF n hnpos
  nlinarith

#print axioms uniform_finite_certificate_bound
#print axioms head_sum_certificate_bound
#print axioms eventual_density_bound

end DDT
