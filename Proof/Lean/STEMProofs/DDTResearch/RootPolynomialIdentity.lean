-- Module STEMProofs.DDTResearch.RootPolynomialIdentity, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.RootNumericSemantics
import Mathlib.Tactic.Ring

/-! Identification of the transfer polynomial data with the centered quadratic system.
This module identifies the centered system; it is not the global graph theorem.

Every transfer polynomial is a sum of terms `a / 2 * y_p * y_q` in the extended coordinates `y` (coordinate 66 is
the constant 1). A polynomial of degree at most two equals its Taylor expansion at any centre, so the proof of
`polynomial_system_identity` expands each term at `center` (`term_identity`, `list_identity`) without evaluating the
202-digit data. The data enter only through two finite facts: the shape of the term table (`terms_shape`: at most
7 terms per row and every index at most 66, checked by `decide +kernel`) and `jacobian_eq_derivative`.
-/

namespace DDT.RootNumeric

noncomputable def extendedCoordinate (x : Space) (j : Nat) : ℝ :=
  if h : j < 66 then x ⟨j, h⟩ else 1

noncomputable def polynomialSystem (x : Space) (i : Index) : ℝ :=
  ((polynomialTerms.getD i #[]).toList.map fun t =>
    (t.1 : ℝ) / 2 * extendedCoordinate x t.2.1 * extendedCoordinate x t.2.2).sum

theorem jacobian_eq_derivative (i j : Index) :
    jacobianEntry i j = derivativeNumerator i j := by
  have h := row_certificate i i.isLt
  simp only [rowOK, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  have hj := List.all_eq_true.mp h.2 j (List.mem_range.mpr j.isLt)
  exact (of_decide_eq_true hj).symm

/-- At most 7 terms per row and every index at most 66 (66 is the constant coordinate). -/
def shapeProp (T : Array (Array (Int × Nat × Nat))) : Prop :=
  ∀ i : Fin 66, (T.getD i #[]).toList.length ≤ 7 ∧
    ∀ t ∈ (T.getD i #[]).toList, t.2.1 ≤ 66 ∧ t.2.2 ≤ 66

instance (T : Array (Array (Int × Nat × Nat))) : Decidable (shapeProp T) := by
  unfold shapeProp; infer_instance

theorem terms_shape : shapeProp polynomialTerms := by decide +kernel

/-- Deviation of the extended coordinate from the centre (zero on the constant coordinate). -/
noncomputable def dev (x : Space) (j : Nat) : ℝ :=
  if h : j < 66 then x ⟨j, h⟩ - center ⟨j, h⟩ else 0

theorem denominator_ne : (denominator : ℝ) ≠ 0 := ne_of_gt denominator_pos

theorem extended_split (x : Space) (j : Nat) (hj : j ≤ 66) :
    extendedCoordinate x j = (variableNumerator j : ℝ) / (denominator : ℝ) + dev x j := by
  unfold extendedCoordinate dev
  by_cases h : j < 66
  · have hne : j ≠ 66 := by omega
    simp only [h, dite_true, variableNumerator, hne, if_false, center]
    ring
  · have heq : j = 66 := by omega
    subst heq
    simp only [h, dite_false, variableNumerator, if_true]
    rw [div_self denominator_ne]
    ring

theorem sum_index_ite (p : Nat) (g : Index → ℝ) :
    (∑ j : Index, if p = (j : Nat) then g j else 0) = if h : p < 66 then g ⟨p, h⟩ else 0 := by
  by_cases h : p < 66
  · rw [dif_pos h, Finset.sum_eq_single ⟨p, h⟩]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro hpj
      exact hj (Fin.ext hpj.symm)
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    omega

theorem linear_part (x : Space) (a : Int) (p q : Nat) :
    (∑ j : Index, ((a * ((if p = (j : Nat) then variableNumerator q else 0) +
        (if q = (j : Nat) then variableNumerator p else 0)) : Int) : ℝ) /
        (2 * (denominator : ℝ)) * (x j - center j)) =
      (a : ℝ) / (2 * (denominator : ℝ)) *
        ((variableNumerator q : ℝ) * dev x p + (variableNumerator p : ℝ) * dev x q) := by
  have hterm : ∀ j : Index,
      ((a * ((if p = (j : Nat) then variableNumerator q else 0) +
        (if q = (j : Nat) then variableNumerator p else 0)) : Int) : ℝ) /
        (2 * (denominator : ℝ)) * (x j - center j) =
      (a : ℝ) / (2 * (denominator : ℝ)) *
        ((variableNumerator q : ℝ) * (if p = (j : Nat) then x j - center j else 0) +
         (variableNumerator p : ℝ) * (if q = (j : Nat) then x j - center j else 0)) := by
    intro j
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_index_ite, sum_index_ite]
  rfl

/-- The quadratic part of one term, in the form `quadraticMap` uses. -/
noncomputable def quadPart (x : Space) (t : Int × Nat × Nat) : ℝ :=
  (if t.2.1 < 66 ∧ t.2.2 < 66 then (t.1 : ℝ) else 0) / 2 *
    (x ⟨t.2.1 % 66, Nat.mod_lt _ (by decide)⟩ - center ⟨t.2.1 % 66, Nat.mod_lt _ (by decide)⟩) *
    (x ⟨t.2.2 % 66, Nat.mod_lt _ (by decide)⟩ - center ⟨t.2.2 % 66, Nat.mod_lt _ (by decide)⟩)

theorem quad_part_eq (x : Space) (a : Int) (p q : Nat) :
    quadPart x (a, p, q) = (a : ℝ) / 2 * dev x p * dev x q := by
  unfold quadPart dev
  by_cases h1 : p < 66 <;> by_cases h2 : q < 66
  · have e1 : (⟨p % 66, Nat.mod_lt _ (by decide)⟩ : Index) = ⟨p, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
    have e2 : (⟨q % 66, Nat.mod_lt _ (by decide)⟩ : Index) = ⟨q, h2⟩ := Fin.ext (Nat.mod_eq_of_lt h2)
    simp only [h1, h2, and_self, if_true, dite_true, e1, e2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- One term equals its Taylor expansion at `center`: constant, linear and quadratic part. -/
theorem term_identity (x : Space) (a : Int) (p q : Nat) (hp : p ≤ 66) (hq : q ≤ 66) :
    (a : ℝ) / 2 * extendedCoordinate x p * extendedCoordinate x q =
      ((a * variableNumerator p * variableNumerator q : Int) : ℝ) / (2 * (denominator : ℝ) ^ 2) +
      (∑ j : Index, ((a * ((if p = (j : Nat) then variableNumerator q else 0) +
        (if q = (j : Nat) then variableNumerator p else 0)) : Int) : ℝ) /
        (2 * (denominator : ℝ)) * (x j - center j)) +
      quadPart x (a, p, q) := by
  rw [linear_part, quad_part_eq x a p q, extended_split x p hp, extended_split x q hq]
  have hD := denominator_ne
  push_cast
  field_simp
  ring

/-- A list of terms equals the sum of the terms' expansions. -/
theorem list_identity (x : Space) (L : List (Int × Nat × Nat))
    (hL : ∀ t ∈ L, t.2.1 ≤ 66 ∧ t.2.2 ≤ 66) :
    (L.map fun t => (t.1 : ℝ) / 2 * extendedCoordinate x t.2.1 * extendedCoordinate x t.2.2).sum =
      (((L.map fun t => t.1 * variableNumerator t.2.1 * variableNumerator t.2.2).sum : Int) : ℝ) /
        (2 * (denominator : ℝ) ^ 2) +
      (∑ j : Index, (((L.map fun t => t.1 * ((if t.2.1 = (j : Nat) then variableNumerator t.2.2 else 0) +
        (if t.2.2 = (j : Nat) then variableNumerator t.2.1 else 0))).sum : Int) : ℝ) /
        (2 * (denominator : ℝ)) * (x j - center j)) +
      (L.map (quadPart x)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    obtain ⟨a, p, q⟩ := t
    have ht := hL (a, p, q) (List.mem_cons_self ..)
    have hrest : ∀ s ∈ L, s.2.1 ≤ 66 ∧ s.2.2 ≤ 66 := fun s hs => hL s (List.mem_cons_of_mem _ hs)
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, add_mul, Finset.sum_add_distrib]
    rw [term_identity x a p q ht.1 ht.2, ih hrest]
    ring

/-- The 7 padded term slots that `quadraticMap` reads sum to the sum over the row's terms. -/
theorem sum_fin7_getD (A : Array (Int × Nat × Nat)) (hA : A.toList.length ≤ 7)
    (G : Int × Nat × Nat → ℝ) (h0 : G (0, 66, 66) = 0) :
    (∑ k : Fin 7, G (A.getD k (0, 66, 66))) = (A.toList.map G).sum := by
  obtain ⟨L⟩ := A
  rcases L with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, L⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [Fin.sum_univ_succ, Array.getD]
  all_goals omega

theorem polynomial_system_identity (x : Space) :
    polynomialSystem x =
      centeredQuadratic center residual (matrixMap jacobianMatrix) quadraticMap x := by
  funext i
  have hs := terms_shape i
  simp only [centeredQuadratic, Pi.add_apply, Pi.sub_apply, matrixMap_apply,
    quadraticMap, sparseBilinear_apply, sparseBilinearValue,
    Matrix.mulVec, dotProduct]
  simp_rw [jacobianMatrix, jacobian_eq_derivative]
  have hq : (∑ k : Fin 7, (quadraticCoefficient i k : ℝ) / 2 *
      (x (quadraticLeft i k) - center (quadraticLeft i k)) *
      (x (quadraticRight i k) - center (quadraticRight i k))) =
      ((polynomialTerms.getD i #[]).toList.map (quadPart x)).sum := by
    rw [← sum_fin7_getD _ hs.1 (quadPart x) (by simp [quadPart])]
    apply Finset.sum_congr rfl
    intro k _
    simp only [quadPart, quadraticCoefficient, quadraticLeft, quadraticRight, termAt]
    split_ifs <;> simp_all
  rw [hq, polynomialSystem, list_identity x _ hs.2]
  simp only [residual, polynomialNumerator, derivativeNumerator]

theorem exists_unique_polynomial_zero :
    ∃! x : Space, x ∈ Metric.closedBall center ((1 : ℝ) / 10^30) ∧
      polynomialSystem x = 0 := by
  simpa only [polynomial_system_identity] using exists_unique_centered_zero

#print axioms polynomial_system_identity
#print axioms exists_unique_polynomial_zero

end DDT.RootNumeric
