-- Module STEMProofs.DDTResearch.RootNumericSemantics, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.RootNumerics
import STEMProofs.DDTResearch.CoordinateBounds
import STEMProofs.DDTResearch.SparseBilinear
import STEMProofs.DDTResearch.QuadraticRoot
import STEMProofs.DDTResearch.SparseMatrixIdentity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Interpretation of integer root data in the real sup-norm space.
It is about the root only; the theorem about all words is in `ConciseGlobalProof`.
-/

namespace DDT.RootNumeric

abbrev Index := Fin 66
abbrev Space := Index → ℝ

theorem sum66_eq_fin (f : Nat → Int) : sum66 f = ∑ j : Index, f j := by
  have h : ∀ n : Nat, ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  exact (h 66).trans (Fin.sum_univ_eq_sum_range f 66).symm

theorem magnitude_eq_abs (z : Int) : magnitude z = |z| := by
  simp [magnitude]

theorem inverse_residual_dense (i j : Nat) :
    inverseResidualNumerator i j =
      (if i = j then 2 * denominator * inverseDenominator else 0) -
        sum66 (fun k => inverseEntry i k * jacobianEntry k j) := by
  unfold inverseResidualNumerator
  rw [sum66_eq_fin]
  congr 1
  symm
  unfold jacobianEntry
  simpa only [Fin.val_inj] using
    sparse_column_mul_sum (fun k : Index => inverseEntry i k)
      (jacobianColumns.getD j #[]).toList

theorem polynomial_integer_bound (i : Index) :
    |polynomialNumerator i| * 10^80 ≤ 2 * denominator^2 := by
  have h := row_certificate i i.isLt
  simp only [rowOK, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  simpa only [magnitude_eq_abs] using h.1.1.1.1

theorem inverse_integer_bound (i : Index) :
    (∑ j : Index, |inverseEntry i j|) ≤ 62 * inverseDenominator := by
  have h := row_certificate i i.isLt
  simp only [rowOK, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  simpa only [sum66_eq_fin, magnitude_eq_abs] using h.1.1.1.2

theorem inverse_residual_integer_bound (i : Index) :
    (∑ j : Index, |inverseResidualNumerator i j|) * 10^20 ≤
      2 * denominator * inverseDenominator := by
  have h := row_certificate i i.isLt
  simp only [rowOK, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  simpa only [sum66_eq_fin, magnitude_eq_abs] using h.1.1.2

noncomputable def center : Space :=
  fun i => (centerNumerators.getD i 0 : ℝ) / (denominator : ℝ)

noncomputable def residual : Space :=
  fun i => (polynomialNumerator i : ℝ) / (2 * (denominator : ℝ)^2)

noncomputable def inverseMatrix : Matrix Index Index ℝ :=
  fun i j => (inverseEntry i j : ℝ) / (inverseDenominator : ℝ)

noncomputable def jacobianMatrix : Matrix Index Index ℝ :=
  fun i j => (jacobianEntry i j : ℝ) / (2 * (denominator : ℝ))

theorem denominator_pos : 0 < (denominator : ℝ) := by
  norm_num [denominator]

theorem inverseDenominator_pos : 0 < (inverseDenominator : ℝ) := by
  norm_num [inverseDenominator]

theorem residual_norm_bound : ‖residual‖ ≤ (1 : ℝ) / 10^80 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hi : |(polynomialNumerator i : ℝ)| * 10^80 ≤ 2 * (denominator : ℝ)^2 := by
    exact_mod_cast polynomial_integer_bound i
  have hden := denominator_pos
  have hd : 0 < 2 * (denominator : ℝ)^2 := by positivity
  change ‖(polynomialNumerator i : ℝ) / (2 * (denominator : ℝ)^2)‖ ≤ _
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  norm_num at hi ⊢
  nlinarith

theorem inverse_matrix_norm_bound : ‖matrixMap inverseMatrix‖ ≤ 62 := by
  apply matrixMap_norm_le inverseMatrix (62 : NNReal)
  intro i
  have hi : (∑ j : Index, |(inverseEntry i j : ℝ)|) ≤
      62 * (inverseDenominator : ℝ) := by
    exact_mod_cast inverse_integer_bound i
  simp only [inverseMatrix, norm_div, Real.norm_eq_abs,
    abs_of_pos inverseDenominator_pos]
  rw [← Finset.sum_div]
  exact (div_le_iff₀ inverseDenominator_pos).2 hi

theorem inverse_residual_entry (i j : Index) :
    (1 - inverseMatrix * jacobianMatrix) i j =
      (inverseResidualNumerator i j : ℝ) /
        (2 * (denominator : ℝ) * (inverseDenominator : ℝ)) := by
  classical
  simp only [Matrix.sub_apply, Matrix.mul_apply, inverseMatrix, jacobianMatrix,
    inverse_residual_dense, sum66_eq_fin, Int.cast_sub, Int.cast_sum,
    Int.cast_mul]
  have hD := ne_of_gt denominator_pos
  have hA := ne_of_gt inverseDenominator_pos
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.one_apply_eq, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
    field_simp
    <;> ring
  · have hij' : (i : Nat) ≠ (j : Nat) := fun h => hij (Fin.ext h)
    simp only [Matrix.one_apply_ne hij, if_neg hij', Int.cast_zero]
    field_simp
    <;> ring

theorem inverse_residual_norm_bound :
    ‖ContinuousLinearMap.id ℝ Space -
      (matrixMap inverseMatrix).comp (matrixMap jacobianMatrix)‖ ≤ (1 : ℝ) / 10^20 := by
  have hcast : (((1 : NNReal) / 10^20 : NNReal) : ℝ) = (1 : ℝ) / 10^20 := by norm_num
  rw [← hcast]
  apply matrixMap_inverse_residual_le inverseMatrix jacobianMatrix ((1 : NNReal) / 10^20)
  intro i
  have hi : (∑ j : Index, |(inverseResidualNumerator i j : ℝ)|) * 10^20 ≤
      2 * (denominator : ℝ) * (inverseDenominator : ℝ) := by
    exact_mod_cast inverse_residual_integer_bound i
  have hden := denominator_pos
  have hinv := inverseDenominator_pos
  have hd : 0 < 2 * (denominator : ℝ) * (inverseDenominator : ℝ) := by
    positivity
  simp only [inverse_residual_entry, norm_div, Real.norm_eq_abs, abs_of_pos hd]
  rw [← Finset.sum_div]
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat]
  apply (div_le_iff₀ hd).2
  norm_num at hi ⊢
  nlinarith

def termAt (i : Index) (j : Fin 7) : Int × Nat × Nat :=
  (polynomialTerms.getD i #[]).getD j (0, 66, 66)

def quadraticCoefficient (i : Index) (j : Fin 7) : Int :=
  if (termAt i j).2.1 < 66 ∧ (termAt i j).2.2 < 66 then (termAt i j).1 else 0

def quadraticLeft (i : Index) (j : Fin 7) : Index :=
  ⟨(termAt i j).2.1 % 66, Nat.mod_lt _ (by decide)⟩

def quadraticRight (i : Index) (j : Fin 7) : Index :=
  ⟨(termAt i j).2.2 % 66, Nat.mod_lt _ (by decide)⟩

theorem quadratic_integer_bound :
    ∀ i : Index, (∑ j : Fin 7, |quadraticCoefficient i j|) ≤ 12 := by decide +kernel

theorem quadratic_real_bound (i : Index) :
    (∑ j : Fin 7, ‖(quadraticCoefficient i j : ℝ) / 2‖) ≤ 6 := by
  have hi : (∑ j : Fin 7, |(quadraticCoefficient i j : ℝ)|) ≤ 12 := by
    exact_mod_cast quadratic_integer_bound i
  simp only [norm_div, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← Finset.sum_div]
  linarith

noncomputable def quadraticMap : Space →L[ℝ] Space →L[ℝ] Space :=
  sparseBilinear (fun i j => (quadraticCoefficient i j : ℝ) / 2)
    quadraticLeft quadraticRight 6 (by norm_num) quadratic_real_bound

theorem quadratic_norm_bound : ‖quadraticMap‖ ≤ 6 :=
  sparseBilinear_norm_le _ _ _ _ _ _

/-- The centered polynomial has a unique local zero. Its identification with
the original transfer equations is proved in `RootPolynomialIdentity`. -/
theorem exists_unique_centered_zero :
    ∃! x : Space, x ∈ Metric.closedBall center ((1 : ℝ) / 10^30) ∧
      centeredQuadratic center residual (matrixMap jacobianMatrix) quadraticMap x = 0 :=
  quadratic_root_of_coarse_bounds center residual (matrixMap jacobianMatrix)
    (matrixMap inverseMatrix) quadraticMap inverse_matrix_norm_bound
    quadratic_norm_bound inverse_residual_norm_bound residual_norm_bound

#print axioms residual_norm_bound
#print axioms inverse_matrix_norm_bound
#print axioms inverse_residual_norm_bound
#print axioms exists_unique_centered_zero

end DDT.RootNumeric
