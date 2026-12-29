-- Module STEMProofs.DDTResearch.TransferPositive, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.TransferSlack
import STEMProofs.DDTResearch.TransferFeasibility
import STEMProofs.DDTResearch.RootNumericSemantics
import STEMProofs.DDTResearch.MatrixPerturbation
import STEMProofs.DDTResearch.PositiveThree

/-! Exact positive charts and factor pivots throughout the isolated root ball.
The chart inequalities are evaluated directly from the checked root-center data.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DDT.Transfer

open Matrix

theorem qSlack_hermitian (x : Point) (k : Fin 3) : (qSlack x k).IsHermitian := by
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using qSlack_symmetric x k

theorem rSlack_hermitian (x : Point) (k : Fin 3) : (rSlack x k).IsHermitian := by
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using rSlack_symmetric x k

theorem half_abs_sub_le (a b r : ℝ) (hr : 0 ≤ r) (h : |a-b| ≤ r) : |a-b| / 2 ≤ r := by
  linarith

theorem qSlack_entry_error (x y : Point) (r : ℝ) (hr : 0 ≤ r)
    (hxy : ∀ i, |x i-y i| ≤ r) (k : Fin 3) (i j : Fin 5) :
    |qSlack x k i j - qSlack y k i j| ≤ r := by
  have hyx (i : Fin 66) : |y i-x i| ≤ r := by simpa only [abs_sub_comm] using hxy i
  have hn (i : Fin 66) : |-x i+y i| ≤ r := by simpa only [neg_add_eq_sub] using hyx i
  have hh (i : Fin 66) : |-x i+y i| / 2 ≤ r := by linarith [hn i]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [qSlack, qSlackUpper, inputDiagA, inputDiagB, inputHandleA, inputHandleB,
      previous, multiplier, neg_sub_neg, ← sub_div, abs_div]
  all_goals first
    | exact hr
    | exact hn _
    | exact hh _
    | exact hxy _
    | exact hyx _
    | exact half_abs_sub_le _ _ r hr (hxy _)
    | exact half_abs_sub_le _ _ r hr (hyx _)

theorem rSlack_entry_error (x y : Point) (r : ℝ) (hr : 0 ≤ r)
    (hxy : ∀ i, |x i-y i| ≤ r) (k : Fin 3) (i j : Fin 4) :
    |rSlack x k i j - rSlack y k i j| ≤ r := by
  have hyx (i : Fin 66) : |y i-x i| ≤ r := by simpa only [abs_sub_comm] using hxy i
  have hn (i : Fin 66) : |-x i+y i| ≤ r := by simpa only [neg_add_eq_sub] using hyx i
  have hh (i : Fin 66) : |-x i+y i| / 2 ≤ r := by linarith [hn i]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [rSlack, rSlackUpper, inputDiagB, inputHandleB,
      previous, multiplier, neg_sub_neg, ← sub_div, abs_div]
  all_goals first
    | exact hr
    | exact hn _
    | exact hh _
    | exact hxy _
    | exact hyx _
    | exact half_abs_sub_le _ _ r hr (hxy _)
    | exact half_abs_sub_le _ _ r hr (hyx _)

def qChartIndex (c i : Fin 3) : Fin 5 :=
  if c = 0 then (if i = 0 then 0 else if i = 1 then 1 else 4)
  else if c = 1 then qrLeft i else outgoing i

def rChartIndex (i : Fin 3) : Fin 4 := Fin.natAdd 1 i

noncomputable def qChart (x : Point) (k c : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (qSlack x k).submatrix (qChartIndex c) (qChartIndex c)

noncomputable def rChart (x : Point) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (rSlack x k).submatrix rChartIndex rChartIndex

noncomputable def chartMargin : ℝ := 1 / 10^26

theorem q_center_safe (k c : Fin 3) :
    (qChart RootNumeric.center k c - Matrix.diagonal (fun _ => chartMargin)).PosDef := by
  apply posDef_three_of_minors
  · exact ((qSlack_hermitian RootNumeric.center k).submatrix (qChartIndex c)).sub
      (Matrix.isHermitian_diagonal _)
  all_goals
    fin_cases k <;> fin_cases c <;>
      norm_num [qChart, qChartIndex, qrLeft, outgoing, qSlack, qSlackUpper,
        inputDiagA, inputDiagB, inputHandleA, inputHandleB, previous, multiplier,
        RootNumeric.center, RootNumeric.centerNumerators, RootNumeric.denominator,
        chartMargin, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
        Matrix.det_fin_three, Fin.ext_iff]

theorem r_center_safe (k : Fin 3) :
    (rChart RootNumeric.center k - Matrix.diagonal (fun _ => chartMargin)).PosDef := by
  apply posDef_three_of_minors
  · exact ((rSlack_hermitian RootNumeric.center k).submatrix rChartIndex).sub
      (Matrix.isHermitian_diagonal _)
  all_goals
    fin_cases k <;>
      norm_num [rChart, rChartIndex, rSlack, rSlackUpper, inputDiagB, inputHandleB,
        previous, multiplier, RootNumeric.center, RootNumeric.centerNumerators,
        RootNumeric.denominator, chartMargin, Matrix.sub_apply, Matrix.submatrix_apply,
        Matrix.diagonal_apply, Matrix.det_fin_three, Fin.ext_iff]

theorem ball_coordinate_error (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30)) :
    ∀ i, |x i - RootNumeric.center i| ≤ (1 : ℝ) / 10^30 := by
  have hnorm : ‖x - RootNumeric.center‖ ≤ (1 : ℝ) / 10^30 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  intro i
  have h := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / 10^30)).mp hnorm i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using h

theorem q_chart_posDef (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30)) (k c : Fin 3) :
    (qChart x k c).PosDef := by
  apply posDef_of_row_error (qChart x k c) (qChart RootNumeric.center k c)
    ((qSlack_hermitian x k).submatrix (qChartIndex c))
    ((qSlack_hermitian RootNumeric.center k).submatrix (qChartIndex c))
    chartMargin (by norm_num [chartMargin])
  · intro i
    have he (j : Fin 3) : |(qChart x k c - qChart RootNumeric.center k c) i j| ≤
        (1 : ℝ) / 10^30 :=
      qSlack_entry_error x RootNumeric.center _ (by positivity) (ball_coordinate_error x hx)
        k (qChartIndex c i) (qChartIndex c j)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
    have hn : (∑ _j : Fin 3, (1 : ℝ) / 10^30) ≤ chartMargin := by norm_num [chartMargin]
    exact h.trans hn
  · exact q_center_safe k c

theorem r_chart_posDef (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30)) (k : Fin 3) :
    (rChart x k).PosDef := by
  apply posDef_of_row_error (rChart x k) (rChart RootNumeric.center k)
    ((rSlack_hermitian x k).submatrix rChartIndex)
    ((rSlack_hermitian RootNumeric.center k).submatrix rChartIndex)
    chartMargin (by norm_num [chartMargin])
  · intro i
    have he (j : Fin 3) : |(rChart x k - rChart RootNumeric.center k) i j| ≤
        (1 : ℝ) / 10^30 :=
      rSlack_entry_error x RootNumeric.center _ (by positivity) (ball_coordinate_error x hx)
        k (rChartIndex i) (rChartIndex j)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
    have hn : (∑ _j : Fin 3, (1 : ℝ) / 10^30) ≤ chartMargin := by norm_num [chartMargin]
    exact h.trans hn
  · exact r_center_safe k

def pivotVariable (p : Fin 3) : Fin 13 := if p = 0 then 0 else if p = 1 then 2 else 9

theorem center_pivot_lower (k p : Fin 3) :
    (1 : ℝ) / 100 ≤ coordinate RootNumeric.center k (pivotVariable p) := by
  fin_cases k <;> fin_cases p <;>
    norm_num [coordinate, pivotVariable, RootNumeric.center,
      RootNumeric.centerNumerators, RootNumeric.denominator, Fin.ext_iff]

theorem factor_pivot_positive (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30)) (k p : Fin 3) :
    0 < coordinate x k (pivotVariable p) := by
  have he := ball_coordinate_error x hx ⟨13 * k.val + (pivotVariable p).val, by omega⟩
  change |coordinate x k (pivotVariable p) - coordinate RootNumeric.center k (pivotVariable p)| ≤
    (1 : ℝ) / 10^30 at he
  have hl := (abs_le.mp he).1
  have hc := center_pivot_lower k p
  norm_num at hl hc ⊢
  linarith

#print axioms q_chart_posDef
#print axioms r_chart_posDef
#print axioms factor_pivot_positive

end DDT.Transfer
