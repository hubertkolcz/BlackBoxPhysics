-- Module STEMProofs.DDTResearch.GlobalAnchorSemantics, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalAnchorNumeric
import STEMProofs.DDTResearch.TransferRoot
import STEMProofs.DDTResearch.TransferObjective

/-! Real enclosures of the fifteen quantities used by the global certificate. -/

namespace DDT.Transfer

open Matrix

private theorem anchor_scale_pos : (0 : ℝ) < (GlobalAnchorNumeric.scale : ℝ) := by
  norm_num [GlobalAnchorNumeric.scale]

theorem center_factor_bound (i : Fin 39) :
    |RootNumeric.center ⟨i.val, by omega⟩| ≤ 10 := by
  have h := List.all_eq_true.mp GlobalAnchorNumeric.center_bounds_certificate i.val
    (List.mem_range.mpr i.isLt)
  change decide (RootNumeric.magnitude (GlobalAnchorNumeric.centerInteger i.val) ≤
    10 * RootNumeric.denominator) = true at h
  have hi := of_decide_eq_true h
  rw [RootNumeric.magnitude_eq_abs] at hi
  have hr : |(GlobalAnchorNumeric.centerInteger i.val : ℝ)| ≤ 10 * (RootNumeric.denominator : ℝ) := by
    exact_mod_cast hi
  change |(GlobalAnchorNumeric.centerInteger i.val : ℝ) / (RootNumeric.denominator : ℝ)| ≤ 10
  rw [abs_div, abs_of_pos RootNumeric.denominator_pos]
  exact (div_le_iff₀ RootNumeric.denominator_pos).mpr hr

theorem coordinate_center_bound (k : Fin 3) (i : Fin 13) :
    |coordinate RootNumeric.center k i| ≤ 10 := by
  have hk := k.isLt
  have hi := i.isLt
  exact center_factor_bound ⟨13*k.val+i.val, by omega⟩

theorem qFactor_center_bound (k : Fin 3) (i : Fin 5) (j : Fin 2) :
    |qFactor RootNumeric.center k i j| ≤ 10 := by
  unfold qFactor
  split_ifs
  · exact coordinate_center_bound k 0
  · norm_num
  · exact coordinate_center_bound k _

theorem qFactor_ball_error (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30))
    (k : Fin 3) (i : Fin 5) (j : Fin 2) :
    |qFactor x k i j - qFactor RootNumeric.center k i j| ≤ (1 : ℝ) / 10^30 := by
  unfold qFactor
  split_ifs
  · exact coordinate_bound_of_mem_ball x hx _
  · norm_num
  · exact coordinate_bound_of_mem_ball x hx _

theorem bounded_product_error (a b c d : ℝ)
    (ha : |a-c| ≤ (1 : ℝ) / 10^30) (hb : |b-d| ≤ (1 : ℝ) / 10^30)
    (hc : |c| ≤ 10) (hd : |d| ≤ 10) : |a*b-c*d| ≤ (21 : ℝ) / 10^30 := by
  have haa : |a| ≤ 11 := by
    have ht := abs_add_le (a-c) c
    rw [sub_add_cancel] at ht
    linarith
  have h1 : |a| * |b-d| ≤ 11 * ((1 : ℝ) / 10^30) :=
    mul_le_mul haa hb (abs_nonneg _) (by norm_num)
  have h2 : |a-c| * |d| ≤ ((1 : ℝ) / 10^30) * 10 :=
    mul_le_mul ha hd (abs_nonneg _) (by positivity)
  have he : a*b-c*d = a*(b-d)+(a-c)*d := by ring
  rw [he]
  have ht := abs_add_le (a*(b-d)) ((a-c)*d)
  rw [abs_mul, abs_mul] at ht
  linarith

theorem Q_ball_error (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30))
    (k : Fin 3) (i j : Fin 5) :
    |Q x k i j - Q RootNumeric.center k i j| ≤ (42 : ℝ) / 10^30 := by
  have hp (a : Fin 2) := bounded_product_error
    (qFactor x k i a) (qFactor x k j a) (qFactor RootNumeric.center k i a)
    (qFactor RootNumeric.center k j a) (qFactor_ball_error x hx k i a)
    (qFactor_ball_error x hx k j a) (qFactor_center_bound k i a) (qFactor_center_bound k j a)
  have he : Q x k i j - Q RootNumeric.center k i j =
      (qFactor x k i 0 * qFactor x k j 0 - qFactor RootNumeric.center k i 0 * qFactor RootNumeric.center k j 0) +
      (qFactor x k i 1 * qFactor x k j 1 - qFactor RootNumeric.center k i 1 * qFactor RootNumeric.center k j 1) := by
    simp [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by have h0 := hp 0; have h1 := hp 1; linarith)

theorem R_ball_error (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30))
    (k : Fin 3) (i j : Fin 4) :
    |R x k i j - R RootNumeric.center k i j| ≤ (21 : ℝ) / 10^30 := by
  have h := bounded_product_error (rFactor x k i ()) (rFactor x k j ())
    (rFactor RootNumeric.center k i ()) (rFactor RootNumeric.center k j ())
    (coordinate_bound_of_mem_ball x hx _) (coordinate_bound_of_mem_ball x hx _)
    (coordinate_center_bound k _) (coordinate_center_bound k _)
  simpa only [R, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_unique] using h

def globalAnchor (x : Point) (k : Fin 3) (j : Fin 5) : ℝ :=
  match j.val with
  | 0 => Q x k 2 2
  | 1 => Q x k 2 4
  | 2 => Q x k 3 3 + R x k 1 1
  | 3 => Q x k 3 4 + R x k 1 3
  | _ => Q x k 4 4 + R x k 3 3

theorem globalAnchor_ball_error (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30)) (k : Fin 3) (j : Fin 5) :
    |globalAnchor x k j - globalAnchor RootNumeric.center k j| ≤ (1 : ℝ) / 10^25 := by
  have combined (a b : Fin 5) (c d : Fin 4) :
      |(Q x k a b + R x k c d) - (Q RootNumeric.center k a b + R RootNumeric.center k c d)| ≤
      (1 : ℝ) / 10^25 := by
    have hq := Q_ball_error x hx k a b
    have hr := R_ball_error x hx k c d
    have he : (Q x k a b + R x k c d) - (Q RootNumeric.center k a b + R RootNumeric.center k c d) =
        (Q x k a b - Q RootNumeric.center k a b) + (R x k c d - R RootNumeric.center k c d) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  fin_cases j
  · exact (Q_ball_error x hx k 2 2).trans (by norm_num)
  · exact (Q_ball_error x hx k 2 4).trans (by norm_num)
  · exact combined 3 3 1 1
  · exact combined 3 4 1 3
  · exact combined 4 4 3 3

theorem qFactor_center_integer (k : Fin 3) (i : Fin 5) (j : Fin 2) :
    qFactor RootNumeric.center k i j =
      (GlobalAnchorNumeric.qFactorInteger k.val i.val j.val : ℝ) / (RootNumeric.denominator : ℝ) := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      rfl
    · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [qFactor, GlobalAnchorNumeric.qFactorInteger, hj, hjv]
  · have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have he : 13*k.val+(2*i.val+j.val-1) = 13*k.val+2*i.val+j.val-1 := by omega
    simp only [qFactor, hi, if_false, GlobalAnchorNumeric.qFactorInteger, hiv]
    simp only [coordinate, RootNumeric.center, GlobalAnchorNumeric.centerInteger, he]

theorem qGram_center_integer (k : Fin 3) (i j : Fin 5) :
    Q RootNumeric.center k i j =
      (GlobalAnchorNumeric.qGramInteger k.val i.val j.val : ℝ) / (RootNumeric.denominator : ℝ)^2 := by
  simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  simp only [qFactor_center_integer]
  simp only [GlobalAnchorNumeric.qGramInteger, Int.cast_add, Int.cast_mul]
  norm_num only [Fin.val_zero, Fin.val_succ]
  ring

theorem rGram_center_integer (k : Fin 3) (i j : Fin 4) :
    R RootNumeric.center k i j =
      (GlobalAnchorNumeric.rGramInteger k.val i.val j.val : ℝ) / (RootNumeric.denominator : ℝ)^2 := by
  simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_unique, rFactor,
    coordinate, RootNumeric.center, GlobalAnchorNumeric.rGramInteger,
    GlobalAnchorNumeric.centerInteger, Int.cast_mul, Nat.add_assoc]
  ring

theorem globalAnchor_center_integer (k : Fin 3) (j : Fin 5) :
    globalAnchor RootNumeric.center k j =
      (GlobalAnchorNumeric.anchorNumerator k.val j.val : ℝ) / (RootNumeric.denominator : ℝ)^2 := by
  have hadd (a b : Fin 5) (c d : Fin 4) :
      Q RootNumeric.center k a b + R RootNumeric.center k c d =
        ((GlobalAnchorNumeric.qGramInteger k.val a.val b.val +
          GlobalAnchorNumeric.rGramInteger k.val c.val d.val : Int) : ℝ) / (RootNumeric.denominator : ℝ)^2 := by
    rw [qGram_center_integer, rGram_center_integer, Int.cast_add]
    ring
  fin_cases j
  · exact qGram_center_integer k 2 2
  · exact qGram_center_integer k 2 4
  · exact hadd 3 3 1 1
  · exact hadd 3 4 1 3
  · exact hadd 4 4 3 3

theorem globalAnchor_center_rounding (k : Fin 3) (j : Fin 5) :
    |globalAnchor RootNumeric.center k j -
      (GlobalAnchorNumeric.anchorInteger k.val j.val : ℝ) / (GlobalAnchorNumeric.scale : ℝ)| ≤
      (1 : ℝ) / (GlobalAnchorNumeric.scale : ℝ) := by
  have h := List.all_eq_true.mp (GlobalAnchorNumeric.anchor_row_certificate k.val k.isLt) j.val
    (List.mem_range.mpr j.isLt)
  change decide (RootNumeric.magnitude (GlobalAnchorNumeric.anchorNumerator k.val j.val * GlobalAnchorNumeric.scale -
    GlobalAnchorNumeric.anchorInteger k.val j.val * RootNumeric.denominator^2) ≤ RootNumeric.denominator^2) = true at h
  have hi := of_decide_eq_true h
  rw [RootNumeric.magnitude_eq_abs] at hi
  have hr : |(GlobalAnchorNumeric.anchorNumerator k.val j.val : ℝ) * GlobalAnchorNumeric.scale -
      (GlobalAnchorNumeric.anchorInteger k.val j.val : ℝ) * (RootNumeric.denominator : ℝ)^2| ≤
      (RootNumeric.denominator : ℝ)^2 := by exact_mod_cast hi
  rw [globalAnchor_center_integer]
  have he : (GlobalAnchorNumeric.anchorNumerator k.val j.val : ℝ) / (RootNumeric.denominator : ℝ)^2 -
      (GlobalAnchorNumeric.anchorInteger k.val j.val : ℝ) / (GlobalAnchorNumeric.scale : ℝ) =
      ((GlobalAnchorNumeric.anchorNumerator k.val j.val : ℝ) * GlobalAnchorNumeric.scale -
        (GlobalAnchorNumeric.anchorInteger k.val j.val : ℝ) * (RootNumeric.denominator : ℝ)^2) /
      ((RootNumeric.denominator : ℝ)^2 * GlobalAnchorNumeric.scale) := by
    field_simp [RootNumeric.denominator_pos.ne', anchor_scale_pos.ne']
  rw [he, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos RootNumeric.denominator_pos) anchor_scale_pos)]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos RootNumeric.denominator_pos) anchor_scale_pos)).mpr
  calc
    _ ≤ (RootNumeric.denominator : ℝ)^2 := hr
    _ = (1 / (GlobalAnchorNumeric.scale : ℝ)) *
        ((RootNumeric.denominator : ℝ)^2 * GlobalAnchorNumeric.scale) := by
      field_simp [anchor_scale_pos.ne']

theorem globalAnchor_enclosure (x : Point)
    (hx : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30)) (k : Fin 3) (j : Fin 5) :
    |globalAnchor x k j - (GlobalAnchorNumeric.anchorInteger k.val j.val : ℝ) /
      (GlobalAnchorNumeric.scale : ℝ)| ≤ (2 : ℝ) / (GlobalAnchorNumeric.scale : ℝ) := by
  have ht := abs_sub_le (globalAnchor x k j) (globalAnchor RootNumeric.center k j)
    ((GlobalAnchorNumeric.anchorInteger k.val j.val : ℝ) / (GlobalAnchorNumeric.scale : ℝ))
  have h1 := globalAnchor_ball_error x hx k j
  have h2 := globalAnchor_center_rounding k j
  norm_num only [GlobalAnchorNumeric.scale] at ht h2 ⊢
  linarith

theorem isolatedRoot_anchor_enclosure (k : Fin 3) (j : Fin 5) :
    |globalAnchor isolatedRoot k j - (GlobalAnchorNumeric.anchorInteger k.val j.val : ℝ) /
      (GlobalAnchorNumeric.scale : ℝ)| ≤ (2 : ℝ) / (GlobalAnchorNumeric.scale : ℝ) :=
  globalAnchor_enclosure isolatedRoot isolatedRoot_mem_ball k j

theorem dual_objective_eq_global_anchors (x : Point) :
    dualObjective x = globalAnchor x 0 4 + globalAnchor x 1 4 + globalAnchor x 2 4 := by
  rw [dual_objective_eq_apex]
  simp [globalAnchor, Fin.sum_univ_succ]
  ring

theorem isolatedRoot_objective_enclosure :
    (GlobalAnchorNumeric.tLower : ℝ) / (GlobalAnchorNumeric.scale : ℝ) ≤ dualObjective isolatedRoot ∧
    dualObjective isolatedRoot ≤ (GlobalAnchorNumeric.tUpper : ℝ) / (GlobalAnchorNumeric.scale : ℝ) := by
  have h0 := abs_le.mp (isolatedRoot_anchor_enclosure 0 4)
  have h1 := abs_le.mp (isolatedRoot_anchor_enclosure 1 4)
  have h2 := abs_le.mp (isolatedRoot_anchor_enclosure 2 4)
  norm_num [GlobalAnchorNumeric.anchorInteger, GlobalAnchorNumeric.anchorIntegers,
    GlobalAnchorNumeric.scale] at h0 h1 h2
  rw [dual_objective_eq_global_anchors]
  norm_num only [GlobalAnchorNumeric.tLower, GlobalAnchorNumeric.tUpper, GlobalAnchorNumeric.scale,
    Int.cast_ofNat]
  constructor <;> linarith

#print axioms globalAnchor_enclosure
#print axioms isolatedRoot_anchor_enclosure
#print axioms isolatedRoot_objective_enclosure

end DDT.Transfer
