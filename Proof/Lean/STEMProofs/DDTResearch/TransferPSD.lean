-- Module STEMProofs.DDTResearch.TransferPSD, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.TransferPositive
import STEMProofs.DDTResearch.TransferStationarity
import STEMProofs.DDTResearch.KernelSubmatrix

/-! Positive semidefiniteness of both primal slack blocks at an isolated-system zero. -/

namespace DDT.Transfer

open Matrix

theorem qChart_outgoing_index : qChartIndex 2 = (Fin.natAdd 2 : Fin 3 → Fin 5) := by
  funext i
  fin_cases i <;> norm_num [qChartIndex, outgoing, Fin.ext_iff] <;> rfl

theorem qSlack_posSemidef (x : Point)
    (hball : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30))
    (hx : rawPolynomial x = 0) (k : Fin 3) : (qSlack x k).PosSemidef := by
  have h0 : coordinate x k 0 ≠ 0 := by
    simpa [pivotVariable] using (factor_pivot_positive x hball k 0).ne'
  have h2 : coordinate x k 2 ≠ 0 := by
    simpa [pivotVariable] using (factor_pivot_positive x hball k 1).ne'
  apply kernel_submatrix_psd (qSlack x k) (qFactor x k)
    (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (qSlack_symmetric x k) (q_kernel x hx k h0)
  · convert (q_chart_posDef x hball k 2).posSemidef using 1
    ext i j
    change qSlack x k (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
      qSlack x k (qChartIndex 2 i) (qChartIndex 2 j)
    rw [qChart_outgoing_index]
  · have heq : ((qFactor x k).submatrix
        (fun i : Fin 2 => (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (.inl i)) id).det =
        coordinate x k 0 * coordinate x k 2 := by
      rw [Matrix.det_fin_two]
      norm_num [Matrix.submatrix_apply, qFactor, Fin.ext_iff]
      exact Or.inl rfl
    rw [heq]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero h0 h2)

theorem rSlack_posSemidef (x : Point)
    (hball : x ∈ Metric.closedBall RootNumeric.center ((1 : ℝ) / 10^30))
    (hx : rawPolynomial x = 0) (k : Fin 3) : (rSlack x k).PosSemidef := by
  have h9 : coordinate x k 9 ≠ 0 := by
    simpa [pivotVariable] using (factor_pivot_positive x hball k 2).ne'
  let K : Matrix (Fin 4) (Fin 1) ℝ := fun i _ => rFactor x k i ()
  have hK : rSlack x k * K = 0 := by
    ext i j
    change (rSlack x k * rFactor x k) i () = 0
    rw [r_kernel x hx k]
    rfl
  apply kernel_submatrix_psd (rSlack x k) K
    (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4) (rSlack_symmetric x k) hK
  · convert (r_chart_posDef x hball k).posSemidef using 1
    ext i j
    rfl
  · rw [Matrix.det_fin_one]
    change IsUnit (coordinate x k 9)
    exact isUnit_iff_ne_zero.mpr h9

#print axioms qSlack_posSemidef
#print axioms rSlack_posSemidef

end DDT.Transfer
