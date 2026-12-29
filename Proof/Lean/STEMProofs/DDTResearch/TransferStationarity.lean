-- Module STEMProofs.DDTResearch.TransferStationarity, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.TransferFeasibility
import STEMProofs.DDTResearch.TransferSlack
import STEMProofs.DDTResearch.KernelPSD

/-! Identification of the 39 stationarity equations with the primal kernels. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DDT.Transfer

open Matrix

def stationarityIndex (k : Fin 3) (i : Fin 13) : Fin 66 :=
  ⟨27 + 13 * k.val + i.val, by omega⟩

def qVariable (i : Fin 5) (j : Fin 2) : Fin 13 :=
  if i = 0 then 0 else ⟨2 * i.val + j.val - 1, by omega⟩

theorem q_stationarity (x : Point) (k : Fin 3) (i : Fin 5) (j : Fin 2)
    (hactive : i ≠ 0 ∨ j = 0) :
    (qSlack x k * qFactor x k) i j = rawPolynomial x (stationarityIndex k (qVariable i j)) := by
  have htwo : ∀ h : 2 < 66, x (⟨2, h⟩ : Fin 66) = x 2 := fun _ => rfl
  simp only [Matrix.mul_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals try { norm_num [Fin.ext_iff] at hactive }
  all_goals
    norm_num [qSlack, qSlackUpper, qFactor, coordinate, inputDiagA, inputDiagB,
      inputHandleA, inputHandleB, previous, multiplier, qVariable, stationarityIndex,
      rawPolynomial, extendedVariable, RootNumeric.polynomialTerms, Fin.sum_univ_succ] <;>
    norm_num [Fin.succ, Fin.ext_iff] <;> (try simp only [htwo]) <;> ring

theorem r_stationarity (x : Point) (k : Fin 3) (i : Fin 4) :
    (rSlack x k * rFactor x k) i () =
      rawPolynomial x (stationarityIndex k ⟨9 + i.val, by omega⟩) := by
  have htwo : ∀ h : 2 < 66, x (⟨2, h⟩ : Fin 66) = x 2 := fun _ => rfl
  simp only [Matrix.mul_apply]
  fin_cases k <;> fin_cases i <;>
    norm_num [rSlack, rSlackUpper, rFactor, coordinate, inputDiagB, inputHandleB,
      previous, multiplier, stationarityIndex, rawPolynomial, extendedVariable,
      RootNumeric.polynomialTerms, Fin.sum_univ_succ] <;>
    norm_num [Fin.succ, Fin.ext_iff] <;> (try simp only [htwo]) <;> ring

theorem r_kernel (x : Point) (hx : rawPolynomial x = 0) (k : Fin 3) :
    rSlack x k * rFactor x k = 0 := by
  ext i u
  cases u
  rw [r_stationarity, hx]
  rfl

theorem q_kernel (x : Point) (hx : rawPolynomial x = 0) (k : Fin 3)
    (hpivot : coordinate x k 0 ≠ 0) : qSlack x k * qFactor x k = 0 := by
  have hu : qSlack x k *ᵥ (fun i => qFactor x k i 0) = 0 := by
    funext i
    change (qSlack x k * qFactor x k) i 0 = 0
    rw [q_stationarity x k i 0 (Or.inr rfl), hx]
    rfl
  have hv : ∀ i, i ≠ 0 → (qSlack x k *ᵥ (fun j => qFactor x k j 1)) i = 0 := by
    intro i hi
    change (qSlack x k * qFactor x k) i 1 = 0
    rw [q_stationarity x k i 1 (Or.inl hi), hx]
    rfl
  have hfull := symmetric_kernel_completion (qSlack x k) (qSlack_symmetric x k)
    (fun i => qFactor x k i 0) (fun i => qFactor x k i 1) 0 hu hv
    (by simpa [qFactor] using hpivot)
  ext i j
  fin_cases j
  · exact congrFun hu i
  · exact congrFun hfull i

#print axioms q_stationarity
#print axioms r_stationarity
#print axioms q_kernel
#print axioms r_kernel

end DDT.Transfer
