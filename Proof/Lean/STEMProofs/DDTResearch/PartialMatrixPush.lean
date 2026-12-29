-- Module STEMProofs.DDTResearch.PartialMatrixPush, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Matrix.Order

/-! Congruence under a partial coordinate map, including discarded coordinates. -/

namespace DDT

open Matrix

variable {L V : Type*} [Fintype L] [Fintype V] [DecidableEq V]

def pushWeights (e : L → Option V) : Matrix V L ℝ :=
  fun v a => if e a = some v then 1 else 0

def pushMatrix (e : L → Option V) (M : Matrix L L ℝ) : Matrix V V ℝ :=
  pushWeights e * M * (pushWeights e)ᵀ

theorem push_psd (e : L → Option V) (M : Matrix L L ℝ) (hM : M.PosSemidef) :
    (pushMatrix e M).PosSemidef := by
  simpa only [pushMatrix, conjTranspose_eq_transpose_of_trivial] using
    hM.mul_mul_conjTranspose_same (pushWeights e)

theorem push_entry (e : L → Option V) (M : Matrix L L ℝ) (v w : V) :
    pushMatrix e M v w =
      ∑ a, ∑ b, if e a = some v ∧ e b = some w then M a b else 0 := by
  simp only [pushMatrix, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : e a = some v <;> by_cases hb : e b = some w <;>
    simp [pushWeights, ha, hb]

def PartialInjective (e : L → Option V) : Prop :=
  ∀ a b v, e a = some v → e b = some v → a = b

theorem push_diagonal (e : L → Option V) (M : Matrix L L ℝ)
    (he : PartialInjective e) (v : V) :
    pushMatrix e M v v = ∑ a, if e a = some v then M a a else 0 := by
  classical
  rw [push_entry]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : e a = some v
  · rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ hba
      have hb : e b ≠ some v := by
        intro hb
        exact hba (he b a v hb ha)
      simp [hb]
    · simp
  · simp [ha]

theorem push_unique_column (e : L → Option V) (M : Matrix L L ℝ)
    (v w : V) (k : L) (hk : ∀ a, e a = some w ↔ a = k) :
    pushMatrix e M v w = ∑ a, if e a = some v then M a k else 0 := by
  classical
  rw [push_entry]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : e a = some v <;> simp [ha, hk]

theorem push_unique_diagonal (e : L → Option V) (M : Matrix L L ℝ)
    (w : V) (k : L) (hk : ∀ a, e a = some w ↔ a = k) :
    pushMatrix e M w w = M k k := by
  classical
  rw [push_unique_column e M w w k hk]
  simp [hk]

theorem push_supported (e : L → Option V) (M : Matrix L L ℝ)
    (r : L → L → Prop) (s : V → V → Prop)
    (hM : ∀ a b, a ≠ b → ¬r a b → M a b = 0)
    (he : ∀ a b v w, e a = some v → e b = some w → r a b → s v w)
    (v w : V) (hne : v ≠ w) (hnot : ¬s v w) : pushMatrix e M v w = 0 := by
  rw [push_entry]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases ha : e a = some v
  · by_cases hb : e b = some w
    · have hab : a ≠ b := by
        intro hab
        subst b
        exact hne (Option.some.inj (ha.symm.trans hb))
      have hr : ¬r a b := fun hr => hnot (he a b v w ha hb hr)
      simp [ha, hb, hM a b hab hr]
    · simp [hb]
  · simp [ha]

#print axioms push_psd
#print axioms push_diagonal
#print axioms push_supported

end DDT
