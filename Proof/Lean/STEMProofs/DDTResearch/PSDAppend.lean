-- Module STEMProofs.DDTResearch.PSDAppend, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.PSDGlue

/-! Append new coordinates to an existing PSD matrix through a positive separator. -/

namespace DDT

open Matrix

variable {S V W : Type*} [Fintype S] [Fintype V] [Fintype W] [DecidableEq S]

theorem exists_psd_append (M : Matrix V V ℝ) (N : Matrix (S ⊕ W) (S ⊕ W) ℝ)
    (e : S → V) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hC : (N.submatrix (Sum.inl : S → S ⊕ W) Sum.inl).PosDef)
    (hmatch : ∀ s t, N (.inl s) (.inl t) = M (e s) (e t)) :
    ∃ P : Matrix (V ⊕ W) (V ⊕ W) ℝ, P.PosSemidef ∧
      (∀ v z, P (.inl v) (.inl z) = M v z) ∧
      (∀ s t, P (Sum.map e id s) (Sum.map e id t) = N s t) := by
  let C := N.submatrix (Sum.inl : S → S ⊕ W) Sum.inl
  let D := M.submatrix id e
  let E := N.submatrix (Sum.inl : S → S ⊕ W) Sum.inr
  let F := N.submatrix (Sum.inr : W → S ⊕ W) Sum.inr
  have hm : ∀ v z, M z v = M v z := fun v z => by simpa using hM.isHermitian.apply v z
  have hn : ∀ s t, N t s = N s t := fun s t => by simpa using hN.isHermitian.apply s t
  have hleft : (fromBlocks C Dᵀ D M).PosSemidef := by
    have heq : fromBlocks C Dᵀ D M = M.submatrix (Sum.elim e id) (Sum.elim e id) := by
      ext (i | i) (j | j)
      · exact hmatch i j
      · exact hm (e i) j
      · rfl
      · rfl
    rw [heq]
    exact hM.submatrix _
  have hright : (fromBlocks C E Eᵀ F).PosSemidef := by
    have heq : fromBlocks C E Eᵀ F = N := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · exact hn (.inr i) (.inl j)
      · rfl
    rw [heq]
    exact hN
  let P := fromBlocks M (D * C⁻¹ * E) (Eᵀ * C⁻¹ * Dᵀ) F
  have hP : P.PosSemidef := by
    have h := glue_psd_over_posDef C Dᵀ E M F hC (by simpa using hleft) hright
    have hs := h.submatrix (Sum.inr : V ⊕ W → S ⊕ (V ⊕ W))
    convert hs using 1
    ext i j
    simp [P, Matrix.submatrix]
  let : Invertible C := hC.isUnit.invertible
  have hrows : D.submatrix e id = C := by
    ext s t
    exact (hmatch s t).symm
  have hcross : (D * C⁻¹ * E).submatrix e id = E := by
    calc
      _ = D.submatrix e id * C⁻¹ * E := by
        ext s w
        simp only [Matrix.submatrix, Matrix.mul_apply]
        rfl
      _ = E := by rw [hrows, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  refine ⟨P, hP, fun _ _ => rfl, ?_⟩
  intro s t
  cases s with
  | inl s =>
    cases t with
    | inl t => exact (hmatch s t).symm
    | inr w => exact congrFun (congrFun hcross s) w
  | inr w =>
    cases t with
    | inr z => rfl
    | inl s =>
      change P (.inr w) (.inl (e s)) = N (.inr w) (.inl s)
      have hp := hP.isHermitian.apply (.inl (e s)) (.inr w)
      have hx : P (.inl (e s)) (.inr w) = N (.inl s) (.inr w) :=
        congrFun (congrFun hcross s) w
      simpa only [star_trivial, hx, hn (.inr w) (.inl s)] using hp

#print axioms exists_psd_append

end DDT
