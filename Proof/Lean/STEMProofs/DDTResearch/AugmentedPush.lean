-- Module STEMProofs.DDTResearch.AugmentedPush, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.PartialMatrixPush

/-! Partial vertex maps that preserve the common auxiliary coordinate. -/

namespace DDT

open Matrix

variable {L V : Type*} [Fintype L] [Fintype V] [DecidableEq V]

def augmentedMap (e : L → Option V) : L ⊕ Unit → Option (V ⊕ Unit)
  | .inl a => (e a).map Sum.inl
  | .inr _ => some (.inr ())

@[simp] theorem augmentedMap_vertex (e : L → Option V) (a : L) (v : V) :
    augmentedMap e (.inl a) = some (.inl v) ↔ e a = some v := by
  cases h : e a <;> simp [augmentedMap, h]

@[simp] theorem augmentedMap_handle_vertex (e : L → Option V) (v : V) :
    augmentedMap e (.inr ()) ≠ some (.inl v) := by simp [augmentedMap]

theorem augmentedMap_handle (e : L → Option V) (a : L ⊕ Unit) :
    augmentedMap e a = some (.inr ()) ↔ a = .inr () := by
  cases a with
  | inl a => cases h : e a <;> simp [augmentedMap, h]
  | inr u => cases u; simp [augmentedMap]

theorem augmentedMap_injective (e : L → Option V) (he : PartialInjective e) :
    PartialInjective (augmentedMap e) := by
  intro a b v ha hb
  cases v with
  | inr u =>
    cases u
    exact ((augmentedMap_handle e a).mp ha).trans ((augmentedMap_handle e b).mp hb).symm
  | inl v =>
    cases a with
    | inr u => cases u; exact False.elim (augmentedMap_handle_vertex e v ha)
    | inl a =>
      cases b with
      | inr u => cases u; exact False.elim (augmentedMap_handle_vertex e v hb)
      | inl b =>
        exact congrArg Sum.inl (he a b v ((augmentedMap_vertex e a v).mp ha)
          ((augmentedMap_vertex e b v).mp hb))

theorem augmented_push_diagonal (e : L → Option V)
    (M : Matrix (L ⊕ Unit) (L ⊕ Unit) ℝ) (he : PartialInjective e) (v : V) :
    pushMatrix (augmentedMap e) M (.inl v) (.inl v) =
      ∑ a : L, if e a = some v then M (.inl a) (.inl a) else 0 := by
  rw [push_diagonal _ _ (augmentedMap_injective e he)]
  simp [Fintype.sum_sum_type]

theorem augmented_push_handle (e : L → Option V)
    (M : Matrix (L ⊕ Unit) (L ⊕ Unit) ℝ) (v : V) :
    pushMatrix (augmentedMap e) M (.inl v) (.inr ()) =
      ∑ a : L, if e a = some v then M (.inl a) (.inr ()) else 0 := by
  rw [push_unique_column _ _ _ _ (.inr ()) (augmentedMap_handle e)]
  simp [Fintype.sum_sum_type]

theorem augmented_push_apex (e : L → Option V)
    (M : Matrix (L ⊕ Unit) (L ⊕ Unit) ℝ) :
    pushMatrix (augmentedMap e) M (.inr ()) (.inr ()) = M (.inr ()) (.inr ()) :=
  push_unique_diagonal _ _ _ _ (augmentedMap_handle e)

def augmentedRelation (r : L → L → Prop) : L ⊕ Unit → L ⊕ Unit → Prop
  | .inl a, .inl b => r a b
  | _, _ => True

theorem augmented_push_supported (e : L → Option V)
    (M : Matrix (L ⊕ Unit) (L ⊕ Unit) ℝ) (r : L → L → Prop) (s : V → V → Prop)
    (hM : ∀ a b, a ≠ b → ¬r a b → M (.inl a) (.inl b) = 0)
    (he : ∀ a b v w, e a = some v → e b = some w → r a b → s v w)
    (v w : V) (hne : v ≠ w) (hnot : ¬s v w) :
    pushMatrix (augmentedMap e) M (.inl v) (.inl w) = 0 := by
  apply push_supported _ _ (augmentedRelation r) (augmentedRelation s)
  · intro a b hab hr
    cases a with
    | inr u => exact False.elim (hr trivial)
    | inl a =>
      cases b with
      | inr u => exact False.elim (hr trivial)
      | inl b => exact hM a b (fun h => hab (congrArg Sum.inl h)) hr
  · intro a b v w ha hb hr
    cases v with
    | inr u => trivial
    | inl v =>
      cases w with
      | inr u => trivial
      | inl w =>
        cases a with
        | inr u => cases u; exact False.elim (augmentedMap_handle_vertex e v ha)
        | inl a =>
          cases b with
          | inr u => cases u; exact False.elim (augmentedMap_handle_vertex e w hb)
          | inl b =>
            exact he a b v w ((augmentedMap_vertex e a v).mp ha)
              ((augmentedMap_vertex e b w).mp hb) hr
  · exact fun h => hne (Sum.inl.inj h)
  · exact hnot

#print axioms augmented_push_diagonal
#print axioms augmented_push_supported

end DDT
