-- Module STEMProofs.DDTResearch.GlobalMemory, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.PentagonChain

/-! Every infinite d/t word gives a path through the twelve-letter memory graph. -/

namespace DDT.Global

abbrev Memory := Fin 4096
abbrev Bit := Fin 2

def encode : Alpha.Letter → Bit
  | .d => 0
  | .t => 1

def letter (u : Memory) : Alpha.Letter := if u.val % 2 = 0 then .d else .t

def shift (u : Memory) (b : Bit) : Memory :=
  ⟨(2*u.val+b.val)%4096, Nat.mod_lt _ (by decide)⟩

theorem shift_prefix (u : Memory) (b : Bit) :
    (shift u b).val / 2 = u.val % 2048 := by
  have hu := u.isLt
  have hb := b.isLt
  change ((2*u.val+b.val)%4096)/2 = u.val%2048
  omega

theorem shift_parity (u : Memory) (b : Bit) : (shift u b).val % 2 = b.val := by
  have hu := u.isLt
  have hb := b.isLt
  change ((2*u.val+b.val)%4096)%2 = b.val
  omega

theorem shift_letter (u : Memory) (a : Alpha.Letter) : letter (shift u (encode a)) = a := by
  unfold letter
  rw [shift_parity]
  cases a <;> rfl

def path (w : Word) : ℕ → Memory
  | 0 => ⟨(encode (w 0)).val, by have h := (encode (w 0)).isLt; omega⟩
  | n+1 => shift (path w n) (encode (w (n+1)))

theorem path_zero (w : Word) : (path w 0).val = (encode (w 0)).val := rfl

theorem path_succ (w : Word) (n : ℕ) :
    path w (n+1) = shift (path w n) (encode (w (n+1))) := rfl

theorem path_letter (w : Word) (n : ℕ) : letter (path w n) = w n := by
  cases n with
  | zero => cases h : w 0 <;> simp [path, letter, h, encode]
  | succ n => exact shift_letter (path w n) (w (n+1))

theorem path_initial_prefix (w : Word) : (path w 0).val / 2 = 0 := by
  rw [path_zero]
  have h := (encode (w 0)).isLt
  omega

theorem path_interface (w : Word) (n : ℕ) :
    (path w (n+1)).val / 2 = (path w n).val % 2048 :=
  shift_prefix _ _

theorem path_orientation (w : Word) (n : ℕ) :
    ((path w (n+1)).val / 2 % 2 = 0) ↔ w n = .d := by
  rw [path_interface]
  have hmod : (path w n).val % 2048 % 2 = (path w n).val % 2 := by omega
  rw [hmod, ← path_letter w n]
  unfold letter
  split_ifs <;> simp_all

#print axioms path_letter
#print axioms path_interface
#print axioms path_orientation

end DDT.Global
