-- Module STEMProofs.DDTResearch.GlobalMatrixAssembly, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalMatrixData
import STEMProofs.DDTResearch.GlobalMemory
import STEMProofs.DDTResearch.ChainThetaUpper

/-! Exact support and vertex masses of the global matrix assignment along every word. -/

namespace DDT.Global

open Matrix Transfer

noncomputable def diagonalMass (x : Point) (node : Nat) : Fin 5 → ℝ :=
  ![1 - interface x (node / 2) (if node / 2 % 2 = 0 then 0 else 2),
    1 - interface x (node / 2) (if node / 2 % 2 = 0 then 2 else 0),
    interface x (node % 2048) 0, interface x (node % 2048) 2, 1]

noncomputable def handleMass (x : Point) (node : Nat) : Fin 5 → ℝ :=
  ![1 - interface x (node / 2) (if node / 2 % 2 = 0 then 1 else 3),
    1 - interface x (node / 2) (if node / 2 % 2 = 0 then 3 else 1),
    interface x (node % 2048) 1, interface x (node % 2048) 3, 1]

theorem matrix_zero_support (x : Point)
    (hx : ∀ k j, Transfer.constraint x k j = 0) (node : Nat) :
    Q x node 1 2 = 0 ∧ Q x node 0 3 = 0 ∧
      Q x node 1 3 + R x node 0 1 = 0 := by
  have hc (k : Fin 3) : Transfer.Q x k 1 2 = 0 ∧ Transfer.Q x k 0 3 = 0 ∧
      Transfer.Q x k 1 3 + Transfer.R x k 0 1 = 0 :=
    ⟨hx k 2, hx k 3, hx k 4⟩
  by_cases h1 : node = 585
  · subst node
    simpa [Q, R] using hc 2
  by_cases h2 : node = 1170
  · subst node
    simpa [Q, R] using hc 0
  by_cases h3 : node = 2340
  · subst node
    simpa [Q, R] using hc 1
  simp only [Q, R, h1, h2, h3, if_false]
  norm_num [qConstruct, qUpper, GlobalNumeric.realR, GlobalNumeric.rEntry,
    GlobalNumeric.rUpper]

theorem matrix_diagonal_mass (x : Point)
    (hx : ∀ k j, Transfer.constraint x k j = 0) (node : Nat) :
    tileDiagonal (Q x node) (R x node) = diagonalMass x node := by
  have h22 (k : Fin 3) : Transfer.R x k 2 2 = 1 := by
    have h := hx k 0
    change Transfer.R x k 2 2 - 1 = 0 at h
    linarith
  have hi (k : Fin 3) := hx k 5
  have hj (k : Fin 3) := hx k 6
  by_cases h1 : node = 585
  · subst node
    have ha := hi 1
    have hb := hj 1
    norm_num [Transfer.constraint, Transfer.next, Transfer.targetA, Transfer.targetB, Fin.ext_iff] at ha hb
    change Transfer.Q x 1 2 2 + Transfer.Q x 2 0 0 - 1 = 0 at ha
    change Transfer.Q x 1 3 3 + Transfer.R x 1 1 1 +
      Transfer.Q x 2 1 1 + Transfer.R x 2 0 0 - 1 = 0 at hb
    ext i
    fin_cases i <;>
      norm_num [Q, R, tileDiagonal, diagonalMass, interface, globalAnchor, h22] <;> linarith
  by_cases h2 : node = 1170
  · subst node
    have ha := hi 2
    have hb := hj 2
    norm_num [Transfer.constraint, Transfer.next, Transfer.targetA, Transfer.targetB, Fin.ext_iff] at ha hb
    ext i
    fin_cases i <;>
      norm_num [Q, R, tileDiagonal, diagonalMass, interface, globalAnchor, h22] <;> linarith
  by_cases h3 : node = 2340
  · subst node
    have ha := hi 0
    have hb := hj 0
    norm_num [Transfer.constraint, Transfer.next, Transfer.targetA, Transfer.targetB, Fin.ext_iff] at ha hb
    ext i
    fin_cases i <;>
      norm_num [Q, R, tileDiagonal, diagonalMass, interface, globalAnchor, h22] <;> linarith
  simp only [Q, R, h1, h2, h3, if_false]
  ext i
  fin_cases i <;>
    norm_num [tileDiagonal, diagonalMass, qConstruct, qUpper,
      GlobalNumeric.realR, GlobalNumeric.rEntry, GlobalNumeric.rUpper,
      GlobalNumeric.denominator]

theorem matrix_handle_mass (x : Point)
    (hx : ∀ k j, Transfer.constraint x k j = 0) (node : Nat) :
    tileHandle (Q x node) (R x node) = handleMass x node := by
  have h23 (k : Fin 3) : Transfer.R x k 2 3 = 1 := by
    have h := hx k 1
    change Transfer.R x k 2 3 - 1 = 0 at h
    linarith
  have hi (k : Fin 3) := hx k 7
  have hj (k : Fin 3) := hx k 8
  by_cases h1 : node = 585
  · subst node
    have ha := hi 1
    have hb := hj 1
    norm_num [Transfer.constraint, Transfer.next, Transfer.targetA, Transfer.targetB, Fin.ext_iff] at ha hb
    change Transfer.Q x 1 2 4 + Transfer.Q x 2 0 4 - 1 = 0 at ha
    change Transfer.Q x 1 3 4 + Transfer.R x 1 1 3 +
      Transfer.Q x 2 1 4 + Transfer.R x 2 0 3 - 1 = 0 at hb
    ext i
    fin_cases i <;>
      norm_num [Q, R, tileHandle, handleMass, interface, globalAnchor, h23] <;> linarith
  by_cases h2 : node = 1170
  · subst node
    have ha := hi 2
    have hb := hj 2
    norm_num [Transfer.constraint, Transfer.next, Transfer.targetA, Transfer.targetB, Fin.ext_iff] at ha hb
    ext i
    fin_cases i <;>
      norm_num [Q, R, tileHandle, handleMass, interface, globalAnchor, h23] <;> linarith
  by_cases h3 : node = 2340
  · subst node
    have ha := hi 0
    have hb := hj 0
    norm_num [Transfer.constraint, Transfer.next, Transfer.targetA, Transfer.targetB, Fin.ext_iff] at ha hb
    ext i
    fin_cases i <;>
      norm_num [Q, R, tileHandle, handleMass, interface, globalAnchor, h23] <;> linarith
  simp only [Q, R, h1, h2, h3, if_false]
  ext i
  fin_cases i <;>
    norm_num [tileHandle, handleMass, qConstruct, qUpper,
      GlobalNumeric.realR, GlobalNumeric.rEntry, GlobalNumeric.rUpper,
      GlobalNumeric.denominator]


theorem interface_mass_compatible (x : Point) (a b : Fin 4) (w : Word) :
    VertexMassCompatible w
      ![1 - interface x 0 a, 1 - interface x 0 b,
        interface x 0 a, interface x 0 b, 1]
      (fun k => ![
        1 - interface x ((path w k).val / 2)
          (if (path w k).val / 2 % 2 = 0 then a else b),
        1 - interface x ((path w k).val / 2)
          (if (path w k).val / 2 % 2 = 0 then b else a),
        interface x ((path w k).val % 2048) a,
        interface x ((path w k).val % 2048) b, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change interface x 0 a + (1 - interface x ((path w 0).val / 2)
      (if (path w 0).val / 2 % 2 = 0 then a else b)) = 1
    rw [path_initial_prefix]
    norm_num
  · change interface x 0 b + (1 - interface x ((path w 0).val / 2)
      (if (path w 0).val / 2 % 2 = 0 then b else a)) = 1
    rw [path_initial_prefix]
    norm_num
  · intro k
    change interface x ((path w k).val % 2048) a +
      (if w k = .d then
        1 - interface x ((path w (k + 1)).val / 2)
          (if (path w (k + 1)).val / 2 % 2 = 0 then a else b)
      else
        1 - interface x ((path w (k + 1)).val / 2)
          (if (path w (k + 1)).val / 2 % 2 = 0 then b else a)) = 1
    by_cases hw : w k = .d
    · have ho := (path_orientation w k).mpr hw
      simp only [hw, ho, if_true]
      rw [path_interface]
      ring
    · have ho : ¬(path w (k + 1)).val / 2 % 2 = 0 :=
        fun h => hw ((path_orientation w k).mp h)
      simp only [hw, ho, if_false]
      rw [path_interface]
      ring
  · intro k
    change interface x ((path w k).val % 2048) b +
      (if w k = .d then
        1 - interface x ((path w (k + 1)).val / 2)
          (if (path w (k + 1)).val / 2 % 2 = 0 then b else a)
      else
        1 - interface x ((path w (k + 1)).val / 2)
          (if (path w (k + 1)).val / 2 % 2 = 0 then a else b)) = 1
    by_cases hw : w k = .d
    · have ho := (path_orientation w k).mpr hw
      simp only [hw, ho, if_true]
      rw [path_interface]
      ring
    · have ho : ¬(path w (k + 1)).val / 2 % 2 = 0 :=
        fun h => hw ((path_orientation w k).mp h)
      simp only [hw, ho, if_false]
      rw [path_interface]
      ring
  · intro k
    rfl

theorem path_diagonal_compatible (w : Word) :
    VertexMassCompatible w (tileDiagonal (Q isolatedRoot 0) (R isolatedRoot 0))
      (fun k => tileDiagonal (Q isolatedRoot (path w k).val)
        (R isolatedRoot (path w k).val)) := by
  simp_rw [matrix_diagonal_mass isolatedRoot isolatedRoot_feasible]
  simpa only [diagonalMass, Nat.zero_div, Nat.zero_mod, if_pos rfl, if_true] using
    interface_mass_compatible isolatedRoot 0 2 w

theorem path_handle_compatible (w : Word) :
    VertexMassCompatible w (tileHandle (Q isolatedRoot 0) (R isolatedRoot 0))
      (fun k => tileHandle (Q isolatedRoot (path w k).val)
        (R isolatedRoot (path w k).val)) := by
  simp_rw [matrix_handle_mass isolatedRoot isolatedRoot_feasible]
  simpa only [handleMass, Nat.zero_div, Nat.zero_mod, if_pos rfl, if_true] using
    interface_mass_compatible isolatedRoot 1 3 w

theorem isolatedRoot_zero_support (node : Nat) :
    Q isolatedRoot node 1 2 = 0 ∧ Q isolatedRoot node 0 3 = 0 ∧
      Q isolatedRoot node 1 3 + R isolatedRoot node 0 1 = 0 :=
  matrix_zero_support isolatedRoot isolatedRoot_feasible node

theorem theta_upper_of_global_psd
    (hQ : ∀ node, node < 4096 → (Q isolatedRoot node).PosSemidef)
    (hR : ∀ node, node < 4096 → (R isolatedRoot node).PosSemidef)
    (w : Word) (n : ℕ) :
    lovaszTheta (chainGraph n w) ≤
      Q isolatedRoot 0 4 4 + R isolatedRoot 0 3 3 +
      (∑ k ∈ Finset.range n, (Q isolatedRoot (path w k).val 4 4 +
        R isolatedRoot (path w k).val 3 3)) +
      (Q isolatedRoot (path w n).val 4 4 + R isolatedRoot (path w n).val 3 3) := by
  exact chain_theta_upper n w (Q isolatedRoot 0) (R isolatedRoot 0)
    (fun k => Q isolatedRoot (path w k).val) (fun k => R isolatedRoot (path w k).val)
    (hQ 0 (by decide)) (hR 0 (by decide))
    (fun k => hQ _ (path w k).isLt) (fun k => hR _ (path w k).isLt)
    (isolatedRoot_zero_support 0) (fun k => isolatedRoot_zero_support (path w k).val)
    (path_diagonal_compatible w) (path_handle_compatible w)

#print axioms matrix_zero_support
#print axioms matrix_diagonal_mass
#print axioms matrix_handle_mass
#print axioms path_diagonal_compatible
#print axioms path_handle_compatible
#print axioms theta_upper_of_global_psd

end DDT.Global
