-- Module STEMProofs.DDTResearch.GlobalMatrixData, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalAnchorSemantics
import STEMProofs.DDTResearch.GlobalNumericSemantics

/-! The real matrix assignment, with the three transfer phases inserted exactly. -/

namespace DDT.Global

open Matrix
open Transfer

noncomputable def interface (x : Point) (node : Nat) (j : Fin 4) : ℝ :=
  if node = 292 then globalAnchor x 1 ⟨j.val, by omega⟩ else
  if node = 585 then globalAnchor x 2 ⟨j.val, by omega⟩ else
  if node = 1170 then globalAnchor x 0 ⟨j.val, by omega⟩ else
  (GlobalNumeric.interfaceEntry node j.val : ℝ) / (GlobalNumeric.denominator : ℝ)

noncomputable def qUpper (x : Point) (node i j : Nat) : ℝ :=
  let direct := node / 2 % 2 = 0
  let incoming := node / 2
  let outgoing := node % 2048
  let r (k : Nat) : ℝ := (GlobalNumeric.rFreeEntry node k : ℝ) / (GlobalNumeric.denominator : ℝ)
  let q (k : Nat) : ℝ := (GlobalNumeric.qFreeEntry node k : ℝ) / (GlobalNumeric.denominator : ℝ)
  match i, j with
  | 0, 0 => 1 - interface x incoming (if direct then 0 else 2)
  | 0, 1 => q 0
  | 0, 2 => q 1
  | 0, 4 => 1 - interface x incoming (if direct then 1 else 3)
  | 1, 1 => 1 - interface x incoming (if direct then 2 else 0) - r 0
  | 1, 3 => -r 1
  | 1, 4 => 1 - interface x incoming (if direct then 3 else 1) - r 3
  | 2, 2 => interface x outgoing 0
  | 2, 3 => q 2
  | 2, 4 => interface x outgoing 1
  | 3, 3 => interface x outgoing 2 - r 4
  | 3, 4 => interface x outgoing 3 - r 6
  | 4, 4 => q 3
  | _, _ => 0

noncomputable def qConstruct (x : Point) (node : Nat) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => qUpper x node (min i.val j.val) (max i.val j.val)

noncomputable def Q (x : Point) (node : Nat) : Matrix (Fin 5) (Fin 5) ℝ :=
  if node = 585 then Transfer.Q x 2 else
  if node = 1170 then Transfer.Q x 0 else
  if node = 2340 then Transfer.Q x 1 else qConstruct x node

noncomputable def R (x : Point) (node : Nat) : Matrix (Fin 4) (Fin 4) ℝ :=
  if node = 585 then Transfer.R x 2 else
  if node = 1170 then Transfer.R x 0 else
  if node = 2340 then Transfer.R x 1 else GlobalNumeric.realR node

theorem interface_error (node : Nat) (j : Fin 4) :
    |interface isolatedRoot node j - (GlobalAnchorNumeric.interfaceInteger node j.val : ℝ) /
      (GlobalAnchorNumeric.scale : ℝ)| ≤ (2 : ℝ) / (GlobalAnchorNumeric.scale : ℝ) := by
  by_cases h1 : node = 292
  · subst node
    exact isolatedRoot_anchor_enclosure 1 ⟨j.val, by omega⟩
  by_cases h2 : node = 585
  · subst node
    exact isolatedRoot_anchor_enclosure 2 ⟨j.val, by omega⟩
  by_cases h0 : node = 1170
  · subst node
    exact isolatedRoot_anchor_enclosure 0 ⟨j.val, by omega⟩
  simp only [interface, GlobalAnchorNumeric.interfaceInteger, h1, h2, h0, if_false]
  change |(GlobalNumeric.interfaceEntry node j.val : ℝ) / (1000000000000 : ℝ) -
    (GlobalNumeric.interfaceEntry node j.val : ℝ) / (1000000000000 : ℝ)| ≤ 2 / (1000000000000 : ℝ)
  norm_num

theorem qConstruct_hermitian (x : Point) (node : Nat) : (qConstruct x node).IsHermitian := by
  ext i j
  change qUpper x node (min j.val i.val) (max j.val i.val) =
    qUpper x node (min i.val j.val) (max i.val j.val)
  rw [min_comm, max_comm]

theorem nonexceptional_interfaces (node : Nat) (hn : node < 4096)
    (hc : GlobalNumeric.cycleNode node = false) (hv : GlobalNumeric.variableQNode node = false) :
    node / 2 ≠ 292 ∧ node / 2 ≠ 585 ∧ node / 2 ≠ 1170 ∧
    node % 2048 ≠ 292 ∧ node % 2048 ≠ 585 ∧ node % 2048 ≠ 1170 := by
  simp only [GlobalNumeric.cycleNode, GlobalNumeric.variableQNode, decide_eq_false_iff_not,
    not_or] at hc hv
  omega

theorem interface_eq_raw (x : Point) (node : Nat) (j : Fin 4)
    (h1 : node ≠ 292) (h2 : node ≠ 585) (h0 : node ≠ 1170) :
    interface x node j = (GlobalNumeric.interfaceEntry node j.val : ℝ) /
      (GlobalNumeric.denominator : ℝ) := by simp only [interface, h1, h2, h0, if_false]

theorem qConstruct_eq_realQ (x : Point) (node : Nat) (hn : node < 4096)
    (hc : GlobalNumeric.cycleNode node = false) (hv : GlobalNumeric.variableQNode node = false) :
    qConstruct x node = GlobalNumeric.realQ node := by
  obtain ⟨h1, h2, h0, g1, g2, g0⟩ := nonexceptional_interfaces node hn hc hv
  have hi (j : Fin 4) := interface_eq_raw x (node/2) j h1 h2 h0
  have ho (j : Fin 4) := interface_eq_raw x (node%2048) j g1 g2 g0
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qConstruct, qUpper, GlobalNumeric.realQ, GlobalNumeric.qEntry, GlobalNumeric.qUpper,
      hi, ho, GlobalNumeric.denominator] <;>
    (try split_ifs) <;> norm_num <;> ring

theorem qConstruct_posDef_of_nonexceptional (x : Point) (node : Nat) (hn : node < 4096)
    (hc : GlobalNumeric.cycleNode node = false) (hv : GlobalNumeric.variableQNode node = false)
    (hr : GlobalNumeric.rowOK node = true) : (qConstruct x node).PosDef := by
  rw [qConstruct_eq_realQ x node hn hc hv]
  exact GlobalNumeric.realQ_posDef_of_row node hc hv hr

theorem noncycle_R_posDef (x : Point) (node : Nat)
    (hc : GlobalNumeric.cycleNode node = false) (hr : GlobalNumeric.rowOK node = true) :
    (R x node).PosDef := by
  have hnot := hc
  simp only [GlobalNumeric.cycleNode, decide_eq_false_iff_not, not_or] at hnot
  simp only [R, hnot.1, hnot.2.1, hnot.2.2, if_false]
  exact GlobalNumeric.realR_posDef_of_row node hc hr

#print axioms interface_error
#print axioms nonexceptional_interfaces
#print axioms qConstruct_eq_realQ

end DDT.Global
