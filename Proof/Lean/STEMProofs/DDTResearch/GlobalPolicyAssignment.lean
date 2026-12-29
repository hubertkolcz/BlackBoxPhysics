-- Module STEMProofs.DDTResearch.GlobalPolicyAssignment, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalPolicyParameters
import STEMProofs.DDTResearch.GlobalMatrixData
import STEMProofs.DDTResearch.GlobalChainBound

/-! The checked finite policy interpreted on the twelve-letter memory graph.
The scalar apex is identified with the actual matrix assignment. -/

namespace DDT.Global.Policy

open GlobalPolicyNumeric

noncomputable def d (u : Memory) : ℝ := realApex parameters u.val
noncomputable def psi (u : Memory) : ℝ := realPotential parameters u.val
noncomputable def phi (u : Memory) (s : Fin 3) : ℝ := realPhi u.val s.val
noncomputable def rate (u : Memory) (c : Bit) : ℝ := realRate u.val c.val

def a (u : Memory) (c : Bit) (s : Fin 3) : Bool := moveA u.val c.val s.val
def b (u : Memory) (c : Bit) (s : Fin 3) : Bool := moveB u.val c.val s.val
def x (u : Memory) (c : Bit) (s : Fin 3) : Bool := moveX u.val c.val s.val

theorem local_bound (u : Memory) (c : Bit) :
    d (shift u c) + psi (shift u c) - psi u - rate u c ≤
      Transfer.dualObjective Transfer.isolatedRoot / 3 - 4 / 3 :=
  actual_local_bound u c

theorem policy_bound (u : Memory) (c : Bit) (s : Fin 3) :
    Alpha.allowed s (a u c s) (b u c s) (x u c s) = true ∧
    rate u c ≤ (Alpha.gain (a u c s) (b u c s) (x u c s) : ℝ) +
      phi (shift u c) (Alpha.output (letter u) (a u c s) (b u c s)) - phi u s :=
  actual_policy_choice u c s

theorem apex_eq (u : Memory) :
    d u = Q Transfer.isolatedRoot u.val 4 4 + R Transfer.isolatedRoot u.val 3 3 := by
  unfold d
  by_cases h0 : u.val = 585
  · rw [h0]
    change affineValue parameters (3 • affineVariable 4) / 3 = _
    rw [affineValue_nsmul, affineValue_variable]
    norm_num [parameters, Q, R, Transfer.globalAnchor]
    rfl
  by_cases h1 : u.val = 1170
  · rw [h1]
    change affineValue parameters (3 • affineVariable 2) / 3 = _
    rw [affineValue_nsmul, affineValue_variable]
    norm_num [parameters, Q, R, Transfer.globalAnchor]
    rfl
  by_cases h2 : u.val = 2340
  · rw [h2]
    change affineValue parameters (3 • affineVariable 3) / 3 = _
    rw [affineValue_nsmul, affineValue_variable]
    norm_num [parameters, Q, R, Transfer.globalAnchor]
    rfl
  simp only [realApex, apexThree, h0, h1, h2, if_false,
    affineValue_scalar parameters parameters_zero, Q, R]
  change ((3 * apexInteger u.val : Int) : ℝ) / (denominator : ℝ) / 3 =
    (GlobalNumeric.qFreeEntry u.val 3 : ℝ) / (GlobalNumeric.denominator : ℝ) +
    (GlobalNumeric.rFreeEntry u.val 7 : ℝ) / (GlobalNumeric.denominator : ℝ)
  norm_num only [apexInteger, denominator, GlobalNumeric.denominator, Int.cast_mul,
    Int.cast_add, Int.cast_ofNat]
  ring

#print axioms local_bound
#print axioms policy_bound
#print axioms apex_eq

end DDT.Global.Policy
