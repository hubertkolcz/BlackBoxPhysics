-- Module STEMProofs.DDTResearch.GlobalAnchorNumeric, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.RootNumerics
import STEMProofs.DDTResearch.GlobalNumericData
import Mathlib.Tactic.IntervalCases

/- Literal center arithmetic for 12 interface entries and 3 apices.
Root input SHA256: e5a97b0de2e1e40d46b74611108b371aa62ee41ca0f505eb9c408fb1c563cf85
Global certificate SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
No real-root containment or full global theorem is asserted here.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalAnchorNumeric

def scale : Int := 1000000000000
def anchorIntegers : Array (Array Int) := #[#[95882664248, 95882664248, 189931867605, 189931867605, 1104176737833], #[904117335751, 904117335751, 810068132394, 810068132394, 2001339132049], #[93065114113, 93065114113, 906934885886, 906934885886, 1104176737833]]
def anchorInteger (k j : Nat) : Int := (anchorIntegers.getD k #[]).getD j 0
def tLower : Int := 4209692600000
def tUpper : Int := 4209692700000

def centerInteger (i : Nat) : Int := RootNumeric.centerNumerators.getD i 0
def qFactorInteger (k i j : Nat) : Int :=
  if i = 0 then (if j = 0 then centerInteger (13*k) else 0)
  else centerInteger (13*k+2*i+j-1)
def qGramInteger (k i j : Nat) : Int :=
  qFactorInteger k i 0 * qFactorInteger k j 0 + qFactorInteger k i 1 * qFactorInteger k j 1
def rGramInteger (k i j : Nat) : Int := centerInteger (13*k+9+i) * centerInteger (13*k+9+j)
def anchorNumerator (k j : Nat) : Int :=
  match j with
  | 0 => qGramInteger k 2 2
  | 1 => qGramInteger k 2 4
  | 2 => qGramInteger k 3 3 + rGramInteger k 1 1
  | 3 => qGramInteger k 3 4 + rGramInteger k 1 3
  | _ => qGramInteger k 4 4 + rGramInteger k 3 3

def centerBoundsOK : Bool := (List.range 39).all (fun i =>
  decide (RootNumeric.magnitude (centerInteger i) ≤ 10 * RootNumeric.denominator))
def anchorRowOK (k : Nat) : Bool := (List.range 5).all (fun j =>
  decide (RootNumeric.magnitude (anchorNumerator k j * scale -
    anchorInteger k j * RootNumeric.denominator^2) ≤ RootNumeric.denominator^2))
def objectiveBoundsOK : Bool :=
  decide (tLower ≤ anchorInteger 0 4 + anchorInteger 1 4 + anchorInteger 2 4 - 6 ∧
    anchorInteger 0 4 + anchorInteger 1 4 + anchorInteger 2 4 + 6 ≤ tUpper)

def interfaceInteger (node j : Nat) : Int :=
  if node = 292 then anchorInteger 1 j else
  if node = 585 then anchorInteger 2 j else
  if node = 1170 then anchorInteger 0 j else GlobalNumeric.interfaceEntry node j

def variableQUpper (node i j : Nat) : Int :=
  let direct := node / 2 % 2 = 0
  let incoming := node / 2
  let outgoing := node % 2048
  match i, j with
  | 0, 0 => scale - interfaceInteger incoming (if direct then 0 else 2)
  | 0, 1 => GlobalNumeric.qFreeEntry node 0
  | 0, 2 => GlobalNumeric.qFreeEntry node 1
  | 0, 4 => scale - interfaceInteger incoming (if direct then 1 else 3)
  | 1, 1 => scale - interfaceInteger incoming (if direct then 2 else 0) - GlobalNumeric.rFreeEntry node 0
  | 1, 3 => -GlobalNumeric.rFreeEntry node 1
  | 1, 4 => scale - interfaceInteger incoming (if direct then 3 else 1) - GlobalNumeric.rFreeEntry node 3
  | 2, 2 => interfaceInteger outgoing 0
  | 2, 3 => GlobalNumeric.qFreeEntry node 2
  | 2, 4 => interfaceInteger outgoing 1
  | 3, 3 => interfaceInteger outgoing 2 - GlobalNumeric.rFreeEntry node 4
  | 3, 4 => interfaceInteger outgoing 3 - GlobalNumeric.rFreeEntry node 6
  | 4, 4 => GlobalNumeric.qFreeEntry node 3
  | _, _ => 0

def variableQEntry (node i j : Nat) : Int := variableQUpper node (min i j) (max i j)
def safeQEntry (node i j : Nat) : Int := variableQEntry node i j - if i = j then 100 else 0
def safeQOK (node : Nat) : Bool := GlobalNumeric.minorsOK (safeQEntry node) 5

theorem center_bounds_certificate : centerBoundsOK = true := by decide +kernel
theorem anchor_row_certificate_0 : anchorRowOK 0 = true := by decide +kernel
theorem anchor_row_certificate_1 : anchorRowOK 1 = true := by decide +kernel
theorem anchor_row_certificate_2 : anchorRowOK 2 = true := by decide +kernel
theorem objective_bounds_certificate : objectiveBoundsOK = true := by decide +kernel

theorem anchor_row_certificate (k : Nat) (hk : k < 3) : anchorRowOK k = true := by
  interval_cases k
  · exact anchor_row_certificate_0
  · exact anchor_row_certificate_1
  · exact anchor_row_certificate_2

theorem safe_q_certificate_292 : safeQOK 292 = true := by decide +kernel
theorem safe_q_certificate_584 : safeQOK 584 = true := by decide +kernel
theorem safe_q_certificate_1171 : safeQOK 1171 = true := by decide +kernel
theorem safe_q_certificate_2341 : safeQOK 2341 = true := by decide +kernel
theorem safe_q_certificate_2633 : safeQOK 2633 = true := by decide +kernel
theorem safe_q_certificate_3218 : safeQOK 3218 = true := by decide +kernel

#print axioms center_bounds_certificate
#print axioms anchor_row_certificate
#print axioms objective_bounds_certificate
#print axioms safe_q_certificate_3218

end DDT.GlobalAnchorNumeric
