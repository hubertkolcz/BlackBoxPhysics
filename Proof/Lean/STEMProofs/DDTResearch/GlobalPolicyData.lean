-- Module STEMProofs.DDTResearch.GlobalPolicyData, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalPolicyTable00
import STEMProofs.DDTResearch.GlobalPolicyTable01
import STEMProofs.DDTResearch.GlobalPolicyTable02
import STEMProofs.DDTResearch.GlobalPolicyTable03
import STEMProofs.DDTResearch.GlobalPolicyTable04
import STEMProofs.DDTResearch.GlobalPolicyTable05
import STEMProofs.DDTResearch.GlobalPolicyTable06
import STEMProofs.DDTResearch.GlobalPolicyTable07
import STEMProofs.DDTResearch.GlobalNumericData
import STEMProofs.DDTResearch.AlphaDDT

/- Literal policy and potential data.
Underlying certificate SHA256: d63f3fcc6531028b1033ed494c62e976b75066b8c7e8a8b4d64a8390179c1a0b
Global certificate SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
Transfer root data SHA256: e5a97b0de2e1e40d46b74611108b371aa62ee41ca0f505eb9c408fb1c563cf85
Finite arithmetic only; the real interpretation is separate.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalPolicyNumeric

def denominator : Int := 1000000000000000000
def parameterScale : Int := 1000000000000
def phiData : Array (Array (Array Int)) := phiDataLeft ++ phiDataRight
def moveData : Array (Array (Array Nat)) := moveDataLeft ++ moveDataRight
def rateData : Array (Array (Array Int)) := rateDataLeft ++ rateDataRight
def potentialData : Array (Array Int) := potentialDataLeft ++ potentialDataRight
def parameterLower : Array Int := #[1000000000000, 4209692600000, 1104176737831, 2001339132047, 1104176737831]
def parameterUpper : Array Int := #[1000000000000, 4209692700000, 1104176737835, 2001339132051, 1104176737835]

def phiInteger (node state : Nat) : Int := ((phiData.getD (node/64) #[]).getD (node%64) #[]).getD state 0
def moveCode (node letter state : Nat) : Nat := ((moveData.getD (node/64) #[]).getD (node%64) #[]).getD (3*letter+state) 0
def rateInteger (node letter : Nat) : Int := ((rateData.getD (node/64) #[]).getD (node%64) #[]).getD letter 0
def potentialInteger (node : Nat) : Int := (potentialData.getD (node/64) #[]).getD (node%64) 0
def apexInteger (node : Nat) : Int :=
  (GlobalNumeric.qFreeEntry node 3 + GlobalNumeric.rFreeEntry node 7) * 1000000

def nextNode (node letter : Nat) : Nat := (2*node+letter)%4096
def nodeLetter (node : Nat) : Alpha.Letter := if node%2 = 0 then .d else .t
def moveA (node letter state : Nat) : Bool := decide (moveCode node letter state % 2 = 1)
def moveB (node letter state : Nat) : Bool := decide (moveCode node letter state / 2 % 2 = 1)
def moveX (node letter state : Nat) : Bool := decide (moveCode node letter state / 4 % 2 = 1)
def moveTarget (node letter state : Nat) : Fin 3 :=
  Alpha.output (nodeLetter node) (moveA node letter state) (moveB node letter state)
def moveGain (node letter state : Nat) : Int :=
  Alpha.gain (moveA node letter state) (moveB node letter state) (moveX node letter state)

def choiceOK (node letter : Nat) (state : Fin 3) : Bool :=
  Alpha.allowed state (moveA node letter state.val) (moveB node letter state.val) (moveX node letter state.val) &&
  decide (rateInteger node letter ≤ moveGain node letter state.val * denominator +
    phiInteger (nextNode node letter) (moveTarget node letter state.val).val - phiInteger node state.val)

abbrev Affine := Fin 5 → Int
def scalar (c : Int) : Affine := fun i => if i = 0 then c else 0
def affineVariable (j : Fin 5) : Affine := fun i => if i = j then denominator else 0
def apexThree (node : Nat) : Affine :=
  if node = 585 then 3 • affineVariable 4 else
  if node = 1170 then 3 • affineVariable 2 else
  if node = 2340 then 3 • affineVariable 3 else scalar (3*apexInteger node)
def potentialThree (node : Nat) : Affine :=
  if node = 585 then 0 else
  if node = 1170 then scalar (3*rateInteger 585 0-4*denominator) + affineVariable 1 - 3 • affineVariable 2 else
  if node = 2340 then scalar (3*(rateInteger 585 0+rateInteger 1170 0)-8*denominator) +
    2 • affineVariable 1 - 3 • affineVariable 2 - 3 • affineVariable 3 else scalar (3*potentialInteger node)
def edgeAffine (node letter : Nat) : Affine :=
  apexThree (nextNode node letter) + potentialThree (nextNode node letter) - potentialThree node -
    scalar (3*rateInteger node letter) - affineVariable 1 + scalar (4*denominator)
def cycleEdge (node letter : Nat) : Bool :=
  decide ((node = 585 ∧ letter = 0) ∨ (node = 1170 ∧ letter = 0) ∨ (node = 2340 ∧ letter = 1))
def upperNumerator (c : Affine) : Int :=
  (List.finRange 5).map (fun i => c i *
    (if 0 ≤ c i then parameterUpper.getD i.val 0 else parameterLower.getD i.val 0)) |>.sum
def scalarOK (node letter : Nat) : Bool := if cycleEdge node letter then true else
  decide (200000 * upperNumerator (edgeAffine node letter) + 3*denominator*parameterScale ≤ 0)
def rowOK (node : Nat) : Bool := (List.range 2).all (fun letter => scalarOK node letter &&
  (List.finRange 3).all (fun state => choiceOK node letter state))
def chunkOK (chunk : Nat) : Bool := (List.range 32).all (fun j => rowOK (32*chunk+j))

end DDT.GlobalPolicyNumeric
