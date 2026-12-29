-- Module STEMProofs.DDTResearch.DDTStatement, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import Mathlib.Analysis.Matrix.Order
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statement of the DDT global optimality theorem

This file is the only Lean text a reader has to read to know what `DDT.Concise.complete` asserts.
It imports Mathlib only: no definition of the other modules is used here. Every definition below is
a verbatim copy of the corresponding definition in `PentagonChain.lean` and `ThetaSDP.lean`.
`DDTStatementBridge.lean` proves `Claim` from `DDT.Concise.complete` and shows that the constant
`g` in `Claim` is forced to be `DDT.Global.optimalGap`.
-/

namespace DDTStatement

open Matrix
open scoped MatrixOrder

/-! ## Glued pentagon chains -/

/-- The two gluing letters. -/
inductive Letter | d | t deriving DecidableEq

/-- An infinite gluing word. -/
abbrev Word := ℕ → Letter

/-- `n` glued pentagons have `3 n + 2` vertices. -/
abbrev ChainVertex (n : ℕ) := Fin (3 * n + 2)

def previousA (k : ℕ) : ℕ := if k = 0 then 0 else 3 * k - 1
def previousB (k : ℕ) : ℕ := if k = 0 then 1 else 3 * k

def inputU (w : Word) (k : ℕ) : ℕ :=
  if k = 0 ∨ w (k - 1) = .d then previousA k else previousB k

def inputV (w : Word) (k : ℕ) : ℕ :=
  if k = 0 ∨ w (k - 1) = .d then previousB k else previousA k

def orientedChainEdge (n : ℕ) (w : Word) (i j : ChainVertex n) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ ∃ k : Fin n,
    (i.val = inputU w k ∧ j.val = 3 * k.val + 2) ∨
    (i.val = 3 * k.val + 2 ∧ j.val = 3 * k.val + 3) ∨
    (i.val = 3 * k.val + 3 ∧ j.val = 3 * k.val + 4) ∨
    (i.val = 3 * k.val + 4 ∧ j.val = inputV w k)

/-- The exclusivity graph of the first `n` pentagons glued along `w`. -/
def chainGraph (n : ℕ) (w : Word) : SimpleGraph (ChainVertex n) :=
  SimpleGraph.fromRel (orientedChainEdge n w)

/-- The periodic word `(ddt)^∞`. -/
def ddtWord (k : ℕ) : Letter := if k % 3 = 2 then .t else .d

/-! ## Lovász theta (trace-one SDP convention) -/

section Theta

variable {V : Type*} [Fintype V] [DecidableEq V]

def onesMatrix : Matrix V V ℝ := fun _ _ => 1

def ThetaFeasible (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ i j, G.Adj i j → X i j = 0

def thetaValues (G : SimpleGraph V) : Set ℝ :=
  {r | r = 0 ∨ ∃ X : Matrix V V ℝ, ThetaFeasible G X ∧ r = (onesMatrix * X).trace}

noncomputable def lovaszTheta (G : SimpleGraph V) : ℝ := sSup (thetaValues G)

end Theta

/-! ## Gap and gap density -/

/-- Quantum (theta) minus classical (independence number) maximum. -/
noncomputable def chainGap (n : ℕ) (w : Word) : ℝ :=
  lovaszTheta (chainGraph n w) - ((chainGraph n w).indepNum : ℝ)

noncomputable def chainGapDensity (n : ℕ) (w : Word) : ℝ := chainGap n w / (n : ℝ)

/-! ## The statement -/

/-- There are a gap `g` and a boundary `C ≥ 0` with: the finite bound for every word and length;
a uniform asymptotic bound over all words; attainment of `g` by `(ddt)^∞`; and a 12-digit enclosure
of `g`. Attainment determines `g` uniquely (see `DDTStatementBridge.claim_gap_unique`). -/
def Claim : Prop :=
  ∃ g C : ℝ, 0 ≤ C ∧
    (∀ (w : Word) (n : ℕ), chainGap n w ≤ (n : ℝ) * g + C) ∧
    (∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ,
      ∀ (w : Word) (n : ℕ), N ≤ n → 0 < n → chainGapDensity n w ≤ g + epsilon) ∧
    Filter.Tendsto (fun n => chainGapDensity n ddtWord) Filter.atTop (nhds g) ∧
    (69897535903 : ℝ) / 10^12 ≤ g ∧ g ≤ (69897535907 : ℝ) / 10^12

end DDTStatement
