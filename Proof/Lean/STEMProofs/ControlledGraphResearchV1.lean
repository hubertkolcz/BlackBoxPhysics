import Mathlib

/-! Definitions of finite graphs, words and the theta number.
Words use false for d and true for t. Graph values carry their finite vertex count.
The theta operation is the real, trace-one Lovasz SDP with zeros on edges.
This file imports Mathlib only. -/

namespace ControlledGraphResearchV1
noncomputable section
open Matrix

abbrev Word := ℕ → Bool

def makeWord (f : ℕ → Bool) : Word := f

def naturalRecursor {α : Type} (initial : α) (step : ℕ → α → α) (n : ℕ) : α :=
  Nat.rec initial step n

theorem naturalRecursor_zero {α : Type} (initial : α) (step : ℕ → α → α) :
    naturalRecursor initial step 0 = initial := rfl

theorem naturalRecursor_succ {α : Type} (initial : α) (step : ℕ → α → α) (n : ℕ) :
    naturalRecursor initial step (n+1) = step n (naturalRecursor initial step n) := rfl

structure FiniteGraph where
  order : ℕ
  graph : SimpleGraph (Fin order)

def graphFromRelation (n : ℕ) (r : Fin n → Fin n → Prop) : FiniteGraph :=
  ⟨n, SimpleGraph.fromRel r⟩

def adjacency (G : FiniteGraph) (i j : Fin G.order) : Prop := G.graph.Adj i j

def conditional {α : Type} (p : Prop) (a b : α) : α := by
  classical
  exact if p then a else b

def uniqueChoice (n : ℕ) (p : (Fin n → ℝ) → Prop) : Fin n → ℝ := by
  classical
  exact if h : ∃! x, p x then h.exists.choose else 0

theorem uniqueChoice_eq (n : ℕ) (p : (Fin n → ℝ) → Prop)
    (h : ∃! x, p x) (x : Fin n → ℝ) (hx : p x) : uniqueChoice n p = x := by
  classical
  unfold uniqueChoice
  rw [dif_pos h]
  exact h.unique h.exists.choose_spec hx

theorem uniqueChoice_default (n : ℕ) (p : (Fin n → ℝ) → Prop)
    (h : ¬ ∃! x, p x) : uniqueChoice n p = 0 := by
  classical
  exact dif_neg h

theorem graphFromRelation_adjacency (n : ℕ) (r : Fin n → Fin n → Prop) (i j : Fin n) :
    adjacency (graphFromRelation n r) i j ↔ i ≠ j ∧ (r i j ∨ r j i) := by
  rfl

abbrev realNum (n : ℕ) : ℝ := n
abbrev natNum (n : ℕ) : ℕ := n
abbrev natCast (n : ℕ) : ℝ := n
abbrev realAdd (a b : ℝ) := a + b
abbrev realSub (a b : ℝ) := a - b
abbrev realMul (a b : ℝ) := a * b
abbrev realDiv (a b : ℝ) := a / b
abbrev realNeg (a : ℝ) := -a
abbrev realAbs (a : ℝ) := |a|
abbrev realPow (a : ℝ) (n : ℕ) := a ^ n
abbrev realLe (a b : ℝ) := a ≤ b
abbrev realLt (a b : ℝ) := a < b
abbrev natAdd (a b : ℕ) := a + b
abbrev natSub (a b : ℕ) := a - b
abbrev natMul (a b : ℕ) := a * b
abbrev natDiv (a b : ℕ) := a / b
abbrev natMod (a b : ℕ) := a % b
abbrev natLe (a b : ℕ) := a ≤ b
abbrev natLt (a b : ℕ) := a < b

def previousA (k : ℕ) := if k = 0 then 0 else 3 * k - 1
def previousB (k : ℕ) := if k = 0 then 1 else 3 * k
def inputU (w : Word) (k : ℕ) :=
  if k = 0 ∨ w (k - 1) = false then previousA k else previousB k
def inputV (w : Word) (k : ℕ) :=
  if k = 0 ∨ w (k - 1) = false then previousB k else previousA k

def orientedChainEdge (n : ℕ) (w : Word) (i j : Fin (3*n+2)) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ ∃ k : Fin n,
    (i.val = inputU w k ∧ j.val = 3*k.val+2) ∨
    (i.val = 3*k.val+2 ∧ j.val = 3*k.val+3) ∨
    (i.val = 3*k.val+3 ∧ j.val = 3*k.val+4) ∨
    (i.val = 3*k.val+4 ∧ j.val = inputV w k)

def chain (n : ℕ) (w : Word) : FiniteGraph :=
  ⟨3*n+2, SimpleGraph.fromRel (orientedChainEdge n w)⟩

def ddt : Word := fun k => decide (k % 3 = 2)

def thetaFeasible (G : FiniteGraph) (X : Matrix (Fin G.order) (Fin G.order) ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ i j, G.graph.Adj i j → X i j = 0

def onesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1

def thetaValues (G : FiniteGraph) : Set ℝ :=
  {r | r = 0 ∨ ∃ X, thetaFeasible G X ∧
    r = (onesMatrix G.order * X).trace}

def theta (G : FiniteGraph) : ℝ := sSup (thetaValues G)
def independence (G : FiniteGraph) : ℝ := G.graph.indepNum

def rangeSum (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range n, f k

def tendsTo (f : ℕ → ℝ) (g : ℝ) : Prop :=
  Filter.Tendsto f Filter.atTop (nhds g)

def upperLimit (f : ℕ → ℝ) (g : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → 0 < n → f n ≤ g + epsilon

theorem density_upper_of_finite_bound (f : ℕ → ℝ) (g C : ℝ)
    (h : ∀ n, f n ≤ (n : ℝ)*g+C) :
    upperLimit (fun n => f n / (n : ℝ)) g := by
  intro epsilon he
  obtain ⟨N, hN⟩ := exists_nat_gt (C / epsilon)
  refine ⟨N, ?_⟩
  intro n hn hnpos
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hquot : C / epsilon < (n : ℝ) := hN.trans_le hnn
  have hC : C < (n : ℝ)*epsilon := (div_lt_iff₀ he).mp hquot
  have hpos : (0 : ℝ) < n := by exact_mod_cast hnpos
  apply (div_le_iff₀ hpos).mpr
  have hf := h n
  nlinarith

#print axioms density_upper_of_finite_bound
#print axioms uniqueChoice_eq
#print axioms uniqueChoice_default
#print axioms graphFromRelation_adjacency
#print axioms naturalRecursor_zero
#print axioms naturalRecursor_succ

end
end ControlledGraphResearchV1
