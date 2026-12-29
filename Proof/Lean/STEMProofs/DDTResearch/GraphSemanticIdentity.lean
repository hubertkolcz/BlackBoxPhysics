-- Module STEMProofs.DDTResearch.GraphSemanticIdentity, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.ControlledGraphResearchV1
import STEMProofs.DDTResearch.GlobalOptimality

/-! The graph definitions of `ControlledGraphResearchV1` agree with those of the DDT graph.
The interval theorem retains attainment and the universal all-word conclusion. -/

namespace DDT.GraphSemanticIdentity

abbrev CWord := ControlledGraphResearchV1.Word

def toWord (w : CWord) : Word := fun k => if w k then .t else .d

def fromWord (w : Word) : CWord := fun k => match w k with | .d => false | .t => true

theorem toWord_fromWord (w : Word) : toWord (fromWord w) = w := by
  funext k
  cases h : w k <;> simp [toWord, fromWord, h]

theorem fromWord_toWord (w : CWord) : fromWord (toWord w) = w := by
  funext k
  cases h : w k <;> simp [toWord, fromWord, h]

theorem toWord_surjective : Function.Surjective toWord := by
  intro w
  exact ⟨fromWord w, toWord_fromWord w⟩

theorem toWord_is_d (w : CWord) (k : Nat) : toWord w k = .d ↔ w k = false := by
  cases h : w k <;> simp [toWord, h]

theorem chain_identity (n : Nat) (w : CWord) :
    (ControlledGraphResearchV1.chain n w).graph = chainGraph n (toWord w) := by
  have hu (k : Nat) : ControlledGraphResearchV1.inputU w k = inputU (toWord w) k := by
    simp only [ControlledGraphResearchV1.inputU, inputU, toWord_is_d,
      ControlledGraphResearchV1.previousA, ControlledGraphResearchV1.previousB,
      previousA, previousB]
  have hv (k : Nat) : ControlledGraphResearchV1.inputV w k = inputV (toWord w) k := by
    simp only [ControlledGraphResearchV1.inputV, inputV, toWord_is_d,
      ControlledGraphResearchV1.previousA, ControlledGraphResearchV1.previousB,
      previousA, previousB]
  change SimpleGraph.fromRel (ControlledGraphResearchV1.orientedChainEdge n w) =
    SimpleGraph.fromRel (orientedChainEdge n (toWord w))
  congr 1
  funext i j
  simp only [ControlledGraphResearchV1.orientedChainEdge, orientedChainEdge, hu, hv]

theorem theta_identity (n : Nat) (w : CWord) :
    ControlledGraphResearchV1.theta (ControlledGraphResearchV1.chain n w) =
      lovaszTheta (chainGraph n (toWord w)) := by
  unfold ControlledGraphResearchV1.theta lovaszTheta
  congr 1
  ext r
  simp only [ControlledGraphResearchV1.thetaValues, thetaValues,
    ControlledGraphResearchV1.thetaFeasible, ThetaFeasible,
    chain_identity, onesMatrix, ControlledGraphResearchV1.onesMatrix]
  rfl

theorem independence_identity (n : Nat) (w : CWord) :
    ControlledGraphResearchV1.independence (ControlledGraphResearchV1.chain n w) =
      ((chainGraph n (toWord w)).indepNum : ℝ) := by
  simp only [ControlledGraphResearchV1.independence, chain_identity]
  rfl

theorem ddt_identity : toWord ControlledGraphResearchV1.ddt = ddtWord := by
  funext k
  simp only [toWord, ControlledGraphResearchV1.ddt, ddtWord]
  split_ifs <;> simp_all

theorem exact_gap_interval :
    (69897535903 : ℝ) / 10^12 ≤ Global.optimalGap ∧
      Global.optimalGap ≤ (69897535907 : ℝ) / 10^12 := by
  exact Global.optimalGap_enclosure

theorem graph_global_optimum_exists :
    ∃ g C : ℝ, (69897535903 : ℝ) / 10^12 ≤ g ∧ g ≤ (69897535907 : ℝ) / 10^12 ∧
      ControlledGraphResearchV1.tendsTo (fun n =>
        (ControlledGraphResearchV1.theta (ControlledGraphResearchV1.chain n ControlledGraphResearchV1.ddt) -
          ControlledGraphResearchV1.independence (ControlledGraphResearchV1.chain n ControlledGraphResearchV1.ddt)) /
          (n : ℝ)) g ∧
      (∀ w : CWord, ∀ n : ℕ,
        ControlledGraphResearchV1.theta (ControlledGraphResearchV1.chain n w) -
          ControlledGraphResearchV1.independence (ControlledGraphResearchV1.chain n w) ≤ (n : ℝ)*g+C) ∧
      ∀ w : CWord, ControlledGraphResearchV1.upperLimit (fun n =>
        (ControlledGraphResearchV1.theta (ControlledGraphResearchV1.chain n w) -
          ControlledGraphResearchV1.independence (ControlledGraphResearchV1.chain n w)) / (n : ℝ)) g := by
  refine ⟨Global.optimalGap, Global.globalBoundary, exact_gap_interval.1, exact_gap_interval.2, ?_, ?_, ?_⟩
  · simpa only [ControlledGraphResearchV1.tendsTo, theta_identity, independence_identity,
      ddt_identity, chainGapDensity, chainGap] using Global.global_ddt_optimality.1
  · intro w n
    simpa only [theta_identity, independence_identity, chainGap] using Global.global_finite_gap_bound (toWord w) n
  · intro w
    simpa only [ControlledGraphResearchV1.upperLimit, theta_identity, independence_identity,
      AsymptoticUpperBound, chainGapDensity, chainGap] using Global.global_ddt_optimality.2 (toWord w)

theorem graph_finite_bound_exists :
    ∃ g C : ℝ, (69897535903 : ℝ) / 10^12 ≤ g ∧ g ≤ (69897535907 : ℝ) / 10^12 ∧
      ∀ w : CWord, ∀ n : ℕ,
        ControlledGraphResearchV1.theta (ControlledGraphResearchV1.chain n w) -
          ControlledGraphResearchV1.independence (ControlledGraphResearchV1.chain n w) ≤ (n : ℝ)*g+C := by
  refine ⟨Global.optimalGap, Global.globalBoundary, exact_gap_interval.1, exact_gap_interval.2, ?_⟩
  intro w n
  simpa only [theta_identity, independence_identity, chainGap] using Global.global_finite_gap_bound (toWord w) n

theorem density_definition :
    let D : ℕ → CWord → ℝ := fun n w =>
      (ControlledGraphResearchV1.theta (ControlledGraphResearchV1.chain n w) -
        ControlledGraphResearchV1.independence (ControlledGraphResearchV1.chain n w)) / (n : ℝ)
    ∀ n w, D n w =
      (ControlledGraphResearchV1.theta (ControlledGraphResearchV1.chain n w) -
        ControlledGraphResearchV1.independence (ControlledGraphResearchV1.chain n w)) / (n : ℝ) := by
  dsimp only
  intro n w
  rfl

theorem coordinate_box_iff_closedBall (x c : Fin 66 → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ i, |x i - c i| ≤ r) ↔ x ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg hr (x := x - c)).symm

theorem polynomial_zero_unique_in_box :
    ∃! x : Fin 66 → ℝ,
      (∀ i, |x i - RootNumeric.center i| ≤ (1 : ℝ) / 10^30) ∧
        RootNumeric.polynomialSystem x = 0 := by
  have h (x : Fin 66 → ℝ) := coordinate_box_iff_closedBall x RootNumeric.center
    ((1 : ℝ) / 10^30) (by positivity)
  simpa only [h] using RootNumeric.exists_unique_polynomial_zero

theorem unique_choice_isolatedRoot :
    ControlledGraphResearchV1.uniqueChoice 66 (fun x =>
      (∀ i, |x i - RootNumeric.center i| ≤ (1 : ℝ) / 10^30) ∧
        RootNumeric.polynomialSystem x = 0) = Transfer.isolatedRoot := by
  apply ControlledGraphResearchV1.uniqueChoice_eq 66 _ polynomial_zero_unique_in_box
  exact ⟨Transfer.isolatedRoot_coordinate_bound, Transfer.isolatedRoot_polynomial_zero⟩

theorem unique_choice_of_system_identity (F : (Fin 66 → ℝ) → (Fin 66 → ℝ))
    (c : Fin 66 → ℝ) (hF : F = RootNumeric.polynomialSystem) (hc : c = RootNumeric.center) :
    ControlledGraphResearchV1.uniqueChoice 66 (fun x =>
      (∀ i, |x i - c i| ≤ (1 : ℝ) / 10^30) ∧ F x = 0) = Transfer.isolatedRoot := by
  rw [hF, hc]
  exact unique_choice_isolatedRoot

#print axioms chain_identity
#print axioms toWord_fromWord
#print axioms fromWord_toWord
#print axioms toWord_surjective
#print axioms theta_identity
#print axioms independence_identity
#print axioms graph_global_optimum_exists
#print axioms graph_finite_bound_exists
#print axioms coordinate_box_iff_closedBall
#print axioms polynomial_zero_unique_in_box
#print axioms unique_choice_isolatedRoot
#print axioms unique_choice_of_system_identity

end DDT.GraphSemanticIdentity
