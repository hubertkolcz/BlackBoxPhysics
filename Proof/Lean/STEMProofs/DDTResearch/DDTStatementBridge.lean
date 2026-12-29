-- Module STEMProofs.DDTResearch.DDTStatementBridge, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.DDTStatement
import STEMProofs.DDTResearch.ConciseGlobalProof

/-!
Bridge from the statement `DDTStatement.Claim` to the theorem `DDT.Concise.complete`.
The definitions in `DDTStatement` are copies; here they are shown equal to the originals, so `Claim`
follows from `complete`, and the gap in `Claim` is shown to be `DDT.Global.optimalGap`.
-/

namespace DDTStatement

def toLetter : Letter → DDT.Alpha.Letter
  | .d => .d
  | .t => .t

theorem toLetter_eq_d (x : Letter) : toLetter x = .d ↔ x = .d := by
  cases x <;> simp [toLetter]

theorem inputU_eq (w : Word) (k : ℕ) : inputU w k = DDT.inputU (toLetter ∘ w) k := by
  simp only [inputU, DDT.inputU, Function.comp_apply, toLetter_eq_d]
  rfl

theorem inputV_eq (w : Word) (k : ℕ) : inputV w k = DDT.inputV (toLetter ∘ w) k := by
  simp only [inputV, DDT.inputV, Function.comp_apply, toLetter_eq_d]
  rfl

theorem chainGraph_eq (n : ℕ) (w : Word) :
    chainGraph n w = DDT.chainGraph n (toLetter ∘ w) := by
  unfold chainGraph DDT.chainGraph
  congr 1
  funext i j
  simp only [orientedChainEdge, DDT.orientedChainEdge, inputU_eq, inputV_eq]

theorem lovaszTheta_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    lovaszTheta G = DDT.lovaszTheta G := rfl

theorem chainGap_eq (n : ℕ) (w : Word) : chainGap n w = DDT.chainGap n (toLetter ∘ w) := by
  simp only [chainGap, DDT.chainGap, chainGraph_eq, lovaszTheta_eq]

theorem chainGapDensity_eq (n : ℕ) (w : Word) :
    chainGapDensity n w = DDT.chainGapDensity n (toLetter ∘ w) := by
  simp only [chainGapDensity, DDT.chainGapDensity, chainGap_eq]

theorem ddtWord_eq : toLetter ∘ ddtWord = DDT.ddtWord := by
  funext k
  simp only [Function.comp_apply, ddtWord, DDT.ddtWord]
  split_ifs <;> rfl

/-- The statement `Claim` follows from `DDT.Concise.complete`. -/
theorem claim : Claim := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := DDT.Concise.complete
  refine ⟨DDT.Global.optimalGap, DDT.Global.globalBoundary, h0, ?_, ?_, ?_, h4, h5⟩
  · intro w n
    rw [chainGap_eq]
    exact h1 _ n
  · intro epsilon he
    obtain ⟨N, hN⟩ := h2 epsilon he
    exact ⟨N, fun w n hn hp => by rw [chainGapDensity_eq]; exact hN _ n hn hp⟩
  · have h : (fun n => chainGapDensity n ddtWord) = fun n => DDT.chainGapDensity n DDT.ddtWord := by
      funext n
      rw [chainGapDensity_eq, ddtWord_eq]
    rw [h]
    exact h3

/-- The existential in `Claim` loses nothing: attainment forces `g = optimalGap`. -/
theorem claim_gap_unique (g : ℝ)
    (h : Filter.Tendsto (fun n => chainGapDensity n ddtWord) Filter.atTop (nhds g)) :
    g = DDT.Global.optimalGap := by
  have h' : (fun n => chainGapDensity n ddtWord) = fun n => DDT.chainGapDensity n DDT.ddtWord := by
    funext n
    rw [chainGapDensity_eq, ddtWord_eq]
  rw [h'] at h
  exact tendsto_nhds_unique h DDT.Concise.attainment

#print axioms claim
#print axioms claim_gap_unique

end DDTStatement
