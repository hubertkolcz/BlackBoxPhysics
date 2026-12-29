-- Module STEMProofs.DDTResearch.ThetaStructure, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ThetaFinite

/-!
A transfer inequality for the trace-one theta SDP of `ThetaSDP.lean` and for
the independence number, proved from their definitions.

Let `R` be a finite set of vertices of `G` and `f : V → W` a map that is
injective on the vertices outside `R` and such that every edge of `H` between
images of two vertices outside `R` comes from an edge of `G`. Then
`lovaszTheta G ≤ lovaszTheta H + |R|` and `G.indepNum ≤ H.indepNum + |R|`.
With `R = ∅` and a graph embedding this is monotonicity; in general it
combines the deletion of `R` with such a map.
-/

namespace DDT

open Matrix
open scoped BigOperators

section Transfer

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### Elementary inequalities for positive semidefinite matrices -/

theorem psd_symm (X : Matrix V V ℝ) (hX : X.PosSemidef) (a b : V) : X b a = X a b := by
  have h := hX.1.apply a b
  simpa using h

theorem psd_two_mul_le (X : Matrix V V ℝ) (hX : X.PosSemidef) (a b : V) :
    2 * X a b ≤ X a a + X b b := by
  by_cases hab : a = b
  · subst hab
    have h := hX.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ))
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at h
    linarith
  · have h := hX.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ) - Pi.single b 1)
    have hs := psd_symm X hX a b
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib, hab, Ne.symm hab] at h
    linarith

theorem psd_diag_nonneg (X : Matrix V V ℝ) (hX : X.PosSemidef) (a : V) : 0 ≤ X a a := by
  have h := hX.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- The block of a positive semidefinite matrix on `R` has entry sum at most
`|R|` times its trace. -/
theorem psd_block_sum_le (X : Matrix V V ℝ) (hX : X.PosSemidef) (R : Finset V) :
    ∑ a ∈ R, ∑ b ∈ R, X a b ≤ (R.card : ℝ) * ∑ a ∈ R, X a a := by
  calc ∑ a ∈ R, ∑ b ∈ R, X a b
      ≤ ∑ a ∈ R, ∑ b ∈ R, (X a a / 2 + X b b / 2) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        have := psd_two_mul_le X hX a b
        linarith
    _ = (R.card : ℝ) * ∑ a ∈ R, X a a := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div]
        ring

/-! ### Pushing a matrix forward along a map -/

/-- The `0/1` matrix of a map `f : V → W`. -/
def pushMat (f : V → W) : Matrix W V ℝ := fun i a => if f a = i then 1 else 0

theorem push_apply (f : V → W) (M : Matrix V V ℝ) (i j : W) :
    (pushMat f * M * (pushMat f)ᴴ) i j =
      ∑ a, ∑ b, if f a = i ∧ f b = j then M a b else 0 := by
  simp only [Matrix.mul_apply, pushMat, Matrix.conjTranspose_apply, star_trivial,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h1 : f a = i <;> by_cases h2 : f b = j <;> simp [h1, h2]

theorem push_sum (f : V → W) (M : Matrix V V ℝ) :
    ∑ i, ∑ j, (pushMat f * M * (pushMat f)ᴴ) i j = ∑ a, ∑ b, M a b := by
  simp only [push_apply]
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ i, ∑ a, ∑ b, (if f a = i ∧ f b = j then M a b else 0) =
      ∑ a, ∑ b, if f b = j then M a b else 0 := by
    intro j
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single (f b)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem push_trace (f : V → W) (M : Matrix V V ℝ)
    (hdiag : ∀ a b, a ≠ b → f a = f b → M a b = 0) :
    (pushMat f * M * (pushMat f)ᴴ).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, push_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (f a)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro i _
    by_cases h1 : f a = i
    · by_cases h2 : f b = i
      · rw [if_pos ⟨h1, h2⟩]
        exact hdiag a b (Ne.symm hb) (h1.trans h2.symm)
      · simp [h2]
    · simp [h1]
  · simp

/-! ### The transfer inequality for theta -/

theorem lovaszTheta_le_of_map (G : SimpleGraph V) (H : SimpleGraph W) (R : Finset V)
    (f : V → W) (hinj : ∀ a b, a ∉ R → b ∉ R → f a = f b → a = b)
    (hrefl : ∀ a b, a ∉ R → b ∉ R → H.Adj (f a) (f b) → G.Adj a b) :
    lovaszTheta G ≤ lovaszTheta H + R.card := by
  have hA : 0 ≤ lovaszTheta H := lovaszTheta_nonneg H
  have hB : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  apply csSup_le (show (thetaValues G).Nonempty from ⟨0, Or.inl rfl⟩)
  rintro r (rfl | ⟨X, hX, rfl⟩)
  · linarith
  have hpsd := hX.1
  have hs : ∀ g : V → ℝ, ∑ a, g a = ∑ a ∈ R, g a + ∑ a ∈ Rᶜ, g a :=
    fun g => (Finset.sum_add_sum_compl R g).symm
  -- block sums
  have htot : (onesMatrix * X).trace =
      (∑ a ∈ Rᶜ, ∑ b ∈ Rᶜ, X a b) + 2 * (∑ a ∈ Rᶜ, ∑ b ∈ R, X a b) +
        (∑ a ∈ R, ∑ b ∈ R, X a b) := by
    rw [ones_objective_eq_sum]
    have hp : ∑ a ∈ R, ∑ b ∈ Rᶜ, X a b = ∑ a ∈ Rᶜ, ∑ b ∈ R, X a b := by
      calc ∑ a ∈ R, ∑ b ∈ Rᶜ, X a b = ∑ b ∈ Rᶜ, ∑ a ∈ R, X a b := Finset.sum_comm
        _ = ∑ a ∈ Rᶜ, ∑ b ∈ R, X a b := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact psd_symm X hpsd a b
    rw [hs]
    simp only [hs (fun b => X _ b), Finset.sum_add_distrib]
    linarith [hp]
  have htr : (∑ a ∈ Rᶜ, X a a) + (∑ a ∈ R, X a a) = 1 := by
    have h := hX.2.1
    simp only [Matrix.trace, Matrix.diag_apply] at h
    rw [hs] at h
    linarith
  have ht : 0 ≤ ∑ a ∈ Rᶜ, X a a :=
    Finset.sum_nonneg (fun a _ => psd_diag_nonneg X hpsd a)
  have ht' : 0 ≤ ∑ a ∈ R, X a a :=
    Finset.sum_nonneg (fun a _ => psd_diag_nonneg X hpsd a)
  have hy : (∑ a ∈ R, ∑ b ∈ R, X a b) ≤ (R.card : ℝ) * ∑ a ∈ R, X a a :=
    psd_block_sum_le X hpsd R
  -- quadratic form with z = d on the complement of R and -c on R
  have hq : ∀ c d : ℝ, 2 * c * d * (∑ a ∈ Rᶜ, ∑ b ∈ R, X a b) ≤
      d ^ 2 * (∑ a ∈ Rᶜ, ∑ b ∈ Rᶜ, X a b) + c ^ 2 * (∑ a ∈ R, ∑ b ∈ R, X a b) := by
    intro c d
    let z : V → ℝ := fun a => if a ∈ R then -c else d
    have h := hpsd.dotProduct_mulVec_nonneg z
    simp only [Matrix.mulVec, dotProduct, star_trivial] at h
    have hinner : ∀ a, ∑ b, X a b * z b =
        -c * (∑ b ∈ R, X a b) + d * (∑ b ∈ Rᶜ, X a b) := by
      intro a
      rw [hs, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro b hb
        simp [z, hb]
        ring
      · apply Finset.sum_congr rfl
        intro b hb
        simp [z, Finset.mem_compl.mp hb]
        ring
    simp only [hinner] at h
    rw [hs] at h
    have h1 : ∑ a ∈ R, z a * (-c * (∑ b ∈ R, X a b) + d * (∑ b ∈ Rᶜ, X a b)) =
        c ^ 2 * (∑ a ∈ R, ∑ b ∈ R, X a b) - c * d * (∑ a ∈ R, ∑ b ∈ Rᶜ, X a b) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      simp [z, ha]
      ring
    have h2 : ∑ a ∈ Rᶜ, z a * (-c * (∑ b ∈ R, X a b) + d * (∑ b ∈ Rᶜ, X a b)) =
        d ^ 2 * (∑ a ∈ Rᶜ, ∑ b ∈ Rᶜ, X a b) - c * d * (∑ a ∈ Rᶜ, ∑ b ∈ R, X a b) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      simp [z, Finset.mem_compl.mp ha]
      ring
    have hp : ∑ a ∈ R, ∑ b ∈ Rᶜ, X a b = ∑ a ∈ Rᶜ, ∑ b ∈ R, X a b := by
      calc ∑ a ∈ R, ∑ b ∈ Rᶜ, X a b = ∑ b ∈ Rᶜ, ∑ a ∈ R, X a b := Finset.sum_comm
        _ = ∑ a ∈ Rᶜ, ∑ b ∈ R, X a b := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact psd_symm X hpsd a b
    rw [h1, h2, hp] at h
    linarith
  -- the part outside R is a theta value of H after pushing forward
  have hx : (∑ a ∈ Rᶜ, ∑ b ∈ Rᶜ, X a b) ≤ (∑ a ∈ Rᶜ, X a a) * lovaszTheta H := by
    let m : V → ℝ := fun a => if a ∈ R then 0 else 1
    let XS : Matrix V V ℝ := diagonal m * X * (diagonal m)ᴴ
    have hXS : XS.PosSemidef := hpsd.mul_mul_conjTranspose_same (diagonal m)
    have hXSe : ∀ a b, XS a b = m a * X a b * m b := by
      intro a b
      simp [XS, Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply]
    have hXSsum : ∑ a, ∑ b, XS a b = ∑ a ∈ Rᶜ, ∑ b ∈ Rᶜ, X a b := by
      simp only [hXSe]
      rw [hs]
      have h0 : ∑ a ∈ R, ∑ b, m a * X a b * m b = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        apply Finset.sum_eq_zero
        intro b _
        simp [m, ha]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hs]
      have h0' : ∑ b ∈ R, m a * X a b * m b = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        simp [m, hb]
      rw [h0', zero_add]
      apply Finset.sum_congr rfl
      intro b hb
      simp [m, Finset.mem_compl.mp ha, Finset.mem_compl.mp hb]
    have hXStr : XS.trace = ∑ a ∈ Rᶜ, X a a := by
      simp only [Matrix.trace, Matrix.diag_apply, hXSe]
      rw [hs]
      have h0 : ∑ a ∈ R, m a * X a a * m a = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        simp [m, ha]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro a ha
      simp [m, Finset.mem_compl.mp ha]
    let Y : Matrix W W ℝ := pushMat f * XS * (pushMat f)ᴴ
    have hY : Y.PosSemidef := hXS.mul_mul_conjTranspose_same (pushMat f)
    have hYtr : Y.trace = ∑ a ∈ Rᶜ, X a a := by
      rw [← hXStr]
      apply push_trace
      intro a b hab hfab
      rw [hXSe]
      by_cases ha : a ∈ R
      · simp [m, ha]
      by_cases hb : b ∈ R
      · simp [m, hb]
      exact absurd (hinj a b ha hb hfab) hab
    have hYsum : ∑ i, ∑ j, Y i j = ∑ a ∈ Rᶜ, ∑ b ∈ Rᶜ, X a b := by
      rw [← hXSsum]
      exact push_sum f XS
    have hYzero : ∀ i j, H.Adj i j → Y i j = 0 := by
      intro i j hij
      simp only [Y, push_apply]
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      by_cases hab : f a = i ∧ f b = j
      · rw [if_pos hab, hXSe]
        by_cases ha : a ∈ R
        · simp [m, ha]
        by_cases hb : b ∈ R
        · simp [m, hb]
        have hG : G.Adj a b := hrefl a b ha hb (by rw [hab.1, hab.2]; exact hij)
        rw [hX.2.2 a b hG]
        ring
      · rw [if_neg hab]
    rcases (lt_or_eq_of_le ht) with htpos | htzero
    · -- normalize and compare with the theta value of H
      let Z : Matrix W W ℝ := (∑ a ∈ Rᶜ, X a a)⁻¹ • Y
      have hZ : ThetaFeasible H Z := by
        refine ⟨hY.smul (inv_nonneg.mpr ht), ?_, ?_⟩
        · simp [Z, Matrix.trace_smul, hYtr, htpos.ne']
        · intro i j hij
          simp [Z, hYzero i j hij]
      have hval := theta_objective_le_lovaszTheta H Z hZ (thetaValues_bddAbove H)
      rw [ones_objective_eq_sum] at hval
      have hZsum : ∑ i, ∑ j, Z i j = (∑ a ∈ Rᶜ, X a a)⁻¹ * ∑ a ∈ Rᶜ, ∑ b ∈ Rᶜ, X a b := by
        simp only [Z, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hYsum]
      rw [hZsum] at hval
      have := (inv_mul_le_iff₀ htpos).mp hval
      linarith
    · -- zero trace outside R forces a zero block
      have hb := psd_block_sum_le X hpsd Rᶜ
      rw [← htzero, mul_zero] at hb
      rw [← htzero, zero_mul]
      exact hb
  -- assemble with an arbitrary positive slack
  rw [htot]
  apply le_of_forall_pos_le_add
  intro ε hε
  set x := ∑ a ∈ Rᶜ, ∑ b ∈ Rᶜ, X a b with hxdef
  set y := ∑ a ∈ R, ∑ b ∈ R, X a b with hydef
  set p := ∑ a ∈ Rᶜ, ∑ b ∈ R, X a b with hpdef
  set t := ∑ a ∈ Rᶜ, X a a with htdef
  set t' := ∑ a ∈ R, X a a with ht'def
  set A := lovaszTheta H with hAdef
  set B : ℝ := (R.card : ℝ) with hBdef
  have hA' : 0 < A + ε / 2 := by linarith
  have hB' : 0 < B + ε / 2 := by linarith
  have hkey := hq (A + ε / 2) (B + ε / 2)
  have hx' : x ≤ t * (A + ε / 2) :=
    calc x ≤ t * A := hx
      _ ≤ t * (A + ε / 2) := mul_le_mul_of_nonneg_left (by linarith) ht
  have hy' : y ≤ t' * (B + ε / 2) :=
    calc y ≤ B * t' := hy
      _ = t' * B := mul_comm _ _
      _ ≤ t' * (B + ε / 2) := mul_le_mul_of_nonneg_left (by linarith) ht'
  have hS : 0 ≤ (A + ε / 2) + (B + ε / 2) := by linarith
  have F2 : ((A + ε / 2) + (B + ε / 2)) * ((B + ε / 2) * x) ≤
      ((A + ε / 2) + (B + ε / 2)) * ((B + ε / 2) * (t * (A + ε / 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx' hB'.le) hS
  have F3 : ((A + ε / 2) + (B + ε / 2)) * ((A + ε / 2) * y) ≤
      ((A + ε / 2) + (B + ε / 2)) * ((A + ε / 2) * (t' * (B + ε / 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy' hA'.le) hS
  have F4 : ((A + ε / 2) + (B + ε / 2)) * (A + ε / 2) * (B + ε / 2) * t +
      ((A + ε / 2) + (B + ε / 2)) * (A + ε / 2) * (B + ε / 2) * t' =
      ((A + ε / 2) + (B + ε / 2)) * (A + ε / 2) * (B + ε / 2) := by
    rw [← mul_add, htr, mul_one]
  have hprod : (A + ε / 2) * (B + ε / 2) * (x + 2 * p + y) ≤
      (A + ε / 2) * (B + ε / 2) * ((A + ε / 2) + (B + ε / 2)) := by
    nlinarith [hkey, F2, F3, F4]
  have hfinal := le_of_mul_le_mul_left hprod (mul_pos hA' hB')
  linarith

/-! ### The transfer inequality for the independence number -/

theorem indepNum_le_of_map (G : SimpleGraph V) (H : SimpleGraph W) (R : Finset V)
    (f : V → W) (hinj : ∀ a b, a ∉ R → b ∉ R → f a = f b → a = b)
    (hrefl : ∀ a b, a ∉ R → b ∉ R → H.Adj (f a) (f b) → G.Adj a b) :
    G.indepNum ≤ H.indepNum + R.card := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let s0 := s.filter (fun a => a ∉ R)
  have hinjOn : Set.InjOn f (s0 : Set V) := by
    intro a ha b hb hab
    simp only [s0, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    exact hinj a b ha.2 hb.2 hab
  have hind : H.IsIndepSet (s0.image f : Set W) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hne : a ≠ b := fun h => hxy (by rw [h])
    exact hs.isIndepSet ha'.1 hb'.1 hne (hrefl a b ha'.2 hb'.2 hadj)
  have hcard_img : (s0.image f).card = s0.card := Finset.card_image_of_injOn hinjOn
  have hle := hind.card_le_indepNum
  have hsplit : s.card = s0.card + (s.filter (fun a => ¬ (a ∉ R))).card :=
    (Finset.card_filter_add_card_filter_not (s := s) (fun a => a ∉ R)).symm
  have hR : (s.filter (fun a => ¬ (a ∉ R))).card ≤ R.card := by
    apply Finset.card_le_card
    intro a ha
    simpa using (Finset.mem_filter.mp ha).2
  rw [← hs.card_eq]
  omega

end Transfer

#print axioms lovaszTheta_le_of_map
#print axioms indepNum_le_of_map

end DDT
