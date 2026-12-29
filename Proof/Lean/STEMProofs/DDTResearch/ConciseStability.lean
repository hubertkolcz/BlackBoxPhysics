-- Module STEMProofs.DDTResearch.ConciseStability, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.ConciseGlobalProof

/-!
Stability of the ddt optimum for the literal open pentagon chains of
`DDT.Concise.complete`.

A step `k` of a word is a ddt step when the thirteen letters at positions
`k - 11, ..., k + 1` coincide with thirteen consecutive letters of `(ddt)^∞`.
Every other step with a complete window lowers the uniform upper bound on the
gap by `1/200000`. The proof reuses the finite certificate of
`DDT.Concise.complete` and its off-cycle slack
(`GlobalPolicyNumeric.offcycle_bound_of_row`); no certificate data are
regenerated. Consequences: if the non-ddt steps eventually make up at least a
fraction `rho > 0` of all steps, the gap density stays at least `rho / 400000`
below the optimum, and a word whose gap density converges to the optimum has
non-ddt steps of density zero.
-/

namespace DDT.Stability

open scoped BigOperators
open Global

/-! ### Definitions used in the statements -/

/-- Step `k` (from position `k` to position `k + 1`) is a ddt step when the
thirteen letters `w (k + 1 - j)`, `j = 0, ..., 12`, are thirteen consecutive
letters `ddtWord (r + 12 - j)` of `(ddt)^∞` for some phase `r`. The window lies
inside the word exactly when `11 ≤ k`. -/
def DdtStep (w : Word) (k : ℕ) : Prop :=
  ∃ r : Fin 3, ∀ j : Fin 13, w (k + 1 - j.val) = ddtWord (r.val + 12 - j.val)

instance (w : Word) (k : ℕ) : Decidable (DdtStep w k) := by
  unfold DdtStep
  infer_instance

/-- The number of steps `k < n` whose window lies inside the word (`11 ≤ k`)
and is not a window of `(ddt)^∞`. -/
def defectCount (w : Word) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => 11 ≤ k ∧ ¬ DdtStep w k)).card

/-- Indicator of a memory-graph edge outside the three edges of the ddt cycle. -/
def offCycle (u : Memory) (c : Bit) : ℝ :=
  if GlobalPolicyNumeric.cycleEdge u.val c.val then 0 else 1

/-! ### Letters as bits -/

/-- Numeric code of a letter: `d ↦ 0`, `t ↦ 1`. -/
def bitOf (a : Alpha.Letter) : ℕ := (encode a).val

theorem bitOf_d : bitOf .d = 0 := rfl
theorem bitOf_t : bitOf .t = 1 := rfl

theorem bitOf_lt (a : Alpha.Letter) : bitOf a < 2 := (encode a).isLt

theorem bitOf_inj (a b : Alpha.Letter) : bitOf a = bitOf b ↔ a = b := by
  cases a <;> cases b <;> simp [bitOf_d, bitOf_t]

theorem bitOf_ddtWord (m : ℕ) : bitOf (ddtWord m) = m % 3 / 2 := by
  unfold ddtWord
  split_ifs with h
  · rw [bitOf_t]; omega
  · rw [bitOf_d]; omega

/-! ### The memory state stores the last twelve letters -/

theorem shift_bit_zero (v c : ℕ) (hc : c < 2) : (2 * v + c) % 4096 % 2 = c := by
  omega

theorem shift_bit_succ (v c i : ℕ) (_hv : v < 4096) (hc : c < 2) (hi : i < 11) :
    (2 * v + c) % 4096 / 2 ^ (i + 1) % 2 = v / 2 ^ i % 2 := by
  interval_cases i <;> norm_num <;> omega

theorem path_bit (w : Word) (k i : ℕ) (hi : i < 12) :
    (path w k).val / 2 ^ i % 2 = if i ≤ k then bitOf (w (k - i)) else 0 := by
  induction k generalizing i with
  | zero =>
      have h0 : (path w 0).val = bitOf (w 0) := path_zero w
      have hl := bitOf_lt (w 0)
      rw [h0]
      interval_cases i <;> simp <;> omega
  | succ k ih =>
      have hv := (path w k).isLt
      have hl := bitOf_lt (w (k + 1))
      have hs : (path w (k + 1)).val = (2 * (path w k).val + bitOf (w (k + 1))) % 4096 := rfl
      rw [hs]
      cases i with
      | zero =>
          simp only [pow_zero, Nat.div_one, Nat.zero_le, if_true, Nat.sub_zero]
          exact shift_bit_zero _ _ hl
      | succ i =>
          rw [shift_bit_succ _ _ _ hv hl (by omega), ih i (by omega)]
          by_cases hik : i ≤ k
          · rw [if_pos hik, if_pos (by omega)]
            congr 2
            omega
          · rw [if_neg hik, if_neg (by omega)]

/-- Two numbers below `4096` with the same twelve low binary digits are equal. -/
theorem eq_of_low_bits (v N : ℕ) (hv : v < 4096) (hN : N < 4096)
    (h : ∀ i < 12, v / 2 ^ i % 2 = N / 2 ^ i % 2) : v = N := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h i hi]
  · have h12 : 4096 ≤ 2 ^ i := by
      calc (4096 : ℕ) = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (show v < 2 ^ i by omega),
      Nat.testBit_lt_two_pow (show N < 2 ^ i by omega)]

/-- For a complete window, the memory edge used at step `k` lies on the ddt cycle
exactly when step `k` is a ddt step. -/
theorem cycleEdge_iff (w : Word) (k : ℕ) (hk : 11 ≤ k) :
    GlobalPolicyNumeric.cycleEdge (path w k).val (encode (w (k + 1))).val = true ↔
      DdtStep w k := by
  have hv := (path w k).isLt
  have hc : (encode (w (k + 1))).val = bitOf (w (k + 1)) := rfl
  have hcl := bitOf_lt (w (k + 1))
  -- bits of the window: position `k + 1 - j`
  have hwin : ∀ j : ℕ, j < 13 →
      bitOf (w (k + 1 - j)) =
        if j = 0 then bitOf (w (k + 1)) else (path w k).val / 2 ^ (j - 1) % 2 := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; simp
    · rw [if_neg h0, path_bit w k (j - 1) (by omega), if_pos (by omega)]
      congr 2
      omega
  have hstep : DdtStep w k ↔ ∃ r : Fin 3, ∀ j : Fin 13,
      bitOf (w (k + 1 - j.val)) = (r.val + 12 - j.val) % 3 / 2 := by
    unfold DdtStep
    simp only [← bitOf_ddtWord, bitOf_inj]
  rw [hstep, hc]
  unfold GlobalPolicyNumeric.cycleEdge
  rw [decide_eq_true_iff]
  set v := (path w k).val with hvdef
  set c := bitOf (w (k + 1)) with hcdef
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨0, fun j => ?_⟩
      rw [hwin j.val j.isLt]
      fin_cases j <;> simp [h1, h2]
    · refine ⟨1, fun j => ?_⟩
      rw [hwin j.val j.isLt]
      fin_cases j <;> simp [h1, h2]
    · refine ⟨2, fun j => ?_⟩
      rw [hwin j.val j.isLt]
      fin_cases j <;> simp [h1, h2]
  · rintro ⟨r, hr⟩
    obtain ⟨rv, hrv⟩ := r
    have e : ∀ j : ℕ, (hj : j < 13) →
        (if j = 0 then c else v / 2 ^ (j - 1) % 2) = (rv + 12 - j) % 3 / 2 := by
      intro j hj
      rw [← hwin j hj]
      exact hr ⟨j, hj⟩
    have hbits : ∀ i < 12, v / 2 ^ i % 2 = (rv + 11 - i) % 3 / 2 := by
      intro i hi
      have h := e (i + 1) (by omega)
      rw [if_neg (by omega), show i + 1 - 1 = i by omega,
        show rv + 12 - (i + 1) = rv + 11 - i by omega] at h
      exact h
    have hc0 : c = (rv + 12) % 3 / 2 := by
      have h := e 0 (by omega)
      rw [if_pos rfl, Nat.sub_zero] at h
      exact h
    interval_cases rv
    · left
      refine ⟨eq_of_low_bits v 585 hv (by norm_num) (fun i hi => ?_), by omega⟩
      rw [hbits i hi]
      interval_cases i <;> decide
    · right; left
      refine ⟨eq_of_low_bits v 1170 hv (by norm_num) (fun i hi => ?_), by omega⟩
      rw [hbits i hi]
      interval_cases i <;> decide
    · right; right
      refine ⟨eq_of_low_bits v 2340 hv (by norm_num) (fun i hi => ?_), by omega⟩
      rw [hbits i hi]
      interval_cases i <;> decide

/-! ### The local inequality with its off-cycle margin -/

theorem margin_local_bound (u : Memory) (c : Bit) :
    Policy.d (shift u c) + Policy.psi (shift u c) - Policy.psi u - Policy.rate u c ≤
      optimalGap - (1 / 200000) * offCycle u c := by
  unfold offCycle
  cases hc : GlobalPolicyNumeric.cycleEdge u.val c.val with
  | true =>
      simp only [if_true, mul_zero, sub_zero]
      exact Policy.local_bound u c
  | false =>
      have h := GlobalPolicyNumeric.offcycle_bound_of_row GlobalPolicyNumeric.parameters
        GlobalPolicyNumeric.parameters_zero GlobalPolicyNumeric.parameters_bounds u.val c hc
        (GlobalPolicyNumeric.row_certificate u.val u.isLt)
      have hp : GlobalPolicyNumeric.parameters 1 =
          Transfer.dualObjective Transfer.isolatedRoot := rfl
      rw [hp] at h
      change Policy.d (shift u c) + Policy.psi (shift u c) - Policy.psi u -
        Policy.rate u c ≤ optimalGap - 1 / 200000 at h
      simp only [Bool.false_eq_true, if_false, mul_one]
      exact h

/-! ### Assembly with the margin kept -/

private theorem abs_le_sum {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    |f i| ≤ ∑ j, |f j| :=
  Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)

/-- The assembly of `finite_memory_gap_bound`, keeping an edge-dependent loss. -/
theorem margin_gap_bound
    (d psi : Memory → ℝ) (phi : Memory → Fin 3 → ℝ) (rate : Memory → Bit → ℝ)
    (a b x : Memory → Bit → Fin 3 → Bool) (off : Memory → Bit → ℝ) (g loss seed : ℝ)
    (hlocal : ∀ u c, d (shift u c) + psi (shift u c) - psi u - rate u c ≤ g - loss * off u c)
    (hpolicy : ∀ u c s,
      Alpha.allowed s (a u c s) (b u c s) (x u c s) = true ∧
      rate u c ≤ (Alpha.gain (a u c s) (b u c s) (x u c s) : ℝ) +
        phi (shift u c) (Alpha.output (letter u) (a u c s) (b u c s)) - phi u s)
    (htheta : ∀ (w : Word) (n : Nat), lovaszTheta (chainGraph n w) ≤
      seed + (∑ k ∈ Finset.range n, d (path w k)) + d (path w n))
    (w : Word) (n : Nat) :
    chainGap n w ≤ (n : ℝ) * g -
      loss * (∑ k ∈ Finset.range n, off (path w k) (encode (w (k + 1)))) +
      finiteMemoryBoundary d psi phi seed := by
  let s := statePath a b w
  let aa := fun k => a (path w k) (encode (w (k+1))) (s k)
  let bb := fun k => b (path w k) (encode (w (k+1))) (s k)
  let xx := fun k => x (path w k) (encode (w (k+1))) (s k)
  have hnext (k : Nat) : s (k+1) = Alpha.output (w k) (aa k) (bb k) := by
    change Alpha.output (letter (path w k)) (aa k) (bb k) = _
    rw [path_letter]
  have hallowed (k : Nat) : Alpha.allowed (s k) (aa k) (bb k) (xx k) = true :=
    (hpolicy (path w k) (encode (w (k+1))) (s k)).1
  have halphaInt := indepNum_ge_legal_path n w s aa bb xx hallowed hnext
  have halpha : (∑ k ∈ Finset.range n, (Alpha.gain (aa k) (bb k) (xx k) : ℝ)) ≤
      ((chainGraph n w).indepNum : ℝ) := by exact_mod_cast halphaInt
  have hrate (k : Nat) : rate (path w k) (encode (w (k+1))) ≤
      (Alpha.gain (aa k) (bb k) (xx k) : ℝ) + phi (path w (k+1)) (s (k+1)) -
        phi (path w k) (s k) := by
    have hp := (hpolicy (path w k) (encode (w (k+1))) (s k)).2
    change rate (path w k) (encode (w (k+1))) ≤
      (Alpha.gain (aa k) (bb k) (xx k) : ℝ) +
        phi (shift (path w k) (encode (w (k+1))))
          (Alpha.output (letter (path w k)) (aa k) (bb k)) - phi (path w k) (s k) at hp
    rw [path_letter, ← hnext] at hp
    exact hp
  have hshift (m : Nat) : (∑ k ∈ Finset.range m, d (path w k)) + d (path w m) =
      d (path w 0) + ∑ k ∈ Finset.range m, d (path w (k+1)) := by
    induction m with
    | zero => simp
    | succ m ih => simp only [Finset.sum_range_succ]; linarith
  have ht : lovaszTheta (chainGraph n w) ≤
      (∑ k ∈ Finset.range n, d (path w (k+1))) + (seed + d (path w 0)) := by
    have hh := htheta w n
    have he := hshift n
    linarith
  have hb := head_sum_certificate_bound (fun k => d (path w k))
    (fun k => (Alpha.gain (aa k) (bb k) (xx k) : ℝ))
    (fun k => rate (path w k) (encode (w (k+1)))) (fun k => psi (path w k))
    (fun k => phi (path w k) (s k)) (fun k => off (path w k) (encode (w (k+1))))
    g loss (seed + d (path w 0)) n
    (lovaszTheta (chainGraph n w)) ((chainGraph n w).indepNum : ℝ)
    (fun k _ => by simpa only [path_succ] using hlocal (path w k) (encode (w (k+1))))
    (fun k _ => hrate k) ht halpha
  beta_reduce at hb
  have hd := (abs_le.mp (abs_le_sum d (path w 0))).2
  have hp0 := abs_le.mp (abs_le_sum psi (path w 0))
  have hpn := abs_le.mp (abs_le_sum psi (path w n))
  have hf (u : Memory) (s : Fin 3) : |phi u s| ≤ ∑ v, ∑ t, |phi v t| := by
    exact (abs_le_sum (phi u) s).trans
      (Finset.single_le_sum (fun v _ => Finset.sum_nonneg (fun t _ => abs_nonneg (phi v t)))
        (Finset.mem_univ u))
  have hf0 := abs_le.mp (hf (path w 0) (s 0))
  have hfn := abs_le.mp (hf (path w n) (s n))
  have hseed := le_abs_self seed
  dsimp only [chainGap, finiteMemoryBoundary]
  linarith

/-! ### Main results -/

/-- Each non-ddt step lowers the bound by `1/200000`, with the boundary constant
of `DDT.Concise.complete`, uniformly in the word and the length. -/
theorem defect_bound (w : Word) (n : ℕ) :
    chainGap n w ≤ (n : ℝ) * optimalGap - (defectCount w n : ℝ) / 200000 + globalBoundary := by
  have h := margin_gap_bound Policy.d Policy.psi Policy.phi Policy.rate Policy.a Policy.b
    Policy.x offCycle optimalGap (1 / 200000) (Policy.d 0) margin_local_bound
    Policy.policy_bound actual_theta_upper w n
  have hcount : (defectCount w n : ℝ) ≤
      ∑ k ∈ Finset.range n, offCycle (path w k) (encode (w (k + 1))) := by
    unfold defectCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : 11 ≤ k ∧ ¬ DdtStep w k
    · rw [if_pos hk]
      have hne : GlobalPolicyNumeric.cycleEdge (path w k).val (encode (w (k + 1))).val ≠ true :=
        fun he => hk.2 ((cycleEdge_iff w k hk.1).mp he)
      unfold offCycle
      rw [if_neg hne]
    · rw [if_neg hk]
      unfold offCycle
      split_ifs <;> norm_num
  have hg : globalBoundary = finiteMemoryBoundary Policy.d Policy.psi Policy.phi (Policy.d 0) :=
    rfl
  rw [hg]
  linarith

/-- `(ddt)^∞` itself has no defects. -/
theorem ddt_defectCount (n : ℕ) : defectCount ddtWord n = 0 := by
  unfold defectCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk
  apply hk.2
  refine ⟨⟨(k + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, fun j => ?_⟩
  have hj := j.isLt
  have hk11 := hk.1
  unfold ddtWord
  have hmod : (k + 1 - j.val) % 3 = ((k + 1) % 3 + 12 - j.val) % 3 := by omega
  simp only [hmod]

/-- If the non-ddt steps eventually make up at least a fraction `rho > 0` of all
steps, the gap density stays at least `rho / 400000` below the optimum for all
large lengths. -/
theorem strict_loss (w : Word) (rho : ℝ) (hrho : 0 < rho) (N0 : ℕ)
    (hdef : ∀ n : ℕ, N0 ≤ n → rho * (n : ℝ) ≤ (defectCount w n : ℝ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      chainGapDensity n w ≤ optimalGap - rho / 400000 := by
  obtain ⟨N1, hN1⟩ := exists_nat_gt (400000 * globalBoundary / rho)
  refine ⟨max N0 N1, fun n hn hpos => ?_⟩
  have hn0 : N0 ≤ n := le_of_max_le_left hn
  have hn1 : (N1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos
  have hs := defect_bound w n
  have hd := hdef n hn0
  have hC : 400000 * globalBoundary / rho < n := lt_of_lt_of_le hN1 hn1
  have hC' : 400000 * globalBoundary < n * rho := (div_lt_iff₀ hrho).mp hC
  unfold chainGapDensity
  rw [div_le_iff₀ hnpos]
  nlinarith

/-- A word whose gap density converges to the optimum has non-ddt steps of
density zero. -/
theorem defect_density_of_tendsto (w : Word)
    (h : Filter.Tendsto (fun n => chainGapDensity n w) Filter.atTop (nhds optimalGap)) :
    Filter.Tendsto (fun n : ℕ => (defectCount w n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto
      (fun n : ℕ => 200000 * (optimalGap - chainGapDensity n w + globalBoundary / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := optimalGap)).sub h).add
      (tendsto_const_div_atTop_nhds_zero_nat globalBoundary)
    have h2 := h1.const_mul (200000 : ℝ)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Filter.Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hs := defect_bound w n
    unfold chainGapDensity
    rw [div_le_iff₀ hnpos]
    have e1 : 200000 * (optimalGap - chainGap n w / n + globalBoundary / n) * n =
        200000 * (n * optimalGap - chainGap n w + globalBoundary) := by
      field_simp
    rw [e1]
    linarith

/-- The bundled statement: the uniform defect bound, no defects for `(ddt)^∞`,
strict loss at positive lower defect density, and zero defect density for every
word whose gap density converges to the optimum. -/
theorem complete :
    (∀ (w : Word) (n : ℕ),
      chainGap n w ≤ (n : ℝ) * optimalGap - (defectCount w n : ℝ) / 200000 + globalBoundary) ∧
    (∀ n : ℕ, defectCount ddtWord n = 0) ∧
    (∀ (w : Word) (rho : ℝ), 0 < rho → ∀ N0 : ℕ,
      (∀ n : ℕ, N0 ≤ n → rho * (n : ℝ) ≤ (defectCount w n : ℝ)) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → chainGapDensity n w ≤ optimalGap - rho / 400000) ∧
    (∀ w : Word,
      Filter.Tendsto (fun n => chainGapDensity n w) Filter.atTop (nhds optimalGap) →
      Filter.Tendsto (fun n : ℕ => (defectCount w n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)) :=
  ⟨defect_bound, ddt_defectCount, fun w rho hrho N0 hdef => strict_loss w rho hrho N0 hdef,
    defect_density_of_tendsto⟩

#print axioms cycleEdge_iff
#print axioms margin_local_bound
#print axioms defect_bound
#print axioms ddt_defectCount
#print axioms strict_loss
#print axioms defect_density_of_tendsto
#print axioms complete

end DDT.Stability
