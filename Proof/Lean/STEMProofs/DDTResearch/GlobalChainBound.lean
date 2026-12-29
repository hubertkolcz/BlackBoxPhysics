-- Module STEMProofs.DDTResearch.GlobalChainBound, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalMemory
import STEMProofs.DDTResearch.FiniteCertificateBound
import STEMProofs.DDTResearch.LegalPathIndependence

/-! Finite-memory certificates bound the actual graph gap for every word and length.
The hypotheses are the explicitly listed local certificate conditions and the
theta assembly bound; concrete certificate verification remains separate. -/

namespace DDT.Global

def statePath (a b : Memory → Bit → Fin 3 → Bool) (w : Word) : ℕ → Fin 3
  | 0 => 0
  | n+1 => Alpha.output (letter (path w n))
      (a (path w n) (encode (w (n+1))) (statePath a b w n))
      (b (path w n) (encode (w (n+1))) (statePath a b w n))

noncomputable def finiteMemoryBoundary (d psi : Memory → ℝ) (phi : Memory → Fin 3 → ℝ)
    (seed : ℝ) : ℝ :=
  |seed| + (∑ u, |d u|) + 2 * (∑ u, |psi u|) + 2 * (∑ u, ∑ s, |phi u s|)

private theorem abs_le_total {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    |f i| ≤ ∑ j, |f j| :=
  Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)

theorem finite_memory_gap_bound
    (d psi : Memory → ℝ) (phi : Memory → Fin 3 → ℝ) (rate : Memory → Bit → ℝ)
    (a b x : Memory → Bit → Fin 3 → Bool) (g seed : ℝ)
    (hlocal : ∀ u c, d (shift u c) + psi (shift u c) - psi u - rate u c ≤ g)
    (hpolicy : ∀ u c s,
      Alpha.allowed s (a u c s) (b u c s) (x u c s) = true ∧
      rate u c ≤ (Alpha.gain (a u c s) (b u c s) (x u c s) : ℝ) +
        phi (shift u c) (Alpha.output (letter u) (a u c s) (b u c s)) - phi u s)
    (htheta : ∀ (w : Word) (n : Nat), lovaszTheta (chainGraph n w) ≤
      seed + (∑ k ∈ Finset.range n, d (path w k)) + d (path w n))
    (w : Word) (n : Nat) :
    chainGap n w ≤ (n : ℝ) * g + finiteMemoryBoundary d psi phi seed := by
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
    (fun k => phi (path w k) (s k)) (fun _ => 0) g 0 (seed + d (path w 0)) n
    (lovaszTheta (chainGraph n w)) ((chainGraph n w).indepNum : ℝ)
    (fun k _ => by simpa only [path_succ, zero_mul, sub_zero] using hlocal (path w k) (encode (w (k+1))))
    (fun k _ => hrate k) ht halpha
  simp only [zero_mul, sub_zero] at hb
  have hd := (abs_le.mp (abs_le_total d (path w 0))).2
  have hp0 := abs_le.mp (abs_le_total psi (path w 0))
  have hpn := abs_le.mp (abs_le_total psi (path w n))
  have hf (u : Memory) (s : Fin 3) : |phi u s| ≤ ∑ v, ∑ t, |phi v t| := by
    exact (abs_le_total (phi u) s).trans
      (Finset.single_le_sum (fun v _ => Finset.sum_nonneg (fun t _ => abs_nonneg (phi v t)))
        (Finset.mem_univ u))
  have hf0 := abs_le.mp (hf (path w 0) (s 0))
  have hfn := abs_le.mp (hf (path w n) (s n))
  have hseed := le_abs_self seed
  dsimp only [chainGap, finiteMemoryBoundary]
  linarith

theorem finite_memory_asymptotic
    (d psi : Memory → ℝ) (phi : Memory → Fin 3 → ℝ) (rate : Memory → Bit → ℝ)
    (a b x : Memory → Bit → Fin 3 → Bool) (g seed : ℝ)
    (hlocal : ∀ u c, d (shift u c) + psi (shift u c) - psi u - rate u c ≤ g)
    (hpolicy : ∀ u c s,
      Alpha.allowed s (a u c s) (b u c s) (x u c s) = true ∧
      rate u c ≤ (Alpha.gain (a u c s) (b u c s) (x u c s) : ℝ) +
        phi (shift u c) (Alpha.output (letter u) (a u c s) (b u c s)) - phi u s)
    (htheta : ∀ (w : Word) (n : Nat), lovaszTheta (chainGraph n w) ≤
      seed + (∑ k ∈ Finset.range n, d (path w k)) + d (path w n)) :
    ∀ w : Word, AsymptoticUpperBound (fun n => chainGapDensity n w) g := by
  intro w
  exact eventual_density_bound (fun n => chainGap n w) g (finiteMemoryBoundary d psi phi seed)
    (fun n _ => finite_memory_gap_bound d psi phi rate a b x g seed hlocal hpolicy htheta w n)

#print axioms finite_memory_gap_bound
#print axioms finite_memory_asymptotic

end DDT.Global
