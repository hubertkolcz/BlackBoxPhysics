# How to check this proof

The theorem is in [README.md](README.md). This page helps you to judge how far to trust its proof.

## 1. What you have to trust

- **The statement:** one short file, [DDTStatement.lean](Lean/STEMProofs/DDTResearch/DDTStatement.lean). Compare
  it with the talk:

| Name in the file | What it must say |
|---|---|
| `chainGraph` | first edge 0–1; pentagon k (from 0) adds the vertices 3k+2, 3k+3, 3k+4 and four edges; d joins directly, t swaps the ends of the shared edge (3k−1)–3k |
| `indepNum` (Mathlib) | independence number α: the most vertices with no edge between them |
| `lovaszTheta` | theta number ϑ: the largest sum of the entries of a positive semidefinite matrix with trace 1 and 0 on every edge |
| `chainGap` | the gap ϑ − α; `chainGapDensity` divides it by n |
| `Claim` | the four points of the theorem |

- **Mathlib's definitions** of graph, positive semidefinite matrix, supremum and limit.
- **Lean's kernel** (Lean 4.33.0), the part of Lean that checks each step.
- **Three standard axioms:** `propext`, `Classical.choice`, `Quot.sound`.

The machine checks everything else, also the number tables. How they were found does not matter.

## 2. A path for a reader

### Ten minutes: the statement

Read the file. Three places where a formal statement can lose its meaning:

- An unbounded set has the supremum 0 in Mathlib. Here no value is above the number of vertices (M1 below).
- x/0 is 0. The bound on the gap per pentagon asks for n > 0.
- "There is a g" could leave g open. `claim_gap_unique` in `DDTStatementBridge.lean` shows that only one g fits.

An example by hand, n = 1: the edges 0–1, 0–2, 2–3, 3–4, 4–1 form one pentagon. So α = 2. Take the matrix with 1/5
on the diagonal, 0 on the edges and (√5 − 1)/10 elsewhere. It is positive semidefinite, and its entries add up to
√5. By the symmetry of the pentagon no allowed matrix has a larger sum. So ϑ = √5, and the gap is √5 − 2 ≈ 0.236.

### One hour: the written proof

Download [Proof-EN.html](DDTProof/Proof/Proof-EN.html) and open it in a browser, because GitHub does not show its
formulas. Read Appendix A. The source is [Proof-EN.md](DDTProof/Proof/Proof-EN.md). In brackets: the same step in
`ConciseGlobalProof.lean`.

- M1 and M2: tools for bounds on ϑ and for positive semidefinite matrices.
- L1: 66 equations have exactly one solution within 10⁻³⁰ of a given centre (`root_unique`).
- L2: at this solution the upper and the lower bound for ddt agree.
- L3: so ϑ per pentagon of ddt has a limit (`theta_density`).
- L4: allowed choices, pentagon by pentagon, are independent sets.
- L5: α per pentagon of ddt tends to 4/3 (`independence_density`).
- L6: narrow bounds for 15 numbers from this solution.
- L7: the matrices of all 4096 windows of 12 letters are positive semidefinite.
- L8: glued together, they bound ϑ for every word and length (`theta_certificate`).
- L9: two inequalities hold for every window and next letter (`local_certificate`).
- L10: their sum gives Δₙ(w) ≤ n·g + C (`finite_bound`).
- T1: division by n gives the theorem (`complete`).

You can count the cases of L7 (4087 + 6 + 3 = 4096, 4093 + 3 = 4096) and L9 (8189 + 3 = 2 · 4096). Their
inequalities need a computer.

### A few hours: Lean

With elan and Git installed, in the folder `Proof/Lean`:

```text
lake exe cache get
lake build STEMProofs.DDTResearch.DDTStatementBridge
lake build STEMProofs.DDTResearch.NecklaceDensity
```

The first line fetches Mathlib already compiled. Without it, the recorded build took 5.76 hours on 2 cores. A
passing build ends without an error; both recorded builds had 71 warnings. To print the axioms, save this as
`Axioms.lean` in the same folder and run `lake env lean Axioms.lean`:

```lean
import STEMProofs.DDTResearch.DDTStatementBridge
#print axioms DDTStatement.claim
```

The answer must name only the three axioms above.

### Another route: Wolfram Language 15.0 or later

In the folder `Proof`:

```text
wolframscript -file DDTProof/Scripts/Verify.wls
wolframscript -file DDTProof/Scripts/Test.wls
```

The first must print `CERTIFICATE_CHECKS_PASSED = True`, the second `AllTestsPassed -> True`. Both write over files
in `DDTProof/Results/`. This route uses no Lean. It checks the finite data in exact arithmetic: equations,
matrices, inequalities and the printed tables. It does not prove the theorem for all words and lengths, so the
first also prints `FULL_NATIVE_FORMAL_PROOF_VERIFIED = False`.

## 3. Checks on record

| Date | Step and version | Shows | Does not show |
|---|---|---|---|
| 16 November 2026 | Wolfram 15.0.1, Windows: 68 of 68 checks, 19 of 19 tests | the finite data meet the conditions | the step to all words and lengths; rings |
| 26 November 2026 | Lean 4.33.0, Mathlib v4.33.0, Windows: build of the four final modules, then `leanchecker`; 99 to 123 seconds for each module, with the library already built | the theorems follow from the three axioms | that the statement is the right one |
| 23 December 2026 | Lean 4.33.0, Linux, 2 cores, 8 GB of memory: Mathlib and proof built from source without a cache in 5.76 hours (8813 jobs, 0 errors, 0 `sorry`), `leanchecker` on the four final modules, axioms of all 2815 declarations listed | same result on a second computer; only the three axioms | the verdict of a checker other than Lean |

The four final modules are `ConciseGlobalProof`, `DDTStatementBridge`, `ConciseStability` and `NecklaceDensity`.

## 4. How a mistake would show itself

**A wrong number in a table.** In Lean each block of a table is a theorem, such as `chunkOK 0 = true`. If a wrong
number breaks an inequality, this theorem is false and the build stops. If all inequalities still hold, so does
the proof. No Lean run with altered tables is on record. Four Wolfram tests each put one error into a copy, and the
expected check failed:

| Error | Check that failed |
|---|---|
| one matrix entry | 4087 matrices; comparison with the printed tables |
| one rate raised | 24,576 moves |
| centre of the solution moved by 10⁻⁴⁰ | error of the equations at the centre |
| swap for t removed | 8192 links between windows |

**A statement weaker than said.** No program notices this. `DDTStatementBridge.lean` only shows that the
definitions you read are those of the proof. Only a reader can see whether they are right.

**A missing case.** The Lean theorems speak of every word, length and window. A missing case leaves an error, or a
`sorry`, which the list of axioms shows as `sorryAx`. The program that listed the axioms on 23 December flagged a
test file with a `sorry` and an added axiom. In the Wolfram package a stage passes only if every check on a fixed
list ran and passed.

## 5. What was not done

- No person outside the project has reviewed the proof. Reviews so far were made only by AI tools.
- No checker other than Lean was used.
- Mathlib was not replayed with `leanchecker`, and neither was every module of the project. On 23 December it read
  the four final modules, and 41 modules one by one.
- This copy was not built, and its Wolfram package was not run, after comment lines were changed.
- Four parts are open in the Wolfram route: existence of the exact solution, matrices of any size, induction over
  the length, and the step to all words.
- Rings are proved only in Lean (`NecklaceDensity.lean`, with definitions in `Necklace.lean` and
  `ConciseStability.lean`).

## 6. Report a mistake

Please open an issue in this repository. Name the file and the line.
