# Mathematical and computational scope

## Literal result

For the seeded open pentagon graph G_n(w) defined in D1 of the accompanying
proof, let Delta_n(w)=theta(G_n(w))-alpha(G_n(w)). The exact value is
g=(T(x_*)-4)/3, where x_* is the unique zero in the radius 10^-30 maximum-norm
ball about the supplied rational centre. The theorem asserts a finite C>=0,
independent of w and n, with Delta_n(w)<=n*g+C for all words and n>=0. Its
epsilon bound is uniform over words, and Delta_n(ddt)/n tends to g. The exact
enclosure is [69897535903/10^12,69897535907/10^12].

## Evidence map

Every stage has a fixed manifest of expected checks (Kernel/DDTProof.wl); a stage
passes only if exactly those checks ran and all passed. Each check carries a kind:
`certificate` (exact finite data or certificate inequality, 29 checks),
`identification` (WL encoding versus a literal object of the proof, 12),
`scalar-lemma` (generic real algebra, limit or induction-step identity on a few
symbols, 14) and `construction` (true by construction or constant budget
arithmetic; sanity only, 13). The counts are reported in `CheckCounts`.

| Proof step | Actual native operation | Generic argument in the full proof |
|---|---|---|
| D3, L1: exact transfer root | Rational residual, preconditioner and inverse-residual norms, degree-two structure and bilinear coefficient bound, data radius 1/10^30 | L1: contraction on a complete closed ball, injectivity, equivalence of fixed points and zeros |
| D3, L2: transfer primal and dual witnesses | Expanded polynomial identities (objective contact, stationarity by symmetry), leading minors of the twelve shifted charts, affine slack coefficient norms, pivot bounds | M2 and L2: perturbation, kernel reduction, positive-definite-block completion |
| L6: anchor enclosures | Fifteen centre anchors within 1/10^12 of the stated rationals; anchors are homogeneous quadratics with at most three unit products; root-box perturbation budget | L6: perturbation of a bounded quadratic over the root box |
| T1 (A33): certified value | Apex enclosure implies [69897535903/10^12, 69897535907/10^12] (Resolve over the reals, centre computed from the anchor table) | T1: identification of g with the transfer value |
| D7, L7: every global matrix | All 4087 regular Q and 4093 regular R leading-minor checks; six shifted safe centres; exhaustive exceptional-node classification | L7: exhaustive case split and row-sum perturbation estimate |
| D7, L8: tile structure | Generic tile masses and the five local nonedge zeros from the single tile builder (A25); all 8192 memory edges: shared-vertex diagonal and handle masses of consecutive tiles sum to one in the orientation read from the literal graph DDTChain (anchor interfaces symbolic); cycle-node masses equal the global-interface masses modulo the root equations (A11) | L8: gluing of consecutive tiles along shared interfaces, theta bound from the assembled matrix |
| D5, L4: independent-set states | Package transition matrices (four new-edge constraints (A22)) equal the D5 matrices; regression tests against independent-set enumeration (n<=3) and maximum independent sets (n<=8) of the literal graph | L4: legal paths are exactly the independent sets of the literal graph |
| L5: periodic independence value | All periodic phase-potential inequalities and the explicit lower cycle with equality | L5: induction, summation and bounded endpoints |
| D8, L9: every memory edge | (A28): all 24576 chosen moves legal with the integer rate inequality. (A27): three cycle rates sum to four, cycle affine identities under T=D0+D1+D2, and all 8189 noncycle affine interval bounds with slack at least 1/200000 | L9: both local inequalities on every memory edge |
| D2, Appendix B: printed data | The nine tables in Proof-EN.md and Proof-PL.md equal the 110918 portable input integers | Faithful printing of the certificate |
| L8, L10, T1: every word and length | Scalar lemmas only: elimination of the intermediate rate, telescoping step and base, word-independent epsilon algebra, periodic limits | The all-word statement rests on the conventional L8/L10/T1 arguments (PSD assembly for every length, induction, theta bounds, limits); the native checks support single algebraic steps of these arguments |

All native stages use exact integer/rational arithmetic for certification;
the reported execution timings are ordinary machine numbers with no role in
the mathematical inequalities. This is not a separate small-kernel replay
of the complete theorem.

## Review and the Lean proof

- **Lean proof of the same theorem.** The theorem `DDT.Concise.complete` was
  checked with Lean 4.33.0 and uses only the axioms propext, Classical.choice
  and Quot.sound. The Lean proof does not verify this package, and this package
  does not call Lean.
- **Review.** No person outside the project has reviewed the proof or this
  package. Reviews so far were made by AI tools. The tables of Appendix B were
  compared by program, not read.

## Negative controls

Tests/Package.wlt runs the actual stage programs on temporary copies with one
injected defect each. Every listed gate must then fail:

- one Q entry broken: the regular-Q positivity check fails, and so do the EN and
  PL table checks;
- one policy rate raised: the (A28) move inequality fails;
- the root centre shifted by 10^-40: the residual budget fails;
- the orientation swap removed: exactly the 8192-edge mass check fails.

## Trust boundary

- Wolfram Language exact arithmetic and the built-ins relied on: Det, Norm,
  CoefficientArrays, Expand, Resolve (over Reals), Limit, FullSimplify,
  Import with RawJSON and ToExpression (restricted to integer/rational strings).
- The correspondence between D1-D8 of the proof and the WL encodings, and the
  stated constants (anchor table Kernel/Anchors.wl, from which the apex centres,
  the value centre and the policy parameter box are derived; exceptional-node
  list; cycle nodes; stated T interval), is established by reading.
- `VerifyDDTCertificate[]` recomputes every stage by default. The records under
  Results/ are the outputs of the recorded run, not a cache. With
  `"UseCache" -> True` matching records in the results directory are trusted
  files, not recomputations; the report states `AllStagesRecomputedThisRun`.

The accompanying texts contain complete conventional proofs of the generic
arguments. This yields a computer-assisted mathematical proof with native WL
computational evidence when those arguments and object correspondences are
accepted. It does not supply native formal proofs of real completeness,
Banach's theorem, arbitrary-dimensional PSD constructions or graph induction.
Those remain open for a stronger, fully machine-formalized native WL
proof; a held ForAll expression, a successful test report or an AI review
would not close them.

## Reproducibility

Checks/ contains the actual programs. Kernel/TransferSystem.wl defines all
66 polynomials, including the explicit coordinate order; Kernel/GlobalTile.wl
is the single tile encoding (A25) together with the node-to-interface indexing
used by both the positivity certificate and the 8192-edge identification, and
Kernel/Anchors.wl the single anchor table. Running the verifier inside the
package directory replaces the shipped Results/ records with those of the new
run; `"ResultsDirectory" -> dir` keeps them. Data/ contains the three independently retained exact input tables.
Results/ records the actual version, source/data hashes, outcomes and timings
of the recorded run; Results/Tests.json records the hashes of the tested files.
No Python process, Lean process or remote service takes part in the checks.

The native table comparison reads the Markdown editions. The HTML editions are
renderings of the same Markdown; this package does not compare them.

Unused data fields: global-matrices.json also contains a `potential` table at
scale 10^12 (it equals the policy potential divided by 10^6 for all 4096 nodes),
and transfer-root.json lists the variable names; neither enters a check, and the
residual check validates the coordinate order implicitly.

The programs carry a few comment and text changes made after the recorded run,
so the SHA-256 values in Results/ do not match Kernel/DDTProof.wl,
Checks/Certificate.wl, Checks/Root.wl and Checks/Transfer.wl. No check was
changed, and the package was not run again after these changes.

## Wolfram Language documentation

- [Resolve](https://reference.wolfram.com/language/ref/Resolve.html): real quantified algebra; used with explicit Reals domains.
- [PacletObject](https://reference.wolfram.com/language/ref/PacletObject.html): package metadata.
- [PacletDirectoryLoad](https://reference.wolfram.com/language/ref/PacletDirectoryLoad.html): local development loading.
- [VerificationTest](https://reference.wolfram.com/language/ref/VerificationTest.html): program regression checks, distinct from mathematical proof.

No new generic proof method is introduced and no assertion is made that
existing Wolfram facilities cannot provide a stronger formalization.
