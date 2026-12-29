# DDTProof

A Wolfram Language package with exact checks of the finite certificate behind the ddt theorem for open
pentagon chains, and with the full proof as a text. It needs Wolfram Language 15.0 or later. It uses
neither Python nor Lean.

## Use

Replace the path with the folder of the package:

```wolfram
PacletDirectoryLoad["path/to/DDTProof"];
Needs["DDTProof`"];
report = VerifyDDTCertificate["ResultsDirectory" -> CreateDirectory[]];
report["CertificateChecksPassed"]
```

```wolfram
DDTChain[{"d", "d", "t"}]
DDTIndependenceNumber[{"d", "d", "t"}]
DDTValueInterval[]
Length[DDTTransferSystem[]["Polynomials"]]  (* 66 *)
DDTProofFiles[]
DDTProofInformation[]
```

From a command line, in the folder `Proof`:

```text
wolframscript -file DDTProof/Scripts/Verify.wls
wolframscript -file DDTProof/Scripts/Test.wls
```

`VerifyDDTCertificate[]` computes all 68 checks in four stages (Root, Certificate, Transfer, Structure).
Without `"ResultsDirectory"` it writes its records over the files in `Results/`.

A chain has one first edge and one pentagon for each letter. The last letter only sets the direction of the
next pentagon, so it does not change the graph. The functions accept lists of `"d"` and `"t"` only.

## Recorded run

`Results/` holds the records of one run on 16 November 2026: Wolfram 15.0.1 on 64-bit Windows, 68 of 68
checks passed in about 15 seconds, and 19 of 19 tests passed. Four of the tests put one error into a copy
of the data and require the matching check to fail. After that run, comments and some descriptive
strings were changed in `Kernel/DDTProof.wl`, `Checks/Certificate.wl`, `Checks/Root.wl` and
`Checks/Transfer.wl`. The SHA-256 values in `Results/` belong to the files before this change. The package
was not run again.

## What the checks prove

The checks cover the finite data and the listed algebraic identities. They are not a complete formal proof
in the Wolfram Language: `FullNativeFormalProofVerified` is `False`. `DDTProofInformation[]` lists the four
open parts:

- native proof of contraction, completeness, and existence and uniqueness of the isolated root,
- arguments on positive semidefinite matrices of any size, theta, and completion over a positive definite block,
- the induction that links the graphs and the finite certificate for every length,
- the composition of these arguments into the theorem for all words.

The text in [Proof/Proof-EN.md](Proof/Proof-EN.md) contains these arguments. To read it with its formulas, download
[Proof/Proof-EN.html](Proof/Proof-EN.html) and open it in a browser, because GitHub does not show them. `Proof-PL`
is the Polish edition, which one of the checks also reads. The HTML copies contain style sheets and fonts of KaTeX.
Their licences are in [Proof/KaTeX-LICENSES.txt](Proof/KaTeX-LICENSES.txt).
[Proof/NativeScope.md](Proof/NativeScope.md) lists which step is checked by which program.

The package is about open chains and the gap per pentagon. It does not claim that ddt is the only best
order, it does not cover rings, and it says nothing about a physical device.

The same theorem was checked with Lean 4.33.0. No person outside the project has reviewed the proof, and reviews
so far were made only by AI tools.

Author: Hubert Kołcz. Licence: MIT, see `LICENSE`.
