# No order of joins beats repeated ddt in the long run: the proof

Pentagons are glued into a chain. Each join is direct (d) or twisted (t), so a chain is a word in the letters
d and t. The gap of a graph G is Δ(G) = ϑ(G) − α(G): the quantum limit (Lovász theta) minus the largest
number of vertices without an edge between them (the classical limit). This folder holds the proof that no
word keeps more gap per pentagon in long chains than ddtddtddt…

Status: checked with Lean 4.33.0. No person outside the project has reviewed the proof, and reviews so far were
made only by AI tools. This copy was not built again after it was collected.

## The theorem

`DDT.Concise.complete`, in `Lean/STEMProofs/DDTResearch/ConciseGlobalProof.lean`. Let Δₙ(w) be the gap of the
chain of the first n pentagons of the word w; it has 3n + 2 vertices. There are numbers g and C ≥ 0 with

1. Δₙ(w) ≤ n·g + C for every word w and every n,
2. for every ε > 0 there is one N for all words: Δₙ(w)/n ≤ g + ε for every w and every n ≥ N, n > 0,
3. Δₙ(ddtddt…)/n → g,
4. 0.069897535903 ≤ g ≤ 0.069897535907.

In Lean, g is `optimalGap` and C is `globalBoundary`. To read the statement you need only one file,
`DDTStatement.lean`. It imports Mathlib only. `DDTStatementBridge.lean` proves it (`DDTStatement.claim`) and
shows that g is unique (`DDTStatement.claim_gap_unique`).

Rings, `DDT.NecklaceDensity.complete`: closing a chain of N pentagons into a ring changes the gap by at most 6.
So points 2 and 3 also hold for rings, with the same g. If the gap per pentagon of the rings of a word tends to
g, then the share of its steps that do not follow the pattern ddt tends to 0.

**Not claimed:** that ddt is the only best order (others may tie); anything about one fixed length (at nine
pentagons the ring `ddddttttt` has the larger gap, 0.6697 against 0.6275); anything about a device. No device
was measured.

## Folders

| Folder | Contents |
|---|---|
| `Lean/` | the Lean project, with the number tables of the proof in `Global*.lean` and `RootNumerics.lean` |
| `Generators/` | the Python programs that write these tables, and their input files |
| `DDTProof/` | a Wolfram Language package with exact checks of the same finite data, and the proof as a text |
| `FILES.tsv` | each file: size, SHA-256, and whether it is the same as the checked file |

## Build

You need [elan](https://github.com/leanprover/elan) and Git. In the check of 26 November the largest step used
3.9 GB of memory. From the root of a clone:

```text
cd Proof/Lean
lake exe cache get
lake build STEMProofs.DDTResearch.DDTStatementBridge
lake build STEMProofs.DDTResearch.NecklaceDensity
```

The first target is the theorem on chains, the second the theorem on rings. Name the target: there is no root
module `STEMProofs`. Each target prints the axioms it uses.

## Checks made before

Lean 4.33.0 accepted the proof on two computers, on 26 November and on 23 December 2026. Both checks found only
the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. [CHECKING.md](CHECKING.md) lists the
checks on record and what was not done. It also shows you, step by step, how to check the proof yourself.

The SHA-256 of all 117 files of the Lean project was compared with the records of the check of 26 November: all
were the same. After that only comment lines were changed. The code did not change. The three build files are the
same.

Author: Hubert Kołcz. Licence: MIT, see `LICENSE`.
