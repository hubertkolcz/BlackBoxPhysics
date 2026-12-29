# Methods

This page says in words how the numbers of the talk were found and how they are checked. Everything is calculated or simulated.

Names in code type are functions of the package, built-in functions of the Wolfram Language, replays in `BlackBoxPhysics/RuleLab/Replay/` or programs in `BlackBoxPhysics/RuleLab/Programs/`. `RuleLab[n]` runs the replay for slide *n*. The programs belong to the slides and are no functions of the package.

One idea returns in every section: **a search may be numerical, but its result is rounded to whole numbers or fractions and then checked exactly.** The check does not trust the search. Where a value stays numerical, this page says so.

## Limits of a graph

Each vertex is an event. An edge joins two events that exclude each other.

- **Lists.** The limit for fixed lists is the independence number: the most events without an edge between them. `ExclusivityBounds` finds it exactly.
- **Light.** The quantum limit is the Lovász number. `ExclusivityBounds[g, "Quantum"]` calculates it by semidefinite optimisation, a search over symmetric matrices without negative eigenvalues. This value is numerical: its last digits are not exact, and it can lie slightly below the true limit (by about 10⁻⁸ for the ring of nine).
- **The gap** is the difference of the two.

For 64 rings the quantum limit is also enclosed exactly, by one matrix from below and one from above. A numerical solver proposed them. They are stored as whole numbers, and `Graph.wl` tests with exact determinants that they are positive. This covers every order of nine joins. There `ddddttttt` has the largest gap, 0.6697; `ddtddtddt` has 0.6275.

`Survey.wl` calculates all 297 repeating patterns with up to eleven letters, numerically.

## The value g of repeated ddt

`GluingAdvantage["ddt"]` treats the endless ring. A Fourier step reduces the light side to small matrix conditions for one period, solved numerically. The list side is exact: 4/3 per pentagon.

`Ring.wl` encloses the light side exactly. It finds a point numerically, rounds it to 14 decimals and tests with fractions that the matrices are sums of squares. The gap per pentagon then lies between 0.0698975358960 and 0.0698975359064. The proof gives the narrower interval from 0.069897535903 to 0.069897535907.

## The proof for every order

**Status:** the proof is the author's own. Lean 4.33.0 accepted it on two computers, in November and December 2026. There is no outside review yet; so far only AI tools have reviewed it.

The claim: in long rings no order of direct and twist joins keeps more gap per pentagon than repeated `ddt`. Other orders may tie. Nothing is claimed for one fixed length.

1. **Memory.** A chain grows pentagon by pentagon. The proof remembers only the last twelve joins, so there are 4,096 memories.
2. **Two tables for each memory.** They have 5 × 5 and 4 × 4 cells and are sums of squares. Along a chain they fit together into one large matrix that bounds the light side from above. Two corner cells add up to the *number for light* of the memory.
3. **Legal list.** For each memory, each state of the shared edge (no end marked, the first, the second) and each next join, the proof fixes one legal way to mark new events. These marks bound the best list from below.
4. **Balance.** Some steps gain more than *g*, others less. A stored number, the balance, carries the difference. The rule for one step: *number for light − new marks ≤ g + balance before − balance after.* It has 24,576 cases. A memory with its next join is a window. Only the three windows of repeated `ddt` leave no room. Every other window leaves at least 1/200,000.
5. **Adding up.** Along a chain the balances in the middle cancel. A chain of *n* pentagons has at most the gap *n g* plus a constant below 4.
6. **Closing the ring.** Take two events from the ring and four from the chain: the same graph is left. Each event changes the gap by at most 1. So a ring has at most *n g* plus a constant below 10. Per pentagon the constant vanishes in long rings.

The Lean theorems are `DDT.Concise.complete` for chains and `DDT.NecklaceDensity.complete` for rings. The bounds 4 and 10 are calculated from the tables by `Records.wl`. The Lean theorem has a larger constant and gives no number for it.

The tables were found by a computer search with semidefinite optimisation and turned into fractions. The Lean sources, the tables and the programs that made them are in the folder `Proof`. `Records.wl` tests 8,186 of the 8,192 tables and all cases of the rule with exact numbers. The six tables of repeated `ddt` hold numbers that are not fractions; the Lean proof treats them separately. Two facts are taken from the Lean proof: bounds for these numbers, and that twelve of them lie within 2/10¹² of the values used in six more tables.

## The ring of nine on three paths

Each of the 27 events needs a direction with three real numbers, and exclusive events need right angles. A numerical search looked for directions with a large sum of chances for the state ψ. Nine of them were rounded to whole numbers. The other 18 are cross products of two known neighbours, so every right angle is exact.

`FullRingWitness.wl` checks the 36 settings and the sum of chances: it lies between 12.627522254131 and 12.627522254132, and lists reach at most 12. It is not claimed that this design is the best. For other graphs `QutritRealization` looks for directions numerically. It gives a failure when the directions it finds do not fit on three paths or are not at right angles.

## Beam splitters and click chances

The chance of a click is the squared projection of the state on the direction of the detector. In Wolfram Language this is `Abs[Conjugate[v] . psi]^2` for a direction `v` and a state `psi`, both of length 1. Three beam splitters set the directions of one setting: on paths 1 and 2, then 2 and 3, then 1 and 2. For two directions `a` and `b` at a right angle, the built-in `EulerAngles[{a, b, Cross[a, b]}, {3, 1, 3}]` gives the three angles, the last beam splitter first. `EulerMatrix` turns them back into the directions. `EulerAngles` refuses directions with small numerical errors, as `QutritRealization` gives them; apply `Orthogonalize` first.

The receiver is turned by 60° or 30° about the direction of ψ. All chances are exact numbers *a* + *b*√3. Ten states, 36 settings and three detectors give 1,080 chances for each angle. `PrepareMeasureBehavior` makes such a table for any states and settings.

## Classical copies

Sender and receiver share a random draw, which picks a plan. The plan sorts the ten states into groups, and the sender sends only the symbol of the group. The shared plan is not counted.

All conditions on the weights of the plans and on the replies are linear. A numerical search proposed them, and they were rounded to whole numbers. The small rest of each chance is supplied exactly by draws in which a state has a symbol of its own.

- **60°:** 156 plans with four symbols. `FullRingCopies.wl` checks all 1,080 chances and finds no negative rest.
- **30°:** 85 plans with four symbols copy nine of the ten states. A fifth symbol for the missing state completes the table (`Ideal.wl`).

`ClassicalSimulationCertificateQ` makes this kind of exact check for any table. For small tables of your own, `SmallestAlphabet` searches for a code with few symbols and for a penalty test that excludes fewer. Numerical programs only propose the code and the test; every bound in the result is checked with exact numbers. `ClassicalSimulationBounds` gives a lower and an upper bound for a table, and you can give it codes and a penalty test of your own.

## Penalty tests for the lower bounds

A penalty test charges one point for certain clicks. For every pair of its states, some setting leaves no free reply for both. So with *k* symbols and *n* states, at least *n* − *k* states pay in every draw.

- **30°:** six states and four symbols. A copy pays at least 2, light pays 1.9424. Four symbols are not enough.
- **60°:** four states and three symbols. A copy pays at least 1, light pays 0.9227. Three symbols are not enough.

`FullRingWitness.wl` checks both exactly. With the copies above, the least numbers are 5 and 4. This result is calculated with exact numbers. It was not checked in Lean and has no outside review yet.

## Noise and loss

**Noise.** White noise gives each of three detectors the chance 1/3 and lowers the sum of chances. The list limit and the quantum limit fix the least visibility. For long rings of `ddt` it is about 82.7 percent (`GluingAdvantage`).

**Loss.** No trial is thrown away: silence counts as a fourth outcome. For 5 percent loss, linear optimisation proposed a copy with 198 plans and four symbols. `Loss.wl` checks its 1,440 chances at each angle. Whether four symbols are needed with loss is not shown. By `FullRingPlan.wl`, the test at 30° excludes four symbols only if more than about 98.861 percent of the photons are detected, with the same loss at all detectors.

## What is recomputed and what is only checked

| File in `RuleLab/Data/` | Content | Program | It is |
|---|---|---|---|
| `ring-certificates.json` | matrices for 64 rings | `Graph.wl` | checked |
| `ddt-limit-interval.json` | bounds for repeated `ddt` | `Ring.wl` | recomputed |
| `ring-survey.json` | limits of 297 patterns | `Survey.wl` | recomputed |
| `proof-records.json`, `proof-room.json` | numbers of the proof | `Records.wl` | checked |
| `ring-strategies.json` | copies at 60° and 30° | `FullRingCopies.wl`, `Ideal.wl` | checked |
| `loss/` | copy with 5 percent loss | `Loss.wl` | checked |
| `event-lists.json` | 26 weighted lists for ψ | `Fraction.wl` | checked |
| `slide-table-60.json` | 1,080 numbers of slide 75 | `Tables.wl` | recomputed |
| `one-pentagon-runs.json` | simulated devices, fixed seed | `Early.wl` | recomputed for the three devices of the slides |
| `pentagon-2011.json` | readings published by others | `Early.wl` | only read |

## What was not done

- The author measured no device.
- Nobody outside the project has reviewed the proof or the copies.
- The package does not repeat the searches for the directions, the copies and the tables of the proof. It does not run Lean.

The question about copies and a five-symbol example come from Schlösser and Kleinmann, [arXiv:2603.01255](https://arxiv.org/abs/2603.01255). The exact statement of the main result is in [MainResult.md](MainResult.md).
