# BlackBoxPhysics

This repository belongs to the talk **Evaluating Black-Box Physics Through Optical Emulation** by Hubert Kołcz. It holds a Wolfram Language package (a paclet), a proof in Lean, the slides and the essay. It is for listeners who want to read on, for Wolfram Language users who want to calculate the numbers again, and for readers who want to check the proof.

A black box is a device that we know only by its answers. The package joins pentagons of yes-or-no questions into rings. It calculates how many "yes" answers fixed lists (answers written down in advance) can give, and how large the sum of the chances of "yes" can be in quantum theory. It also checks classical copies of ideal light.

**The main result of the talk:** in long rings no order of the two ways to join keeps more quantum advantage per pentagon than `ddt` (direct, direct, twist), repeated. Quantum advantage is the lead of quantum theory over fixed lists. The proof is the author's own. It was checked with Lean, a program that checks every step of a proof. There is no outside review yet; so far only AI tools have reviewed it. [More on this](#what-the-talk-says-and-how-sure-it-is).

**Your own figure and joins.** The talk shows one choice: pentagons with the joins `d` and `t`. `GluedGraph` and `GluingAdvantage` also take another cell and other joins. So you can build other sequences, compare them and look for proofs for them. Some gluings are refused, and large cells take long. Here the cell has seven sides:

```wl
h = <|"Cell" -> CycleGraph[7], "Ports" -> {{1, 2}, {7, 6}}, "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>;
GluingAdvantage[h, "ddt"]["Advantage"]   (* about 0.08963 *)
```

This is a numerical value for one word. The package gives no proof for another cell, and the main result says nothing about it. [Any cell and any set of joins](docs/AnyCell.md) explains more.

The package adds only what the Wolfram Language and Quantum Framework do not have as one function, as far as a search showed. For the rest it uses built-in functions, for example `CycleGraph` for a pentagon and `EulerAngles` for beam splitters. The page [What Wolfram already has, and what this package adds](docs/Wolfram.md) compares them.

| You want to | Go to |
|---|---|
| see the slides | [Slides (PDF)](Talk/Slides.pdf), [slide table](Talk/README.md) |
| use the package | [Install](#install), [first example](#first-example), [the nine functions](#the-nine-functions), [any cell and joins](docs/AnyCell.md), [guide](docs/Guide.md) |
| check the proof | [Proof](Proof/README.md), [how to check it](Proof/CHECKING.md), [exact statement](docs/MainResult.md) |
| see examples | [Examples](Examples/README.md) |
| know how the numbers were found | [Methods](docs/Methods.md) |
| read the essay | [Essay](Essay/README.md) |
| report a mistake or ask a question | [Contributing](CONTRIBUTING.md) |

![Pentagons that share an edge, joined by a direct join and by a twist](docs/joins.png)

Two pentagons share the thick edge. The gold corner is the free tip of a pentagon. After a direct join both tips are on the same side, after a twist on opposite sides. Dashed edges wait for the next pentagon.

## Install

You need Wolfram Language 15.0 or later. No other paclet is needed. The paclet is not in the Wolfram Paclet Repository: install it from the address of the release or load it from a clone.

This is version 0.5.0. Names of functions can still change before version 1.0.

From the release:

```wl
PacletInstall["https://github.com/hubertkolcz/BlackBoxPhysics/releases/download/v0.5.0/HubertKolcz__BlackBoxPhysics-0.5.0.paclet"]
Needs["HubertKolcz`BlackBoxPhysics`"]
```

From a file that you downloaded from the release:

```wl
PacletInstall[File["path/to/HubertKolcz__BlackBoxPhysics-0.5.0.paclet"]]
```

From a clone of this repository, without installing:

```wl
PacletDirectoryLoad["path/to/the/clone/BlackBoxPhysics"];
Needs["HubertKolcz`BlackBoxPhysics`"]
```

To remove an installed copy: `PacletUninstall["HubertKolcz/BlackBoxPhysics"]`.

## First example

Each vertex is a yes-or-no question. An edge joins two questions that never both get "yes". A setting is a group of questions that are asked together. One pentagon is the built-in `CycleGraph[5]`:

```wl
ExclusivityBounds[CycleGraph[5]]
(* <|"Classical" -> 2, "Quantum" -> 2.23607, "Exclusivity" -> 5/2|> *)
```

Fixed lists of answers reach at most 2 "yes" answers. In quantum theory each "yes" has a chance, and the five chances can add up to about 2.236, the square root of 5. The difference is the gap, or quantum advantage. `"Exclusivity"` is the limit if only the rule for edges holds. The [guide](docs/Guide.md#words) explains the words.

The letters `d` (direct) and `t` (twist) say how neighbouring pentagons are joined in a ring:

```wl
g = PentagonRingGraph["ddt", 3];   (* 9 pentagons, 27 questions, 36 settings *)
ExclusivityBounds[g]
(* <|"Classical" -> 12, "Quantum" -> 12.6275, "Exclusivity" -> 27/2|> *)
```

The gap per pentagon in long rings:

```wl
GluingAdvantage["ddt"]["Advantage"]   (* 0.06989752373639324 *)
GluingAdvantage["t"]["Advantage"]     (* 0.04338441041485974 *)
GluingAdvantage["d"]["Advantage"]     (* 0 *)
```

The first two values are numerical, with about six correct digits. The proved interval for `ddt` is in the table below.

Light on three paths reaches the quantum limit of the pentagon. Each question is a direction, and neighbours are at a right angle. The built-in `EulerAngles` gives the three beam splitters that measure two neighbours together:

```wl
direction[k_] := N[{Sqrt[1 - 1/Sqrt[5]] Cos[4 Pi k/5], Sqrt[1 - 1/Sqrt[5]] Sin[4 Pi k/5], 5^(-1/4)}]
{a, b} = {direction[0], direction[1]};
EulerAngles[{a, b, Cross[a, b]}, {3, 1, 3}]/Degree
(* {135., 71.0393, -162.} *)
```

The angles are in degrees, the last beam splitter first.

Short notebooks with stored outputs are in [Examples](Examples/README.md).

## The nine functions

[All functions](docs/Functions.md) shows each one with its options and examples.

**Rings and limits**

| Function | What it does |
|---|---|
| `PentagonRingGraph` | the graph of a ring of pentagons, for a word such as `ddt`; with `"Closed" -> False` the open chain |
| `GluedGraph` | the graph of a ring, open chain or finite net of any cell, from joins that you name |
| `ExclusivityBounds` | the limits of any graph for fixed lists, for quantum theory and for the exclusivity rule alone |
| `GluingAdvantage` | the gap per pentagon or cell in long rings that repeat a word, and the noise and loss that a device may have |

**Light**

| Function | What it does |
|---|---|
| `QutritRealization` | looks numerically for directions of light on three paths that reach the quantum limit of a graph |
| `PrepareMeasureBehavior` | the table of exact chances for states and settings, or for a classical code (explained below) |

**Copies**

A classical copy is an ordinary program that gives the same chances as light. In each trial a sender sends one symbol in place of the light, and a receiver answers for the setting. Both follow a shared plan, drawn by chance before the trial. All plans with their chances are the code. A table lists the chance of every answer.

| Function | What it does |
|---|---|
| `ClassicalSimulationCertificateQ` | tests with exact numbers whether a classical code gives a table |
| `ClassicalSimulationBounds` | a lower and an upper bound for the number of symbols that a copy of a table needs |
| `SmallestAlphabet` | searches for the least number of symbols for your own small table, and for a proof that fewer are not enough |

Some forms that are easy to miss:

```wl
ExclusivityBounds[g, "Quantum"]               (* only the quantum limit, the Lovász number *)
ExclusivityBounds[g, "Inequality"][p]         (* the inequality for fixed lists, for the chances p *)
PentagonRingGraph["ddt", "Closed" -> False]   (* the open chain of four pentagons *)
SmallestAlphabet[table]["Minimum"]            (* the least number of symbols, if the bounds agree *)
```

`RuleLab` stands beside these functions. It calculates the numbers of the slides again, see [below](#recompute-a-slide). Its programs are in `BlackBoxPhysics/RuleLab/Programs`. They belong to the slides and are no functions of the package.

## What the talk says, and how sure it is

**Everything here is calculated or simulated. The author measured no device.** Published measurements of others are used on some slides and are cited there.

In a classical copy, a sender sends one symbol per trial in place of the light. The receiver answers for the setting. The copies here are exact copies of ideal light. Sender and receiver share a plan, and the plan is not counted. The question and a five-symbol example come from Schlösser and Kleinmann, [arXiv:2603.01255](https://arxiv.org/abs/2603.01255).

| Statement | How it was checked | Check it here |
|---|---|---|
| In long rings no order of direct and twist joins keeps more quantum advantage per pentagon than repeated `ddt`. For repeated `ddt` this value, called g, lies between 0.069897535903 and 0.069897535907. | Own proof of the author, checked with Lean 4.33.0. No outside review yet; so far only AI tools have reviewed it. | The proof: [Proof](Proof/README.md), with [a guide to checking it](Proof/CHECKING.md). The value: `RuleLab["Ring"]` calculates its own exact interval, 0.0698975358960 to 0.0698975359064. It is longer than the one from the proof and overlaps it. `GluingAdvantage["ddt"]` gives a numerical value with about six correct digits. The finite tables: `RuleLab["Records"]` tests 8,186 of the 8,192 with exact numbers and does not run Lean. For six of these it takes facts from the Lean proof. |
| A classical copy of one ring of nine, for ten chosen states, needs 4 symbols if the receiver is turned by 60° and 5 at 30°. | Calculated with exact numbers in Wolfram Language. Not checked in Lean. No outside review yet. | The copies: `RuleLab[76]` and `RuleLab[81]`, in full `RuleLab["Ideal"]`. Why fewer symbols are not enough: `RuleLab[80]` and `RuleLab[82]`, in full `RuleLab["Loss"]` and `RuleLab["Tables"]`. |
| If 5% of the trials give no click, 4 symbols are enough at both angles. Whether 4 are needed is not shown. | Calculated. | `RuleLab["Loss"]` |

### What is not claimed

- The main result is about pentagons with direct and twist joins only, and about the limit of long rings. Other orders may tie.
- For another cell or other joins, a survey of words is evidence and no proof. A proof would need an upper bound for all orders. The folder [Proof](Proof/README.md) shows this for pentagons.
- It says nothing about one fixed length. At nine pentagons `ddddttttt` has a larger gap (0.6697) than `ddtddtddt` (0.6275).
- Answers alone do not name the device. A high score can exclude fixed lists. It does not prove that light was used.

The exact statement is in [docs/MainResult.md](docs/MainResult.md).

## Recompute a slide

```wl
Needs["HubertKolcz`BlackBoxPhysics`RuleLab`"]
r = RuleLab[44];          (* slide 44: three rings of nine pentagons *)
r["OK"]
(* True *)
r["Results"][[2]]["Values"]
(* <|"ringNine.settings" -> 36, "nine.choices.1.cells" -> 9,
     "nine.choices.2.cells" -> 9, "nine.choices.3.cells" -> 9, "ok" -> True|> *)
```

Each result row says what the numbers show, where they come from and whether they were calculated again, checked against a stored solution, simulated with a fixed seed, or measured by others.

The first call of a topic runs its program. Slides 48, 49 and 64 can take some minutes. Slides 14, 16 to 18 and 22 to 29 use the built-in `GraphData`. Its first use can take half a minute and may need the internet.

| Slides | What you get |
|---|---|
| 1-6, 10, 11, 13, 19, 38, 39, 73 | These slides show no number to recompute. |
| 57-62 | The numbers of the slide, from the finite tables of the proof. The limits for seven to eleven joins on slide 57 are not calculated here. The step from the tables to every length is in the [Lean proof](Proof/README.md), not in `RuleLab`. |
| all others | The numbers of the slide. |

[The slide table](Talk/README.md) lists every slide.

## What is where

| Folder | Content |
|---|---|
| [BlackBoxPhysics](BlackBoxPhysics) | the paclet: nine functions, and RuleLab with its data and the programs of the slides |
| [Proof](Proof) | the proof of the main result in Lean, the programs that write its tables, exact checks in Wolfram Language |
| [Examples](Examples) | example notebooks with stored outputs |
| [Talk](Talk) | the slides and the slide table |
| [Essay](Essay) | the essay from the Wolfram Summer Research Institute 2026, as notebook and PDF |
| [docs](docs) | guide, functions, main result, methods, comparison with built-in functions |
| [Tests](Tests), [Scripts](Scripts) | tests; programs that build and test the paclet and write the documentation |
| [references.bib](references.bib) | published sources |

The older repository [BlackBox](https://github.com/hubertkolcz/BlackBox) holds the computations of the essay. This repository is made for the talk.

## Tests

```
wolframscript -f Scripts/BuildPaclet.wls
wolframscript -f Scripts/TestPaclet.wls
```

The first program builds the paclet archive. The second unpacks it into a temporary folder, runs the tests and recomputes the slides.

| Last run | Kernel and system | Tests passed | Slides without a failed check |
|---|---|---|---|
| 2026-12-29 | 15.0.1 for Microsoft Windows (64-bit) (July 2, 2026) | 281 of 281 | 70 of 70 |

Seconds for one calculation of each topic in that run:

| Topic | Seconds | Topic | Seconds | Topic | Seconds |
|---|---|---|---|---|---|
| Opening | 0.3 | Graph | 3.2 | Ideal | 2.7 |
| Foundations | 0.3 | Ring | 2.8 | Loss | 11.4 |
| Reference | 1.1 | Steps | 0.0 | Tables | 4.4 |
| Noise | 0.2 | Survey | 44.2 | Receiver | 3.3 |
| Early | 18.5 | Joins | 0.5 | Fraction | 0.3 |
| Records | 4.9 | | | | |

Only the kernel and system in the table were tested. If you see another result, or a mistake anywhere, please [report it](CONTRIBUTING.md).

## Use of AI

Generative AI tools helped with code, figures and text. The author is responsible for the content.

## Cite

Use the "Cite this repository" button, or:

> Hubert Kołcz, *BlackBoxPhysics*, version 0.5.0, 2026, https://github.com/hubertkolcz/BlackBoxPhysics

For the essay:

> Hubert Kołcz, *Evaluating Black-Box Physics Through Optical Emulation*, Wolfram Community, 2026, https://community.wolfram.com/groups/-/m/t/3763738

## Licence

- [MIT](LICENSE): the folders BlackBoxPhysics (with its documentation pages), Examples, Proof, Scripts and Tests.
- CC BY 4.0: the folders [docs](docs/LICENSE) and [Talk](Talk/LICENSE).
- The other files in the main folder: MIT.
- The [essay](Essay/README.md) has its own terms.
- The HTML copies of the proof contain style sheets and fonts of KaTeX. These keep [their own licences](Proof/DDTProof/Proof/KaTeX-LICENSES.txt).
