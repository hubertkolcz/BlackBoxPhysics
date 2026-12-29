# Guide: the questions of the talk

A black box is a device that we know only by its answers. Can the answers tell what is inside? This guide follows the talk with six questions. Every answer shows input that you can copy, and its real output in a comment `(* ... *)`.

1. [How large is the gap of one pentagon?](#1-how-large-is-the-gap-of-one-pentagon)
2. [How do pentagons join to a ring?](#2-how-do-pentagons-join-to-a-ring)
3. [Which order of joins keeps the most?](#3-which-order-of-joins-keeps-the-most)
4. [What does light do?](#4-what-does-light-do)
5. [How many symbols does a copy need?](#5-how-many-symbols-does-a-copy-need)
6. [How do I recompute a slide?](#6-how-do-i-recompute-a-slide)

You need Wolfram Language 15.0 or later. Load the package first. [The README](../README.md) says how to install it.

```wl
Needs["HubertKolcz`BlackBoxPhysics`"]
```

## Words

| Word | Meaning |
|---|---|
| event | one question gets the answer "yes". In a drawing it is a vertex (a corner). |
| exclusive | two events that never happen together. In a drawing they are joined by an edge. |
| setting | events that exclude each other and are asked together. Here it is one edge, a pair of events. |
| list | answers that are fixed before anybody asks. A list marks events with "yes", never two neighbours. |
| list limit | the largest number of events that a list can mark: the independence number of the graph |
| quantum limit | the largest sum of the chances of all events that quantum theory allows, for light on any number of paths: the Lovász number of the graph |
| gap | quantum limit minus list limit, also called quantum advantage |
| direct | the join `d`: two pentagons share an edge, and their free tips are on the same side |
| twist | the join `t`: two pentagons share an edge, and their free tips are on opposite sides |
| ring | a chain of pentagons whose last one is joined to the first |
| visibility | the share of ideal light in a mixture with random noise: 1 is ideal light, 0 is noise only |
| copy | an ordinary program that gives the same chances as light |
| symbol | the one letter that the sender of a copy sends in each trial |
| shared plan | what sender and receiver of a copy agree on before the trial. It is drawn by chance and says which symbol to send and how to answer. |
| code | all shared plans of a copy with their chances |

## 1. How large is the gap of one pentagon?

Five events stand in a circle. Neighbours exclude each other.

```wl
pentagon = CycleGraph[5]
(* Graph[<5>, <5>] *)
```

![Pentagon of five events](images/Guide.png)

A list marks at most two events. Quantum theory reaches the square root of 5, about 2.236. The rule "neighbours never together" alone would allow 5/2.

```wl
ExclusivityBounds[pentagon]
(* <|"Classical" -> 2, "Quantum" -> 2.23607, "Exclusivity" -> 5/2|> *)
```

So the gap of one pentagon is about 0.236. The list limit is an inequality for the five chances. Light can break it, because it gives each event the chance 1/Sqrt[5]:

```wl
inequality = ExclusivityBounds[pentagon, "Inequality"];
inequality[p]
(* p[1] + p[2] + p[3] + p[4] + p[5] <= 2 *)
inequality[p] /. p[_] -> 1/Sqrt[5]
(* False *)
```

A sum above 2 excludes fixed lists and every mixture of them. It does not prove that light was used. Section 5 comes back to this.

## 2. How do pentagons join to a ring?

Two pentagons share an edge. There are two ways to go on: a direct join and a twist.

![Two pentagons that share an edge: a direct join on the left, a twist on the right](joins.png)

In the picture, thick lines are shared edges, dashed lines wait for the next pentagon, and the gold corner is the free tip. A word such as `ddt` lists the joins in order. With `"Closed" -> False` the last pentagon stays free. This is the open chain of `ddt`, drawn as a graph:

```wl
chain[word_] := PentagonRingGraph[word, "Closed" -> False]
chain["ddt"]
(* Graph[<14>, <17>] *)
```

![Open chain of four pentagons, joined along the word ddt](images/Guide-2.png)

Each join adds three events and four settings. Here the chain grows from one pentagon to four:

```wl
Table[word -> {VertexCount[chain[word]], EdgeCount[chain[word]]}, {word, {"", "d", "dd", "ddt"}}]
(* {"" -> {5, 5}, "d" -> {8, 9}, "dd" -> {11, 13}, "ddt" -> {14, 17}} *)
```

In a ring the last letter joins the last pentagon to the first. `ddt` alone makes a ring of three. Three times `ddt` makes a ring of nine, with 27 events and 36 settings:

```wl
ring = PentagonRingGraph["ddt", 3]
(* Graph[<27>, <36>] *)
{VertexCount[ring], EdgeCount[ring]}
(* {27, 36} *)
ExclusivityBounds[ring]
(* <|"Classical" -> 12, "Quantum" -> 12.6275, "Exclusivity" -> 27/2|> *)
```

![Ring of nine pentagons](images/Guide-3.png)

You can also start from your own test. List its settings, and join the events of each setting. Here one setting has three events and one has two:

```wl
test = {{"a", "b", "c"}, {"c", "e"}};
own = SimpleGraph[UndirectedEdge @@@ Catenate[Subsets[#, {2}] & /@ test]];
ExclusivityBounds[own]
(* <|"Classical" -> 2, "Quantum" -> 2., "Exclusivity" -> 2|> *)
```

The three limits agree, so this test has no gap. An event that excludes no other event is missing from this graph: add it with `VertexAdd`. If you have a rule instead of a list, use `RelationGraph` with the option `DirectedEdges -> False`.

## 3. Which order of joins keeps the most?

Compare three rings of nine pentagons. All need the same 36 settings. The direct ring has the largest quantum limit, but `ddt` has the largest gap of the three:

```wl
rings = <|"ddddddddd" -> PentagonRingGraph["d", 9], "ttttttttt" -> PentagonRingGraph["t", 9], "ddtddtddt" -> ring|>;
rows = ExclusivityBounds /@ rings;
rows[[All, {"Classical", "Quantum"}]]
(* <|"ddddddddd" -> <|"Classical" -> 13, "Quantum" -> 13.3601|>,
   "ttttttttt" -> <|"Classical" -> 12, "Quantum" -> 12.3097|>,
   "ddtddtddt" -> <|"Classical" -> 12, "Quantum" -> 12.6275|>|> *)
#["Quantum"] - #["Classical"] & /@ rows
(* <|"ddddddddd" -> 0.36009, "ttttttttt" -> 0.309729, "ddtddtddt" -> 0.627522|> *)
```

To compare rings of different lengths, divide the gap by the number of pentagons. In long rings, repeated `ddt` keeps about 30% of the gap of one pentagon:

```wl
long = GluingAdvantage["ddt"]
(* <|"Classical" -> 4/3, "Quantum" -> 1.40323, "Advantage" -> 0.0698975,
   "VisibilityThreshold" -> 0.826656, "EfficiencyThreshold" -> 0.950188|> *)
long["Advantage"]/(Sqrt[5] - 2)
(* 0.296091 *)
```

The last two numbers of the first answer say how good a device must be. In long rings of `ddt` the visibility must be above about 0.827.

Many words give the same long rings: turn a word, read it backwards, or repeat it. The built-in `GroupOrbits` finds one word for each class of turned and reversed words with k letters. Without the words that only repeat a shorter one, 62 words with up to eight letters remain:

```wl
classes[k_] := StringJoin /@ GroupOrbits[DihedralGroup[k], Tuples[{"d", "t"}, k], Permute][[All, 1]]
noRepeatQ[w_] := DuplicateFreeQ[Table[StringRotateLeft[w, i], {i, StringLength[w]}]]
words = Join[{"d", "t", "dt"}, Select[Catenate[Table[classes[k], {k, 3, 8}]], noRepeatQ]];
Length[words]
(* 62 *)
```

`AssociationMap` compares them, and `ddt` leads:

```wl
survey = AssociationMap[GluingAdvantage[#]["Advantage"] &, words];
TakeLargest[survey, 3]
(* <|"ddt" -> 0.0698975, "ddtdtt" -> 0.0679611, "dtdttt" -> 0.0656829|> *)
```

### Every order of joins

A search over finitely many words is not a proof. The main result of the talk is a theorem: in long rings no order of direct and twist joins keeps more gap per pentagon than repeated `ddt`. Other orders may tie. The proof is the author's own. It was checked with Lean 4.33.0 on two computers. It has no outside review yet; so far only AI tools have reviewed it. [The page on the main result](MainResult.md) has the exact statement. The proof is in the folder [Proof](../Proof/README.md), with [a page on how to check it](../Proof/CHECKING.md).

The theorem speaks about long rings only. With nine pentagons another order wins:

```wl
ExclusivityBounds["ddddttttt", "Quantum"] - ExclusivityBounds["ddddttttt", "Classical"]
(* 0.669728 *)
```

Repeated in long rings, this winner keeps less than `ddt`:

```wl
{GluingAdvantage["ddddttttt"]["Advantage"], GluingAdvantage["ddt"]["Advantage"]}
(* {0.0269333, 0.0698975} *)
```

### Another figure, other joins

The talk shows one choice: pentagons with the joins `d` and `t`. You can choose another figure and other joins. Here are cells with seven sides:

```wl
joins = <|"d" -> {1, 2}, "t" -> {2, 1}|>;
h = <|"Cell" -> CycleGraph[7], "Ports" -> {{1, 2}, {7, 6}}, "Joins" -> joins|>;
AssociationMap[GluingAdvantage[h, #]["Advantage"] &, {"d", "t", "ddt", "dtt"}]
(* <|"d" -> 0, "t" -> 0.0662354, "ddt" -> 0.0896275, "dtt" -> 0.0814329|> *)
```

These are numbers for four words. They do not prove that one of them is the best, and the main result says nothing about other figures. [Any cell and any set of joins](AnyCell.md) shows joins at a vertex, nets, tiles and extra edges, and what a proof would need.

## 4. What does light do?

One photon on three paths is an arrow with three entries. A question is an arrow too. The chance of "yes" is the squared projection of one arrow on the other. A right angle between two questions means that they never both get "yes".

Five arrows around the axis {0, 0, 1} do this for the pentagon. The products of neighbours are 0, so these are right angles. The five chances add up to the quantum limit:

```wl
arrows = Table[{Sqrt[1 - 1/Sqrt[5]] Cos[4 Pi k/5], Sqrt[1 - 1/Sqrt[5]] Sin[4 Pi k/5], 5^(-1/4)}, {k, 0, 4}];
Chop[N[Table[arrows[[i]] . arrows[[Mod[i, 5] + 1]], {i, 5}]]]
(* {0, 0, 0, 0, 0} *)
light = {0, 0, 1};
chances = Abs[Conjugate[#] . light]^2 & /@ arrows
(* {1/Sqrt[5], 1/Sqrt[5], 1/Sqrt[5], 1/Sqrt[5], 1/Sqrt[5]} *)
Total[chances]
(* Sqrt[5] *)
```

A setting is measured with three beam splitters. The built-in `EulerAngles` gives their angles, here for the first pair and in degrees. The first beam splitter mixes paths 1 and 2 and has the last angle. The second mixes paths 2 and 3, the third paths 1 and 2 again:

```wl
EulerAngles[N[{arrows[[1]], arrows[[2]], Cross[arrows[[1]], arrows[[2]]]}], {3, 1, 3}]/Degree
(* {135., 71.0393, -162.} *)
```

For other graphs the package looks for such arrows. The ring of nine pentagons needs only three paths too:

```wl
QutritRealization[ring]["Value"]
(* 12.6275 *)
```

This light is ideal. Everything here is calculated or simulated. The author measured no device.

## 5. How many symbols does a copy need?

The answers do not name the device. A list is told nothing, and it stays at or below the list limit. A program that is told the setting can draw its answers from the table of light, so its chances are the same. How much must an ordinary program be told?

In the talk a sender sees which state is prepared and sends one symbol. A receiver sees the symbol and the setting and answers. Both may use a shared plan, drawn by chance before the trial. The plan is not counted.

### A small table

The target is a table of exact chances. Here is one with three preparations, two settings and two replies. A and B answer in opposite ways, C is in between:

```wl
target = {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}, {{2/3, 1/3}, {1/3, 2/3}}};
```

Two symbols are enough. In the first plan C uses the symbol of A, in the second that of B:

```wl
replies = {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}};
code = <|"Alphabet" -> {"a", "b"}, "Weights" -> {2/3, 1/3}, "Encoder" -> {{"a", "b", "a"}, {"a", "b", "b"}}, "Decoder" -> {replies, replies}|>;
PrepareMeasureBehavior[code] == target
(* True *)
ClassicalSimulationCertificateQ[target, code]
(* True *)
```

Change one row of the target, and the code fails. The report names the first wrong cell: preparation 3, setting 2, reply 1.

```wl
changed = ReplacePart[target, {3, 2} -> {2/3, 1/3}];
ClassicalSimulationCertificateQ[changed, code, "Report"][[{"Valid", "FirstMismatch", "Target", "Actual"}]]
(* <|"Valid" -> False, "FirstMismatch" -> {3, 2, 1}, "Target" -> 2/3, "Actual" -> 1/3|> *)
```

Does another code with two symbols work? No. The function finds a table of charges that excludes two symbols, and a code with three:

```wl
bounds = ClassicalSimulationBounds[changed];
bounds[[{"Lower", "Upper", "Minimum"}]]
(* <|"Lower" -> 3, "Upper" -> 3, "Minimum" -> 3|> *)
bounds["Evidence"][2]["LowerEvidence"][[{"ClassicalFloor", "Target"}]]
(* <|"ClassicalFloor" -> -2, "Target" -> -8/3|> *)
ClassicalSimulationCertificateQ[changed, bounds["Construction"]]
(* True *)
```

Every code with two symbols pays at least `"ClassicalFloor"`. The target pays less, so two symbols cannot copy it. (Charges can be negative. Only the comparison counts.)

### A table of light

The chances of light often hold roots. Then use `SmallestAlphabet`. Here a photon on two paths has four preparations and two settings:

```wl
states = Table[{Cos[a], Sin[a]}, {a, 0, 3 Pi/4, Pi/4}];
settings = Table[{{Cos[a], Sin[a]}, {-Sin[a], Cos[a]}}, {a, {Pi/8, 3 Pi/8}}];
table = PrepareMeasureBehavior[states, settings];
smallest = SmallestAlphabet[table];
smallest[[{"Lower", "Upper", "Minimum", "Status"}]]
(* <|"Lower" -> 3, "Upper" -> 3, "Minimum" -> 3, "Status" -> "Proved"|> *)
ClassicalSimulationCertificateQ[table, smallest["Construction"]]
(* True *)
```

A copy needs three symbols. Numerical programs only propose the code and the charges. Both are then checked with exact numbers.

### The ring of nine

For one `ddt` ring of nine pentagons and ten chosen states the table has 1,080 chances. Its copy needs four symbols if the receiver is turned by 60 degrees, and five at 30 degrees. The gap of the ring is the same at both angles, so the gap does not tell how many symbols a copy needs. This was calculated with exact numbers. It was not checked with Lean, and it has no outside review yet. The question, and a first table that needs five symbols, come from Schlösser and Kleinmann, [arXiv:2603.01255](https://arxiv.org/abs/2603.01255).

`RuleLab[76]`, `RuleLab[80]`, `RuleLab[81]` and `RuleLab[82]` calculate this for the ring of nine. The next section shows how.

## 6. How do I recompute a slide?

`RuleLab` calculates the numbers of the slides again. It has its own context:

```wl
Needs["HubertKolcz`BlackBoxPhysics`RuleLab`"]
```

Give the number of the slide. Every row says what its numbers show and where they come from. This is the first row for slide 17:

```wl
First[RuleLab[17]["Results"]]
(* <|"Shows" -> "The three limits of the pentagon are 2 for lists,
   Sqrt[5] for quantum theory and 5/2 for the pairs alone.", "Origin" -> "calculated again",
   "Calculation" -> "Opening", "Values" -> <|"ThreeBounds.Classical" -> 2,
   "ThreeBounds.QuantumExact" -> "Sqrt[5]", "ThreeBounds.Exclusivity" -> 2.5|>|> *)
```

`RuleLab[]` lists the slides and some forms for your own questions. One form takes four states and two settings of the ring of nine and turns the receiver. This smaller case shows the same effect as the ten states:

```wl
Table[angle -> RuleLab["Receiver", angle]["Minimum"], {angle, {60, 30}}]
(* {60 -> 2, 30 -> 3} *)
```

`RuleLab["Records"]` tests the finite tables of the proof with exact numbers, without Lean. The test does not prove the theorem: the step from the tables to every length is in the Lean proof. [The page on the main result](MainResult.md#the-finite-tables-of-the-proof) says what is tested and what is not.

## Where to go next

* [All functions](Functions.md), with examples and limits
* [Any cell and any set of joins](AnyCell.md): build your own sequences
* [What Wolfram already has, and what this package adds](Wolfram.md)
* [The main result](MainResult.md), and [its proof](../Proof/README.md)
* [The methods](Methods.md): how the numbers were found and how they are checked
* [The slides](../Talk/README.md), with the call that recomputes each one
* [Short notebooks](../Examples)
