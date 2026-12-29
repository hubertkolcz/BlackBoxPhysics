<!-- Written by Scripts/BuildDocumentation.wls. Change Scripts/Documentation/Functions.wl or the usage messages. -->

# All functions

The package has 9 functions, and `RuleLab` for the slides. Load them with

```wl
Needs["HubertKolcz`BlackBoxPhysics`"]
Needs["HubertKolcz`BlackBoxPhysics`RuleLab`"]
```

Outputs stand in comments `(* ... *)`. They were calculated with Wolfram Language 15.0.1. Decimal numbers are shown with six digits, a `Failure` with its message.

New here? The [guide](Guide.md) leads through the same functions step by step and explains the words.

The package holds only what the Wolfram Language does not have in one function. The line **Inside** names the built-in functions that do the work and says what the function adds.

**Rings and limits**

| Function | What it gives |
|---|---|
| [PentagonRingGraph](#pentagonringgraph) | a ring of pentagons, or an open chain |
| [GluedGraph](#gluedgraph) | rings, chains and nets of any cell and any joins |
| [ExclusivityBounds](#exclusivitybounds) | the list limit, the quantum limit and the inequality of a test |
| [GluingAdvantage](#gluingadvantage) | the gap per cell of a ring, or of long rings |

**Light on three paths**

| Function | What it gives |
|---|---|
| [QutritRealization](#qutritrealization) | a state and arrows on three paths that reach the quantum limit |

**Copies of light**

| Function | What it gives |
|---|---|
| [PrepareMeasureBehavior](#preparemeasurebehavior) | the table of chances of light, or of a classical code |
| [ClassicalSimulationCertificateQ](#classicalsimulationcertificateq) | whether a code copies a table exactly |
| [ClassicalSimulationBounds](#classicalsimulationbounds) | how many symbols a copy of a small table needs, with all the evidence |
| [SmallestAlphabet](#smallestalphabet) | a search for the copy with the fewest symbols, also for tables with roots |

**Slides**

| Function | What it gives |
|---|---|
| [RuleLab](#rulelab) | the numbers on a slide of the talk, calculated again |

## Rings and limits

### PentagonRingGraph

Joins pentagons along their edges, one letter for each join, and closes them to a ring.

`PentagonRingGraph[word]` gives the exclusivity graph of a closed ring of pentagons, in which letter i of word says how pentagon i is glued to the next one: d for a direct join, t for a twisted join.

`PentagonRingGraph[word, k]` gives the ring of word repeated k times.

`PentagonRingGraph[word, "Closed" -> False]` gives the open chain of `StringLength[word]` + 1 pentagons, where a direct join d keeps the free corner of the next pentagon on the same side of the chain and a twisted join t puts it on the other side, and `PentagonRingGraph[word, k, "Closed" -> False]` gives the chain of word repeated k times.

**Input**

* `word` is a string of the letters `d` (direct join) and `t` (twist).
* `k` is a positive integer. The word is then used k times.

**Output**

* A `Graph` with the vertices 1, 2, 3 and so on. A vertex is an event, an edge is a setting of two events that exclude each other.
* A ring of n pentagons has n letters, 3 n events and 4 n settings.
* An open chain of m letters has m + 1 pentagons, 3 m + 5 events and 4 m + 5 settings. The empty string gives one pentagon.

**Inside** The result is an ordinary `Graph`, so every graph function of the Wolfram Language works with it. This function adds the rule that turns a word of joins into edges.

**Options**

| Option | Default | Meaning |
|---|---|---|
| `"Closed"` | `True` | `True` joins the last pentagon to the first. `False` leaves the chain open |

**Examples**

A ring of nine pentagons, joined by ddt three times:

```wl
g = PentagonRingGraph["ddt", 3]
(* Graph[<27>, <36>] *)
{VertexCount[g], EdgeCount[g]}
(* {27, 36} *)
```

![PentagonRingGraph](images/PentagonRingGraph.png)

An open chain. One letter joins two pentagons along an edge:

```wl
{VertexCount[#], EdgeCount[#]} &[PentagonRingGraph["d", "Closed" -> False]]
(* {8, 9} *)
```

In an open chain a join between two inner pentagons matters. The first and the last join do not, because the pentagon at an end is symmetric:

```wl
open = PentagonRingGraph[#, "Closed" -> False] & /@ <|"ddd" -> "ddd", "dtd" -> "dtd", "tdt" -> "tdt"|>;
{IsomorphicGraphQ[open["ddd"], open["dtd"]], IsomorphicGraphQ[open["ddd"], open["tdt"]]}
(* {False, True} *)
```

**Wrong input**

Two pentagons do not make a ring:

```wl
PentagonRingGraph["dt"]
(* PentagonRingGraph::short: A ring needs at least three pentagons. *)
(* $Failed *)
```

**Limits**

* The graph is exact. It does not say how to build a device for it.
* A ring needs at least three pentagons.
* An open chain of two or three pentagons is the same graph for every word.

**See also** [GluedGraph](#gluedgraph) · [ExclusivityBounds](#exclusivitybounds) · [GluingAdvantage](#gluingadvantage) · [QutritRealization](#qutritrealization) · [Graph](https://reference.wolfram.com/language/ref/Graph.html) · [CycleGraph](https://reference.wolfram.com/language/ref/CycleGraph.html) · [IsomorphicGraphQ](https://reference.wolfram.com/language/ref/IsomorphicGraphQ.html) · [MathWorld: Cycle Graph](https://mathworld.wolfram.com/CycleGraph.html)

### GluedGraph

Joins copies of a graph of your choice by rules that you name, into a ring, an open chain or a finite net.

`GluedGraph[gluing, word]` gives the exclusivity graph of a closed ring of copies of a cell, where gluing is \<|"Cell" -> graph, "Joins" -> \<|name -> join, ...|>|> and word is a string or a list of join names.

`GluedGraph[gluing, word, k]` gives the ring of word repeated k times.

`GluedGraph[gluing, word, "Closed" -> False]` and `GluedGraph[gluing, word, k, "Closed" -> False]` give the open chain.

`GluedGraph[gluing, {DirectedEdge[a, b, name], ...}]` gives the graph of a finite net of cells, in which the join name leads from cell a to cell b; a graph with such edges is accepted too. A join is a list of rules u -> w, which make vertex u of a cell and vertex w of the next cell one event, or a permutation of the port, such as {2, 1}, or \<|"Identify" -> rules or permutation, "Edges" -> {{u, w}, {u, w, r}, ...}|>, which also lets vertex u exclude vertex w of the next cell, or of the cell r steps further. The optional key "Ports" -> {left, right} gives two cliques of the cell as lists of the same length. A permutation perm needs them: it makes vertex right[[j]] of a cell and vertex left[[perm[[j]]]] of the next cell one event. The optional key "Levels" -> n gives every event the chance 1/n in white noise. Only the visibility threshold of GluingAdvantage uses it.

**Input**

* `gluing` is `<|"Cell" -> graph, "Joins" -> <|name -> join, ...|>|>`. The cell is a simple undirected graph.
* The optional key `"Ports"` is `{left, right}`: two lists of events of the same length. The events of one list all exclude each other. The two lists may share events.
* The optional key `"Levels"` is an integer of at least 2, and at least the number of events that all exclude each other. It is used only by `GluingAdvantage`, for noise.
* A join is a permutation such as `{2, 1}`: event `right[[j]]` of a cell is event `left[[perm[[j]]]]` of the next cell.
* A join can also be rules such as `{3 -> 1}`: that event of a cell is this event of the next one.
* A join `<|"Identify" -> rules, "Edges" -> {{u, w}, {u, w, r}}|>` also adds exclusions: event u of a cell excludes event w of the cell r steps further. Without r it is the next cell.
* `word` is a string with one character for each join, or a list of join names. `k` is a positive integer and repeats the word.
* A net is a list of `DirectedEdge[a, b, name]`: the join `name` leads from cell `a` to cell `b`.

**Output**

* A `Graph` with the vertices 1, 2, 3 and so on. It is the closed ring, unless you ask for the chain or give a net.

**Inside** `GraphDisjointUnion`, `VertexContract` and `EdgeAdd` glue graphs, and `ConnectedComponents` finds the events that are one. This function adds named joins along a word. `VertexContract` alone can drop an exclusion without a message. This function refuses such gluings and says why.

**Options**

| Option | Default | Meaning |
|---|---|---|
| `"Closed"` | `True` | `True` joins the last cell to the first. `False` leaves the chain open |

**Examples**

Pentagons with the joins d and t are one choice. The result is the graph of `PentagonRingGraph`:

```wl
p = <|"Cell" -> CycleGraph[5], "Ports" -> {{1, 2}, {5, 4}}, "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>;
GluedGraph[p, "ddt", 3] === PentagonRingGraph["ddt", 3]
(* True *)
```

Two pentagons that share an edge. Here the built-in functions do the same in one line:

```wl
two = SimpleGraph[VertexContract[GraphDisjointUnion[CycleGraph[5], CycleGraph[5]], {{1, 6}, {2, 7}}]];
IsomorphicGraphQ[two, GluedGraph[p, "d", "Closed" -> False]]
(* True *)
```

Seven-sided cycles, joined in the same way. `ExclusivityBounds` takes the graph:

```wl
h = <|"Cell" -> CycleGraph[7], "Ports" -> {{1, 2}, {7, 6}}, "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>;
ring = GluedGraph[h, "ddt", 2];
{VertexCount[ring], EdgeCount[ring]}
(* {30, 36} *)
ExclusivityBounds[ring]
(* <|"Classical" -> 14, "Quantum" -> 14.4701, "Exclusivity" -> 15|> *)
```

Pentagons that share one event only. These are the list limits of rings of 3, 4 and 5 cells:

```wl
v = <|"Cell" -> CycleGraph[5], "Joins" -> <|"v" -> {3 -> 1}|>|>;
Table[ExclusivityBounds[GluedGraph[v, "v", k], "Classical"], {k, 3, 5}]
(* {6, 8, 10} *)
```

A net: one pentagon with three neighbors, each on another edge:

```wl
s = <|"Cell" -> CycleGraph[5], "Joins" -> <|"a" -> {1 -> 1, 2 -> 2}, "b" -> {3 -> 1, 4 -> 2}, "c" -> {5 -> 1, 1 -> 2}|>|>;
star = GluedGraph[s, {DirectedEdge[1, 2, "a"], DirectedEdge[1, 3, "b"], DirectedEdge[1, 4, "c"]}];
{VertexCount[star], EdgeCount[star]}
(* {14, 17} *)
ExclusivityBounds[star]
(* <|"Classical" -> 6, "Quantum" -> 6.38863, "Exclusivity" -> 7|> *)
```

**Wrong input**

A closed ring needs at least three cells:

```wl
GluedGraph[<|"Cell" -> CycleGraph[5], "Joins" -> <|"v" -> {3 -> 1}|>|>, "vv"]
(* GluedGraph::short: A ring needs at least three cells. *)
(* $Failed *)
```

**Limits**

* The graph is exact. It does not say how to build a device for it.
* Joins that make two events of one cell into one, or an event that excludes itself, are refused.
* The graph of a net is finite. There is no value per cell for a net that branches without end.
* Gluing copies of a graph is well known. Chains and rings of this kind are the rotagraphs and polygraphs of graph theory.

**See also** [PentagonRingGraph](#pentagonringgraph) · [ExclusivityBounds](#exclusivitybounds) · [GluingAdvantage](#gluingadvantage) · [GraphDisjointUnion](https://reference.wolfram.com/language/ref/GraphDisjointUnion.html) · [VertexContract](https://reference.wolfram.com/language/ref/VertexContract.html) · [EdgeAdd](https://reference.wolfram.com/language/ref/EdgeAdd.html) · [ConnectedComponents](https://reference.wolfram.com/language/ref/ConnectedComponents.html) · [CycleGraph](https://reference.wolfram.com/language/ref/CycleGraph.html) · [Klavzar and Vesel, computing graph invariants on rotagraphs](https://users.fmf.uni-lj.si/klavzar/preprints/vesel-dam-2003-scan.pdf)

### ExclusivityBounds

Says how large the sum of the chances of all events can be: for fixed lists, for quantum theory, and for the rule of exclusion alone.

`ExclusivityBounds[g]` gives the largest sum of the probabilities of all events of the exclusivity graph g for classical behaviors (the independence number), for quantum behaviors (the Lovász number, a numerical value) and for behaviors that only respect exclusivity (the fractional packing number).

`ExclusivityBounds[g, key]` gives one of these bounds, where key is "Classical", "Quantum" or "Exclusivity".

`ExclusivityBounds[g, "Inequality"]` gives a function that turns the probabilities p into the inequality that every model with fixed answers fulfills: the sum of p[v] over all events v of g is at most the classical bound.

`ExclusivityBounds[word]` and `ExclusivityBounds[word, key]` do the same for the ring of a word of at least three letters d and t.

**Input**

* `g` is an undirected graph of events. A word of at least three letters stands for its ring.
* `key` is `"Classical"`, `"Quantum"`, `"Exclusivity"` or `"Inequality"`.
* `p` is a symbol or a function. `p[v]` stands for the chance of the event `v`.

**Output**

* Without `key` an association with three limits. `"Classical"` is the list limit, `"Quantum"` the quantum limit. The gap is the difference of the two. `"Exclusivity"` is the limit if only one rule holds: the chances of events that exclude each other add up to at most 1.
* With one of these three keys, one number.
* With `"Inequality"` a function. Apply it to `p` to get the inequality that every fixed list obeys. With numbers for all `p[v]` it becomes `True` or `False`.

**Inside** `FindIndependentVertexSet` gives the list limit, `SemidefiniteOptimization` the quantum limit, `FindClique` and `LinearOptimization` the limit of exclusion. This function adds the conditions for these programs and gives the three limits and the inequality of any such graph in one call. `GraphData` also has Lovász numbers, but only for graphs with a name.

**Examples**

One pentagon:

```wl
ExclusivityBounds[CycleGraph[5]]
(* <|"Classical" -> 2, "Quantum" -> 2.23607, "Exclusivity" -> 5/2|> *)
```

A ring of nine pentagons, as a graph and as a word:

```wl
ExclusivityBounds[PentagonRingGraph["ddt", 3]]
(* <|"Classical" -> 12, "Quantum" -> 12.6275, "Exclusivity" -> 27/2|> *)
ExclusivityBounds["ddtddtddt", "Classical"]
(* 12 *)
```

The inequality of Klyachko, Can, Binicioğlu and Shumovsky (KCBS). Light on three paths gives every event the chance 1/Sqrt[5] and breaks it:

```wl
ExclusivityBounds[CycleGraph[5], "Inequality"][p]
(* p[1] + p[2] + p[3] + p[4] + p[5] <= 2 *)
ExclusivityBounds[CycleGraph[5], "Inequality"][p] /. p[_] -> 1/Sqrt[5]
(* False *)
```

Your own test: list its settings, and join the events of each setting. Here one setting has three events and one has two. The three limits agree, so this test has no gap:

```wl
settings = {{"a", "b", "c"}, {"c", "e"}};
g = SimpleGraph[UndirectedEdge @@@ Catenate[Subsets[#, {2}] & /@ settings]];
ExclusivityBounds[g]
(* <|"Classical" -> 2, "Quantum" -> 2., "Exclusivity" -> 2|> *)
```

For an odd cycle there is a formula for the quantum limit:

```wl
{ExclusivityBounds[CycleGraph[7], "Quantum"], N[7 Cos[Pi/7]/(1 + Cos[Pi/7])]}
(* {3.31767, 3.31767} *)
```

**Wrong input**

A number is not a graph:

```wl
ExclusivityBounds[5]
(* ExclusivityBounds::graph: 5 should be a simple undirected graph with at least one vertex, or
   a word of at least three letters d and t. *)
(* $Failed *)
```

**Limits**

* `"Classical"` and `"Exclusivity"` are exact. `"Quantum"` is a decimal number from a semidefinite program with about six correct digits. It is not a proved bound.
* A sum above the list limit excludes fixed lists and all mixtures of them. A sum below it excludes nothing. No sum proves that light was used.
* The quantum limit allows any number of light paths. A device with three paths can stay below it.
* The function does not check whether a real device can measure the settings of a graph.
* All events have the weight 1. The time grows quickly with the size of the graph.

**See also** [PentagonRingGraph](#pentagonringgraph) · [GluedGraph](#gluedgraph) · [GluingAdvantage](#gluingadvantage) · [QutritRealization](#qutritrealization) · [FindIndependentVertexSet](https://reference.wolfram.com/language/ref/FindIndependentVertexSet.html) · [SemidefiniteOptimization](https://reference.wolfram.com/language/ref/SemidefiniteOptimization.html) · [FindClique](https://reference.wolfram.com/language/ref/FindClique.html) · [LinearOptimization](https://reference.wolfram.com/language/ref/LinearOptimization.html) · [SimpleGraph](https://reference.wolfram.com/language/ref/SimpleGraph.html) · [RelationGraph](https://reference.wolfram.com/language/ref/RelationGraph.html) · [GraphData](https://reference.wolfram.com/language/ref/GraphData.html) · [MathWorld: Independence Number](https://mathworld.wolfram.com/IndependenceNumber.html) · [MathWorld: Lovász Number](https://mathworld.wolfram.com/LovaszNumber.html)

### GluingAdvantage

Says how much of the gap an order of joins keeps for each cell, a pentagon or a cell of your choice.

`GluingAdvantage[word]` gives, per pentagon and in the limit of long rings that repeat word, the classical bound, the quantum bound, their difference (the gap), and the visibility, for noise that gives every event the chance 1/3, and the detection efficiency that a device must exceed to show the gap.

`GluingAdvantage[word, k]` gives the same numbers for the finite ring of k repetitions of word.

`GluingAdvantage[gluing, word]` gives, per cell and in the limit of long rings, the two bounds, their difference and the efficiency threshold for a gluing of a cell by joins, as described in the usage message of GluedGraph, and the visibility threshold if gluing has the key "Levels"; the classical bound is exact and the quantum bound is numerical. A gluing with too many events shared between neighboring cells is refused, and large cells or long words take long.

`GluingAdvantage[gluing, word, k]` gives the same numbers for the finite ring of k repetitions of word.

**Input**

* `word` is a string of the letters `d` and `t`. The rings repeat it. The cells are then pentagons.
* `gluing` gives another cell and other joins, as for `GluedGraph`. The word then holds the names of these joins.
* `k` is a positive integer. With it you get the finite ring of `k` repetitions, without it the limit of long rings.

**Output**

* An association. `"Classical"`, `"Quantum"` and `"Advantage"` are the list limit, the quantum limit and the gap, each divided by the number of cells.
* `"VisibilityThreshold"` is the visibility that a device must exceed to show a gap. The visibility is the share of ideal light in a mixture with random noise.
* For words in `d` and `t` the noise gives every event the chance 1/3. For a gluing with `"Levels" -> n` it is 1/n. Without this key a gluing has no visibility entry.
* `"EfficiencyThreshold"` is the share of trials with a click that a device must exceed. For both, the value 1 means that there is no gap.

**Inside** `SemidefiniteOptimization` calculates the quantum limit. This function adds what an endless ring needs: matrix conditions for one period of the word that cover all lengths, and a short recursion that gives the exact list limit.

**Examples**

Long rings of repeated ddt:

```wl
GluingAdvantage["ddt"]
(* <|"Classical" -> 4/3, "Quantum" -> 1.40323, "Advantage" -> 0.0698975,
   "VisibilityThreshold" -> 0.826656, "EfficiencyThreshold" -> 0.950188|> *)
```

A ring of nine pentagons:

```wl
GluingAdvantage["ddt", 3]["Advantage"]
(* 0.0697247 *)
```

`AssociationMap` compares several orders. Of these five repeated ddt keeps the most, and repeated d or dt keeps nothing:

```wl
ReverseSort[AssociationMap[GluingAdvantage[#]["Advantage"] &, {"d", "t", "dt", "ddt", "dtt"}]]
(* <|"ddt" -> 0.0698975, "dtt" -> 0.0603589, "t" -> 0.0433844, "d" -> 0, "dt" -> 0|> *)
```

To turn a word or to read it backwards gives the same long rings. The built-in `GroupOrbits` finds one word for each class, here for three letters:

```wl
StringJoin /@ GroupOrbits[DihedralGroup[3], Tuples[{"d", "t"}, 3], Permute][[All, 1]]
(* {"ddd", "ddt", "dtt", "ttt"} *)
```

Another cell, here a seven-sided cycle, and then every word of three letters for it:

```wl
h = <|"Cell" -> CycleGraph[7], "Ports" -> {{1, 2}, {7, 6}}, "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>;
GluingAdvantage[h, "ddt"]
(* <|"Classical" -> 7/3, "Quantum" -> 2.42296, "Advantage" -> 0.0896275,
   "EfficiencyThreshold" -> 0.963009|> *)
AssociationMap[GluingAdvantage[h, #]["Advantage"] &, StringJoin /@ Tuples[Keys[h["Joins"]], 3]]
(* <|"ddd" -> 0, "ddt" -> 0.0896275, "dtd" -> 0.0896275, "dtt" -> 0.0814329,
   "tdd" -> 0.0896275, "tdt" -> 0.0814329, "ttd" -> 0.0814329, "ttt" -> 0.0662355|> *)
```

**Wrong input**

Without a gluing, the only letters are d and t:

```wl
GluingAdvantage["abc"]
(* GluingAdvantage::word: "abc" is not a word over the letters d and t, or it is too short. *)
(* $Failed *)
```

**Limits**

* `"Classical"` is exact. The other numbers are numerical, with about six correct digits. A gap below 10^-6 is shown as 0.
* For words in `d` and `t` the noise is a model for light on three paths. With more paths random noise gives an event a smaller chance than 1/3, and the visibility must be higher than the number shown.
* Every word needs one semidefinite program. A large cell or a long word can take long, or be refused because the list limit needs too many states.
* The function treats one word at a time, and a comparison of finitely many words is not a proof. That no other order of joins beats repeated ddt in long rings is a theorem about pentagons and not an output of this function.
* For another cell the package gives no proof. A survey of words is evidence and suggests a candidate. A proof would also need an upper bound for all orders of the joins.

**See also** [ExclusivityBounds](#exclusivitybounds) · [PentagonRingGraph](#pentagonringgraph) · [GluedGraph](#gluedgraph) · [SemidefiniteOptimization](https://reference.wolfram.com/language/ref/SemidefiniteOptimization.html) · [AssociationMap](https://reference.wolfram.com/language/ref/AssociationMap.html) · [GroupOrbits](https://reference.wolfram.com/language/ref/GroupOrbits.html) · [TakeLargest](https://reference.wolfram.com/language/ref/TakeLargest.html) · [MathWorld: Lovász Number](https://mathworld.wolfram.com/LovaszNumber.html) · [MathWorld: Necklace](https://mathworld.wolfram.com/Necklace.html)

## Light on three paths

### QutritRealization

Finds light on three paths that reaches the quantum limit of a graph, if three paths are enough.

`QutritRealization[g]` gives numerically a state of a three-level system and one direction for each event of the exclusivity graph g, or of the ring of a word g of at least three letters, such that exclusive events have orthogonal directions and the probabilities sum to the Lovász number of the graph, or a Failure when the optimum found gives no such directions.

**Input**

* `g` is an undirected graph, or a word of at least three letters for its ring.

**Output**

* An association. `"State"` is the arrow of the light. `"Directions"` has one arrow for each event. `"Probabilities"` has their chances, and `"Value"` is the sum of the chances.
* A `Failure` if the optimum that was found gives no such arrows on three paths.

**Inside** `SemidefiniteOptimization` finds the optimum, `Eigensystem` and `RotationMatrix` turn it into arrows. This function adds the tests that three paths are enough and that exclusive events have arrows at right angles.

**Examples**

The chance of an event is the squared projection of its arrow on the state. For the pentagon every chance is 1/Sqrt[5], about 0.447:

```wl
r = QutritRealization[CycleGraph[5]];
Abs[Conjugate[#] . r["State"]]^2 & /@ r["Directions"]
(* {0.447214, 0.447214, 0.447214, 0.447214, 0.447214} *)
```

Nine pentagons joined by ddt need only three paths:

```wl
ring = PentagonRingGraph["ddt", 3];
s = QutritRealization[ring];
{s["Value"], Length[s["Directions"]]}
(* {12.6275, 27} *)
```

Exclusive events have arrows at right angles. The largest error over all 36 pairs is below 10^-4:

```wl
Max[Abs[s["Directions"][[First[#]]] . s["Directions"][[Last[#]]]] & /@ EdgeList[ring]] < 10^-4
(* True *)
```

Three beam splitters measure one setting. The built-in `EulerAngles` gives their angles, and `EulerMatrix` gives the two arrows back. `Orthogonalize` first removes the small numerical errors of the arrows, because `EulerAngles` refuses them:

```wl
{a, b} = r["Directions"][[{1, 2}]];
{z, y, x} = EulerAngles[Orthogonalize[{a, b, Cross[a, b]}], {3, 1, 3}];
Max[Abs[EulerMatrix[{z, y, x}, {3, 1, 3}] - {a, b, Cross[a, b]}]] < 10^-4
(* True *)
```

Exact arrows for the pentagon, with the state {0, 0, 1}, and the angles for the first setting in degrees. The first beam splitter mixes paths 1 and 2 and has the last angle, the second mixes paths 2 and 3, the third paths 1 and 2:

```wl
arrows = Table[{Sqrt[1 - 1/Sqrt[5]] Cos[4 Pi k/5], Sqrt[1 - 1/Sqrt[5]] Sin[4 Pi k/5], 5^(-1/4)}, {k, 0, 4}];
EulerAngles[N[{arrows[[1]], arrows[[2]], Cross[arrows[[1]], arrows[[2]]]}], {3, 1, 3}]/Degree
(* {135., 71.0393, -162.} *)
```

**Wrong input**

A number is not a graph:

```wl
QutritRealization[5]
(* QutritRealization::graph: 5 should be a simple undirected graph with at least one vertex, or
   a word of at least three letters d and t. *)
(* $Failed *)
```

Some graphs need more paths:

```wl
QutritRealization[PentagonRingGraph["t", 9]]
(* Failure: The optimum found for the quantum bound needs more than three levels. *)
```

**Limits**

* The arrows are numerical. The last example shows exact arrows for the pentagon.
* A failure does not mean that three paths show no gap. The function does not search for the best value on three paths.
* An event with the chance 0 at the optimum has no arrow of its own, only rounding noise. If this noise is not at right angles to the arrows of its neighbors, the answer is a failure, even where a fitting arrow exists.
* The light is ideal. No device was measured.

**See also** [ExclusivityBounds](#exclusivitybounds) · [PentagonRingGraph](#pentagonringgraph) · [PrepareMeasureBehavior](#preparemeasurebehavior) · [EulerAngles](https://reference.wolfram.com/language/ref/EulerAngles.html) · [EulerMatrix](https://reference.wolfram.com/language/ref/EulerMatrix.html) · [Orthogonalize](https://reference.wolfram.com/language/ref/Orthogonalize.html) · [SemidefiniteOptimization](https://reference.wolfram.com/language/ref/SemidefiniteOptimization.html) · [Eigensystem](https://reference.wolfram.com/language/ref/Eigensystem.html) · [RotationMatrix](https://reference.wolfram.com/language/ref/RotationMatrix.html) · [MathWorld: Lovász Number](https://mathworld.wolfram.com/LovaszNumber.html) · [MathWorld: Euler Angles](https://mathworld.wolfram.com/EulerAngles.html)

## Copies of light

### PrepareMeasureBehavior

Writes down the exact chance of every answer, for light or for an ordinary program that sends symbols.

`PrepareMeasureBehavior[states, bases]` gives the table of exact probabilities p[[x, y, b]] of the outcome b of the orthonormal basis y in the pure state x.

`PrepareMeasureBehavior[<|"Alphabet" -> symbols, "Weights" -> w, "Encoder" -> e, "Decoder" -> d|>]` gives the table of a classical code, in which e[[r, x]] is the symbol sent for the preparation x and d[[r, s, y]] the distribution of the answer to symbol number s in the setting y when the shared random draw is r.

**Input**

* `states` lists unit vectors, one for each preparation. `bases` lists the settings. Each setting lists its orthonormal arrows, one for each detector. All entries must be exact.
* A code is an association with `"Alphabet"` (the symbols), `"Weights"` (the chances of the shared plans), `"Encoder"` (for each plan the symbol of every preparation) and `"Decoder"` (for each plan, symbol and setting the chances of the outcomes).

**Output**

* A table t. `t[[x, y, b]]` is the exact chance of outcome b for preparation x and setting y.

**Inside** `Conjugate`, `Abs` and `RootReduce` give the exact squared projections. This function adds the test of the input, and one form of table for light and for codes, which the other functions for copies read.

**Examples**

One state and two settings on two paths:

```wl
PrepareMeasureBehavior[{{1, 0}}, {{{1, 0}, {0, 1}}, {{1, 1}, {1, -1}}/Sqrt[2]}]
(* {{{1, 0}, {1/2, 1/2}}} *)
```

A code with two symbols and two shared plans. The third preparation uses symbol a in the first plan and b in the second:

```wl
replies = {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}};
code = <|"Alphabet" -> {"a", "b"}, "Weights" -> {2/3, 1/3}, "Encoder" -> {{"a", "b", "a"}, {"a", "b", "b"}}, "Decoder" -> {replies, replies}|>;
PrepareMeasureBehavior[code]
(* {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}, {{2/3, 1/3}, {1/3, 2/3}}} *)
```

**Wrong input**

The arrows of a setting must be at right angles:

```wl
PrepareMeasureBehavior[{{0, 1}}, {{{1, 0}, {1, 0}}}]
(* Failure: Every state should be a unit vector and every basis a complete orthonormal basis. *)
```

**Limits**

* The result is exact. Decimal numbers are refused: write 1/2, not 0.5.
* Light and detectors are ideal. Every trial gives one outcome.

**See also** [ClassicalSimulationCertificateQ](#classicalsimulationcertificateq) · [ClassicalSimulationBounds](#classicalsimulationbounds) · [SmallestAlphabet](#smallestalphabet) · [RootReduce](https://reference.wolfram.com/language/ref/RootReduce.html) · [MathWorld: Projection](https://mathworld.wolfram.com/Projection.html)

### ClassicalSimulationCertificateQ

Checks with exact numbers whether a classical code gives every chance of a table.

`ClassicalSimulationCertificateQ[target, code]` gives True if the classical code reproduces every probability of the table target exactly.

`ClassicalSimulationCertificateQ[target, code, "Report"]` gives a report that names the first difference or the fault of the input.

**Input**

* `target` is a table of exact chances, `code` a code as in `PrepareMeasureBehavior`.

**Output**

* `True` or `False`. With the third argument `"Report"` an association with the reason, the number of symbols and the first wrong cell.

**Inside** `RootReduce` decides whether two exact chances are equal, also with roots. This function adds the test that the code is allowed, the table that it gives, and the place of the first difference.

**Examples**

A code copies its own table:

```wl
replies = {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}};
code = <|"Alphabet" -> {"a", "b"}, "Weights" -> {2/3, 1/3}, "Encoder" -> {{"a", "b", "a"}, {"a", "b", "b"}}, "Decoder" -> {replies, replies}|>;
target = PrepareMeasureBehavior[code];
ClassicalSimulationCertificateQ[target, code]
(* True *)
```

Change one row and it fails. The report names the first wrong cell: preparation 3, setting 2, outcome 1:

```wl
changed = ReplacePart[target, {3, 2} -> {2/3, 1/3}];
ClassicalSimulationCertificateQ[changed, code]
(* False *)
ClassicalSimulationCertificateQ[changed, code, "Report"][[{"Valid", "Reason", "FirstMismatch"}]]
(* <|"Valid" -> False, "Reason" -> "Mismatch", "FirstMismatch" -> {3, 2, 1}|> *)
```

**Wrong input**

Something that is not a code is not a certificate:

```wl
ClassicalSimulationCertificateQ[{{{1, 0}}}, <||>]
(* False *)
```

**Limits**

* The check is exact. `True` proves that so many symbols are enough for this table.
* It checks one code. A code that fails says nothing about other codes.

**See also** [PrepareMeasureBehavior](#preparemeasurebehavior) · [ClassicalSimulationBounds](#classicalsimulationbounds) · [SmallestAlphabet](#smallestalphabet) · [RootReduce](https://reference.wolfram.com/language/ref/RootReduce.html)

### ClassicalSimulationBounds

Says how many symbols an exact classical copy of a small table needs, and shows why.

`ClassicalSimulationBounds[target]` gives a lower and an upper bound on the number of symbols that a classical code with shared random draws must have available in each trial to reproduce the exact table target, together with a code that reaches the upper bound.

`ClassicalSimulationBounds[target, "Candidates" -> codes, "Penalty" -> costs, "PartitionLimit" -> n, "VariableLimit" -> m, "Names" -> labels]` also tries the named codes, uses a table of costs as a test against small codes, limits the numbers of partitions and of variables in the search and labels the three axes.

**Input**

* `target` is a table of exact chances: preparation, setting, outcome. In every row the chances add up to 1.

**Output**

* An association. If `"Lower"` and `"Upper"` agree, `"Minimum"` is their value, else it is `Missing["Inconclusive"]`.
* `"Construction"` is a code with `"Upper"` symbols. `"Evidence"` holds the calculations for each number of symbols.

**Inside** `LinearOptimization` with exact numbers proposes codes and charges, and `StirlingS2` counts the ways to group the preparations. This function adds the list of all groupings, the conditions for a code, and the exact check of both bounds.

**Options**

| Option | Default | Meaning |
|---|---|---|
| `"Candidates"` | `<||>` | an association of codes to try |
| `"Penalty"` | `None` | a table of charges, of the same shape as the target. If the target pays less than every code with k symbols, k symbols are too few |
| `"PartitionLimit"` | `512` | the largest number of ways to group the preparations |
| `"VariableLimit"` | `512` | the largest number of variables in one linear program |
| `"Names"` | `Automatic` | names for the preparations, the settings and the outcomes |

**Examples**

Two preparations answer in opposite ways. A third one gives the second outcome with the chances p and q:

```wl
law[p_, q_] := Map[{1 - #, #} &, {{0, 1}, {1, 0}, {p, q}}, {2}];
ClassicalSimulationBounds[law[1/3, 2/3]][[{"Lower", "Upper", "Minimum"}]]
(* <|"Lower" -> 2, "Upper" -> 2, "Minimum" -> 2|> *)
ClassicalSimulationBounds[law[1/3, 1/3]][[{"Lower", "Upper", "Minimum"}]]
(* <|"Lower" -> 3, "Upper" -> 3, "Minimum" -> 3|> *)
```

Why two symbols are too few for the second table: every code with two symbols pays at least the floor, and the table pays less. Charges can be negative:

```wl
ClassicalSimulationBounds[law[1/3, 1/3]]["Evidence"][2]["LowerEvidence"][[{"ClassicalFloor", "Target"}]]
(* <|"ClassicalFloor" -> -2, "Target" -> -8/3|> *)
```

**Wrong input**

The chances in a row must add up to 1:

```wl
ClassicalSimulationBounds[{{{1/2, 1/3}}}]
(* Failure: The table should be a nonempty exact array of probability distributions. *)
```

**Limits**

* Both bounds are checked with exact numbers. `"Lower"` means that fewer symbols cannot give this table. `"Upper"` means that a code with so many symbols is in the answer.
* The bounds are for an exact copy. One symbol is sent in each trial. The shared plan is not counted.
* The search for codes works with fractions. Tables with roots are checked against the codes and charges that you give. For a search use `SmallestAlphabet`.
* If a limit of the search is reached, the two bounds can stay apart. That proves nothing about the numbers between them.

**See also** [SmallestAlphabet](#smallestalphabet) · [ClassicalSimulationCertificateQ](#classicalsimulationcertificateq) · [PrepareMeasureBehavior](#preparemeasurebehavior) · [LinearOptimization](https://reference.wolfram.com/language/ref/LinearOptimization.html) · [StirlingS2](https://reference.wolfram.com/language/ref/StirlingS2.html) · [MathWorld: Set Partition](https://mathworld.wolfram.com/SetPartition.html) · [Schlösser and Kleinmann, arXiv:2603.01255](https://arxiv.org/abs/2603.01255)

### SmallestAlphabet

Searches for an exact classical copy with as few symbols as possible, and for a proof that fewer are not enough.

`SmallestAlphabet[table]` searches for the smallest number of symbols with which a classical code with shared random draws reproduces the exact table p[[x, y, b]] of the outcome b in the setting y for the state x, and gives a lower and an upper bound, a code that reaches the upper bound and the evidence for the lower bound.

`SmallestAlphabet[table, "TimeLimit" -> s, "StateLimit" -> n, "Tickets" -> m, "Progress" -> True]` stops after about s seconds, searches only if at most n states are different, first tries weights of the draws that are multiples of 1/m, and prints the steps.

**Input**

* `table` holds exact chances: `table[[x, y, b]]` is the chance of outcome b for preparation x and setting y. Roots such as Sqrt[2] are allowed.

**Output**

* An association. `"Lower"` and `"Upper"` are the bounds. `"Minimum"` is their value if they agree, else `Missing["Inconclusive"]`.
* `"Construction"` is a code with `"Upper"` symbols, in the form of `PrepareMeasureBehavior`.
* `"LowerEvidence"` holds the charges that exclude one symbol less: `"ClassicalFloor"` is a number that every such code pays at least, `"Target"` is what the table pays.
* `"Status"` is `"Proved"`, `"TimeLimit"`, `"StateLimit"` or `"NoCertificate"`, and `"Message"` says it in a sentence. `"Steps"` and `"Seconds"` tell what was tried and how long it took.

**Inside** `LinearOptimization` proposes codes and charges with decimal numbers, and `RootReduce` compares exact numbers. This function adds the search over all groupings of the preparations, the step from decimal to exact numbers, and the exact check of both bounds.

**Options**

| Option | Default | Meaning |
|---|---|---|
| `"TimeLimit"` | `300` | the seconds after which the search stops. It looks at the clock between its steps, so it can end later |
| `"StateLimit"` | `12` | the largest number of different preparations that is searched |
| `"Tickets"` | `1000000000000` | the chances of the shared plans are first rounded to multiples of 1 divided by this number. If no such code passes the check, a small table is also tried with exact numbers that are no such multiples. A smaller number gives shorter fractions but can miss a code |
| `"Progress"` | `False` | whether each step is printed |

**Examples**

A photon on two paths, four preparations and two settings. A copy needs three symbols:

```wl
table = PrepareMeasureBehavior[Table[{Cos[a], Sin[a]}, {a, 0, 3 Pi/4, Pi/4}], Table[{{Cos[a], Sin[a]}, {-Sin[a], Cos[a]}}, {a, {Pi/8, 3 Pi/8}}]];
best = SmallestAlphabet[table];
best[[{"Lower", "Upper", "Minimum", "Status"}]]
(* <|"Lower" -> 3, "Upper" -> 3, "Minimum" -> 3, "Status" -> "Proved"|> *)
```

The code is checked without the search:

```wl
ClassicalSimulationCertificateQ[table, best["Construction"]]
(* True *)
```

Why two symbols are too few: every code with two symbols pays at least 2, and the light pays less:

```wl
{best["LowerEvidence"]["ClassicalFloor"], RootReduce[best["LowerEvidence"]["Target"]], N[best["LowerEvidence"]["Target"]]}
(* {2, 4 - 2*Sqrt[2], 1.17157} *)
```

With a limit of three preparations nothing is searched. The simple bounds stay apart, and the answer says so:

```wl
SmallestAlphabet[table, "StateLimit" -> 3][[{"Lower", "Upper", "Minimum", "Status"}]]
(* <|"Lower" -> 2, "Upper" -> 4, "Minimum" -> Missing["Inconclusive"],
   "Status" -> "StateLimit"|> *)
```

**Wrong input**

Decimal numbers are refused:

```wl
SmallestAlphabet[{{{0.5, 0.5}}}]
(* Failure: Every entry should be an exact number such as 1/3 or (2 + Sqrt[2])/4. Measured or
   rounded numbers need a statistical method, which this function does not have. *)
```

**Limits**

* Numerical programs only propose a code or a list of charges. Both bounds are then checked with exact numbers. The search was not checked with Lean.
* `"Lower"` means that fewer symbols cannot give this table exactly. A table that is only close to it can need fewer.
* One symbol is sent in each trial. The shared plan is not counted.
* The lists of the search grow threefold with each new preparation. A bound `"Lower"` for some of the preparations also holds for the whole table.

**See also** [ClassicalSimulationBounds](#classicalsimulationbounds) · [ClassicalSimulationCertificateQ](#classicalsimulationcertificateq) · [PrepareMeasureBehavior](#preparemeasurebehavior) · [RuleLab](#rulelab) · [LinearOptimization](https://reference.wolfram.com/language/ref/LinearOptimization.html) · [RootReduce](https://reference.wolfram.com/language/ref/RootReduce.html) · [MathWorld: Set Partition](https://mathworld.wolfram.com/SetPartition.html) · [Schlösser and Kleinmann, arXiv:2603.01255](https://arxiv.org/abs/2603.01255)

## Slides

### RuleLab

Calculates the numbers on a slide of the talk again.

`RuleLab[n]` calculates the numbers on slide n of the talk again, for n from 1 to 83. The result has one row for each calculation: what the numbers show, where they come from and their values. The key OK is True if every check of the calculations passed.

`RuleLab[]` lists the slides, the names of the calculations and the interactive forms.

`RuleLab["name"]` gives the full result of one calculation, for example `RuleLab["Opening"]`. A result is kept until the kernel is closed.

`RuleLab["ABC", p, q]` finds the least number of symbols that copies three preparations A, B and C at two settings. A and B answer the settings in opposite ways, C gives reply 1 with the chances p and q.

`RuleLab["Table", rows]` does the same for your own table. Each row is one preparation and lists its chance of reply 1 at every setting.

`RuleLab["Extra", rows, row]` compares the table with and without one more row.

`RuleLab["Receiver", angle]` finds the least number of symbols that copies four states of light at two settings, with the receiver turned by 60 or 30 degrees.

`RuleLab["Gluing", word]` shows how a chain of pentagons grows along a word of the letters d (direct) and t (twist), and what closing it to a ring removes.

**Input**

* `n` is the number of a slide, from 1 to 83.
* The other forms ask one question about your own numbers. `RuleLab[]` lists them.

**Output**

* An association with the rows of the slide. Every row says what its numbers show and where they come from.
* A slide without a calculated number gives a `Failure` that says so.

**Inside** The programs in the folder RuleLab of the package use functions of the Wolfram Language and the functions of this package. RuleLab adds the list that says which calculation belongs to which slide.

**Examples**

The three limits of the pentagon on slide 17. The first row of the answer:

```wl
First[RuleLab[17]["Results"]]
(* <|"Shows" -> "The three limits of the pentagon are 2 for lists,
   Sqrt[5] for quantum theory and 5/2 for the pairs alone.", "Origin" -> "calculated again",
   "Calculation" -> "Opening", "Values" -> <|"ThreeBounds.Classical" -> 2,
   "ThreeBounds.QuantumExact" -> "Sqrt[5]", "ThreeBounds.Exclusivity" -> 2.5|>|> *)
```

How many symbols copy three preparations?

```wl
RuleLab["ABC", 1/3, 1/3][[{"Minimum", "LowerBecause"}]]
(* <|"Minimum" -> 3, "LowerBecause" -> <|"Symbols" -> 2, "EveryCodeScoresAtLeast" -> 1,
   "ThisTableScores" -> 2/3|>|> *)
```

Four states of light and two settings, with the receiver turned by 60 or by 30 degrees:

```wl
Table[angle -> RuleLab["Receiver", angle]["Minimum"], {angle, {60, 30}}]
(* {60 -> 2, 30 -> 3} *)
```

**Wrong input**

The talk has 83 slides:

```wl
RuleLab[84]
(* Failure: The talk has the slides 1 to 83, so there is no slide 84. *)
```

**Limits**

* The first call of a topic runs its program, which can take some time. The result is then kept until you close the kernel.
* Each row says whether its numbers were calculated again, checked against a stored solution, simulated or measured by others.
* Slides 57 to 62 use the finite tables of the proof (`RuleLab["Records"]`). The step from the tables to every length is in the Lean proof in the folder Proof of the repository.

**See also** [ExclusivityBounds](#exclusivitybounds) · [GluingAdvantage](#gluingadvantage) · [ClassicalSimulationBounds](#classicalsimulationbounds) · [SmallestAlphabet](#smallestalphabet)
