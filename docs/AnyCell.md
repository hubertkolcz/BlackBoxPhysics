# Any cell and any set of joins

The [README](../README.md) joins pentagons by `d` and `t`. This page does the same with your own figure and your own joins.

The package gives numbers for your choice. It gives no proof that some order of joins is the best one. See the [last section](#from-a-survey-to-a-proof).

```wl
Needs["HubertKolcz`BlackBoxPhysics`"]
```

## Cell, ports and joins

A **cell** is a graph of yes-or-no questions. An edge joins two questions that never both get "yes". Copies of the cell are glued along a **word**.

A **join** has a name. It says which questions of one cell are questions of the next cell. It can also add edges between the two cells.

**Ports** are two groups of vertices, left and right, each with all its vertices joined by edges. With ports, a join can be a permutation: `{2, 1}` swaps the two ends.

The two ports have the same length, and their order matters. A permutation `perm` makes vertex `right[[j]]` of a cell and vertex `left[[perm[[j]]]]` of the next cell one question. Take a cell with seven sides and the ports `{{1, 2}, {7, 6}}`. The join `{1, 2}` makes vertex 7 the next 1, and vertex 6 the next 2. The join `{2, 1}` makes 7 the next 2, and 6 the next 1. The [reference page](Functions.md#gluedgraph) has all forms.

A gluing is one association:

| Key | Value |
|---|---|
| `"Cell"` | a simple undirected graph |
| `"Joins"` | names and their joins |
| `"Ports"` | optional: `{left, right}` |
| `"Levels"` | optional: white noise gives every question the chance 1/n. It is used only for `"VisibilityThreshold"`. It is at least 2, and at least the number of questions that all exclude each other |

A join has one of three forms:

* a permutation such as `{2, 1}`: it needs ports;
* rules such as `{3 -> 1}`: vertex 3 of this cell is vertex 1 of the next cell;
* `<|"Identify" -> ..., "Edges" -> {{u, w}, {u, w, r}}|>`: in addition, vertex `u` excludes vertex `w` of the cell `r` steps further.

## First example: pentagons with `d` and `t`

```wl
p = <|"Cell" -> CycleGraph[5], "Ports" -> {{1, 2}, {5, 4}},
   "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>, "Levels" -> 3|>;
```

`GluedGraph` makes the ring of a word. The third argument repeats the word. For this gluing it is the same graph as `PentagonRingGraph` gives:

```wl
GluedGraph[p, "ddt", 3] === PentagonRingGraph["ddt", 3]
(* True *)
```

```wl
ExclusivityBounds[GluedGraph[p, "ddt", 3]]
(* <|"Classical" -> 12, "Quantum" -> 12.6275, "Exclusivity" -> 27/2|> *)
```

`GluingAdvantage` gives the numbers per cell in long rings that repeat the word:

```wl
GluingAdvantage[p, "ddt"]
(* <|"Classical" -> 4/3, "Quantum" -> 1.40323, "Advantage" -> 0.0698975,
   "VisibilityThreshold" -> 0.826656, "EfficiencyThreshold" -> 0.950188|> *)
```

`"Classical"` is the limit for fixed lists, and `"Quantum"` the limit of quantum theory. `"Advantage"` is their difference, the gap. In `ExclusivityBounds`, `"Exclusivity"` is the limit if only the rule for edges holds. With `"Closed" -> False`, `GluedGraph` gives the open chain.

`"VisibilityThreshold"` is the share of ideal light, mixed with white noise, that a device must exceed to show the gap. `"EfficiencyThreshold"` is the share of trials with a click that it must exceed.

A word is a string with one character for each join, or a list of names such as `{"right", "up", "right"}`.

## A join at a vertex

A rule joins one vertex. No ports are needed.

```wl
v = <|"Cell" -> CycleGraph[5], "Joins" -> <|"v" -> {3 -> 1}|>|>;
GluingAdvantage[v, "v"]
(* <|"Classical" -> 2, "Quantum" -> 2., "Advantage" -> 0, "EfficiencyThreshold" -> 1|> *)
```

The gap is zero.

## Shared edges that touch

The two ports may share a vertex. Then one question can belong to three or more pentagons.

```wl
s = <|"Cell" -> CycleGraph[5], "Ports" -> {{1, 2}, {3, 2}},
   "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>;
AssociationMap[GluingAdvantage[s, #]["Advantage"] &, {"d", "t"}]
(* <|"d" -> 0, "t" -> 0.0565867|> *)
```

Some short rings cannot be built, because the joins make two questions of one cell into one. The function says so:

```wl
GluedGraph[s, "tdt"]
(* $Failed, with the message GluedGraph::collapse *)
```

## Another figure: seven sides

```wl
h = <|"Cell" -> CycleGraph[7], "Ports" -> {{1, 2}, {7, 6}},
   "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>;
g = GluedGraph[h, "ddt", 2];
{VertexCount[g], EdgeCount[g], ExclusivityBounds[g, "Classical"]}
(* {30, 36, 14} *)
```

```wl
GluingAdvantage[h, "ddt"]
(* <|"Classical" -> 7/3, "Quantum" -> 2.42296, "Advantage" -> 0.0896275,
   "EfficiencyThreshold" -> 0.963009|> *)
```

With a number `k`, `GluingAdvantage` gives the numbers of one finite ring, per cell:

```wl
GluingAdvantage[h, "ddt", 2]
(* <|"Cells" -> 6, "Classical" -> 7/3, "Quantum" -> 2.41169, "Advantage" -> 0.0783558,
   "EfficiencyThreshold" -> 0.96751|> *)
```

## A survey of words

Built-in functions are enough for a survey, so the package has no function for it. The lines need join names of one character. These lines take all words of one to four letters. Turning a word gives the same ring, so one word is kept for each turn.

```wl
words = Catenate[Table[StringJoin /@ Tuples[Keys[h["Joins"]], n], {n, 4}]];
words = DeleteDuplicatesBy[words, Sort[Table[StringRotateLeft[#, i], {i, StringLength[#]}]] &];
Length[words]
(* 15 *)
```

```wl
survey = AssociationMap[GluingAdvantage[h, #]["Advantage"] &, words];
TakeLargest[survey, 5]
(* <|"ddt" -> 0.0896275, "dtt" -> 0.0814329, "tt" -> 0.0662355, "ttt" -> 0.0662355,
   "tttt" -> 0.0662355|> *)
```

A repeated word, such as `dd` for `d`, gives the same long rings. Equal values can differ in the last digits.

## Branches, nets and tiles

A **net** is a list of edges `DirectedEdge[a, b, name]`. Here `a` and `b` are cells, and `name` is the join from `a` to `b`. A graph with such tagged edges works too.

One pentagon with three neighbours:

```wl
n3 = <|"Cell" -> CycleGraph[5], "Joins" -> <|"a" -> {1 -> 1, 2 -> 2},
    "b" -> {3 -> 1, 4 -> 2}, "c" -> {5 -> 1, 1 -> 2}|>|>;
star = GluedGraph[n3, {DirectedEdge[0, 1, "a"], DirectedEdge[0, 2, "b"], DirectedEdge[0, 3, "c"]}];
{VertexCount[star], EdgeCount[star], ExclusivityBounds[star]}
(* {14, 17, <|"Classical" -> 6, "Quantum" -> 6.38863, "Exclusivity" -> 7|>} *)
```

A patch of tiles is a net too. Here are four squares that share edges, two by two:

```wl
q = <|"Cell" -> CycleGraph[4], "Joins" -> <|"right" -> {2 -> 1, 3 -> 4}, "up" -> {4 -> 1, 3 -> 2}|>|>;
patch = GluedGraph[q, {DirectedEdge["a", "b", "right"], DirectedEdge["c", "d", "right"],
    DirectedEdge["a", "c", "up"], DirectedEdge["b", "d", "up"]}];
{IsomorphicGraphQ[patch, GridGraph[{3, 3}]], ExclusivityBounds[patch]}
(* {True, <|"Classical" -> 5, "Quantum" -> 5., "Exclusivity" -> 5|>} *)
```

A finite net gets a graph and its limits. It gets no value per cell. A pattern that repeats in two directions gets no value per cell either.

A strip that repeats in one direction is a ring: take one repeating piece as the cell. Here is a strip of squares. Fixed lists reach the quantum limit, 1 per square:

```wl
squares = <|"Cell" -> CycleGraph[4], "Ports" -> {{1, 2}, {4, 3}}, "Joins" -> <|"s" -> {1, 2}|>|>;
Chop[Values[KeyTake[GluingAdvantage[squares, "s"], {"Classical", "Quantum", "Advantage"}]], 0.000001]
(* {1, 1., 0} *)
```

## More edges between distant questions

Here the free tips of neighbouring pentagons also exclude each other:

```wl
x = <|p, "Joins" -> <|"x" -> <|"Identify" -> {1, 2}, "Edges" -> {{3, 3}}|>|>|>;
GluingAdvantage[x, "x"]
(* <|"Classical" -> 1, "Quantum" -> 1.1573, "Advantage" -> 0.157298,
   "VisibilityThreshold" -> Missing["NotDefined"], "EfficiencyThreshold" -> 0.864081|> *)
```

`Missing["NotDefined"]` means that white noise alone already reaches the limit for fixed lists.

With `{3, 3, 2}`, each tip excludes the tip two cells further:

```wl
y = <|p, "Joins" -> <|"y" -> <|"Identify" -> {1, 2}, "Edges" -> {{3, 3, 2}}|>|>|>;
GluingAdvantage[y, "y"]
(* <|"Classical" -> 5/4, "Quantum" -> 1.29701, "Advantage" -> 0.0470064,
   "VisibilityThreshold" -> 0.841733, "EfficiencyThreshold" -> 0.963758|> *)
```

In long rings, the extra edges repeat with the word and reach a fixed number of cells. In a net, they reach only the next cell. For a finite graph, the built-in `EdgeAdd` also adds edges.

## Exact and numerical

| Value | How it is found |
|---|---|
| `"Classical"` of a finite graph | exact, by the built-in search for independent sets |
| `"Classical"` per cell in long rings | exact, by a finite recursion over the states between two periods |
| `"Quantum"` | numerical, by semidefinite programming. The package proves no error bound |
| `"Advantage"` and thresholds | numerical, because they use `"Quantum"`. A gap below 0.000001 is given as 0 |

A vertex that stays in every cell of a ring is left out of the values per cell. Leaving such vertices out changes the bounds of a ring by at most their number. That is never more than the number of vertices of the cell.

## How the time grows

* The search for the largest independent set can take exponentially longer as a graph grows.
* The semidefinite program grows with the number of events, so long words take longer.
* For long rings, the classical limit uses states between two periods. More than 64 states, or more than 12 shared events, are refused.
* A survey with two joins up to length `n` has about 2^(n+1) words, before turns are removed.

Seconds for heptagon words of 3, 6 and 12 letters, on one computer:

```wl
Table[{3 k, Round[First[AbsoluteTiming[GluingAdvantage[h, StringRepeat["ddt", k]]]], 0.01]}, {k, {1, 2, 4}}]
(* {{3, 0.09}, {6, 0.26}, {12, 4.62}} *)
```

## What the results do not say

* A survey is no proof that a word is the best. A longer word, or an order that never repeats, is not tried.
* The values per cell are limits for long rings. At one fixed length, another word can have a larger gap.
* The [main result](MainResult.md) is about pentagons joined by `d` and `t` only. It says nothing about other cells or joins.
* A net with branches has no value per cell.
* The three limits of an exclusivity graph come from [Cabello, Severini and Winter](https://arxiv.org/abs/1401.7081).
* Gluing copies of a graph into chains and rings is well known. See Klavžar and Vesel on [rotagraphs](https://users.fmf.uni-lj.si/klavzar/preprints/vesel-dam-2003-scan.pdf).

## From a survey to a proof

A survey gives a **candidate**: a word with the largest value among the words that you tried. It is evidence.

A proof needs more:

1. The exact value of the candidate, or a narrow interval around it, for both limits.
2. An upper bound for **all** orders of joins, at every length: no order gets more than the candidate, up to a fixed amount.
3. A separate step for rings, if the bound was proved for chains.

The folder [Proof](../Proof/README.md) does this for pentagons joined by `d` and `t`. [How to check this proof](../Proof/CHECKING.md) lists its steps. In short:

* The values for `ddt` come from 66 equations with one solution near a given centre.
* The proof remembers the last twelve joins, so there are finitely many cases: 4096 windows.
* For each window, a positive semidefinite matrix helps to bound the quantum limit from above.
* For each window, allowed choices give independent sets, which bound the classical limit from below.
* Two inequalities for each window and next letter add up to the bound for every word.
* Closing a chain into a ring changes the gap by a bounded amount.

The package makes none of these certificates for another cell. It is not known that the same method works for your cell.

These parts are written for pentagons with `d` and `t` only, and would have to be changed:

| Part | What is fixed to pentagons |
|---|---|
| [`DDTStatement.lean`](../Proof/Lean/STEMProofs/DDTResearch/DDTStatement.lean) | the letters `d` and `t`, the chain graph with 3n + 2 vertices, the word `ddt` |
| the other [Lean files](../Proof/Lean/STEMProofs/DDTResearch) | the pentagon blocks, the chain and ring graphs, the number tables |
| [`Generators`](../Proof/Generators/README.md) | the block sizes, the rules for `d` and `t`, the input files. The programs for the rounding and for the centre of the solution are not in the folder |
| [`DDTProof`](../Proof/DDTProof/README.md) | the period-three equations and tables. `DDTChain` accepts `d` and `t` only |

A proof for another cell needs its own blocks, equations and tables, and its own statement in Lean.
