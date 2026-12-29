# What Wolfram already has, and what this package adds

Most steps of this work need no package. The Wolfram Language has them, or they are a short line of built-in functions. This page shows these lines first, then the steps for which Quantum Framework is the right tool, and at the end what the nine functions add.

## 1. What the Wolfram Language has

The lines use the pentagon as an example: five yes-or-no events, and two neighbours never both get "yes". Run this first.

```wl
g = CycleGraph[5];
contexts = {{1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 1}};       (* events that are asked together *)
lists = FindIndependentVertexSet[g, Infinity, All];        (* the fixed lists that cannot take one more "yes" *)
m = Table[Boole[MemberQ[s, k]], {k, 5}, {s, lists}];       (* 1 where list s says "yes" to event k *)
p = Table[1/Sqrt[5], 5];                                   (* the chances of the five events for light *)
v = Array[x, 5];                                           (* five unknown numbers *)
{psi, a, b} = {{0, 0, 1}, {2, 2, 1}/3, {-2, 1, 2}/3};      (* a state on three paths, two directions at a right angle *)
```

| Task | Built in | One line | Result |
|---|---|---|---|
| Exclusivity graph from the settings | `Subsets`, `SimpleGraph` | `SimpleGraph[UndirectedEdge @@@ Catenate[Subsets[#, {2}] & /@ contexts]]` | the pentagon |
| The same from a rule for two events | `RelationGraph` | `RelationGraph[MemberQ[{1, 4}, Abs[#1 - #2]] &, Range[5], DirectedEdges -> False]` | the pentagon |
| Limit for fixed lists (independence number) | `FindIndependentVertexSet` | `Length[First[FindIndependentVertexSet[g]]]` | 2 |
| Quantum limit (Lovász number) of a graph with a name | `GraphData` | `GraphData[{"Cycle", 5}, "LovaszNumber"]` | √5 |
| The same as a semidefinite program | `SemidefiniteOptimization` | `t /. SemidefiniteOptimization[t, VectorGreaterEqual[{t IdentityMatrix[5] + w Normal[AdjacencyMatrix[g]] - 1, 0}, {"SemidefiniteCone", 5}], {t, w}]` | 2.23607 |
| Limit of the exclusivity rule alone (fractional packing) | `LinearOptimization` | `Total[v] /. LinearOptimization[-Total[v], Join[Total[v[[#]]] <= 1 & /@ contexts, Thread[v >= 0]], v]` | 5/2 |
| Are the chances `p` a mixture of fixed lists? Yes, if the result is at most 1 | `LinearOptimization` | `Total[v] /. LinearOptimization[Total[v], Join[Thread[m . v >= p], Thread[v >= 0]], v]` | 1.118, so no |
| Chance of an event, for unit vectors | `Dot`, `Conjugate` | `Abs[Conjugate[a] . psi]^2` | 1/9 |
| Chances of a whole setting | the same | `Abs[Conjugate[{a, b, Cross[a, b]}] . psi]^2` | {1/9, 4/9, 4/9} |
| Angles of the three beam splitters of a setting | `EulerAngles` | `EulerAngles[{a, b, Cross[a, b]}, {3, 1, 3}]` | three angles, the last beam splitter first |
| All words with three letters | `Tuples` | `StringJoin /@ Tuples[{"d", "t"}, 3]` | 8 words |
| One word for each class of rotations and reversals | `GroupOrbits` | `StringJoin /@ GroupOrbits[DihedralGroup[3], Tuples[{"d", "t"}, 3], Permute][[All, 1]]` | ddd, ddt, dtt, ttt |

Notes:

* The first line leaves out an event that stands alone in its setting. Add it with `VertexAdd`.
* In the semidefinite program one weight `w` is enough, because all edges of the pentagon are alike. For any graph with the vertices 1 to *n*, take one weight for each edge:

  ```wl
  n = VertexCount[g];
  y = Normal[AdjacencyMatrix[g]] Array[x[Min[##], Max[##]] &, {n, n}];
  t /. SemidefiniteOptimization[t, VectorGreaterEqual[{t IdentityMatrix[n] + y - 1, 0}, {"SemidefiniteCone", n}], Append[Variables[Flatten[y]], t]]
  ```

* For the packing of any graph, take `FindClique[g, Infinity, All]` in place of `contexts`.
* The light meets the three beam splitters on paths 1 and 2, then 2 and 3, then 1 and 2. `EulerAngles` lists the angles in the opposite order. `EulerMatrix[angles, {3, 1, 3}]` gives the directions back. The same turn has a second set of angles: add π to the first and the last, and change the sign of the middle one. `EulerAngles` refuses directions with small numerical errors, as `QutritRealization` gives them. Apply `Orthogonalize` to the three directions first.
* The first use of `GraphData` can take half a minute and may need the internet.
* To compare several words, map a function of the package over them: `AssociationMap[GluingAdvantage[#]["Advantage"] &, {"d", "t", "dt", "ddt", "dtt"}]`.

## 2. Where Quantum Framework is the right tool

The paclet `Wolfram/QuantumFramework` works with states, operators, channels, measurements and optical networks. BlackBoxPhysics does not need it. It is not part of the Wolfram Language: install it once with `PacletInstall["Wolfram/QuantumFramework"]`. Then take the chances of a measurement and the settings of an interferometer from it. The lines use `psi`, `a` and `b` from the first block of this page:

```wl
Needs["Wolfram`QuantumFramework`"]
setting = QuantumMeasurementOperator[QuantumBasis[{a, b, Cross[a, b]}], {1}];
Normal[setting[QuantumState[psi, 3]]["ProbabilitiesList"]]
(* {1/9, 4/9, 4/9} *)
```

```wl
Needs["Wolfram`QuantumFramework`SecondQuantization`"]
device = QuantumInterferometer[N[{a, b, Cross[a, b]}], Method -> "Reck"];
device["Elements"]                     (* beam splitters and phases, in the order of the light *)
device["Probabilities", {0, 0, 1}]     (* one photon enters on path 3 *)
```

The network gets the setting as its matrix.
These cases were compared once, with version 2.1.8 of the framework and Wolfram Language 15.0.1. The programs of this comparison are not in this repository. The framework gave the same values in all these cases:

| Case | How the framework calculates it | How closely it agrees |
|---|---|---|
| Five events of the pentagon | measurement of the five settings | exact numbers, compared to 25 digits |
| Table of four states and two settings, receiver turned by 60° and by 30° (48 chances) | measurement; and the turn as an operator before a fixed measurement | exact numbers, compared to 25 digits |
| The same table with noise and with 5% loss | two channels written for this comparison | 40-digit numbers, compared to 25 digits |
| The same table with one photon, without loss and with 5% loss | `QuantumInterferometer` | machine numbers, difference below 10⁻¹⁵ |
| Weak laser light and detectors that only click or stay silent | `QuantumInterferometer` | equal to the formula 1 − exp(−*ημp*) for one detector, difference below 10⁻¹⁵ |

These are single cases, not the whole range of inputs. The last one is no table of this package: with laser light more than one detector can click in a trial.

## 3. What the nine functions add

The documentation of the Wolfram Language, Quantum Framework 2.1.8, and the Paclet, Function and Example Repositories were searched in December 2026. "None found" is the strongest claim on this page. It does not show that nothing exists.

| Function | What it adds | A ready function? |
|---|---|---|
| `PentagonRingGraph` | rings and open chains of pentagons from a word in `d` and `t`, always numbered in the same way | A convenience: a short composition of graph functions does it. |
| `ExclusivityBounds` | the three limits and the inequality of any exclusivity graph in one call | A convenience: it calls the solvers of the first table. `GraphData` has the Lovász number of graphs with a name only. For any graph, the [reference page of `SemidefiniteOptimization`](https://reference.wolfram.com/language/ref/SemidefiniteOptimization.html) shows a short program under Graph Problems. |
| `GluedGraph` | rings, open chains and finite nets of any cell, from named joins | `GraphDisjointUnion`, `VertexContract` and `EdgeAdd` glue graphs. No function was found that takes named joins along a word. |
| `GluingAdvantage` | the limits per cell of an endless ring, for pentagons or for any cell and joins | For the quantum limit none was found. The function writes one semidefinite program and solves it with `SemidefiniteOptimization`. The value is numerical. |
| `QutritRealization` | from a graph to a state and directions on three paths, with a test of the right angles | No single function was found. It is a composition of `SemidefiniteOptimization` and `Eigensystem`. |
| `PrepareMeasureBehavior` | exact tables of light and of a classical code in one format, the input of the next three functions | A convenience: for light the chances are one line, see above. It also refuses states and settings that are not valid. |
| `ClassicalSimulationBounds` | a lower and an upper limit for the number of symbols that a copy needs, with the conflicts and a code | None found. For small tables of fractions one can write a linear program for `LinearOptimization`. The list of all groupings is also in the Function Repository, as `KSetPartitions`. |
| `ClassicalSimulationCertificateQ` | an exact test that a code is allowed and gives the table | `RootReduce` compares the numbers. For the test of the code itself none was found. |
| `SmallestAlphabet` | a search for the least number of symbols, from the table alone, with evidence that fewer are not enough | None found. `LinearOptimization` proposes codes and penalties, and exact numbers decide. |

### Any cell and any joins

Two pentagons that share an edge are one line of built-in functions:

```wl
SimpleGraph[VertexContract[GraphDisjointUnion[CycleGraph[5], CycleGraph[5]], {{1, 6}, {2, 7}}]]
```

So one gluing needs no package. `VertexContract` removes edges between the vertices that it merges. A gluing can thus lose an exclusion without a message.

`GluedGraph`, and `GluingAdvantage` with a gluing, add these things:

* a cell, ports and joins with names, used along a word, with extra edges between cells;
* rings, open chains and finite nets from the same description, with refusal of gluings that do not fit;
* the list limit and the quantum limit per cell of long rings, together with the gap.

A survey of words is one line with `AssociationMap` and `Tuples`, so no function was added for it. [Any cell and any set of joins](AnyCell.md) shows examples.

The mathematics is well known. Chains and rings of copies of a graph are the rotagraphs and polygraphs of graph theory, see [Klavžar and Vesel](https://users.fmf.uni-lj.si/klavzar/preprints/vesel-dam-2003-scan.pdf). A limited search in December 2026 looked for one ready tool that does this. It should join a chosen graph by named rules into rings and report these limits per cell. None was found. The search was not a systematic review.
