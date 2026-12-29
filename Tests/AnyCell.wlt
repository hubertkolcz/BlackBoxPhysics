If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* Any cell and any set of joins (GluedGraph, and GluingAdvantage with a gluing).
   The expected values do not come from the package. Graphs are written here from vertices and edges. The limits are
   calculated with FindIndependentVertexSet and with the semidefinite program of docs/Wolfram.md. The quantum limit of
   long rings is calculated once more here, with one block of the ring for each Fourier mode. *)

alpha0[g_] := Length[First[FindIndependentVertexSet[g]]];

theta0[g_] := Module[{n = VertexCount[g], y, t, x},
  y = Normal[AdjacencyMatrix[g]] Array[x[Min[##], Max[##]] &, {n, n}];
  t /. SemidefiniteOptimization[t, VectorGreaterEqual[{t IdentityMatrix[n] + y - 1, 0}, {"SemidefiniteCone", n}], Append[Variables[Flatten[y]], t]]];

packing0[g_] := Module[{v = Array[z, VertexCount[g]], index = AssociationThread[VertexList[g], Range[VertexCount[g]]]},
  Total[v] /. LinearOptimization[-Total[v], Join[Total[v[[Lookup[index, #]]]] <= 1 & /@ FindClique[g, Infinity, All], Thread[v >= 0]], v]];

close[a_List, b_List] := Dimensions[a] === Dimensions[b] && AllTrue[Flatten[a - b], TrueQ[Abs[#] < 2 10^-4] &];
close[a_, b_] := TrueQ[Abs[a - b] < 2 10^-4];

numbers[r_] := N[{r["Classical"], r["Quantum"], r["Advantage"]}];

(* A ring with a period, written by hand. A block has n events. A cell is the list of its vertices 1, 2, ..., each
   given as {event of the block, number of blocks ahead}. An orbit {u, w, s} says that event u of every block
   excludes event w of the block s steps ahead. *)
cycleEdges[m_] := Table[{k, Mod[k, m] + 1}, {k, m}];
orbit[{a_, s_}, {b_, t_}] := If[s < t || (s == t && a < b), {a, b, t - s}, {b, a, s - t}];
orbits[cells_, edges_, extra_ : {}] := DeleteDuplicates[Join[
   Join @@ Table[orbit[cell[[#[[1]]]], cell[[#[[2]]]]] & /@ edges, {cell, cells}], extra]];
ringGraph[n_, list_, r_] := Graph[Range[n r], DeleteDuplicates[Sort /@ Flatten[Table[
     UndirectedEdge[n i + #[[1]], n Mod[i + #[[3]], r] + #[[2]]] & /@ list, {i, 0, r - 1}], 1]]];

(* The quantum limit per block of a ring of r blocks: the smallest t with t 1 - (J - Y) positive semidefinite,
   where the weights Y are the same in every block. *)
ringTheta[n_, list_, r_] := Module[{w, x, t, unit, constraints},
  w = Array[x, Length[list]];
  unit[a_, b_] := Normal[SparseArray[{{a, b} -> 1}, {n, n}]];
  constraints = Table[Module[{re, im},
     re = r Boole[k == 0] ConstantArray[1, {n, n}] - Sum[w[[e]] N[Cos[2 Pi k list[[e, 3]]/r]] (unit[list[[e, 1]], list[[e, 2]]] + unit[list[[e, 2]], list[[e, 1]]]), {e, Length[list]}];
     im = -Sum[w[[e]] N[Sin[2 Pi k list[[e, 3]]/r]] (unit[list[[e, 1]], list[[e, 2]]] - unit[list[[e, 2]], list[[e, 1]]]), {e, Length[list]}];
     VectorGreaterEqual[{t IdentityMatrix[2 n] - ArrayFlatten[{{re, -im}, {im, re}}], 0}, {"SemidefiniteCone", 2 n}]],
    {k, 0, Floor[r/2]}];
  (t /. SemidefiniteOptimization[t, constraints, Append[w, t]])/r];

(* ---------------- pentagons with d and t ---------------- *)

p = <|"Cell" -> CycleGraph[5], "Ports" -> {{1, 2}, {5, 4}}, "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>, "Levels" -> 3|>;

VerificationTest[
 Select[{"ddd", "ttt", "ddt", "dtt", "ddtt", "ddtddtddt", "ddddttttt", "tdtdtd"},
  ! IsomorphicGraphQ[GluedGraph[p, #], PentagonRingGraph[#]] &],
 {}, TestID -> "pentagons: closed rings are the graphs of PentagonRingGraph"]

VerificationTest[
 Select[{"d", "t", "dt", "ddt", "ddddttttt"},
  ! IsomorphicGraphQ[GluedGraph[p, #, "Closed" -> False], PentagonRingGraph[#, "Closed" -> False]] &],
 {}, TestID -> "pentagons: open chains are the graphs of PentagonRingGraph"]

VerificationTest[
 {IsomorphicGraphQ[GluedGraph[p, "ddt", 3], PentagonRingGraph["ddtddtddt"]],
  IsomorphicGraphQ[GluedGraph[p, {"d", "d", "t"}, 3], PentagonRingGraph["ddt", 3]],
  IsomorphicGraphQ[GluedGraph[p, "ddt", 2, "Closed" -> False], PentagonRingGraph["ddtddt", "Closed" -> False]]},
 {True, True, True}, TestID -> "pentagons: repeated words and a word given as a list"]

VerificationTest[
 With[{g = GluedGraph[p, "ddt", 3]}, {VertexCount[g], EdgeCount[g], alpha0[g], theta0[g]}],
 {27, 36, 12, 12.6275}, SameTest -> close, TestID -> "pentagons: the ring of nine has the limits 12 and 12.6275"]

VerificationTest[
 numbers[GluingAdvantage[p, "ddt"]],
 {4/3., 4/3 + 0.0698975, 0.0698975}, SameTest -> close, TestID -> "pentagons: long rings of ddt, list limit 4/3 and gap 0.0698975"]

VerificationTest[
 With[{r = GluingAdvantage[p, "ddt", 3]}, {First[Keys[r]], r["Cells"], N[r["Classical"]], N[r["Quantum"]]}],
 {"Cells", 9, 4/3., 12.6275/9}, SameTest -> (#1[[;; 2]] === #2[[;; 2]] && close[#1[[3 ;;]], #2[[3 ;;]]] &),
 TestID -> "pentagons: the ring of nine per cell, with Cells first"]

VerificationTest[
 Table[With[{a = GluingAdvantage[p, w], b = GluingAdvantage[w]},
   Keys[a] === Keys[b] && close[N[Values[a]], N[Values[b]]]], {w, {"d", "t", "dt", "ddt", "dtt", "ddddttttt"}}],
 ConstantArray[True, 6], TestID -> "pentagons: a gluing with 3 levels gives every value of GluingAdvantage[word]"]

(* ---------------- 1. join at a vertex ---------------- *)

v = <|"Cell" -> CycleGraph[5], "Joins" -> <|"v" -> {3 -> 1}|>|>;
(* events of a block: 1 the shared vertex, 2, 3, 4 the other vertices; vertex 3 is shared with the next cell *)
vOrbits = orbits[{{{1, 0}, {2, 0}, {1, 1}, {3, 0}, {4, 0}}}, cycleEdges[5]];
vHand = Table[ringGraph[4, vOrbits, m], {m, 3, 5}];

VerificationTest[
 {alpha0 /@ vHand, theta0 /@ vHand},
 {{6, 8, 10}, {6, 8, 10}}, SameTest -> close, TestID -> "vertex join: rings of 3, 4, 5 pentagons written by hand have no gap"]

VerificationTest[
 Table[IsomorphicGraphQ[GluedGraph[v, StringRepeat["v", m]], vHand[[m - 2]]], {m, 3, 5}],
 {True, True, True}, TestID -> "vertex join: GluedGraph gives the hand-built rings"]

VerificationTest[
 With[{r = GluingAdvantage[v, "v"]}, {numbers[r], r["EfficiencyThreshold"], KeyExistsQ[r, "VisibilityThreshold"]}],
 {{2., 2., 0.}, 1, False}, SameTest -> (close[#1[[1]], #2[[1]]] && Rest[#1] === Rest[#2] &), TestID -> "vertex join: 2 and 2 per cell, no gap, no visibility threshold without Levels"]

VerificationTest[
 numbers[GluingAdvantage[<|"Cell" -> CycleGraph[5], "Ports" -> {{1}, {3}}, "Joins" -> <|"v" -> {1}|>|>, "v"]],
 {2., 2., 0.}, SameTest -> close, TestID -> "vertex join: ports of one vertex"]

(* ---------------- 2. shared edges that touch ---------------- *)

s = <|"Cell" -> CycleGraph[5], "Ports" -> {{1, 2}, {3, 2}}, "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>;
(* word t: vertex 2 of a cell is vertex 1 of the next one and vertex 3 is its vertex 2 *)
tOrbits = orbits[{{{1, 0}, {1, 1}, {1, 2}, {2, 0}, {3, 0}}}, cycleEdges[5]];
(* word d: vertex 2 is the same in all cells (event hub), vertex 3 is vertex 1 of the next cell *)
dTouching[m_] := Graph[Join @@ Table[With[{j = Mod[i + 1, m]},
     {UndirectedEdge[a[i], hub], UndirectedEdge[hub, a[j]], UndirectedEdge[a[j], b[i]], UndirectedEdge[b[i], c[i]], UndirectedEdge[c[i], a[i]]}], {i, 0, m - 1}] // DeleteDuplicatesBy[#, Sort] &];

VerificationTest[
 {Table[IsomorphicGraphQ[GluedGraph[s, "t", m], ringGraph[3, tOrbits, m]], {m, {4, 6}}],
  IsomorphicGraphQ[GluedGraph[s, "ddd", 2], dTouching[6]]},
 {{True, True}, True}, TestID -> "touching edges: GluedGraph gives the hand-built rings for t and for d"]

VerificationTest[
 With[{r = GluingAdvantage[s, "t", 6], g = ringGraph[3, tOrbits, 6]}, {N[r["Classical"]], N[r["Quantum"]]} - {alpha0[g], theta0[g]}/6.],
 {0., 0.}, SameTest -> close, TestID -> "touching edges: the ring of six cells per cell agrees with the direct calculation"]

VerificationTest[
 {alpha0[ringGraph[3, tOrbits, 12]]/12, N[GluingAdvantage[s, "t"]["Classical"]]},
 {4/3, 4/3.}, SameTest -> close, TestID -> "touching edges: list limit 4/3 per cell for t"]

VerificationTest[
 GluingAdvantage[s, "t"]["Quantum"] - ringTheta[3, tOrbits, 120],
 0., SameTest -> (Abs[#1 - #2] < 5 10^-4 &), TestID -> "touching edges: quantum limit of long rings of t against a hand ring of 120 cells"]

VerificationTest[
 {alpha0[dTouching[10]]/10, numbers[GluingAdvantage[s, "d"]]},
 {3/2, {1.5, 1.5, 0.}}, SameTest -> (#1[[1]] === #2[[1]] && close[#1[[2]], #2[[2]]] &), TestID -> "touching edges: d gives 3/2 and no gap"]

VerificationTest[GluedGraph[s, "tdt"], $Failed, {GluedGraph::collapse}, TestID -> "touching edges: the short ring tdt brings two vertices of a cell together"]

(* ---------------- 3. seven-sided cells ---------------- *)

h = <|"Cell" -> CycleGraph[7], "Ports" -> {{1, 2}, {7, 6}}, "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>;
(* one block ddt: events 1, 2 the first shared edge, 3-5 free; 6, 7 the second, 8-10 free; 11, 12 the third, 13-15 free.
   The last join is a twist: vertex 7 of the third cell is event 2 and vertex 6 is event 1 of the next block. *)
hCells = {
   {{1, 0}, {2, 0}, {3, 0}, {4, 0}, {5, 0}, {7, 0}, {6, 0}},
   {{6, 0}, {7, 0}, {8, 0}, {9, 0}, {10, 0}, {12, 0}, {11, 0}},
   {{11, 0}, {12, 0}, {13, 0}, {14, 0}, {15, 0}, {1, 1}, {2, 1}}};
hOrbits = orbits[hCells, cycleEdges[7]];
hHand = ringGraph[15, hOrbits, 2];

(* the numbers of the reference page of the talk: 36 exclusive pairs, the largest list marks 14 events *)
VerificationTest[
 {VertexCount[hHand], EdgeCount[hHand], alpha0[hHand], IsomorphicGraphQ[GluedGraph[h, "ddt", 2], hHand]},
 {30, 36, 14, True}, TestID -> "heptagons: ddt twice has 30 events, 36 pairs and list limit 14, as the talk says"]

VerificationTest[
 With[{r = GluingAdvantage[h, "ddt", 2]}, {N[r["Classical"]], N[r["Quantum"]]} - {alpha0[hHand], theta0[hHand]}/6.],
 {0., 0.}, SameTest -> close, TestID -> "heptagons: ddt twice per cell agrees with the direct calculation"]

VerificationTest[
 {alpha0[ringGraph[15, hOrbits, 4]]/12, N[GluingAdvantage[h, "ddt"]["Classical"]]},
 {7/3, 7/3.}, SameTest -> close, TestID -> "heptagons: list limit 7/3 per cell for ddt"]

VerificationTest[
 GluingAdvantage[h, "ddt"]["Quantum"] - ringTheta[15, hOrbits, 40]/3,
 0., SameTest -> (Abs[#1 - #2] < 10^-3 &), TestID -> "heptagons: quantum limit of long rings of ddt against a hand ring of 120 cells"]

VerificationTest[
 With[{list = orbits[{{{1, 0}, {2, 0}, {3, 0}, {4, 0}, {5, 0}, {1, 1}, {2, 1}}}, cycleEdges[7]], r = GluingAdvantage[h, "t"]},
  {N[r["Classical"]] - alpha0[ringGraph[5, list, 12]]/12., r["Quantum"] - ringTheta[5, list, 90]}],
 {0., 0.}, SameTest -> (Max[Abs[#1 - #2]] < 10^-3 &), TestID -> "heptagons: long rings of the twist alone"]

(* long ring against finite rings of growing length *)
VerificationTest[
 With[{limit = GluingAdvantage[h, "ddt"]["Quantum"], finite = Table[GluingAdvantage[h, "ddt", k]["Quantum"], {k, {1, 2, 4}}]},
  {Abs[finite[[3]] - limit] < Abs[finite[[1]] - limit], Abs[finite[[3]] - limit] < 5 10^-3,
   close[finite[[2]], theta0[hHand]/6]}],
 {True, True, True}, TestID -> "long ring: finite heptagon rings of 3, 6, 12 cells approach the value of long rings"]

(* ---------------- 4. finite nets with a branch ---------------- *)

star = <|"Cell" -> CycleGraph[5], "Joins" -> <|"a" -> {1 -> 1, 2 -> 2}, "b" -> {3 -> 1, 4 -> 2}, "c" -> {5 -> 1, 1 -> 2}|>|>;
starNet = {DirectedEdge[0, 1, "a"], DirectedEdge[0, 2, "b"], DirectedEdge[0, 3, "c"]};
(* the middle pentagon 1-5; each neighbour has the two shared events and three of its own *)
starHand = Graph[UndirectedEdge @@@ Join[
     Partition[{1, 2, 3, 4, 5}, 2, 1, 1], Partition[{1, 2, 13, 14, 15}, 2, 1, 1],
     Partition[{3, 4, 23, 24, 25}, 2, 1, 1], Partition[{5, 1, 33, 34, 35}, 2, 1, 1]] // DeleteDuplicatesBy[#, Sort] &];

VerificationTest[
 {VertexCount[starHand], EdgeCount[starHand], IsomorphicGraphQ[GluedGraph[star, starNet], starHand],
  IsomorphicGraphQ[GluedGraph[star, Graph[starNet]], starHand]},
 {14, 17, True, True}, TestID -> "net: a pentagon with three neighbours, as a list and as a graph"]

VerificationTest[
 With[{b = ExclusivityBounds[GluedGraph[star, starNet]]}, N[{b["Classical"], b["Quantum"], b["Exclusivity"]}]],
 N[{alpha0[starHand], theta0[starHand], packing0[starHand]}], SameTest -> close,
 TestID -> "net: the three limits of the branched net"]

square = <|"Cell" -> CycleGraph[4], "Joins" -> <|"r" -> {2 -> 1, 3 -> 4}, "u" -> {4 -> 1, 3 -> 2}|>|>;

VerificationTest[
 With[{g = GluedGraph[square, {DirectedEdge[1, 2, "r"], DirectedEdge[1, 3, "u"], DirectedEdge[2, 4, "u"], DirectedEdge[3, 4, "r"]}]},
  {IsomorphicGraphQ[g, GridGraph[{3, 3}]], alpha0[g]}],
 {True, 5}, TestID -> "net: a patch of 2 x 2 squares is the 3 x 3 grid"]

VerificationTest[
 IsomorphicGraphQ[GluedGraph[p, {DirectedEdge[1, 2, "d"], DirectedEdge[2, 3, "d"], DirectedEdge[3, 4, "t"]}],
  PentagonRingGraph["ddt", "Closed" -> False]],
 True, TestID -> "net: a path of joins is the open chain"]

(* ---------------- 5. extra edges ---------------- *)

extra[list_] := <|"Cell" -> CycleGraph[5], "Ports" -> {{1, 2}, {5, 4}}, "Joins" -> <|"x" -> <|"Identify" -> {1, 2}, "Edges" -> list|>|>|>;
(* events of a block: 1, 2 the shared edge, 3 the free vertex; vertex 5 is event 1 and vertex 4 is event 2 of the next cell *)
dCell = {{{1, 0}, {2, 0}, {3, 0}, {2, 1}, {1, 1}}};
x1 = orbits[dCell, cycleEdges[5], {{3, 3, 1}}];
x2 = orbits[dCell, cycleEdges[5], {{3, 3, 2}}];

VerificationTest[
 {IsomorphicGraphQ[GluedGraph[extra[{{3, 3}}], "x", 8], ringGraph[3, x1, 8]],
  IsomorphicGraphQ[GluedGraph[extra[{{3, 3, 2}}], "x", 8], ringGraph[3, x2, 8]]},
 {True, True}, TestID -> "extra edges: finite rings, to the next cell and to the cell after it"]

VerificationTest[Head[GluingAdvantage[extra[{{3, 3}}], "x"]], Association, TimeConstraint -> 40, TestID -> "extra edges: the call for long rings returns"]

VerificationTest[
 N[GluingAdvantage[extra[{{3, 3}}], "x"]["Classical"]] - alpha0[ringGraph[3, x1, 12]]/12.,
 0., SameTest -> close, TimeConstraint -> 40, TestID -> "extra edges: list limit of long rings, edge to the next cell"]

VerificationTest[
 GluingAdvantage[extra[{{3, 3}}], "x"]["Quantum"] - ringTheta[3, x1, 30],
 0., SameTest -> (Abs[#1 - #2] < 10^-3 &), TimeConstraint -> 40, TestID -> "extra edges: quantum limit of long rings against a hand ring of 30 cells"]

VerificationTest[
 With[{r = GluingAdvantage[extra[{{3, 3, 2}}], "x"]}, {N[r["Classical"]] - alpha0[ringGraph[3, x2, 24]]/24., r["Quantum"] - ringTheta[3, x2, 120]}],
 {0., 0.}, SameTest -> (Max[Abs[#1 - #2]] < 5 10^-4 &), TestID -> "extra edges: long rings, edge that skips a cell"]

VerificationTest[
 With[{spec = <|"Cell" -> CycleGraph[5], "Joins" -> <|"e" -> <|"Identify" -> {5 -> 1, 4 -> 2}, "Edges" -> {{1, 3}, {2, 4}, {3, 5}}|>|>|>,
   hand = Graph[UndirectedEdge @@@ Join[Partition[{1, 2, 3, 4, 5}, 2, 1, 1], Partition[{5, 4, 8, 9, 10}, 2, 1, 1], {{1, 8}, {2, 9}, {3, 10}}] // DeleteDuplicatesBy[#, Sort] &]},
  With[{g = GluedGraph[spec, {DirectedEdge["A", "B", "e"]}]}, {IsomorphicGraphQ[g, hand], alpha0[g], theta0[g], packing0[g]}]],
 {True, 3, 2 + Sqrt[2.], 4}, SameTest -> (#1[[1]] === #2[[1]] && close[N[Rest[#1]], N[Rest[#2]]] &),
 TestID -> "extra edges: two pentagons with three extra edges"]

VerificationTest[
 IsomorphicGraphQ[GluedGraph[extra[{{4, 1}}], "xxxx"], PentagonRingGraph["dddd"]],
 True, TestID -> "extra edges: an edge on a pair that is joined already counts once"]

(* ---------------- another cell and a port of three vertices ---------------- *)

(* two triangles {1, 2, 3} and {4, 5, 6} and a vertex 7: no cycle *)
cell3 = Graph[Range[7], UndirectedEdge @@@ {{1, 2}, {2, 3}, {1, 3}, {4, 5}, {5, 6}, {4, 6}, {1, 4}, {2, 5}, {3, 7}, {7, 6}}];
tri = <|"Cell" -> cell3, "Ports" -> {{1, 2, 3}, {4, 5, 6}}, "Joins" -> <|"i" -> {1, 2, 3}, "r" -> {2, 3, 1}|>|>;
(* word r: vertex 4 is vertex 2 of the next cell, 5 is its vertex 3, 6 is its vertex 1 *)
triOrbits = orbits[{{{1, 0}, {2, 0}, {3, 0}, {2, 1}, {3, 1}, {1, 1}, {4, 0}}}, List @@@ EdgeList[cell3]];

VerificationTest[
 {IsomorphicGraphQ[GluedGraph[tri, "r", 4], ringGraph[4, triOrbits, 4]],
  With[{r = GluingAdvantage[tri, "r", 5], g = ringGraph[4, triOrbits, 5]},
   close[{N[r["Classical"]], N[r["Quantum"]]}, N[{alpha0[g], theta0[g]}/5]]]},
 {True, True}, TestID -> "port of three: finite rings agree with the direct calculation"]

VerificationTest[
 With[{r = GluingAdvantage[tri, "r"]}, {N[r["Classical"]] - alpha0[ringGraph[4, triOrbits, 24]]/24., r["Quantum"] - ringTheta[4, triOrbits, 90]}],
 {0., 0.}, SameTest -> (Max[Abs[#1 - #2]] < 10^-3 &), TestID -> "port of three: long rings"]

(* ---------------- cells that have no edge between the ports, and no edge at all ---------------- *)

VerificationTest[
 numbers[GluingAdvantage[<|"Cell" -> Graph[Range[4], {1 \[UndirectedEdge] 2, 3 \[UndirectedEdge] 4}], "Ports" -> {{1, 2}, {3, 4}}, "Joins" -> <|"d" -> {1, 2}|>|>, "d"]],
 {1., 1., 0.}, SameTest -> close, TestID -> "no edge between the ports: one shared edge per cell"]

VerificationTest[
 numbers[GluingAdvantage[<|"Cell" -> CycleGraph[5], "Joins" -> <|"n" -> <||>|>|>, "n"]],
 {2., Sqrt[5.], Sqrt[5.] - 2}, SameTest -> close, TestID -> "a join that does nothing: separate pentagons"]

VerificationTest[
 numbers[GluingAdvantage[<|"Cell" -> Graph[{1, 2}, {}], "Joins" -> <|"d" -> {2 -> 1}|>|>, "d"]],
 {1., 1., 0.}, SameTest -> close, TestID -> "a cell without edges"]

VerificationTest[
 numbers[GluingAdvantage[<|"Cell" -> PathGraph[{1, 2}], "Ports" -> {{1}, {2}}, "Joins" -> <|"d" -> {1}|>|>, "d"]],
 {0.5, 0.5, 0.}, SameTest -> close, TestID -> "a cell of one edge: long cycles, one half per cell"]

(* ---------------- unsuitable input ---------------- *)

bad[keys__] := Join[p, <|keys|>];

VerificationTest[GluedGraph[<|"Joins" -> p["Joins"]|>, "ddt"], $Failed, {GluedGraph::gluing}, TestID -> "refused: no cell"]
VerificationTest[GluingAdvantage[<|"Cell" -> CycleGraph[5]|>, "ddt"], $Failed, {GluingAdvantage::gluing}, TestID -> "refused: no joins"]
VerificationTest[GluedGraph[bad["Joins" -> <||>], "ddt"], $Failed, {GluedGraph::gluing}, TestID -> "refused: empty joins"]
VerificationTest[GluingAdvantage[bad["Port" -> {}], "ddt"], $Failed, {GluingAdvantage::gluing}, TestID -> "refused: an unknown key"]
VerificationTest[GluedGraph[bad["Cell" -> 5], "ddt"], $Failed, {GluedGraph::cell}, TestID -> "refused: a cell that is no graph"]
VerificationTest[GluingAdvantage[bad["Cell" -> Graph[{DirectedEdge[1, 2]}]], "ddt"], $Failed, {GluingAdvantage::cell}, TestID -> "refused: a directed cell"]
VerificationTest[GluedGraph[bad["Cell" -> Graph[{UndirectedEdge[1, 1], UndirectedEdge[1, 2]}]], "ddt"], $Failed, {GluedGraph::cell}, TestID -> "refused: a cell with a loop"]
VerificationTest[GluedGraph[bad["Ports" -> {{1, 3}, {5, 4}}], "ddt"], $Failed, {GluedGraph::ports}, TestID -> "refused: a port that is no clique"]
VerificationTest[GluingAdvantage[bad["Ports" -> {{1, 2}, {5}}], "ddt"], $Failed, {GluingAdvantage::ports}, TestID -> "refused: ports of different size"]
VerificationTest[GluedGraph[bad["Ports" -> {{1, 9}, {5, 4}}], "ddt"], $Failed, {GluedGraph::ports}, TestID -> "refused: a port with an unknown vertex"]
VerificationTest[GluedGraph[bad["Joins" -> <|"d" -> {1, 1}|>], "ddd"], $Failed, {GluedGraph::join}, TestID -> "refused: no permutation"]
VerificationTest[GluedGraph[<|"Cell" -> CycleGraph[5], "Joins" -> <|"d" -> {1, 2}|>|>, "ddd"], $Failed, {GluedGraph::join}, TestID -> "refused: a permutation without ports"]
VerificationTest[GluingAdvantage[bad["Joins" -> <|"d" -> {9 -> 1}|>], "d"], $Failed, {GluingAdvantage::join}, TestID -> "refused: a rule with an unknown vertex"]
VerificationTest[GluedGraph[bad["Joins" -> <|"d" -> {4 -> 1, 5 -> 1}|>], "ddd"], $Failed, {GluedGraph::join}, TestID -> "refused: rules that are not one-to-one"]
VerificationTest[GluedGraph[extra[{{9, 1}}], "xxx"], $Failed, {GluedGraph::join}, TestID -> "refused: an extra edge with an unknown vertex"]
VerificationTest[GluedGraph[extra[{{3, 3, 0}}], "xxx"], $Failed, {GluedGraph::join}, TestID -> "refused: an extra edge that reaches no further cell"]
VerificationTest[GluingAdvantage[p, ""], $Failed, {GluingAdvantage::letters}, TestID -> "refused: the empty word"]
VerificationTest[GluedGraph[p, {1, 2, 3}], $Failed, {GluedGraph::letters}, TestID -> "refused: a word of numbers"]
VerificationTest[GluedGraph[p, "ddx"], $Failed, {GluedGraph::name}, TestID -> "refused: an unknown letter"]
VerificationTest[GluingAdvantage[p, {"d", "twist"}], $Failed, {GluingAdvantage::name}, TestID -> "refused: an unknown name"]
VerificationTest[GluedGraph[p, "dd"], $Failed, {GluedGraph::short}, TestID -> "refused: a ring of two cells"]
VerificationTest[GluingAdvantage[p, "d", 2], $Failed, {GluingAdvantage::cells}, TestID -> "refused: limits of a ring of two cells"]
VerificationTest[
 GluedGraph[<|"Cell" -> CycleGraph[5], "Joins" -> <|"x" -> {1 -> 2, 2 -> 1}|>|>, "xxx"], $Failed, {GluedGraph::collapse},
 TestID -> "refused: joins that make two vertices of a cell into one"]
VerificationTest[GluedGraph[extra[{{5, 1}}], "xxx"], $Failed, {GluedGraph::loop}, TestID -> "refused: an event that would exclude itself"]
VerificationTest[GluingAdvantage[extra[{{5, 1}}], "x"], $Failed, {GluingAdvantage::loop}, TestID -> "refused: an event that would exclude itself, long rings"]
VerificationTest[GluedGraph[p, "ddt", "Closed" -> 3], $Failed, {GluedGraph::closed}, TestID -> "refused: neither open nor closed"]
VerificationTest[GluedGraph[p, "ddt", "Open" -> True], $Failed, {GluedGraph::option}, TestID -> "refused: an unknown option"]
VerificationTest[GluedGraph[p, "ddt", 0], $Failed, {GluedGraph::args}, TestID -> "refused: no repetition"]
VerificationTest[GluedGraph[5, "ddt"], $Failed, {GluedGraph::args}, TestID -> "refused: a number in place of a gluing"]
VerificationTest[GluingAdvantage[bad["Levels" -> 1], "ddt"], $Failed, {GluingAdvantage::levels}, TestID -> "refused: one level"]
VerificationTest[GluedGraph[p, {UndirectedEdge[1, 2]}], $Failed, {GluedGraph::net}, TestID -> "refused: a net without direction and names"]
VerificationTest[GluedGraph[p, {DirectedEdge[1, 2, "x"]}], $Failed, {GluedGraph::name}, TestID -> "refused: a net with an unknown name"]
VerificationTest[GluedGraph[extra[{{3, 3, 2}}], {DirectedEdge[1, 2, "x"]}], $Failed, {GluedGraph::net}, TestID -> "refused: a net with an edge that skips a cell"]
VerificationTest[GluingAdvantage[p, {DirectedEdge[1, 2, "d"]}], $Failed, {GluingAdvantage::net}, TestID -> "refused: a value per cell of a net"]
VerificationTest[
 GluingAdvantage[<|"Cell" -> Graph[Range[7], {}], "Joins" -> <|"x" -> <|"Edges" -> Table[{k, k}, {k, 7}]|>|>|>, "x"],
 $Failed, {GluingAdvantage::states}, TestID -> "refused: too many states for the list limit"]

(* ---------------- a strip of tiles, events that stay, levels, nets with further arguments ---------------- *)

(* squares glued along opposite edges: the closed strip of m squares is the prism over a cycle of m vertices *)
square = <|"Cell" -> CycleGraph[4], "Ports" -> {{1, 2}, {4, 3}}, "Joins" -> <|"d" -> {1, 2}|>|>;
VerificationTest[
 IsomorphicGraphQ[GluedGraph[square, "dddddd"], GraphProduct[CycleGraph[6], PathGraph[{1, 2}], "Cartesian"]],
 True, TestID -> "strip of squares: the ring of six is the prism"]
VerificationTest[
 numbers[GluingAdvantage[square, "d"]], {1., 1., 0.}, SameTest -> close, TestID -> "strip of squares: 1 and 1 per square"]

(* two vertices that stay in every cell: the ring of six has two events more than six times the value per cell *)
stay = <|"Cell" -> Graph[{1, 2, 3}, {}], "Joins" -> <|"a" -> {1 -> 1, 2 -> 2}|>|>;
VerificationTest[
 {VertexCount[GluedGraph[stay, "aaaaaa"]], alpha0[GluedGraph[stay, "aaaaaa"]], N[GluingAdvantage[stay, "a"]["Classical"]]},
 {8, 8, 1.}, TestID -> "events that stay in every cell are left out of the values per cell"]

triangle = <|"Cell" -> CompleteGraph[3], "Joins" -> <|"a" -> {}|>|>;
VerificationTest[GluingAdvantage[Append[triangle, "Levels" -> 2], "a"], $Failed, {GluingAdvantage::levels},
 TestID -> "refused: fewer levels than events that all exclude each other, long rings"]
VerificationTest[GluingAdvantage[Append[triangle, "Levels" -> 2], "a", 3], $Failed, {GluingAdvantage::levels},
 TestID -> "refused: fewer levels than events that all exclude each other, finite ring"]
VerificationTest[GluingAdvantage[Append[triangle, "Levels" -> 3], "a"]["VisibilityThreshold"], 1,
 TestID -> "three levels for a cell with three events that all exclude each other"]

VerificationTest[GluedGraph[p, {DirectedEdge[1, 2, "d"]}, "Closed" -> False], $Failed, {GluedGraph::net},
 TestID -> "refused: a net with an option"]
VerificationTest[GluedGraph[p, {DirectedEdge[1, 2, "d"]}, 2], $Failed, {GluedGraph::net}, TestID -> "refused: a net repeated"]
VerificationTest[GluingAdvantage[p, {DirectedEdge[1, 2, "d"]}, 2], $Failed, {GluingAdvantage::net},
 TestID -> "refused: a value per cell of a repeated net"]
