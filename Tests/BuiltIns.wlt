If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* The package next to the built-in ways to the same numbers. docs/Wolfram.md describes these ways. Every test
   calculates its numbers with built-in functions alone and compares them with a function of the package. *)

near[tol_] := Function[{a, b}, Dimensions[a] === Dimensions[b] && Max[Abs[Flatten[{N[a] - N[b]}]]] < tol];
rings = PentagonRingGraph /@ {"ttt", "ddt", "ddtt", "ddtdtt", "ddtddtddt"};
others = {CycleGraph[7], PetersenGraph[5, 2], WheelGraph[6], CompleteGraph[4], PentagonRingGraph["ddtt", "Closed" -> False]};

(* ---------------- the three bounds ---------------- *)

(* the largest set of events that do not exclude each other: directly, and as the largest set of
   pairwise linked events in the graph with all links exchanged *)
VerificationTest[
 {Length[First[FindIndependentVertexSet[#]]], Length[First[FindClique[GraphComplement[#]]]]} & /@ Join[rings, others],
 ConstantArray[ExclusivityBounds[#, "Classical"], 2] & /@ Join[rings, others], TestID -> "the classical bound is the independence number"]

(* The Lovasz number as a minimum: the smallest t for which the matrix with t - 1 on the diagonal, any number at the exclusive
   pairs and -1 elsewhere is positive semidefinite. The package solves the dual problem, a maximum. *)
lovaszNumber[g_] := Module[{n = VertexCount[g], y, t, x},
   y = Normal[AdjacencyMatrix[g]] Array[x[Min[##], Max[##]] &, {n, n}];
   t /. SemidefiniteOptimization[t, VectorGreaterEqual[{t IdentityMatrix[n] + y - 1, 0}, {"SemidefiniteCone", n}], Append[Variables[Flatten[y]], t]]];

VerificationTest[lovaszNumber /@ Join[rings, others], ExclusivityBounds[#, "Quantum"] & /@ Join[rings, others],
 SameTest -> near[10^-5], TestID -> "the quantum bound is the Lovasz number of SemidefiniteOptimization"]

(* The fractional packing number as a minimum: the smallest total weight of sets of pairwise exclusive events
   that covers every event with the weight 1. By the duality of linear programs it is the same number. *)
cliqueCover[g_] := Module[{sets = FindClique[IndexGraph[g], Infinity, All], covers},
   covers = Table[Boole[MemberQ[s, v]], {v, VertexCount[g]}, {s, sets}];
   LinearOptimization[ConstantArray[1, Length[sets]],
    {Join[covers, IdentityMatrix[Length[sets]]], Join[ConstantArray[-1, VertexCount[g]], ConstantArray[0, Length[sets]]]},
    "PrimalMinimumValue"]];

VerificationTest[cliqueCover /@ Join[rings, others], ExclusivityBounds[#, "Exclusivity"] & /@ Join[rings, others],
 SameTest -> near[10^-8], TestID -> "the exclusivity bound is the fractional packing number of LinearOptimization"]

(* GraphData knows both numbers of graphs with a name. It takes about twenty seconds to load, and it may need the internet
   the first time. *)
named = {{"Cycle", 5}, {"Cycle", 7}, {"Cycle", 9}, "PetersenGraph"};
VerificationTest[
 GraphData[#, {"IndependenceNumber", "LovaszNumber"}] & /@ named,
 With[{g = GraphData[#]}, {ExclusivityBounds[g, "Classical"], ExclusivityBounds[g, "Quantum"]}] & /@ named,
 SameTest -> near[10^-5], TestID -> "the numbers of GraphData for cycles and the Petersen graph"]

(* Are the chances p of the events a mixture of fixed lists? The smallest total weight of lists that gives every event at least
   its chance is at most 1 exactly when they are. For the pentagon and equal chances the inequality of the package decides
   the same question. *)
listWeight[g_, p_] := Module[{lists = FindIndependentVertexSet[g, Infinity, All], w, v},
   w = Array[v, Length[lists]];
   Total[w] /. LinearOptimization[Total[w], Join[
      Table[Total[Pick[w, MemberQ[#, k] & /@ lists]] >= p, {k, VertexList[g]}], Thread[w >= 0]], w]];

VerificationTest[
 Table[TrueQ[listWeight[CycleGraph[5], c] <= 1], {c, {1/3, 2/5, 41/100, 1/2}}],
 Table[ExclusivityBounds[CycleGraph[5], "Inequality"][p] /. p[_] -> c, {c, {1/3, 2/5, 41/100, 1/2}}], TestID -> "the inequality of the pentagon and mixtures of fixed lists"]

(* ---------------- graphs of events ---------------- *)

(* a setting is a list of events that exclude each other in pairs *)
fromSettings[settings_] := SimpleGraph[UndirectedEdge @@@ Catenate[Subsets[#, {2}] & /@ settings]];

VerificationTest[
 With[{g = fromSettings[Partition[Range[5], 2, 1, 1]]}, {IsomorphicGraphQ[g, CycleGraph[5]], Values[ExclusivityBounds[g]]}],
 {True, {2, Sqrt[5], 5/2}}, SameTest -> (First[#1] === First[#2] && near[10^-5][Last[#1], Last[#2]] &),
 TestID -> "five settings give the pentagon"]

(* The events {a, b, x, y} of the CHSH test: outcomes a, b of the settings x, y of two stations. Two events exclude each
   other when one station has the same setting and another outcome. The chances of the eight events with a + b = x y modulo 2 have
   the sum of at most 3 in classical physics and 2 + Sqrt[2] in quantum physics, and at most 4 by the exclusivity rule alone. *)
excludeQ[e_, f_] := (e[[3]] == f[[3]] && e[[1]] != f[[1]]) || (e[[4]] == f[[4]] && e[[2]] != f[[2]]);
events = Tuples[{0, 1}, 4];
VerificationTest[
 With[{g = RelationGraph[excludeQ, events, DirectedEdges -> False]}, {VertexCount[g], EdgeCount[g], Union[VertexDegree[g]], ExclusivityBounds[g, "Classical"]}],
 {16, 56, {7}, 4}, TestID -> "the events of the CHSH test"]
VerificationTest[
 Values[ExclusivityBounds[RelationGraph[excludeQ, Select[events, Mod[#[[1]] + #[[2]], 2] == #[[3]] #[[4]] &], DirectedEdges -> False]]],
 {3, 2 + Sqrt[2], 4}, SameTest -> near[10^-5], TestID -> "the three bounds of the CHSH test"]

(* ---------------- chances ---------------- *)

(* For unit vectors the chance of a direction v in the state psi is Abs[Conjugate[v] . psi]^2. The three settings are
   the eigenvectors of the Pauli matrices. *)
states = {{1, 0}, {1, I}/Sqrt[2], {3, 4 I}/5, {1, Exp[I Pi/4]}/Sqrt[2]};
bases = Table[Normalize /@ Eigenvectors[PauliMatrix[k]], {k, 3}];
VerificationTest[
 RootReduce[Flatten[PrepareMeasureBehavior[states, bases] - Table[Abs[Conjugate[bases] . psi]^2, {psi, states}]]],
 ConstantArray[0, 4*3*2], TestID -> "a table of chances of a qubit"]

light = QutritRealization /@ <|"pentagon" -> CycleGraph[5], "ring" -> "ddtddtddt"|>;
exclusive = List @@@ EdgeList[#] & /@ <|"pentagon" -> CycleGraph[5], "ring" -> PentagonRingGraph["ddtddtddt"]|>;
VerificationTest[
 Table[Abs[Conjugate[r["Directions"]] . r["State"]]^2, {r, Values[light]}], Lookup[Values[light], "Probabilities"],
 SameTest -> (And @@ MapThread[near[10^-10], {#1, #2}] &), TestID -> "the chances of the directions on three levels"]

(* ---------------- beam splitters ---------------- *)

(* Two directions a and b at right angles are one setting. EulerAngles gives the three angles of the turn with the rows a, b and
   Cross[a, b]: a turn of the paths 1 and 2, one of the paths 2 and 3, and again one of 1 and 2. The directions of
   QutritRealization are right to about six digits. EulerAngles refuses such small errors, so Orthogonalize removes them first. *)
turns = Table[With[{d = light[k]["Directions"]}, {d[[#1]], d[[#2]], Cross[d[[#1]], d[[#2]]]} & @@@ exclusive[k]], {k, {"pentagon", "ring"}}];
angles[turn_] := EulerAngles[Orthogonalize[turn], {3, 1, 3}];

VerificationTest[Length /@ turns, {5, 36}, TestID -> "numbers of settings"]
VerificationTest[
 Max[Abs[EulerMatrix[angles[#], {3, 1, 3}] - #]] & /@ Catenate[turns],
 ConstantArray[0, 41], SameTest -> near[10^-5], TestID -> "EulerMatrix gives back the directions of every setting"]

(* The state goes through three beam splitters, the one with the last angle first. The chances on the paths 1 and 2 are
   those of the two events of the setting. The three turns are written one by one here, to test this order. *)
threeSplitters[{z_, y_, x_}] := RotationMatrix[z, {0, 0, 1}] . RotationMatrix[y, {1, 0, 0}] . RotationMatrix[x, {0, 0, 1}];
VerificationTest[
 MapThread[Function[{k, frames}, Max[MapThread[
     Max[Abs[Take[(threeSplitters[angles[#1]] . light[k]["State"])^2, 2] - light[k]["Probabilities"][[#2]]]] &, {frames, exclusive[k]}]]],
  {{"pentagon", "ring"}, turns}],
 {0, 0}, SameTest -> near[10^-5], TestID -> "three beam splitters give the chances of both events of every setting"]
