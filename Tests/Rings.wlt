If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* Rings and open chains of pentagons, and the inequality of a graph. The graphs are
   compared with graphs that are built here from a picture, without the package. *)

(* An open chain is a strip with the sides 0 and 1. Edges across the strip separate the
   pentagons. Pentagon i has one edge along one side, and its free corner on the other side.
   A direct join d leaves the free corner on the same side, a twisted join t changes the side. *)
strip[word_] := Module[{m = StringLength[word] + 1, side},
   side = FoldList[If[#2 === "t", 1 - #1, #1] &, 0, Characters[word]];
   Graph[Flatten[{
      Table[UndirectedEdge[{0, i}, {1, i}], {i, m + 1}],
      Table[{UndirectedEdge[{1 - side[[i]], i}, {1 - side[[i]], i + 1}],
        UndirectedEdge[{side[[i]], i}, {"free", i}], UndirectedEdge[{"free", i}, {side[[i]], i + 1}]}, {i, m}]}]]];

(* To close the strip, its last cross edge is laid on the first one, turned over when the
   word has an odd number of twisted joins. *)
closedStrip[word_] := With[{n = StringLength[word], turn = Mod[StringCount[word, "t"], 2]},
   SimpleGraph[Graph[EdgeList[strip[StringDrop[word, -1]]] /. {s_Integer, n + 1} :> {Mod[s + turn, 2], 1}]]];

openChain[word_] := PentagonRingGraph[word, "Closed" -> False];
allWords[n_] := StringJoin /@ Tuples[{"d", "t"}, n];

(* ---------------- open chains ---------------- *)

VerificationTest[IsomorphicGraphQ[openChain[""], CycleGraph[5]], True, TestID -> "the empty word gives one pentagon"]

(* the first pentagon has 5 vertices and 5 edges, every further one adds 3 vertices and 4 edges *)
VerificationTest[
 Table[Union[{VertexCount[#], EdgeCount[#]} & /@ openChain /@ allWords[n]], {n, 0, 5}],
 Table[{{5 + 3 n, 5 + 4 n}}, {n, 0, 5}], TestID -> "numbers of vertices and edges of open chains"]

VerificationTest[
 Select[Flatten[Table[allWords[n], {n, 5}]], ! IsomorphicGraphQ[openChain[#], strip[#]] &],
 {}, TestID -> "open chains agree with the strip"]

(* The first and the last pentagon look the same from both sides. So only the join between the
   two inner pentagons matters in a chain of four. *)
VerificationTest[
 {IsomorphicGraphQ[openChain["ddd"], openChain["tdt"]], IsomorphicGraphQ[openChain["ddd"], openChain["dtd"]]},
 {True, False}, TestID -> "a twist changes the chain only between two inner pentagons"]

VerificationTest[
 {EdgeList[PentagonRingGraph["ddt", 2, "Closed" -> False]] === EdgeList[openChain["ddtddt"]],
  EdgeList[PentagonRingGraph["d", 1, "Closed" -> False]] === EdgeList[openChain["d"]]},
 {True, True}, TestID -> "an open chain of a repeated word"]

(* two pentagons are a cycle of eight vertices with a chord between vertices of the same parity:
   the four vertices of the other parity are one classical answer, and four edges cover the cycle *)
VerificationTest[Values[ExclusivityBounds[openChain["d"]]], {4, 4, 4},
 SameTest -> (Max[Abs[N[#1 - #2]]] < 10^-5 &), TestID -> "bounds of two pentagons"]

(* ---------------- closed rings ---------------- *)

VerificationTest[
 Select[Flatten[Table[allWords[n], {n, 3, 6}]], ! IsomorphicGraphQ[PentagonRingGraph[#], closedStrip[#]] &],
 {}, TestID -> "rings agree with the closed strip"]

VerificationTest[
 {EdgeList[PentagonRingGraph["ddt", "Closed" -> True]] === EdgeList[PentagonRingGraph["ddt"]],
  EdgeList[PentagonRingGraph["ddt", 3, "Closed" -> True]] === EdgeList[PentagonRingGraph["ddt", 3]]},
 {True, True}, TestID -> "a ring is closed unless the option says otherwise"]

(* ---------------- bounds and inequalities ---------------- *)

(* The ring of ddt has nine vertices and a cycle through all of them, but no triangle. So the
   weight 1/2 for every event is the best one, and at most four events can be 1 together. Four
   is reached: the free corner of each pentagon and one vertex more. *)
VerificationTest[
 {FindHamiltonianCycle[closedStrip["ddt"]] =!= {}, FindCycle[closedStrip["ddt"], {3}],
  ExclusivityBounds["ddt", "Exclusivity"], ExclusivityBounds["ddt", "Classical"]},
 {True, {}, 9/2, 4}, TestID -> "two bounds of the ring of three pentagons"]

VerificationTest[Keys[ExclusivityBounds[CycleGraph[5]]], {"Classical", "Quantum", "Exclusivity"},
 TestID -> "the bounds of a graph are three numbers"]

VerificationTest[
 {ExclusivityBounds[CycleGraph[5], "Inequality"][p], ExclusivityBounds[CycleGraph[5], "Inequality"][p] /. p[_] -> 2/5},
 {p[1] + p[2] + p[3] + p[4] + p[5] <= 2, True}, TestID -> "the KCBS inequality"]

VerificationTest[
 {ExclusivityBounds[CycleGraph[7], "Inequality"][p], ExclusivityBounds[CycleGraph[5], "Inequality"][p] /. p[_] -> 1/Sqrt[5]},
 {p[1] + p[2] + p[3] + p[4] + p[5] + p[6] + p[7] <= 3, False}, TestID -> "the heptagon, and quantum chances that break the KCBS inequality"]

VerificationTest[
 {ExclusivityBounds[PathGraph[{"a", "b", "c"}], "Inequality"][q], ExclusivityBounds[CompleteGraph[4], "Inequality"][q]},
 {q["a"] + q["b"] + q["c"] <= 2, q[1] + q[2] + q[3] + q[4] <= 1}, TestID -> "inequalities of named events and of a complete graph"]

VerificationTest[ExclusivityBounds["ddt", "Inequality"][p], Total[Array[p, 9]] <= 4, TestID -> "the inequality of the ring of a word"]

VerificationTest[
 Table[With[{g = CompleteGraph[n]}, {ExclusivityBounds[g, "Quantum"], ExclusivityBounds[g]["Quantum"]}], {n, 2, 6}],
 ConstantArray[{1, 1}, 5], TestID -> "complete graphs have the exact quantum bound one"]

(* ---------------- the form "Gluing" of RuleLab ---------------- *)

(* by hand: a chain with n joins has 5 + 3 n events and 5 + 4 n exclusive pairs, a ring of n pentagons 3 n and 4 n *)
Needs["HubertKolcz`BlackBoxPhysics`RuleLab`"];
VerificationTest[
 With[{r = HubertKolcz`BlackBoxPhysics`RuleLab`RuleLab["Gluing", "ddt"]},
  {r["Prefixes"], r["Events"], Values[r["Chain"]], Values[r["ClosedRing"]]}],
 {{"", "d", "dd", "ddt"}, {5, 8, 11, 14}, {4, 14, 17}, {3, 9, 12}}, TestID -> "RuleLab counts the steps of a chain and closes the ring"]
VerificationTest[
 {MissingQ[HubertKolcz`BlackBoxPhysics`RuleLab`RuleLab["Gluing", "dt"]["ClosedRing"]], FailureQ[HubertKolcz`BlackBoxPhysics`RuleLab`RuleLab["Gluing", "dxt"]]},
 {True, True}, TestID -> "RuleLab closes no ring of two pentagons and refuses another letter"]
