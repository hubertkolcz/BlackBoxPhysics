If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* The numbers of the essay "Evaluating Black-Box Physics Through Optical Emulation"
   that the functions of this package give, and the definitions behind them.
   Expected values come from closed formulas, from small cases that can be counted
   by hand, or are numbers calculated once and kept here so that a later change of
   the package is noticed. *)

near[tol_] := Function[{a, b}, Max[Abs[Flatten[{N[a] - N[b]}]]] < tol];
twisted[n_] := StringRepeat["t", n];
direct[n_] := StringRepeat["d", n];
openChain[w_] := PentagonRingGraph[w, "Closed" -> False];
gap[w_] := ExclusivityBounds[w, "Quantum"] - ExclusivityBounds[w, "Classical"];
(* the largest overlap of two directions that should be at right angles *)
largestOverlap[r_, g_] := Max[Abs[(r["Directions"][[#1]] . r["Directions"][[#2]]) & @@@ (List @@@ EdgeList[g])]];

(* ---------------- graphs ---------------- *)

VerificationTest[
 {VertexCount[#], EdgeCount[#]} & /@ {PentagonRingGraph["ddt", 3], PentagonRingGraph["tttt"], openChain["ddtddt"], openChain[""]},
 {{27, 36}, {12, 16}, {23, 29}, {5, 5}}, TestID -> "numbers of events and settings"]

VerificationTest[
 {IsomorphicGraphQ[PentagonRingGraph["ddtdtt"], PentagonRingGraph["dtdttd"]],
  IsomorphicGraphQ[PentagonRingGraph["ddtdtt"], PentagonRingGraph["ttdtdd"]],
  EdgeList[PentagonRingGraph["ddt", 3]] === EdgeList[PentagonRingGraph["ddtddtddt"]]},
 {True, True, True}, TestID -> "rotated and reversed words give the same ring"]

VerificationTest[PentagonRingGraph["dxt"], $Failed, {PentagonRingGraph::word}, TestID -> "a word with another letter is refused"]

(* ---------------- the three bounds ---------------- *)

VerificationTest[
 Values /@ (ExclusivityBounds /@ {CycleGraph[3], CycleGraph[5], CycleGraph[7]}),
 {{1, 1, 1}, {2, Sqrt[5], 5/2}, {3, 7 Cos[Pi/7]/(1 + Cos[Pi/7]), 7/2}},
 SameTest -> near[10^-6], TestID -> "bounds of odd cycles"]

VerificationTest[gap /@ twisted /@ {4, 5, 7, 8}, {0.5014, 0.7702, 0.6037, 1.0028},
 SameTest -> near[10^-4], TestID -> "gaps of rings of twists"]

VerificationTest[gap /@ direct /@ {4, 5, 6, 7, 9, 11}, {0, 0.2361, 0, 0.3177, 0.3601, 0.3863},
 SameTest -> near[10^-4], TestID -> "gaps of rings of direct joins"]

VerificationTest[Values[ExclusivityBounds["ddtddtddt"]], {12, 12.627522, 27/2},
 SameTest -> near[10^-5], TestID -> "bounds of the ddt ring of nine"]

VerificationTest[gap /@ {"ddddttttt", "ddtddtddt"}, {0.6697, 0.6275},
 SameTest -> near[10^-4], TestID -> "at nine pentagons another word has the larger gap"]

VerificationTest[
 Union[Flatten[{Table[ExclusivityBounds[twisted[n], "Classical"] == Floor[4 n/3], {n, 3, 12}],
    Table[ExclusivityBounds[direct[n], "Classical"] == Floor[3 n/2], {n, 3, 12}],
    Table[ExclusivityBounds[StringRepeat["ddt", k], "Classical"] == 4 k, {k, 1, 5}]}]],
 {True}, TestID -> "classical bounds of three families of rings"]

VerificationTest[
 (GluingAdvantage[#, 1]["Classical"] StringLength[#] == ExclusivityBounds[#, "Classical"]) & /@ {"ddtdtt", "dtt", "ddttt", "dddtdt", "tttdtdd"},
 {True, True, True, True, True}, TestID -> "two ways to the classical bound agree"]

VerificationTest[
 Values[KeyTake[ExclusivityBounds[openChain[#]], {"Classical", "Quantum"}]] & /@ {"d", "dd", "ddt", "ddtddt", "ttttt"},
 {{4, 4.}, {5, 5.1366009}, {7, 7.}, {11, 11.0387933}, {9, 9.261047}},
 SameTest -> near[10^-5], TestID -> "bounds of open chains"]

VerificationTest[ExclusivityBounds[#, "Exclusivity"] & /@ {CompleteGraph[4], WheelGraph[6]}, {1, 5/2},
 TestID -> "exclusivity bound of graphs with triangles"]

(* ---------------- long rings ---------------- *)

VerificationTest[
 Values[KeyTake[GluingAdvantage[#], {"Classical", "Quantum", "Advantage"}]] & /@ {"d", "t", "ddt", "ddtt", "dtt", "ddtdtt"},
 {{3/2, 1.5, 0}, {4/3, 1.3767177, 0.0433844}, {4/3, 1.4032309, 0.0698975}, {11/8, 1.4066076, 0.0316076},
  {4/3, 1.3936923, 0.0603589}, {4/3, 1.4012944, 0.0679611}},
 SameTest -> near[10^-6], TestID -> "gap per pentagon in long rings"]

VerificationTest[GluingAdvantage["t"]["Quantum"], Root[49 #^3 - 128 #^2 - 75 # + 218 &, 2],
 SameTest -> near[10^-6], TestID -> "the limit of long rings of twists is a root of a cubic"]

VerificationTest[
 Values[KeyTake[GluingAdvantage["ddt"], {"VisibilityThreshold", "EfficiencyThreshold"}]], {0.8266563, 0.9501881},
 SameTest -> near[10^-6], TestID -> "noise and loss that ddt tolerates"]

VerificationTest[GluingAdvantage["ddt", 6]["Advantage"], (25.255045 - 24)/18,
 SameTest -> near[10^-6], TestID -> "the ddt ring of eighteen"]

VerificationTest[
 With[{words = Flatten[Table[StringJoin /@ Tuples[{"d", "t"}, n], {n, 1, 5}]]},
  With[{gaps = (GluingAdvantage[#]["Advantage"] &) /@ words},
   {Max[gaps], Union[(Sort[Characters[#]] &) /@ Pick[words, (# > Max[gaps] - 10^-6 &) /@ gaps]]}]],
 {0.0698975, {{"d", "d", "t"}}}, SameTest -> (Abs[#1[[1]] - #2[[1]]] < 10^-6 && #1[[2]] === #2[[2]] &),
 TestID -> "ddt has the largest gap among words of up to five letters"]

VerificationTest[
 GluingAdvantage[#]["Quantum"] & /@ {"dtd", "tdd", "ddtddt"}, ConstantArray[GluingAdvantage["ddt"]["Quantum"], 3],
 SameTest -> near[10^-6], TestID -> "words of one class have the same limit"]

(* ---------------- three levels ---------------- *)

VerificationTest[
 With[{r = QutritRealization[CycleGraph[5]]}, {r["Value"], r["Probabilities"], largestOverlap[r, CycleGraph[5]]}],
 {Sqrt[5], ConstantArray[1/Sqrt[5], 5], 0}, SameTest -> near[10^-5], TestID -> "the pentagon on three levels"]

VerificationTest[
 With[{r = QutritRealization["ddtddtddt"]}, {r["Value"], largestOverlap[r, PentagonRingGraph["ddtddtddt"]], r["State"]}],
 {12.627522, 0, {0, 0, 1}}, SameTest -> near[10^-5], TestID -> "the ddt ring of nine on three levels"]

VerificationTest[FailureQ[QutritRealization["ttttt"]], True, TestID -> "the ring of five twists needs more levels"]

(* ---------------- known quantum bounds ---------------- *)

(* known Lovasz numbers: 4 for the Petersen graph, and the square root of the number of vertices
   for the pentagon and the Paley graph with 13 vertices, which are isomorphic to their complements *)
VerificationTest[ExclusivityBounds[#, "Quantum"] & /@ {PetersenGraph[5, 2], CycleGraph[5], CirculantGraph[13, {1, 3, 4}]}, {4, Sqrt[5], Sqrt[13]},
 SameTest -> near[10^-5], TestID -> "three known Lovasz numbers"]
