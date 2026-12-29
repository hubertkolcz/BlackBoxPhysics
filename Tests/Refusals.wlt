If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* Answers that must be right or refused, and wrong option values. No answer that breaks its own promise may come back
   without a word, and the good cases next to it must still work. *)

(* ---------------- directions on three levels ---------------- *)

(* The promise of QutritRealization, tested without the package: real unit vectors, right angles for exclusive events,
   the squares of the third entries as probabilities, and their sum equal to the given number. *)
rightQ[r_, g_, sum_] := AssociationQ[r] && With[{d = r["Directions"], v = VertexList[g]},
   MatrixQ[d, Function[x, NumericQ[x] && Im[x] == 0]] && Dimensions[d] === {Length[v], 3} &&
    AllTrue[d, Abs[# . # - 1] < 2 10^-4 &] &&
    AllTrue[List @@@ EdgeList[g], Abs[d[[First[FirstPosition[v, #[[1]]]]]] . d[[First[FirstPosition[v, #[[2]]]]]]] < 2 10^-4 &] &&
    Max[Abs[r["Probabilities"] - d[[All, 3]]^2]] < 10^-10 && Abs[r["Value"] - sum] < 10^-3 && Abs[Total[d[[All, 3]]^2] - sum] < 10^-3];
graph[pairs_] := Graph[UndirectedEdge @@@ pairs];

(* A triangle 1, 2, 3 with two more events at every corner. A corner and one of its two events have a sum of at most 1,
   so all nine events have at most the sum 6, and 6 needs the chance 0 for the corners and 1 for the other six. These six then
   point along the state. The corners would have to be at right angles to the state and to each other. These
   are four directions at right angles, and three levels have only three. *)
triangle = graph[{{1, 2}, {2, 3}, {1, 3}, {1, 4}, {1, 5}, {2, 6}, {2, 7}, {3, 8}, {3, 9}}];
VerificationTest[ExclusivityBounds[triangle, "Quantum"], 6, SameTest -> (Abs[#1 - #2] < 10^-5 &), TestID -> "a triangle with six more events has the bound 6"]
VerificationTest[QutritRealization[triangle], _Failure, SameTest -> MatchQ, TestID -> "no directions for a triangle with six more events"]

(* Graphs whose optimum gives some events the chance 0. An answer is right or it is refused. The sums: every second
   event of a path from its end, the leaves of a star, and one corner of a triangle with the leaf of another corner can
   have the chance 1. *)
VerificationTest[
 MapThread[With[{r = Quiet[QutritRealization[#1]]}, FailureQ[r] || rightQ[r, #1, #2]] &,
  {{PathGraph[Range[3]], PathGraph[Range[5]], StarGraph[4], StarGraph[7], graph[{{1, 2}, {2, 3}, {1, 3}, {3, 4}}]}, {2, 3, 3, 6, 2}}],
 ConstantArray[True, 5], TestID -> "events with the chance 0: right directions or a refusal"]
VerificationTest[
 Map[With[{g = PentagonRingGraph[#]}, With[{r = Quiet[QutritRealization[g]]}, FailureQ[r] || rightQ[r, g, Quiet[ExclusivityBounds[g, "Quantum"]]]]] &,
  {"dddd", "dddt", "ddttt", "dtttt", "dddddt", "dddtdt", "ttttttt"}],
 ConstantArray[True, 7], TestID -> "rings of four to seven pentagons: right directions or a refusal"]

(* These must not be refused. An odd cycle of n events has the bound n Cos[Pi/n]/(1 + Cos[Pi/n]) and needs three levels. *)
VerificationTest[
 Table[rightQ[QutritRealization[CycleGraph[n]], CycleGraph[n], n Cos[Pi/n]/(1 + Cos[Pi/n])], {n, {5, 7, 9}}],
 {True, True, True}, TestID -> "odd cycles have directions"]
VerificationTest[rightQ[QutritRealization["ddtddtddt"], PentagonRingGraph["ddtddtddt"], 12.627522], True, TestID -> "the ddt ring of nine has directions"]

(* ---------------- the search for the smallest alphabet ---------------- *)

(* Four different states with one setting: at least two symbols, at most four. With the limit 3 nothing is searched. *)
four = Table[{{1 - i/5, i/5}}, {i, 4}];
VerificationTest[
 Lookup[SmallestAlphabet[four, StateLimit -> 3], {"Lower", "Upper", "Status"}], {2, 4, "StateLimit"},
 TestID -> "SmallestAlphabet: the name of an option written as a symbol"]
VerificationTest[SmallestAlphabet[four, StateLimit -> 3]["Construction"], SmallestAlphabet[four, "StateLimit" -> 3]["Construction"],
 TestID -> "SmallestAlphabet: a symbol and a string name the same option"]
VerificationTest[
 {FailureQ[SmallestAlphabet[four, Time -> 3]], StringStartsQ[SmallestAlphabet[four, TimeLimit -> -1]["Message"], "TimeLimit should be"]},
 {True, True}, TestID -> "SmallestAlphabet: an unknown symbol, and a wrong value under a known one"]

(* Three states with three certain answers in both settings. With two symbols two states share one, and one of them gets a
   wrong answer in each setting. So every such code pays at least 2 for the answers that never occur, and the table pays 0. The
   floor in the answer only has to lie between them. *)
apart = {{{1, 0, 0}, {1, 0, 0}}, {{0, 1, 0}, {0, 1, 0}}, {{0, 0, 1}, {0, 0, 1}}};
VerificationTest[
 With[{r = SmallestAlphabet[apart]}, With[{e = r["LowerEvidence"]}, {r["Minimum"], e["Symbols"], e["Target"], 0 < e["ClassicalFloor"] <= 2}]],
 {3, 2, 0, True}, TestID -> "SmallestAlphabet: the floor is a number that every smaller code pays at least"]

(* The third state is the mixture 2/3 of the first and 1/3 of the second. In a code with two symbols it sends the symbol of
   the first state with the total weight 2/3, and that is no multiple of 1/10^12. *)
VerificationTest[
 With[{c = SmallestAlphabet[{{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}, {{2/3, 1/3}, {1/3, 2/3}}}, "Tickets" -> 10^12]["Construction"]},
  {Length[c["Alphabet"]], Total[Pick[c["Weights"], c["Encoder"][[All, 3]] - c["Encoder"][[All, 1]], 0]]}],
 {2, 2/3}, TestID -> "SmallestAlphabet: a weight that is no multiple of 1/Tickets"]
