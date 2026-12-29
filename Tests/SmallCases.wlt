If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* Cases small enough to list completely. Each test calculates its number a second
   time with a few lines of its own that call nothing from the package, and then
   compares it with the package. *)

(* ---------------- copies with one, two and three symbols ---------------- *)

(* Three states A, B and C, two settings, answers 0 and 1. A row holds the chances
   of the answer 1 at the two settings. *)
between = {{0, 1}, {1, 0}, {1/3, 2/3}};
outside = {{0, 1}, {1, 0}, {1/3, 1/3}};
wanted = {{0, 1}, {1, 0}, {0, 0}}; (* the penalty counts answers that differ from these *)
bothAnswers[rows_] := Map[{1 - #, #} &, rows, {2}];

disagreement[rows_] := Total[Flatten[Abs[rows - wanted]]];
(* all k^3 senders with all 4^k receivers *)
penalties[k_] := Flatten[Table[disagreement[replies[[send]]],
    {send, Tuples[Range[k], 3]}, {replies, Tuples[Tuples[{0, 1}, 2], k]}]];

VerificationTest[
 {Length[penalties[#]], Min[penalties[#]]} & /@ Range[3],
 {{4, 2}, {128, 1}, {1728, 0}}, TestID -> "all senders and receivers of three states are listed"]

VerificationTest[
 Table[Module[{evidence, own},
   evidence = ClassicalSimulationBounds[bothAnswers[rows], "Penalty" -> bothAnswers[1 - wanted]]["Evidence"];
   own = disagreement[rows];
   Table[Lookup[evidence[k]["SuppliedTest"], {"ClassicalFloor", "Target", "Excluded"}] ===
     {Min[penalties[k]], own, own < Min[penalties[k]]}, {k, 3}]], {rows, {between, outside}}],
 ConstantArray[True, {2, 3}], TestID -> "the package finds the same smallest penalties"]

VerificationTest[
 {ClassicalSimulationBounds[bothAnswers[between]]["Minimum"], ClassicalSimulationBounds[bothAnswers[outside]]["Minimum"]},
 {2, 3}, TestID -> "the package finds two and three symbols"]

(* A strategy is a list of draws {weight, symbols of A, B and C, answers for each
   symbol}. Its mean is worked out here and by the package. *)
meanOf[draws_] := Total[#1 #3[[#2]] & @@@ draws];
asCode[draws_] := <|"Alphabet" -> Range[Length[draws[[1, 3]]]], "Weights" -> draws[[All, 1]],
   "Encoder" -> draws[[All, 2]], "Decoder" -> bothAnswers /@ draws[[All, 3]]|>;
strategies = <|
   "two symbols" -> {{2/3, {1, 2, 1}, {{0, 1}, {1, 0}}}, {1/3, {1, 2, 2}, {{0, 1}, {1, 0}}}},
   "three symbols, one too many" -> {{2/3, {1, 2, 3}, {{0, 1}, {1, 0}, {0, 1}}}, {1/3, {1, 2, 3}, {{0, 1}, {1, 0}, {1, 0}}}},
   "three symbols" -> {{2/3, {1, 2, 3}, {{0, 1}, {1, 0}, {0, 0}}}, {1/3, {1, 2, 3}, {{0, 1}, {1, 0}, {1, 1}}}},
   "four symbols, one too many" -> {{2/3, {1, 2, 3}, {{0, 1}, {1, 0}, {0, 0}, {1, 1}}}, {1/3, {1, 2, 4}, {{0, 1}, {1, 0}, {0, 0}, {1, 1}}}}|>;

VerificationTest[
 Values[meanOf /@ strategies], {between, between, outside, outside}, TestID -> "four strategies worked out by hand"]

VerificationTest[
 Table[With[{code = asCode[draws], t = bothAnswers[meanOf[draws]]},
   {PrepareMeasureBehavior[code] === t, ClassicalSimulationCertificateQ[t, code]}], {draws, Values[strategies]}],
 ConstantArray[True, {4, 2}], TestID -> "the package evaluates the four strategies alike"]

(* ---------------- bounds of small graphs ---------------- *)

(* the largest set of events without an exclusive pair, from a list of all subsets *)
largestList[g_] := Module[{n = VertexCount[g], pairs = List @@@ EdgeList[IndexGraph[g]]},
   Max[Total /@ Select[Tuples[{0, 1}, n], Function[a, NoneTrue[pairs, a[[#[[1]]]] + a[[#[[2]]]] == 2 &]]]]];

VerificationTest[
 Module[{graphs = Join[CycleGraph /@ Range[3, 9], PentagonRingGraph /@ {"ddd", "ddt", "dtt", "ttt"},
     (PentagonRingGraph[#, "Closed" -> False] &) /@ {"", "d", "t", "dt"}, {PathGraph[Range[6]], WheelGraph[6], PetersenGraph[5, 2]}]},
  Select[graphs, ExclusivityBounds[#, "Classical"] =!= largestList[#] &]],
 {}, TestID -> "classical bounds agree with a list of all subsets"]

(* In a cycle of more than three events only neighbours are exclusive. The weight
   1/2 on every event is allowed, and the sum over the edges shows that no more
   than n/2 is possible. *)
VerificationTest[
 Table[ExclusivityBounds[CycleGraph[n], "Exclusivity"] == n/2, {n, 4, 10}],
 ConstantArray[True, 7], TestID -> "exclusivity bounds of cycles"]

VerificationTest[
 Max[Table[Abs[ExclusivityBounds[CycleGraph[n], "Quantum"] - If[EvenQ[n], n/2, n Cos[Pi/n]/(1 + Cos[Pi/n])]], {n, 4, 10}]] < 10^-5,
 True, TestID -> "quantum bounds of cycles agree with the closed formula"]

(* ---------------- classes of words ---------------- *)

(* Two words are in one class when repeating them for ever gives the same pattern
   up to a shift and the reading direction. Compare the patterns of 24 letters. *)
sameRing[a_, b_] := With[{long = Characters[StringRepeat[#, 24/StringLength[#]]] &},
   MemberQ[Join[NestList[RotateLeft, long[b], 23], NestList[RotateLeft, Reverse[long[b]], 23]], long[a]]];

VerificationTest[
 With[{same = Gather[Flatten[Table[StringJoin /@ Tuples[{"d", "t"}, n], {n, 4}]], sameRing]},
  {Length[same], Select[same, Function[c, With[{r = GluingAdvantage /@ c},
      Length[Union[Lookup[r, "Classical"]]] > 1 || Max[Lookup[r, "Quantum"]] - Min[Lookup[r, "Quantum"]] > 10^-6]]]}],
 {8, {}}, TestID -> "all words of one class have the same bounds per pentagon"]
