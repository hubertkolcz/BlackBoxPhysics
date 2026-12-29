If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* Classical copies of tables whose first rows are certain answers.
   Sender and receiver share one random draw, made before either of them
   sees its input. All probabilities are exact and every setting is compared.

   A row with certain answers has to come out right on every draw. With m
   different rows of this kind, each draw needs m symbols for them alone.
   With exactly m symbols any further row is a mixture of those rows, with
   the same weights at every setting. This rule gives the expected smallest
   number of symbols by hand, so the tests do not depend on an optimiser. *)

(* the code that sends the row itself, with one symbol for each row *)
literalCode[t_] := <|"Alphabet" -> Range[Length[t]], "Weights" -> {1},
   "Encoder" -> {Range[Length[t]]}, "Decoder" -> {t}|>;

(* Rows A and B answer 01 and 10 with certainty. Row C answers 1 with the
   chances p and q at the two settings. *)
abcTable[p_, q_] := Map[{1 - #, #} &, {{0, 1}, {1, 0}, {p, q}}, {2}];
abcTwoSymbols[p_] := <|"Alphabet" -> {"a", "b"}, "Weights" -> {1 - p, p},
   "Encoder" -> {{"a", "b", "a"}, {"a", "b", "b"}},
   "Decoder" -> ConstantArray[{{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}}, 2]|>;
abcPenalty[h_] := Map[{#, 1 - #} &, {{0, 1}, {1, 0}, {h, h}}, {2}];

(* The larger code comes first. A valid code gives an upper bound even when a
   smaller alphabet is enough. *)
runBounds[t_, small_, penalty_ : None, partitions_ : 0] :=
  ClassicalSimulationBounds[t, "PartitionLimit" -> partitions, "Penalty" -> penalty,
   "Candidates" -> <|"literal" -> literalCode[t], "shared" -> small|>];

(* the bounds meet at k, the larger code is valid, the smaller one is valid
   exactly when accept is True, and the returned code gives the whole table *)
boundsMeet[t_, r_, k_, accept_] := Module[{literal, shared, code, check},
   If[! AssociationQ[r], Return[False]];
   literal = r["Candidates"]["literal"];
   shared = r["Candidates"]["shared"];
   code = r["Construction"];
   check = ClassicalSimulationCertificateQ[t, code, "Report"];
   TrueQ[Lookup[r, {"Lower", "Upper", "Minimum"}] === {k, k, k} &&
     literal["Valid"] && literal["Capacity"] === Length[t] && literal["Used"] === Length[t] &&
     shared["Valid"] === accept && Length[code["Alphabet"]] === k &&
     check["Valid"] && check["Checked"] === (Times @@ Dimensions[t]) &&
     ClassicalSimulationCertificateQ[t, code] &&
     AllTrue[Flatten[PrepareMeasureBehavior[code] - t], RootReduce[#] === 0 &]]];

(* The penalty counts wrong answers. Rows A and B cost nothing. Row C costs
   p + q against the answers 00 or 2 - p - q against 11. With two symbols the
   smallest penalty is one in both cases. *)
abcNeeds[p_, q_, k_, h_] := Module[{t = abcTable[p, q]},
   boundsMeet[t, runBounds[t, abcTwoSymbols[p], abcPenalty[h]], k, k === 2]];

VerificationTest[abcNeeds[1/3, 2/3, 2, 0], True,
 TestID -> "a third row between the two certain rows needs two symbols"]

VerificationTest[abcNeeds[1/3, 1/3, 3, 0], True,
 TestID -> "a third row with too few ones needs three symbols"]

VerificationTest[abcNeeds[2/3, 2/3, 3, 1], True,
 TestID -> "a third row with too many ones needs three symbols"]

VerificationTest[{abcNeeds[0, 1, 2, 0], abcNeeds[1, 0, 2, 1]}, {True, True},
 TestID -> "a third row equal to a certain row needs two symbols"]

VerificationTest[{abcNeeds[0, 0, 3, 0], abcNeeds[1, 1, 3, 1]}, {True, True},
 TestID -> "a third certain row needs three symbols"]

VerificationTest[
 {abcNeeds[1/3, 2/3 - 1/10^18, 3, 0], abcNeeds[1/3, 2/3 + 1/10^18, 3, 1]}, {True, True},
 TestID -> "a change in the eighteenth decimal place needs a third symbol"]

VerificationTest[
 AllTrue[{2/29, 13/31, 89/97, Sqrt[2]/2, (Sqrt[5] - 1)/2}, abcNeeds[#, 1 - #, 2, 0] &], True,
 TestID -> "rational and algebraic mixtures need two symbols"]

VerificationTest[{abcNeeds[4/37, 12/29, 3, 0], abcNeeds[8/11, 19/41, 3, 1]}, {True, True},
 TestID -> "rows away from the mixtures need three symbols"]

(* The next tests read the result for the given penalty itself: the smallest
   penalty with k symbols, the penalty of the table, and whether k symbols are
   excluded. The function may still find the minimum in another way when the
   given penalty decides nothing. *)
penaltyResult[t_, small_, penalty_, k_] :=
  Lookup[runBounds[t, small, penalty, 100000]["Evidence"][k]["SuppliedTest"], {"ClassicalFloor", "Target", "Excluded"}];

VerificationTest[
 Table[penaltyResult[abcTable[p, p], abcTwoSymbols[p], abcPenalty[h], 2], {p, {1/3, 2/3}}, {h, {0, 1}}],
 {{{1, 2/3, True}, {1, 4/3, False}}, {{1, 4/3, False}, {1, 2/3, True}}},
 TestID -> "each penalty excludes two symbols on one side only"]

VerificationTest[
 Table[penaltyResult[abcTable[7/19, 12/19], abcTwoSymbols[7/19], abcPenalty[h], 2], {h, {0, 1}}],
 {{1, 1, False}, {1, 1, False}}, TestID -> "a mixture is excluded by neither penalty"]

VerificationTest[
 penaltyResult[abcTable[1/3, 1/3], abcTwoSymbols[1/3], abcPenalty[0]/6, 2],
 {1/6, 1/9, True}, TestID -> "a scaled penalty scales both numbers"]

(* Rows C and D choose between the two certain rows independently. The four
   weights are the chances of the four pairs of choices. *)
VerificationTest[
 Module[{p = 2/7, q = 11/13, t, code},
  t = Append[abcTable[p, 1 - p], Last[abcTable[q, 1 - q]]];
  code = <|"Alphabet" -> {1, 2}, "Weights" -> {(1 - p) (1 - q), (1 - p) q, p (1 - q), p q},
    "Encoder" -> {{1, 2, 1, 1}, {1, 2, 1, 2}, {1, 2, 2, 1}, {1, 2, 2, 2}},
    "Decoder" -> ConstantArray[Take[t, 2], 4]|>;
  boundsMeet[t, runBounds[t, code], 2, True]],
 True, TestID -> "two mixtures with independent draws need two symbols"]

VerificationTest[
 Table[Module[{t = abcTable[1/7, 2/5][[All, {j}]], p, code},
   p = If[j == 1, 1/7, 3/5];
   code = Append[abcTwoSymbols[p], "Decoder" -> ConstantArray[Take[t, 2], 2]];
   boundsMeet[t, runBounds[t, code], 2, True]], {j, 2}],
 {True, True}, TestID -> "two symbols are enough for one setting alone"]

VerificationTest[
 Module[{t, small},
  t = abcTable[2/11, 3/7];
  t[[2]] = t[[1]];
  small = <|"Alphabet" -> {1, 2}, "Weights" -> {1}, "Encoder" -> {{1, 1, 2}}, "Decoder" -> {t[[{1, 3}]]}|>;
  boundsMeet[t, runBounds[t, small], 2, True]],
 True, TestID -> "a repeated row needs no symbol of its own"]

(* The first row is almost 01. On a rare draw it answers 00 instead, and then
   the third row can share its symbol. Rounding the first row to a certain
   answer would wrongly give three symbols. *)
VerificationTest[
 Module[{eps = 1/10^18, t, code},
  t = Map[{1 - #, #} &, {{0, 1 - eps}, {1, 0}, {1 - eps, 0}}, {2}];
  code = <|"Alphabet" -> {1, 2}, "Weights" -> {1 - eps, eps}, "Encoder" -> {{1, 2, 2}, {1, 2, 1}},
    "Decoder" -> {{{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}}, {{{1, 0}, {1, 0}}, {{0, 1}, {1, 0}}}}|>;
  boundsMeet[t, runBounds[t, code, abcPenalty[0]], 2, True]],
 True, TestID -> "an almost certain row can share a symbol"]

(* ---------------- three possible answers ---------------- *)

(* Mixtures of three constant answers are exactly the rows that do not depend
   on the setting. The fourth row moves the probability d from answer 3 to
   answer 1 at the second setting. *)
constantRows[settings_] := Table[ConstantArray[UnitVector[3, i], settings], {i, 3}];
fourRows[p_, d_] := Append[constantRows[2], {p, p + {d, 0, -d}}];
threeSymbols[p_, settings_] := <|"Alphabet" -> Range[3], "Weights" -> p,
   "Encoder" -> Table[{1, 2, 3, i}, {i, 3}], "Decoder" -> ConstantArray[constantRows[settings], 3]|>;

(* Each certain row pays one for a wrong answer. If three symbols keep those
   rows right, row four gets a constant answer and pays one. Changing another
   row costs at least one there. For h = 0 row four pays one, less the chance
   of answer 1 at the first setting, plus that chance at the second setting.
   For h = 1 the settings change places. *)
fourRowPenalty[h_] := Append[1 - constantRows[2], RotateLeft[{{0, 1, 1}, {1, 0, 0}}, h]];

VerificationTest[
 Table[Module[{p = {1/7, 2/7, 4/7}, t},
   t = Append[constantRows[m], ConstantArray[p, m]];
   boundsMeet[t, runBounds[t, threeSymbols[p, m], Append[1 - constantRows[m], ConstantArray[0, {m, 3}]]], 3, True]],
  {m, {1, 2, 5}}],
 {True, True, True}, TestID -> "three answers at one, two and five settings"]

VerificationTest[
 Table[Module[{p = {2/7, 1/7, 4/7}, t},
   t = fourRows[p, d];
   boundsMeet[t, runBounds[t, threeSymbols[p, 2], fourRowPenalty[Boole[d > 0]]], If[d == 0, 3, 4], d == 0]],
  {d, {-1/10^18, 0, 1/10^18}}],
 {True, True, True}, TestID -> "three answers with a tiny change need a fourth symbol"]

VerificationTest[
 Table[With[{p = {1/3, 1/3, 1/3}}, penaltyResult[fourRows[p, d], threeSymbols[p, 2], fourRowPenalty[h], 3]],
  {d, {-1/5, 0, 1/5}}, {h, {0, 1}}],
 {{{1, 4/5, True}, {1, 6/5, False}}, {{1, 1, False}, {1, 1, False}}, {{1, 6/5, False}, {1, 4/5, True}}},
 TestID -> "three answers with both penalties"]

(* Two more certain rows need two more symbols, because all five different rows
   have to be available on the same draw. *)
VerificationTest[
 Module[{t, r},
  t = Join[constantRows[2], {{{1, 0, 0}, {0, 1, 0}}, {{0, 1, 0}, {1, 0, 0}}}];
  r = ClassicalSimulationBounds[t, "PartitionLimit" -> 0, "Penalty" -> 1 - t,
    "Candidates" -> <|"literal" -> literalCode[t]|>];
  {r["Minimum"], r["Candidates"]["literal"]["Valid"], ClassicalSimulationCertificateQ[t, r["Construction"]]}],
 {5, True, True}, TestID -> "five different certain rows need five symbols"]
