If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* A second way to the results of ClassicalSimulationBounds. The code below
   lists every sender and every receiver that use k symbols, also those that
   leave a symbol unused, and takes the smallest penalty by direct search.
   It uses only the table and the penalty, nothing from the package. *)

(* every table of certain answers that k symbols can give *)
allStrategies[{n_, m_, o_}, k_] := Module[{senders, receivers},
   senders = Tuples[Range[k], n];
   receivers = Tuples[Tuples[Range[o], m], k];
   Flatten[Table[receiver[[sender]], {sender, senders}, {receiver, receivers}], 1]];

smallestPenalty[penalty_, k_] := Module[{n, m, o, all},
   {n, m, o} = Dimensions[penalty];
   all = allStrategies[{n, m, o}, k];
   If[Length[all] =!= k^n o^(k m), Return[$Failed]];
   Min[Table[Total[Flatten[Table[penalty[[i, j, r[[i, j]]]], {i, n}, {j, m}]]], {r, all}]]];

(* Rebuild every probability of the returned code by summing over the draws and
   symbols. Then ask the two public checks for the same answer. *)
codeGivesTable[t_, r_] := Module[{a, w, e, d, n, m, o, code, check, rebuilt},
   If[! AssociationQ[r] || ! AssociationQ[r["Construction"]], Return[False]];
   code = r["Construction"];
   {a, w, e, d} = Lookup[code, {"Alphabet", "Weights", "Encoder", "Decoder"}];
   {n, m, o} = Dimensions[t];
   If[Length[a] > r["Upper"] || ! DuplicateFreeQ[a] ||
     Dimensions[e] =!= {Length[w], n} || Dimensions[d] =!= {Length[w], Length[a], m, o} ||
     ! FreeQ[{w, d}, _Real] || ! TrueQ[Min[w] >= 0 && Total[w] == 1 && Min[d] >= 0] ||
     ! AllTrue[Flatten[d, 2], TrueQ[Total[#] == 1] &] ||
     ! AllTrue[Flatten[e], MemberQ[a, #] &], Return[False]];
   rebuilt = Table[Total[Flatten[Table[
        If[e[[i, x]] === a[[s]], w[[i]] d[[i, s, y, b]], 0], {i, Length[w]}, {s, Length[a]}]]],
     {x, n}, {y, m}, {b, o}];
   check = ClassicalSimulationCertificateQ[t, code, "Report"];
   TrueQ[check["Valid"] && check["Checked"] == n m o && ClassicalSimulationCertificateQ[t, code] &&
     AllTrue[Flatten[{rebuilt - t, PrepareMeasureBehavior[code] - t}], RootReduce[#] === 0 &]]];

(* the package and the direct search agree for every number of symbols *)
searchAgrees[t_, penalty_, limit_ : 100000] := Module[{r, own, checks},
   r = ClassicalSimulationBounds[t, "Penalty" -> penalty, "PartitionLimit" -> limit];
   If[! AssociationQ[r] || ! AssociationQ[r["Evidence"]], Return[False]];
   own = Flatten[t] . Flatten[penalty];
   checks = Table[With[{q = r["Evidence"][k]["SuppliedTest"], low = smallestPenalty[penalty, k]},
      AssociationQ[q] && FreeQ[{q["ClassicalFloor"], q["Target"]}, _Real] &&
       RootReduce[q["ClassicalFloor"] - low] === 0 && RootReduce[q["Target"] - own] === 0 &&
       q["Excluded"] === TrueQ[own < low]], {k, Length[t]}];
   TrueQ[And @@ checks && codeGivesTable[t, r]]];

twoSymbolTable = {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}, {{2/3, 1/3}, {1/3, 2/3}}};
threeSymbolTable = ReplacePart[twoSymbolTable, {3, 2} -> {2/3, 1/3}];
wrongAnswers = {{{0, 1}, {1, 0}}, {{1, 0}, {0, 1}}, {{0, 1}, {0, 1}}};

VerificationTest[searchAgrees[twoSymbolTable, wrongAnswers], True,
 TestID -> "a table with exactly the smallest penalty"]

VerificationTest[searchAgrees[threeSymbolTable, wrongAnswers], True,
 TestID -> "a table below the smallest penalty of two symbols"]

VerificationTest[
 searchAgrees[twoSymbolTable, {{{-2, 3/2}, {1/3, -1}}, {{1, 0}, {-2, 3}}, {{0, 0}, {1/7, -1/7}}}],
 True, TestID -> "a penalty with negative and zero entries"]

VerificationTest[searchAgrees[threeSymbolTable, ConstantArray[0, {3, 2, 2}]], True,
 TestID -> "a zero penalty excludes nothing"]

VerificationTest[
 searchAgrees[twoSymbolTable, {{{3, 3}, {-1, -1}}, {{0, 0}, {-4, -4}}, {{2, 2}, {1/3, 1/3}}}],
 True, TestID -> "a penalty that does not depend on the answer"]

VerificationTest[
 searchAgrees[ConstantArray[1, {3, 2, 1}], {{{1}, {-5}}, {{0}, {2}}, {{3/2}, {0}}}],
 True, TestID -> "only one possible answer"]

VerificationTest[
 searchAgrees[{{{1/3, 0, 2/3}, {0, 1/2, 1/2}}}, {{{-2, 0, 3}, {1, -2, 3}}}],
 True, TestID -> "one row with three answers"]

VerificationTest[
 searchAgrees[{{{1, 0}, {0, 1}, {1/2, 1/2}}, {{0, 1}, {1, 0}, {1/3, 2/3}}},
  {{{0, 2}, {-1, 4}, {3, -1}}, {{2, 0}, {4, -1}, {1, 0}}}],
 True, TestID -> "two rows with three settings"]

VerificationTest[
 searchAgrees[{{{1, 0, 0, 0}}, {{0, 1, 0, 0}}, {{0, 0, 0, 1}}},
  {{{-2, 1, 0, 4}}, {{0, -1, 0, 3}}, {{0, 1, 0, -1}}}],
 True, TestID -> "one setting with an answer that never occurs"]

VerificationTest[
 searchAgrees[{{{1/Sqrt[2], 1 - 1/Sqrt[2]}}, {{1/2, 1/2}}}, {{{-Sqrt[2], 1}}, {{1, -1/2}}}, Infinity],
 True, TestID -> "algebraic probabilities and penalties"]

(* The search over all pairs of strategies with certain answers finds a pair
   with this table as its mean. The rows differ, so one symbol is not enough.
   The package gets no hint. *)
VerificationTest[
 Module[{t = {{{0, 1/2, 1/2}}, {{1/2, 0, 1/2}}, {{1/2, 1/2, 0}}}, certain, r},
  certain = DeleteDuplicates[Map[UnitVector[3, #] &, allStrategies[{3, 1, 3}, 2], {3}]];
  r = ClassicalSimulationBounds[t, "PartitionLimit" -> 100000];
  {DuplicateFreeQ[t], AnyTrue[certain, MemberQ[certain, 2 t - #] &], r["Minimum"], codeGivesTable[t, r]}],
 {True, True, 2, True}, TestID -> "three different rows from two draws of two symbols"]

(* A table of the same shape with three different certain rows needs three
   symbols, because every draw has to give all three rows. *)
VerificationTest[
 Module[{t = List /@ IdentityMatrix[3], r},
  r = ClassicalSimulationBounds[t, "PartitionLimit" -> 100000];
  {MemberQ[allStrategies[{3, 1, 3}, 2], {{1}, {2}, {3}}], MemberQ[allStrategies[{3, 1, 3}, 3], {{1}, {2}, {3}}],
   r["Minimum"], codeGivesTable[t, r]}],
 {False, True, 3, True}, TestID -> "three certain rows of the same shape need three symbols"]

VerificationTest[
 With[{r = ClassicalSimulationBounds[threeSymbolTable, "PartitionLimit" -> 0]},
  {r["Lower"], r["Upper"], MissingQ[r["Minimum"]], codeGivesTable[threeSymbolTable, r]}],
 {2, 3, True, True}, TestID -> "without a search the bounds stay apart and the code is valid"]

(* A penalty that ignores one entry cannot tell the two tables apart. The check
   of a code compares every entry and finds the difference. *)
VerificationTest[
 Module[{penalty = ReplacePart[wrongAnswers, {3, 2} -> {0, 0}], r},
  r = ClassicalSimulationBounds[twoSymbolTable, "Penalty" -> penalty, "PartitionLimit" -> 100000];
  {Flatten[penalty] . Flatten[threeSymbolTable - twoSymbolTable], codeGivesTable[twoSymbolTable, r],
   ClassicalSimulationCertificateQ[threeSymbolTable, r["Construction"], "Report"]["FirstMismatch"]}],
 {0, True, {3, 2, 1}}, TestID -> "tables with the same penalty are still told apart"]
