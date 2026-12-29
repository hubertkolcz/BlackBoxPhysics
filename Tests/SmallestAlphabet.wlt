If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* SmallestAlphabet looks for the smallest number of symbols of a classical copy. The
   tables here are so small that this number can be found by hand with four rules.
   1. Two states with different rows need two symbols.
   2. A row with certain answers has to come out right on every draw. So m different rows
      of this kind need m symbols. With exactly m symbols every further row is a mixture
      of them, with the same weights at every setting.
   3. With one setting the sender can draw the answer and send it. As many symbols as
      there are answers are enough.
   4. States with equal rows can use the same symbol. *)

(* A row lists the chance of the answer 1 at every setting. The table needs both answers. *)
bothAnswers[rows_] := Map[{1 - #, #} &, rows, {2}];

(* ---------------- checks that use nothing from the package ---------------- *)

(* the table of a code: a sum over the draws *)
tableOf[code_] := Module[{a, w, e, d}, {a, w, e, d} = Lookup[code, {"Alphabet", "Weights", "Encoder", "Decoder"}];
   Table[Sum[w[[i]] d[[i, First[FirstPosition[a, e[[i, x]]]], y, b]], {i, Length[w]}],
    {x, Length[First[e]]}, {y, Dimensions[d][[3]]}, {b, Dimensions[d][[4]]}]];
codeOK[t_, code_] := FreeQ[code, _Real] && Min[code["Weights"]] >= 0 && RootReduce[Total[code["Weights"]]] === 1 &&
   AllTrue[Flatten[tableOf[code] - t], RootReduce[#] === 0 &];

(* The least cost with k symbols. Try every sender. The best receiver then takes the cheapest
   answer for every symbol and setting. *)
leastCost[costs_, k_] := Min[Table[
    Sum[Min[Total[costs[[Flatten[Position[sender, s]], y]]]], {s, Union[sender]}, {y, Dimensions[costs][[2]]}],
    {sender, Tuples[Range[k], Length[costs]]}]];
(* The table pays less than every code with one symbol less than the lower bound. *)
proofOK[t_, r_] := r["Lower"] === 1 || With[{e = r["LowerEvidence"]},
    e["Symbols"] === r["Lower"] - 1 && FreeQ[e["Penalty"], _Real] &&
     RootReduce[leastCost[e["Penalty"], e["Symbols"]] - Total[Flatten[e["Penalty"] t]]] > 0];

(* both bounds, the length of the alphabet, the status, the code and the proof *)
result[t_, options___] := With[{r = SmallestAlphabet[t, options]},
   {r["Lower"], r["Minimum"], r["Upper"], Length[r["Construction"]["Alphabet"]], r["Status"], codeOK[t, r["Construction"]], proofOK[t, r]}];
proved[k_] := {k, k, k, k, "Proved", True, True};

(* ---------------- tables with a known smallest number ---------------- *)

(* the third row is a mixture of the two certain rows when its chances have the sum 1 *)
VerificationTest[
 result[bothAnswers[{{0, 1}, {1, 0}, #}]] & /@ {{1/3, 2/3}, {2/7, 5/7}, {0, 1}},
 ConstantArray[proved[2], 3], TestID -> "a mixture of two certain rows needs two symbols"]

VerificationTest[
 result[bothAnswers[{{0, 1}, {1, 0}, #}]] & /@ {{1/3, 1/3}, {2/3, 2/3}, {0, 0}},
 ConstantArray[proved[3], 3], TestID -> "a row that is no mixture needs a third symbol"]

(* The mixtures of 01, 10 and 00 have two chances with a sum of at most 1. *)
VerificationTest[
 result[bothAnswers[{{0, 1}, {1, 0}, {0, 0}, #}]] & /@ {{1/3, 1/3}, {2/3, 2/3}},
 {proved[3], proved[4]}, TestID -> "a fourth row inside and outside the triangle of three certain rows"]

VerificationTest[result[bothAnswers[{{1/6}, {1/3}, {1/2}, {2/3}, {5/6}}]], proved[2],
 TestID -> "five states with one setting and two answers need two symbols"]

(* two draws of equal weight: answers 2, 1, 1 and answers 3, 3, 2 *)
VerificationTest[result[{{{0, 1/2, 1/2}}, {{1/2, 0, 1/2}}, {{1/2, 1/2, 0}}}], proved[2],
 TestID -> "three states with one setting and three answers need two symbols"]

VerificationTest[result[List /@ IdentityMatrix[4]], proved[4], TestID -> "four states that are told apart need four symbols"]

VerificationTest[
 {result[bothAnswers[ConstantArray[{1/3, 2/3}, 3]]],
  result[{{{(Sqrt[6] + Sqrt[2])^2/16, (Sqrt[6] - Sqrt[2])^2/16}}, {{(2 + Sqrt[3])/4, (2 - Sqrt[3])/4}}}]},
 {proved[1], proved[1]}, TestID -> "equal rows need one symbol, also when they are written differently"]

VerificationTest[
 result[bothAnswers[{{0, 1}, {1, 0}, {1/3, 1/3}, {0, 1}, {1/3, 1/3}}]], proved[3],
 TestID -> "a repeated state needs no symbol of its own"]

(* Four directions of a qubit and two settings between them. The chances have the square root
   of 2. The number 3 follows from the two checks above: the code and the costs. *)
VerificationTest[
 result[PrepareMeasureBehavior[Table[{Cos[a], Sin[a]}, {a, 0, 3 Pi/4, Pi/4}],
   Table[{{Cos[a], Sin[a]}, {-Sin[a], Cos[a]}}, {a, {Pi/8, 3 Pi/8}}]]],
 proved[3], TestID -> "four states of a qubit need three symbols"]

VerificationTest[
 Table[ClassicalSimulationBounds[bothAnswers[rows]]["Minimum"] === SmallestAlphabet[bothAnswers[rows]]["Minimum"],
  {rows, {{{0, 1}, {1, 0}, {1/3, 2/3}}, {{0, 1}, {1, 0}, {1/3, 1/3}}, {{1/2, 1/2}, {1, 0}, {0, 1}}}}],
 {True, True, True}, TestID -> "ClassicalSimulationBounds finds the same numbers"]

(* Rule 2 gives 2 here as well: the third row is a mixture with the weights Sqrt[2]/2 and
   1 - Sqrt[2]/2. The search may miss a code with irrational weights. The bounds have to hold
   all the same, and the code by hand shows that the number is 2. *)
VerificationTest[
 Module[{w = Sqrt[2]/2, t, r},
  t = bothAnswers[{{0, 1}, {1, 0}, {w, 1 - w}}]; r = SmallestAlphabet[t];
  {r["Lower"], 2 <= r["Upper"] <= 3, codeOK[t, r["Construction"]], proofOK[t, r],
   codeOK[t, <|"Alphabet" -> {1, 2}, "Weights" -> {1 - w, w}, "Encoder" -> {{1, 2, 1}, {1, 2, 2}},
      "Decoder" -> ConstantArray[Take[t, 2], 2]|>]}],
 {2, True, True, True, True}, TestID -> "the bounds hold for a mixture with irrational weights"]

(* ---------------- options ---------------- *)

(* the weights 1/3 and 2/3 are multiples of 1/3 *)
VerificationTest[result[bothAnswers[{{0, 1}, {1, 0}, {1/3, 2/3}}], "Tickets" -> 3], proved[2],
 TestID -> "weights in thirds"]

(* Ten states with one setting and two answers. Two symbols are enough by rule 3, but there is
   no time to find them. Both bounds still hold, and the code with ten symbols is right. *)
VerificationTest[
 result[bothAnswers[Table[{i/11}, {i, 10}]], "TimeLimit" -> 1/1000],
 {2, Missing["Inconclusive"], 10, 10, "TimeLimit", True, True}, TestID -> "a time limit leaves two proved bounds"]

(* Ten states with twelve settings are a long search. One step can pass the limit a little. *)
VerificationTest[
 Module[{t = bothAnswers[Table[(1 + Mod[7 x y + 3 x^2 + 5 y^2, 11])/13, {x, 10}, {y, 12}]], time, r},
  {time, r} = AbsoluteTiming[SmallestAlphabet[t, "TimeLimit" -> 1]];
  {time < 20, 2 <= r["Lower"] <= r["Upper"] <= 10, codeOK[t, r["Construction"]], proofOK[t, r]}],
 {True, True, True, True}, TestID -> "the search ends soon after its time limit"]

VerificationTest[
 result[bothAnswers[{{1/5}, {2/5}, {3/5}, {4/5}}], "StateLimit" -> 3],
 {2, Missing["Inconclusive"], 4, 4, "StateLimit", True, True}, TestID -> "a table with more states than the limit gets the simple bounds"]

VerificationTest[
 Module[{lines, r},
  {r, lines} = Reap[Block[{Print = Function[Null, Sow[{##}]]}, result[bothAnswers[{{0, 1}, {1, 0}, {1/3, 1/3}}], "Progress" -> True]]];
  {r, lines =!= {}}],
 {proved[3], True}, TestID -> "the steps can be printed"]
