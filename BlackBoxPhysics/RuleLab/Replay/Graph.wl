(* ::Package:: *)

(* Replay for the slides about joined pentagons: chains, short rings, the ring
   of nine pentagons and the certificates behind its numbers.

   Read from the folder Data:
     ring-certificates.json    integer certificates of 64 finite rings
     ring-survey.json          quantum limits stored by a separate calculation
     one-pentagon-runs.json    27 stored directions of the ring of nine

   Bounds that come from a certificate are exact fractions. Values whose name
   contains "Estimate" or "perCell" of the short rings are numerical results
   of the package. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Graph`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the numbers of the slides about chains and rings of pentagons. root is the folder RuleLab of the paclet. The result is an association. Its key ok is True only if every check holds; otherwise the key failure names the first check that fails.";

Begin["`Private`"];

(* ---------------- helpers ---------------- *)

(* Replay gives the variable checks a fresh value. The first check that fails ends the replay. *)
check[key_, pass_] := (
   AssociateTo[checks, key -> TrueQ[pass]];
   If[! TrueQ[pass], Throw[<|"ok" -> False, "failure" -> key, "checks" -> checks|>, stopped]]);

existing[root_, name_] := With[{path = FileNameJoin[{root, "Data", name}]},
   check["input: " <> name, FileExistsQ[path]]; path];
readData[root_, name_] := With[{x = Import[existing[root, name], "RawJSON"]},
   check["format: " <> name, AssociationQ[x]]; x];

(* The certificates hold integers with many digits. They are read as text and
   turned into integers digit by digit, so that no digit can be rounded. *)
integer[s_String] := If[StringStartsQ[s, "-"], -FromDigits[StringDrop[s, 1]], FromDigits[s]];
readIntegers[root_, name_] := Module[{raw, x},
   raw = Import[existing[root, name], "Text", CharacterEncoding -> "UTF-8"];
   x = ImportString[StringReplace[raw,
      RegularExpression["(?<=[\\[,:])\\s*(-?[0-9]+)\\s*(?=[,\\]}])"] -> "\"$1\""], "RawJSON"];
   check["format: " <> name, AssociationQ[x]];
   x /. s_String /; StringMatchQ[s, RegularExpression["-?[0-9]+"]] :> integer[s]];

edgePairs[g_] := Sort[Sort /@ (List @@@ EdgeList[g])];
exact[x_] := ToString[x, InputForm];

(* ---------------- two pentagons, five pentagons ---------------- *)

firstJoin[] := Module[{two = PentagonRingGraph["d", "Closed" -> False], partners},
   partners = Sort[AdjacencyList[two, 4]];
   check["thirdPartner", partners === {1, 5, 7} && {VertexCount[two], EdgeCount[two]} === {8, 9}];
   <|"events" -> VertexCount[two], "settings" -> EdgeCount[two], "partnersOf4" -> partners,
    "partnersOf4InOnePentagon" -> Select[partners, # < 6 &]|>];

(* The last join closes the chain. It does not add a sixth pentagon. The open chain of five pentagons starts
   with the edge of the events 1 and 2 and ends with the edge of 16 and 17. A twist glues these edges crosswise. *)
fiveCells[] := Module[{open, direct, twisted, close, result},
   open = PentagonRingGraph["tttt", "Closed" -> False];
   direct = PentagonRingGraph["ddddd"];
   twisted = PentagonRingGraph["ttttt"];
   close[pairs_] := SimpleGraph[VertexContract[open, pairs]];
   check["closureInsteadOfExtension",
    IsomorphicGraphQ[close[{{16, 2}, {17, 1}}], twisted] &&
     IsomorphicGraphQ[close[{{16, 1}, {17, 2}}], PentagonRingGraph["ttttd"]] &&
     VertexCount[open] === 17 && VertexCount[twisted] === 15 &&
     VertexCount[PentagonRingGraph["ttttt", "Closed" -> False]] === 20];
   result = Map[
     With[{list = ExclusivityBounds[#, "Classical"], theta = ExclusivityBounds[#, "Quantum"]},
       <|"list" -> list, "thetaEstimate" -> theta, "gapEstimate" -> theta - list|>] &,
     <|"openTwists" -> open, "closedDirect" -> direct, "closedTwists" -> twisted|>];
   check["fiveCellNumericalComparison",
    ({#["list"], Round[1000 #["thetaEstimate"]]} & /@ Values[result]) ===
     {{8, 8000}, {7, 7236}, {6, 6770}}];
   result];

(* Short rings of twists, each compared with the stored value of its quantum limit. *)
shortTwists[survey_] := AssociationMap[
   Function[word, Module[{g = PentagonRingGraph[word], n = StringLength[word], list, theta},
     list = ExclusivityBounds[g, "Classical"];
     theta = ExclusivityBounds[g, "Quantum"];
     <|"cells" -> n, "list" -> list, "thetaEstimate" -> theta, "gapEstimate" -> theta - list,
      "perCell" -> (theta - list)/n,
      "stored" -> Cases[survey["rings"], {"t", n, list, s_?NumberQ} :> s]|>]],
   {"tttt", "ttttt", "tttttttt"}];

(* ---------------- exact bounds from a certificate ---------------- *)

(* Sylvester's criterion. The bound is a proof only if this test is exact, so the determinants are
   calculated here in whole numbers and the answer does not rest on a tolerance. *)
positiveDefiniteQ[a_] := MatrixQ[a, IntegerQ] && a === Transpose[a] &&
   AllTrue[Range[Length[a]], Det[a[[;; #, ;; #]]] > 0 &];

(* A certificate holds the integers D and t, one integer z for every edge and
   the entries X of a symmetric matrix that is zero on the edges.
   Lower bound: X/Tr[X] is a feasible point of the semidefinite program for the
   Lovasz number, so the sum of its entries is a value of the program.
   Upper bound: t 1 - D J + z on the edges is positive definite (J has only
   ones), so weak duality gives at most t/D. *)
enclose[word_, row_] := Module[
   {g = PentagonRingGraph[word], n = 3 StringLength[word], edges, free, scale, t, z, x,
    half, primal, dual, list, low, high},
   edges = edgePairs[g];
   free = Complement[Flatten[Table[{i, j}, {i, n}, {j, i, n}], 1], edges];
   {scale, t, z, x} = Lookup[row, {"D", "t", "z", "X"}];
   check["certificateShape/" <> word,
    VertexCount[g] === n && Length[edges] === 4 StringLength[word] &&
     IntegerQ[scale] && scale > 0 && IntegerQ[t] && VectorQ[x, IntegerQ] && VectorQ[z, IntegerQ] &&
     Length[z] === Length[edges] && Length[x] === Length[free]];
   half = ReplacePart[ConstantArray[0, {n, n}], Thread[free -> x]];
   primal = half + Transpose[half] - DiagonalMatrix[Diagonal[half]];
   dual = ReplacePart[t IdentityMatrix[n] - ConstantArray[scale, {n, n}],
     Join[Thread[edges -> z - scale], Thread[(Reverse /@ edges) -> z - scale]]];
   check["positiveMatrices/" <> word,
    positiveDefiniteQ[primal] && positiveDefiniteQ[dual] && AllTrue[Extract[primal, edges], # === 0 &]];
   list = Length[First[FindIndependentVertexSet[g]]];
   low = Total[primal, 2]/Tr[primal];
   high = t/scale;
   check["weakDuality/" <> word, low <= high && list <= high];
   <|"alpha" -> list, "theta" -> {low, high}, "gap" -> {low - list, high - list}|>];

(* The name of the first check that a certificate fails, or "none". The list of checks stays as it was. *)
failureOf[word_, row_] := Block[{checks = checks},
   Lookup[Catch[enclose[word, row], stopped], "failure", "none"]];

(* ---------------- all orders of nine joins ---------------- *)

(* The 512 words of nine letters form 60 classes under rotation. Mirror images
   are kept apart. Each class has one certificate; four more belong to other lengths. *)
rotationClasses[n_] := StringJoin[First[Sort[#]]] & /@ GroupOrbits[CyclicGroup[n], Tuples[{"d", "t"}, n], Permute];
otherLengths = {"ddt", "ddtddt", "tttttt", "ddtddtddtddt"};
repeated = "ddtddtddt";

nineJoins[cert_, bounds_, failedAt_, classes_] := Module[
   {low, high, next, place, bestLower, winner, second, third, choices, lengths, pack},
   low[w_] := First[bounds[w]["gap"]];
   high[w_] := Last[bounds[w]["gap"]];
   bestLower = Max[low /@ classes];
   check["strictFiniteLeader", Select[classes, high[#] >= bestLower &] === {"ddddttttt"}];
   winner = "ddddttttt";
   next[used_] := First[MaximalBy[Complement[classes, used], high]];
   second = next[{winner}];
   third = next[{winner, second}];
   check["allCompetitors",
    high[second] < low[winner] && Round[10^6 bounds[winner]["gap"]] === {669728, 669728}];
   (* The largest upper bound that is left does not yet make a word second: its
      lower bound has to be above the upper bounds of all the others. *)
   check["runnerUpIsolated", low[second] > high[third]];
   (* Place by total gap. A word has no certain place if another interval overlaps its own. *)
   place[w_] := With[{others = DeleteCases[classes, w]},
     If[AllTrue[others, low[#] > high[w] || high[#] < low[w] &],
      1 + Count[others, o_ /; low[o] > high[w]], "not certain"]];
   check["certainPlaces", place /@ {winner, second, repeated} === {1, 2, 7}];
   (* Control: the next word has the same gap as its mirror image, so it has no place. *)
   check["placeControl", place[third] === "not certain"];
   choices = {"ddddddddd", "ttttttttt", repeated};
   check["threeNineCellChoices", low[repeated] > Max[high /@ Most[choices]]];
   lengths = Table[StringRepeat["ddt", k], {k, 4}];
   check["nineToTwelve", high[Last[lengths]]/12 < low[repeated]/9];
   pack[w_] := <|"word" -> w, "cells" -> StringLength[w], "list" -> bounds[w]["alpha"],
     "theta" -> (exact /@ bounds[w]["theta"]), "gap" -> (exact /@ bounds[w]["gap"]),
     "perCell" -> (exact /@ (bounds[w]["gap"]/StringLength[w]))|>;
   <|"patterns" -> 2^9, "rotationClasses" -> Length[classes],
    "winner" -> pack[winner], "largestOtherUpper" -> pack[second], "ddtPlace" -> place[repeated],
    "places" -> AssociationMap[place, {winner, second, repeated}],
    "runnerUp" -> <|"word" -> second, "lower" -> exact[low[second]], "nextWord" -> third,
      "nextUpper" -> exact[high[third]], "lowerAboveNext" -> low[second] > high[third],
      "nextPlace" -> place[third]|>,
    "matrixControl" -> <|"change" -> "first diagonal entry of X made negative",
      "originalsPass" -> Count[Lookup[checks, "positiveMatrices/" <> # & /@ Keys[cert]], True],
      "changedFail" -> Count[Keys[cert], w_ /; failedAt[w] === "positiveMatrices/" <> w],
      "failedAt" -> KeyTake[failedAt, Join[{winner, second}, choices]]|>,
    "choices" -> (pack /@ choices), "ddtLengths" -> (pack /@ lengths)|>];

(* ---------------- light on three paths ---------------- *)

(* The score of a state and one integer vector for every event. Orthogonal
   vectors on every edge make it a value that three paths can reach. The chance
   of an event is the squared cosine of the angle between state and vector. *)
threePathScore[word_, row_, bound_] := Module[{state, rays, edges, score},
   {state, rays} = Lookup[row, {"state", "rays"}];
   edges = edgePairs[PentagonRingGraph[word]];
   check["realDirections/" <> word,
    Dimensions[rays] === {3 StringLength[word], 3} && Length[state] === 3 &&
     MatrixQ[Prepend[rays, state], IntegerQ] && AllTrue[Prepend[rays, state], # . # > 0 &] &&
     AllTrue[edges, rays[[First[#]]] . rays[[Last[#]]] === 0 &]];
   score = Total[Cos[VectorAngle[state, #]]^2 & /@ rays];
   check["realScore/" <> word, score <= Last[bound["theta"]] && bound["alpha"] === 12];
   score];

(* With weight 41/50 on the ideal state and white noise for the rest, the best
   ring of nine still beats every fixed list and repeated ddt does not. *)
threePaths[best_, period_, bounds_] := Module[{weight = 41/50, noise = 27/3, required, mixed},
   required = (12 - noise) (1 - weight)/weight;
   mixed[score_] := weight score + (1 - weight) noise;
   check["commonNoise",
    required === 27/41 && best - 12 > required > Last[bounds[repeated]["gap"]] &&
     Round[10^6 (best - 12)] === 659424 && mixed[best] > 12 &&
     mixed[Last[bounds[repeated]["theta"]]] < 12];
   <|"winnerAchieved" -> exact[best], "periodAchieved" -> exact[period], "uniformScore" -> noise,
    "idealWeight" -> exact[weight], "gapRequired" -> exact[required], "winnerNoisy" -> N[mixed[best]],
    "periodNoisyUpper" -> N[mixed[Last[bounds[repeated]["theta"]]]]|>];

(* ---------------- the ring of nine: blocks and turn ---------------- *)

(* One pentagon and two edges in each block of nine events cover every event
   once. So a fixed list marks at most 3 (2 + 1 + 1) = 12 events. *)
blocks[ring_] := Module[{cover, marks, other = {1, 3, 6, 9, 11}, crossings},
   cover = Flatten[Table[{b + {4, 5, 6, 8, 7}, b + {2, 3}, {b + 9, 1 + Mod[b + 9, 27]}}, {b, 0, 18, 9}], 1];
   marks = Flatten[Table[b + {3, 4, 6, 9}, {b, 0, 18, 9}]];
   check["blockCover",
    Sort[Flatten[cover]] === Range[27] &&
     AllTrue[cover, If[Length[#] === 2, EdgeQ[ring, UndirectedEdge @@ #],
        IsomorphicGraphQ[Subgraph[ring, #], CycleGraph[5]]] &] &&
     Total[Floor[Length[#]/2] & /@ cover] === Length[marks] === 12 &&
     EdgeCount[Subgraph[ring, marks]] === 0 && EdgeCount[Subgraph[ring, other]] === 0 &&
     Complement[Range[11], Flatten[Take[cover, 3]]] === {1, 11}];
   crossings = Select[edgePairs[ring], Floor[(First[#] - 1)/9] =!= Floor[(Last[#] - 1)/9] &];
   check["twoEdgesToNextBlock",
    Length[crossings] === 6 && Count[crossings, {a_, b_} /; a <= 9 && 10 <= b <= 18] === 2];
   <|"cover" -> cover, "marks" -> marks, "otherList" -> other,
    "otherListEdges" -> EdgeCount[Subgraph[ring, other]], "crossings" -> crossings|>];

ringNine[ring_] := Module[{pairs = edgePairs[ring], orbits},
   (* Going nine events on maps the ring to itself. The 36 settings form orbits of three. *)
   orbits = Table[Sort /@ NestList[1 + Mod[# + 8, 27] &, e, 2], {e, pairs}];
   check["edgeShift",
    Union[Flatten[orbits, 1]] === pairs && Length[DeleteDuplicates[Sort /@ orbits]] === 12 &&
     Sort[AdjacencyList[ring, 4]] === {1, 5, 7} && MemberQ[pairs, {6, 8}]];
   <|"events" -> VertexCount[ring], "settings" -> EdgeCount[ring],
    "partnersOf4" -> Sort[AdjacencyList[ring, 4]],
    "settingsPerBlock" -> Length[DeleteDuplicates[Sort /@ orbits]]|>];

(* Turn the stored directions by 120 degrees about the state. Event k then sits
   where event k + 9 was. The agreement is numerical, within the tolerance. *)
rotation[ring_, stored_, survey_, bound_, period_] := Module[
   {tolerance = 10^-6, ids = 1 + Mod[Range[27] + 8, 27], v = stored["directions"], turned,
    distance, overlap, length, graphEstimate, fit},
   check["cameraInput", Dimensions[v] === {27, 3} && MatrixQ[v, NumberQ]];
   turned = v . Transpose[N[RotationMatrix[2 Pi/3, {0, 0, 1}]]];
   distance = Norm /@ (turned - v[[ids]]);
   overlap = Max[Abs[v[[First[#]]] . v[[Last[#]]] & /@ edgePairs[ring]]];
   length = Max[Abs[(Norm /@ v) - 1]];
   check["storedTurn",
    ids[[{4, 13, 22}]] === {13, 22, 4} && length < tolerance && Max[distance] < tolerance &&
     overlap < tolerance && Abs[overlap - stored["largestOverlapOfExclusivePairs"]] < 10^-12];
   graphEstimate = Cases[survey["rings"], {"ddt", 9, 12, s_?NumberQ} :> s];
   fit = Cases[survey["threePaths"], {repeated, 9, 12, _?NumberQ, s_?NumberQ, _Integer} :> s];
   (* The certificate, the exact score on three paths and two stored numerical
      values agree to six decimals. *)
   check["independentSixDecimals",
    Length[graphEstimate] === 1 && Length[fit] === 1 &&
     AllTrue[Join[bound["theta"], {period}, graphEstimate, fit], Round[10^6 #] === 12627522 &]];
   <|"orbit" -> {4, 13, 22}, "maxNormError" -> length, "maxEdgeDot" -> overlap,
    "fourToThirteenError" -> distance[[4]], "maxTurnError" -> Max[distance],
    "tolerance" -> N[tolerance], "archiveGraphEstimate" -> First[graphEstimate], "archiveFit" -> First[fit]|>];

(* ---------------- the replay ---------------- *)

Replay[root_String] := Block[{checks = <||>}, Catch[
    Module[{survey, stored, cert, classes, bounds, failedAt, joined, five, short, nine, best, period, paths, ring},
     survey = readData[root, "ring-survey.json"];
     stored = readData[root, "one-pentagon-runs.json"]["ringOfNine"];
     joined = firstJoin[];
     five = fiveCells[];
     classes = rotationClasses[9];
     check["rotationInventory", Length[classes] === 60 &&
       Length[Union @@ (Table[StringRotateLeft[#, j], {j, 9}] & /@ classes)] === 2^9];
     cert = readIntegers[root, "ring-certificates.json"];
     check["certificateNames", Sort[Keys[cert]] === Union[classes, otherLengths]];
     bounds = Association[KeyValueMap[#1 -> enclose[#1, #2] &, cert]];
     (* Control: every certificate once more with the first diagonal entry of X made negative. *)
     failedAt = Association[KeyValueMap[
        #1 -> failureOf[#1, Append[#2, "X" -> MapAt[Minus, #2["X"], 1]]] &, cert]];
     check["matrixControl", AllTrue[Keys[cert],
       checks["positiveMatrices/" <> #] && failedAt[#] === "positiveMatrices/" <> # &]];
     short = shortTwists[survey];
     check["shortRingsKeepMore",
      AllTrue[Values[short], Length[#["stored"]] === 1 &&
          Abs[First[#["stored"]] - #["thetaEstimate"]] < 10^-5 && #["perCell"] > 1/10 &] &&
       Last[bounds["ttttttttt"]["gap"]]/9 < 1/10];
     nine = nineJoins[cert, bounds, failedAt, classes];
     {best, period} = threePathScore[#, cert[#], bounds[#]] & /@ {"ddddttttt", repeated};
     paths = threePaths[best, period, bounds];
     ring = PentagonRingGraph[repeated];
     With[{ringData = ringNine[ring], blockData = blocks[ring],
       turn = rotation[ring, stored, survey, bounds[repeated], period]},
      <|"ok" -> True, "checks" -> Length[checks], "firstJoin" -> joined, "ringNine" -> ringData,
       "fiveCells" -> five, "otherShortRings" -> short,
       "nine" -> nine, "threePaths" -> paths, "blocks" -> blockData, "rotation" -> turn|>]],
    stopped]];

End[];
EndPackage[];
