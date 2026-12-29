(* Slides 7 to 9: the number of the 31 directions. Slides 26 and 30: the limits of the mean of five "yes" chances.

   Replay[root] takes the directions from the public value Directions of Replay/Reference.wl.
   A check whose name starts with "negative" changes an input and confirms that the result changes too. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Noise`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] counts the 31 directions and calculates the limits of the mean \"yes\" chance of one pentagon. root is the folder RuleLab of the paclet. \"OK\" is True if every check of every group holds.";

Begin["`Private`"];

(* ---------- helpers ---------- *)

group[checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks]|>, data];

(* The other replay is loaded once, in a scope of its own, so that its names stay out of the context path. *)
storedDirections[root_] := Module[{path = FileNameJoin[{root, "Replay", "Reference.wl"}]},
   If[! ListQ[HubertKolcz`BlackBoxPhysics`RuleLab`Reference`Directions] && FileExistsQ[path],
    Block[{$ContextPath = {"System`"}}, Get[path, CharacterEncoding -> "UTF-8"]]];
   HubertKolcz`BlackBoxPhysics`RuleLab`Reference`Directions];

(* ---------- slides 26 and 30: one pentagon ---------- *)

(* Every event is asked with each of its two neighbours. A mark needs "yes" both times.
   Two marked neighbours cost one coincidence, so marks minus coincidences is at most two.
   All 1,024 tables of answers are listed here, as a check of the bound that the package gives. *)
pentagon[] := Module[{edges, tables, marked, coincide, kept, results, bounds, list, quantum},
   edges = Table[{i, Mod[i, 5] + 1}, {i, 5}];
   (* Row i holds the answer of event i with its left and with its right partner. *)
   tables = Partition[#, 2] & /@ Tuples[{0, 1}, 10];
   marked[t_] := Flatten[Position[t, {1, 1}, {1}, Heads -> False]];
   coincide[t_] := Count[edges, {i_, j_} /; t[[i, 2]] === 1 && t[[j, 1]] === 1];
   (* Take away one end of every pair of marked neighbours. *)
   kept[m_] := Fold[If[SubsetQ[#1, #2], DeleteCases[#1, First[#2]], #1] &, m, edges];
   (* Marks, marks that survive, coincidences. *)
   results = Function[t, With[{m = marked[t]}, {Length[m], Length[kept[m]], coincide[t]}]] /@ tables;
   bounds = ExclusivityBounds[CycleGraph[5]];
   list = bounds["Classical"]/5;
   quantum = bounds["Quantum"]/5;
   group[
    <|"threeMarksIncludeNeighbours" ->
      AllTrue[Subsets[Range[5], {3}], Function[s, AnyTrue[edges, SubsetQ[s, #] &]]],
     "atMostTwoSurvive" -> Max[results[[All, 2]]] === 2 && bounds["Classical"] === 2,
     "eachRemovalHasItsCoincidence" -> AllTrue[results, #[[1]] - #[[2]] <= #[[3]] &],
     "inequalityAtMostTwo" -> Max[#[[1]] - #[[3]] & /@ results] === 2,
     "listMeanTwoFifths" -> list === 2/5,
     "quantumMeanRootFiveFifths" -> TrueQ[Abs[quantum - Sqrt[5.]/5] < 10^-4] && Round[1000 quantum] === 447,
     "negative: without coincidences the marks reach five" -> Max[results[[All, 1]]] === 5,
     "negative: a hexagon keeps three marks" -> ExclusivityBounds[CycleGraph[6], "Classical"] === 3|>,
    <|"SurvivingMarks" -> Max[results[[All, 2]]], "AnswerTables" -> Length[tables],
     "LargestMarksMinusCoincidences" -> Max[#[[1]] - #[[3]] & /@ results],
     "ListSum" -> bounds["Classical"], "ListMean" -> N[list], "ListMeanExact" -> ToString[list, InputForm],
     "QuantumSumEstimate" -> N[bounds["Quantum"]], "QuantumMeanEstimate" -> N[quantum]|>]];

(* ---------- slides 7 to 9: the number of directions ---------- *)

directions[root_] := Module[{rays = storedDirections[root], distinct, rightAngles, pairs, triples},
   If[! MatrixQ[rays, IntegerQ] || Last[Dimensions[rays]] =!= 3,
    Return[<|"Valid" -> False, "Failed" -> {"The list of directions is missing."}, "Reason" -> "The list of directions is missing."|>]];
   (* An arrow and its opposite are one direction. *)
   distinct[r_] := DeleteDuplicates[r, Cross[#1, #2] === {0, 0, 0} &];
   (* An edge joins two directions at a right angle. No four directions in space are pairwise at right angles,
      so every triple is a maximal clique. *)
   rightAngles[r_] := RelationGraph[r[[#1]] . r[[#2]] === 0 &, Range[Length[r]], DirectedEdges -> False];
   pairs = EdgeList[rightAngles[rays]];
   triples = FindClique[rightAngles[rays], {3}, All];
   group[
    <|"noZeroDirection" -> FreeQ[rays, {0, 0, 0}],
     "thirtyOneDirections" -> Length[distinct[rays]] === 31 && Length[rays] === 31,
     "perpendicularPairs" -> Length[pairs] === 71,
     "perpendicularTriples" -> Length[triples] === 17,
     "negative: an opposite arrow adds no direction" ->
      Length[distinct[Append[rays, -First[rays]]]] === Length[distinct[rays]],
     "negative: one direction less loses a pair" -> EdgeCount[rightAngles[Delete[rays, 19]]] < Length[pairs]|>,
    <|"Directions" -> Length[distinct[rays]], "Pairs" -> Length[pairs], "Triples" -> Length[triples]|>]];

(* ---------- entry point ---------- *)

Replay::root = "Replay needs one argument, the folder RuleLab of the paclet.";
Replay[root_String?DirectoryQ] := Module[{groups},
   groups = <|"Pentagon" -> pentagon[], "Directions" -> directions[root]|>;
   Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &]|>, groups, <|"Groups" -> Keys[groups]|>]];
Replay[___] := (Message[Replay::root]; $Failed);

End[];
EndPackage[];
