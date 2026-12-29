(* ::Package:: *)

(* Replay for the slides about the survey of repeating patterns. It solves one
   semidefinite program for each of the 297 patterns of up to eleven letters,
   so it is the slowest replay. Patterns that differ only by the starting point
   or the direction of reading count once.

   Read from the folder Data:
     ring-survey.json    limits stored by a separate calculation, for comparison only

   All quantum limits are numerical estimates in machine precision. They are
   compared with the stored values within 10^-5. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Survey`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the gap per pentagon in long rings for all 297 repeating patterns of up to eleven joins and ranks them. root is the folder RuleLab of the paclet. The key OK of the result is True only if the group Survey is valid. The calculation takes some minutes.";

Begin["`Private`"];

(* ---------------- helpers ---------------- *)

(* A check whose name starts with "negative" is a control with a wrong or changed input. *)
group[checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks]|>, data];
stop[why_String] := Throw[<|"Valid" -> False, "Failed" -> {why}, "Reason" -> why|>, stopped];

(* x rounded to d decimals, as text. NumberForm works on decimal approximations, this also rounds exact numbers. *)
fixed[x_, d_] := With[{n = Round[x 10^d]},
   If[n < 0, "-", ""] <> IntegerString[Quotient[Abs[n], 10^d]] <> "." <> IntegerString[Mod[Abs[n], 10^d], 10, d]];

(* Rows {word, quantum limit, numerator and denominator of the list limit}, all per pentagon *)
storedRows[root_] := Module[{path = FileNameJoin[{root, "Data", "ring-survey.json"}], x},
   If[! FileExistsQ[path], stop["Missing data file ring-survey.json"]];
   x = Import[path, "RawJSON"];
   If[! AssociationQ[x] || ! MatchQ[x["survey"], {{_String, _?NumberQ, _Integer, _Integer} ..}],
    stop["The file ring-survey.json has an unexpected form."]];
   x["survey"]];

(* ---------------- the patterns ---------------- *)

(* One word for every pattern of n letters: the first in dictionary order among its rotations and reversals.
   A shorter word that is repeated is no pattern of its own. It appears again before the end if the word is
   written twice. *)
patterns[n_] := With[{turns = PermutationGroup[PermutationCycles /@ {RotateLeft[Range[n]], Reverse[Range[n]]}]},
   Sort[Select[StringJoin[First[Sort[#]]] & /@ GroupOrbits[turns, Tuples[{"d", "t"}, n], Permute],
     StringCount[# <> #, #, Overlaps -> True] === 2 &]]];

(* ---------------- the survey ---------------- *)

(* The pattern with the largest gap among all patterns of at most j letters, for j = 1, 2, ... *)
leaders[gap_, longest_] := Table[
   With[{seen = KeySelect[gap, StringLength[#] <= j &]}, With[{best = TakeLargest[seen, 1]},
     <|"Length" -> j, "Classes" -> Length[seen], "Word" -> First[Keys[best]],
      "Gap" -> N[First[best]], "GapText" -> fixed[First[best], 4]|>]], {j, longest}];

survey[root_] := Module[{rows = storedRows[root], tolerance = 10^-5, margin = 10^-4, rival = "ddtddtdtt",
    words, values, gap, storedLimit, storedGap, agrees, upToEight, table, all, top, short},
   words = Flatten[Array[patterns, 11]];
   (* The solver warns about reduced accuracy for some patterns. The comparison below judges the values. *)
   values = AssociationMap[Quiet[GluingAdvantage[#]] &, words];
   If[! AllTrue[Values[values], AssociationQ[#] && NumericQ[#["Quantum"]] &],
    stop["The limit of a pattern was not computed."]];
   gap = Map[#["Quantum"] - #["Classical"] &, values];
   storedLimit = Association[#[[1]] -> #[[2]] & /@ rows];
   storedGap = Association[#[[1]] -> #[[2]] - #[[3]]/#[[4]] & /@ rows];
   agrees[s_] := Sort[Keys[s]] === Sort[words] && TrueQ[Max[Abs[Values[gap] - Lookup[s, words]]] < tolerance];
   short = Select[words, StringLength[#] <= 8 &];
   upToEight = KeyTake[gap, short];
   table = leaders[upToEight, 8];
   all = leaders[gap, 11];
   top = TakeLargest[gap, 2];
   group[
    <|"sixtyTwoClassesThroughEight" -> Length[short] === 62 && short === Flatten[Array[patterns, 8]],
     "lengthOneAndTwoLeader" -> table[[1]]["Word"] === "t" && table[[2]]["Word"] === "t",
     "pageFirstLeader" -> fixed[table[[2]]["Gap"], 3] === "0.043",
     "ddtLeadsThreeToEight" -> AllTrue[table[[3 ;; 8]], #["Word"] === "ddt" &],
     "pageDdtGap" -> fixed[gap["ddt"], 4] === "0.0699",
     "pageRivalGap" -> fixed[gap[rival], 4] === "0.0685",
     "rivalBelowDdt" -> TrueQ[gap[rival] < gap["ddt"] - margin],
     "pageClassCount" -> Length[words] === 297,
     "agreesWithStoredSurvey" -> AllTrue[Append[short, rival],
       KeyExistsQ[storedLimit, #] && TrueQ[Abs[values[#]["Quantum"] - storedLimit[#]] < tolerance] &],
     "ddtLeadsTheRunnerUpStrictly" -> TrueQ[Max[KeyDrop[upToEight, "ddt"]] < gap["ddt"] - margin],
     "all297ClassesSolved" -> Length[gap] === 297,
     "all297AgreeWithStoredSurvey" -> agrees[storedGap],
     "ddtLeadsAll297" -> First[Keys[top]] === "ddt" && TrueQ[Last[top] < First[top] - margin],
     "firstEightLimitsAsAbove" -> Take[all, 8] === table,
     "ddtLeadsThreeToEleven" -> AllTrue[all[[3 ;; 11]], #["Word"] === "ddt" &],
     "pageRivalIsTheRunnerUp" -> Last[Keys[top]] === rival,
     "negative: a shifted stored value is found" -> ! agrees[Append[storedGap, rival -> storedGap[rival] + 2 tolerance]]|>,
    <|"LeaderByLength" -> table,
     "Rival" -> <|"Word" -> rival, "List" -> ToString[values[rival]["Classical"], InputForm],
       "Quantum" -> N[values[rival]["Quantum"]], "Gap" -> N[gap[rival]], "GapText" -> fixed[gap[rival], 4]|>,
     "DdtGap" -> N[gap["ddt"]], "DdtAheadOfRivalBy" -> N[gap["ddt"] - gap[rival]],
     "ClassesThroughEleven" -> Length[words],
     "All" -> <|"Classes" -> Length[gap], "LeaderByLength" -> all,
       "RunnerUp" -> <|"Word" -> Last[Keys[top]], "Length" -> StringLength[Last[Keys[top]]],
         "Gap" -> N[Last[top]], "GapText" -> fixed[Last[top], 4]|>,
       "LeaderAheadBy" -> N[First[top] - Last[top]],
       "LargestDifferenceFromStored" -> N[Max[Abs[Values[gap] - Lookup[storedGap, words]]]],
       "Gaps" -> Map[N, gap]|>,
     "Tolerance" -> N[tolerance],
     "Limit" -> "The quantum values are estimates and not certificates. Patterns with more than eleven letters and orders that never repeat are not covered."|>]];

(* ---------------- the replay ---------------- *)

Replay[root_String] := With[{r = Catch[survey[root], stopped]},
   <|"OK" -> TrueQ[r["Valid"]], "Groups" -> {"Survey"}, "Survey" -> r|>];

End[];
EndPackage[];
