(* ::Package:: *)

(* Replay for the slides about long rings: what each pentagon keeps when a
   pattern of joins is repeated without end.

   The quantum limits are numerical values of the package, from a semidefinite
   program in machine precision. They agree with exact bounds to 10^-7, which
   is enough for the four decimals of the slides. One text with eight decimals,
   Limits.Ddt.Gap8, is taken from exact bounds for repeated ddt in the file
   Data/ddt-limit-interval.json. The replay Ring calculates such bounds again. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Steps`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the gap per pentagon in long rings of direct joins, of twists and of repeated ddt, and compares them with the gap of one pentagon. root is the folder RuleLab of the paclet. The key OK of the result is True only if the group Limits is valid.";

Begin["`Private`"];

(* ---------------- helpers ---------------- *)

(* A check whose name starts with "negative" is a control with a wrong or changed input. *)
group[checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks]|>, data];
stop[why_String] := Throw[<|"Valid" -> False, "Failed" -> {why}, "Reason" -> why|>, stopped];
SetAttributes[guard, HoldFirst];
guard[x_] := With[{r = Catch[x, stopped]},
   If[AssociationQ[r] && KeyExistsQ[r, "Valid"], r,
    <|"Valid" -> False, "Failed" -> {"Unexpected result"}, "Reason" -> "Unexpected result"|>]];

exact[x_] := ToString[x, InputForm];
(* x rounded to d decimals, as text. NumberForm works on decimal approximations, this also rounds exact numbers. *)
fixed[x_, d_] := With[{n = Round[x 10^d]},
   If[n < 0, "-", ""] <> IntegerString[Quotient[Abs[n], 10^d]] <> "." <> IntegerString[Mod[Abs[n], 10^d], 10, d]];

(* ---------------- limits per pentagon ---------------- *)

(* The two exact bounds for the quantum limit of repeated ddt, as fractions *)
interval[root_] := Module[{path = FileNameJoin[{root, "Data", "ddt-limit-interval.json"}], x},
   If[! FileExistsQ[path], stop["Missing data file ddt-limit-interval.json"]];
   x = Import[path, "RawJSON"];
   If[! MatchQ[x, {_String, _String}] || ! AllTrue[x, StringMatchQ[#, DigitCharacter .. ~~ "/" ~~ DigitCharacter ..] &],
    stop["The file ddt-limit-interval.json should hold two fractions."]];
   Divide @@ (FromDigits /@ StringSplit[#, "/"]) & /@ x];

limitOf[word_] := Module[{a = GluingAdvantage[word]},
   If[! AssociationQ[a] || ! NumericQ[a["Quantum"]], stop["No limit was computed for " <> word]];
   <|"Quantum" -> N[a["Quantum"]], "ListRate" -> exact[a["Classical"]],
    "Gap" -> N[a["Quantum"] - a["Classical"]], "Gap4" -> fixed[a["Quantum"] - a["Classical"], 4]|>];

limits[root_] := Module[{bounds = interval[root], tolerance = 10^-7, ddt, direct, twist, gaps, single, half, share},
   {ddt, direct, twist} = limitOf /@ {"ddt", "d", "t"};
   gaps = bounds - 4/3;
   (* One pentagon: quantum limit Sqrt[5], at most two marks. *)
   single = Sqrt[5] - ExclusivityBounds[CycleGraph[5], "Classical"];
   half = single/2;
   share = ddt["Gap"]/single;
   group[
    <|"listRateFourThirds" -> ddt["ListRate"] === "4/3" && twist["ListRate"] === "4/3" && direct["ListRate"] === "3/2",
     "ddtAgreesWithExactBounds" -> AllTrue[bounds, Abs[ddt["Quantum"] - #] < tolerance &],
     "boundsFixEightDecimals" -> fixed[First[gaps], 8] === fixed[Last[gaps], 8],
     "singleQuantumLimit" -> TrueQ[Abs[ExclusivityBounds[CycleGraph[5], "Quantum"] - Sqrt[5]] < 10^-6],
     "directOnlyGapVanishes" -> TrueQ[Abs[direct["Gap"]] < 10^-6],
     "pageTwistGap" -> twist["Gap4"] === "0.0434",
     "pageDdtGapFourPlaces" -> ddt["Gap4"] === "0.0699",
     "pageSingleGap" -> fixed[single, 4] === "0.2361",
     "retainedAboutThirtyPercent" -> Round[10^4 share] === 2961,
     "pageHalfLine" -> fixed[half, 3] === "0.118",
     "longRingBelowHalfAndSingle" -> TrueQ[ddt["Gap"] < half < single],
     "negative: twists only do not reach the ddt value" -> TrueQ[twist["Quantum"] < First[bounds]],
     "negative: a shifted value leaves the tolerance" -> Abs[ddt["Quantum"] + 2 tolerance - Last[bounds]] > tolerance|>,
    <|"Ddt" -> Append[ddt, "Gap8" -> fixed[First[gaps], 8]], "Direct" -> direct, "Twist" -> twist,
     "Single" -> <|"Gap" -> exact[single], "GapText" -> fixed[single, 4]|>,
     "RetainedFraction" -> fixed[share, 5], "RetainedPercent" -> Round[100 share],
     "HalfLine" -> <|"Exact" -> exact[half], "Text" -> fixed[half, 3]|>,
     "Tolerance" -> N[tolerance],
     "Limit" -> "The quantum limits are numerical estimates. Only Ddt.Gap8 comes from exact bounds."|>]];

(* ---------------- the replay ---------------- *)

Replay[root_String] := With[{groups = <|"Limits" -> guard[limits[root]]|>},
   Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &], "Groups" -> Keys[groups]|>, groups]];

End[];
EndPackage[];
