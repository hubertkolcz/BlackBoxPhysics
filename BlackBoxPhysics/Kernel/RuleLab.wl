(* ::Package:: *)

(* RuleLab: the numbers on the slides of the talk, calculated again.

   RuleLab[n] looks up slide n in RuleLab/pages.json. That file names, for every
   row of a slide, the calculation and the fields of its result. A calculation
   is a program in RuleLab/Replay. It is loaded and run when a slide needs it for
   the first time, and its result is kept until the kernel is closed. Longer steps
   of some calculations are programs in RuleLab/Programs.

   The forms "ABC", "Table", "Extra" and "Receiver" ask one question about your
   own numbers: how many symbols does a classical copy of a table need? A sender
   knows the preparation and sends one symbol per trial. The receiver knows the
   symbol and the setting. Both may use a shared random draw, which is not counted. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`", {"HubertKolcz`BlackBoxPhysics`"}];

RuleLab::usage = "RuleLab[n] calculates the numbers on slide n of the talk again, for n from 1 to 83. The result has one row for each calculation: what the numbers show, where they come from and their values. The key OK is True if every check of the calculations passed.\n" <>
  "RuleLab[] lists the slides, the names of the calculations and the interactive forms.\n" <>
  "RuleLab[\"name\"] gives the full result of one calculation, for example RuleLab[\"Opening\"]. A result is kept until the kernel is closed.\n" <>
  "RuleLab[\"ABC\", p, q] finds the least number of symbols that copies three preparations A, B and C at two settings. A and B answer the settings in opposite ways, C gives reply 1 with the chances p and q.\n" <>
  "RuleLab[\"Table\", rows] does the same for your own table. Each row is one preparation and lists its chance of reply 1 at every setting.\n" <>
  "RuleLab[\"Extra\", rows, row] compares the table with and without one more row.\n" <>
  "RuleLab[\"Receiver\", angle] finds the least number of symbols that copies four states of light at two settings, with the receiver turned by 60 or 30 degrees.\n" <>
  "RuleLab[\"Gluing\", word] shows how a chain of pentagons grows along a word of the letters d (direct) and t (twist), and what closing it to a ring removes.";

Begin["`Private`"];

(* The folder RuleLab stands beside the folder Kernel, in a clone and in an installed paclet. *)
ruleRoot = FileNameJoin[{ParentDirectory[DirectoryName[ExpandFileName[$InputFileName]]], "RuleLab"}];
ruleContext = "HubertKolcz`BlackBoxPhysics`RuleLab`";

ruleFailure[tag_String, message_String, values_Association : <||>] :=
  Failure[tag, <|"MessageTemplate" -> message, "MessageParameters" -> values|>];

(* ---------- the calculations ---------- *)

(* The name of a calculation in pages.json is the name of its program in small letters. *)
ruleTopics = <|
  "opening" -> "One pentagon: list limit 2, quantum limit Sqrt[5], the five arrows, noise, interference and beam splitters",
  "foundations" -> "The events of the pentagon, its inequality, graphs with fewer than five vertices and squared projections",
  "reference" -> "The 31 directions of Conway and Kochen, the published pentagon experiment, and noise and closing in rings",
  "noise" -> "The 31 directions counted, and the mean of the five chances",
  "early" -> "The published rates of 2011, a simulated optical model and a table that copies its score",
  "graph" -> "Events, settings and limits of the rings of up to twelve pentagons",
  "joins" -> "Two pentagons joined along an edge, words of joins, and the turned receiver",
  "ring" -> "Repeated ddt: best lists, the bound from blocks of three pentagons and the exact interval of its quantum limit",
  "survey" -> "The gap per pentagon of all 297 repeating patterns with up to eleven letters; it takes some minutes",
  "steps" -> "The gap per pentagon in long rings of d, of t and of ddt",
  "records" -> "The finite check behind the main result: two tables for each memory of twelve joins, every case of the rule, the ends of a chain and the closing of a ring",
  "fraction" -> "Settings shared by neighbouring pentagons, and the sum of the 27 chances",
  "ideal" -> "Classical copies of ten states of a ring of nine with four and with five symbols",
  "loss" -> "Penalty tests against four symbols, and copies when some trials give no click",
  "tables" -> "The table of 1,080 chances, the turned receiver and copies of eight states",
  "receiver" -> "The first shared plan of the copy, a bound on shared symbols and the least loss for four symbols"|>;

ruleResults = <||>;

ruleRun[case_String] := Module[{name = Capitalize[case], file, result},
  file = FileNameJoin[{ruleRoot, "Replay", name <> ".wl"}];
  If[!FileExistsQ[file],
    Return[ruleFailure["MissingFile", "The program of the calculation `Name` is missing from this installation.", <|"Name" -> name|>]]];
  (* The programs are packages with one function Replay each. Their contexts stay off the
     search path of the session and off the path of each other, because one program can load
     another. Their fixed seeds leave the random numbers of the session alone. *)
  Block[{$ContextPath = {"System`"}}, Get[file, CharacterEncoding -> "UTF-8"]];
  result = Block[{$ContextPath = {"System`"}},
    BlockRandom[Symbol[ruleContext <> name <> "`Replay"][ruleRoot]]];
  If[!AssociationQ[result],
    Return[ruleFailure["Calculation", "The calculation `Name` did not finish.", <|"Name" -> name, "Result" -> result|>]]];
  ruleResults[case] = result];

ruleResult[case_String] := If[KeyExistsQ[ruleResults, case], ruleResults[case], ruleRun[case]];

(* A calculation says OK itself, or every group of it says Valid. *)
ruleValids[a_Association] := Join[If[KeyExistsQ[a, "Valid"], {a["Valid"]}, {}], Flatten[ruleValids /@ Values[a]]];
ruleValids[_] := {};
ruleOK[a_Association] := Which[
  KeyExistsQ[a, "OK"], TrueQ[a["OK"]],
  KeyExistsQ[a, "ok"], TrueQ[a["ok"]],
  True, With[{valid = ruleValids[a]}, valid =!= {} && AllTrue[valid, TrueQ]]];

(* ---------- the slides ---------- *)

ruleOrigins = <|
  "recomputed" -> "calculated again",
  "certificate" -> "checked against a stored solution",
  "seeded" -> "simulated with a fixed seed",
  "measured" -> "measured by others and cited"|>;

rulePages[] := Module[{file = FileNameJoin[{ruleRoot, "pages.json"}], pages},
  pages = If[FileExistsQ[file], Import[file, "RawJSON"], $Failed];
  If[!AssociationQ[pages] || !SubsetQ[Keys[pages], {"Slides", "Pages"}],
    Return[ruleFailure["MissingFile", "The list of the slides, pages.json, is missing from this installation or cannot be read."]]];
  rulePages[] = pages];

(* A field is a path of keys with dots between them. A number selects an entry of a list, counted from one. *)
ruleStep[a_Association, key_String] := Which[
  KeyExistsQ[a, key], a[key],
  StringMatchQ[key, DigitCharacter ..] && KeyExistsQ[a, FromDigits[key]], a[FromDigits[key]],
  True, Missing["KeyAbsent", key]];
ruleStep[list_List, key_String] := If[
  StringMatchQ[key, DigitCharacter ..] && 1 <= FromDigits[key] <= Length[list],
  list[[FromDigits[key]]], Missing["KeyAbsent", key]];
ruleStep[_, key_String] := Missing["KeyAbsent", key];
ruleField[result_, path_String] := Fold[ruleStep, result, StringSplit[path, "."]];

ruleRow[row_Association, results_Association] := Join[
  <|"Shows" -> row["Shows"], "Origin" -> ruleOrigins[row["Origin"]], "Calculation" -> Capitalize[row["Case"]]|>,
  KeyTake[row, "Limit"],
  <|"Values" -> AssociationMap[ruleField[results[row["Case"]], #] &, row["Fields"]]|>];

ruleSlide[n_Integer] := Module[{pages = rulePages[], rows, cases, results, table},
  If[FailureQ[pages], Return[pages]];
  If[!(1 <= n <= pages["Slides"]),
    Return[ruleFailure["UnknownSlide", "The talk has the slides 1 to `Last`, so there is no slide `Slide`.", <|"Last" -> pages["Slides"], "Slide" -> n|>]]];
  rows = Lookup[pages["Pages"], ToString[n], {}];
  If[rows === {},
    Return[ruleFailure["NoNumber", "Slide `Slide` shows no number that this package calculates.", <|"Slide" -> n|>]]];
  cases = DeleteDuplicates[Lookup[rows, "Case"]];
  results = AssociationMap[ruleResult, cases];
  If[AnyTrue[results, FailureQ], Return[SelectFirst[results, FailureQ]]];
  table = ruleRow[#, results] & /@ rows;
  <|"Slide" -> n,
    "OK" -> AllTrue[results, ruleOK] && FreeQ[Lookup[table, "Values"], Missing["KeyAbsent", _]],
    "Calculations" -> Capitalize /@ cases,
    "Results" -> table|>];

ruleForms = <|
  "RuleLab[\"ABC\", p, q]" -> "Three preparations at two settings: the least number of symbols for the chances p and q of the third",
  "RuleLab[\"Table\", rows]" -> "The least number of symbols for your own table of chances",
  "RuleLab[\"Extra\", rows, row]" -> "The same table with and without one more row",
  "RuleLab[\"Receiver\", angle]" -> "Four states of light, with the receiver turned by 60 or 30 degrees",
  "RuleLab[\"Gluing\", word]" -> "A chain of pentagons that grows along a word of d and t"|>;

ruleList[] := Module[{pages = rulePages[]},
  If[FailureQ[pages], Return[pages]];
  <|"Slides" -> Sort[FromDigits /@ Keys[pages["Pages"]]],
    "Calculations" -> KeyMap[Capitalize, ruleTopics],
    "Forms" -> ruleForms|>];

(* ---------- the interactive forms ---------- *)

(* A row lists the chance of reply 1 at every setting. The table needs both replies. *)
ruleExactQ[rows_] := MatrixQ[rows, MatchQ[#, _Integer | _Rational] && 0 <= # <= 1 &] && Min[Dimensions[rows]] >= 1;
ruleBothReplies[rows_] := Map[{1 - #, #} &, rows, {2}];

(* Why one symbol less than "Lower" cannot work. *)
ruleReason[bounds_] := Module[{k = bounds["Lower"] - 1, evidence},
  If[k < 1, Return["One symbol is the least possible."]];
  evidence = Lookup[Lookup[bounds["Evidence"], Key[k], <||>], "LowerEvidence", None];
  Which[
    AssociationQ[evidence],
      <|"Symbols" -> k, "EveryCodeScoresAtLeast" -> evidence["ClassicalFloor"], "ThisTableScores" -> evidence["Target"]|>,
    k === 1, "Two preparations have different rows, so one symbol cannot serve both.",
    True, "ClassicalSimulationBounds returns the evidence for this table."]];

ruleReport[rows_, options___] := Module[{table = ruleBothReplies[rows], bounds},
  bounds = ClassicalSimulationBounds[table, options];
  If[FailureQ[bounds], Return[bounds]];
  <|"Rows" -> AssociationThread[Take[CharacterRange["A", "Z"], Length[rows]], rows],
    "Lower" -> bounds["Lower"], "Upper" -> bounds["Upper"], "Minimum" -> bounds["Minimum"],
    "LowerBecause" -> ruleReason[bounds],
    "Code" -> bounds["Construction"],
    "CodeCheck" -> ClassicalSimulationCertificateQ[table, bounds["Construction"], "Report"],
    "Table" -> table|>];

(* A and B answer the two settings in opposite ways. C is the row that the reader chooses.
   Two codes are offered. The first uses two symbols and a shared draw. It is a copy
   when p + q = 1. The second sends the name of the row. The penalty test charges one
   point for every disagreement with three fixed pairs of replies. *)
ruleABC[p_, q_] := Module[{rows = {{0, 1}, {1, 0}, {p, q}}, corner = Boole[p + q > 1], shared, literal},
  shared = <|"Alphabet" -> {"a", "b"}, "Weights" -> {1 - p, p},
    "Encoder" -> {{"a", "b", "a"}, {"a", "b", "b"}},
    "Decoder" -> ConstantArray[Take[ruleBothReplies[rows], 2], 2]|>;
  literal = <|"Alphabet" -> Range[3], "Weights" -> {1},
    "Encoder" -> {Range[3]}, "Decoder" -> {ruleBothReplies[rows]}|>;
  ruleReport[rows,
    "Penalty" -> Map[{#, 1 - #} &, {{0, 1}, {1, 0}, {corner, corner}}, {2}],
    "Candidates" -> <|"shared" -> shared, "literal" -> literal|>]];

ruleExtra[rows_, row_] := Module[{before = ruleReport[rows], after = ruleReport[Append[rows, row]]},
  If[FailureQ[before], Return[before]];
  If[FailureQ[after], Return[after]];
  <|"Before" -> before["Minimum"], "After" -> after["Minimum"],
    "AtMostOneMore" -> If[IntegerQ[before["Minimum"]] && IntegerQ[after["Minimum"]],
      before["Minimum"] <= after["Minimum"] <= before["Minimum"] + 1, Missing["Inconclusive"]],
    "CodeCheck" -> after["CodeCheck"]|>];

(* The program ReceiverRotation gives a copy as a list of shared plans. Each plan groups the
   four states, one symbol per group. Write it as a code with an encoder and a decoder. *)
rulePlanCode[copy_] := Module[{plan, rows, allocations, single, groupings, reply},
  {plan, rows, allocations, single} = Lookup[copy, {"Plan", "Rows", "Allocations", "SingletonProbabilities"}];
  groupings = Last /@ plan;
  reply[group_] := If[Length[group] == 1,
    single[[First[FirstPosition[rows, First[group]]]]],
    Last[SelectFirst[allocations, First[#] === group &]] / Total[First /@ Select[plan, MemberQ[Last[#], group] &]]];
  <|"Alphabet" -> Range[copy["Labels"]], "Weights" -> (First /@ plan) / copy["Total"],
    "Encoder" -> Table[First[FirstPosition[groups, state]], {groups, groupings}, {state, rows}],
    "Decoder" -> Table[reply /@ groups, {groups, groupings}]|>];

ruleRotation[] := Module[{data = Block[{$ContextPath = {"System`"}},
    Get[FileNameJoin[{ruleRoot, "Programs", "ReceiverRotation.wl"}]];
    Symbol["ReceiverRotation`ReceiverRotation"][]]},
  If[AssociationQ[data], ruleRotation[] = data,
    ruleFailure["Calculation", "The table of the turned receiver was not calculated.", <|"Result" -> data|>]]];

ruleReceiver[angle_String] := Module[{data = ruleRotation[], table, bounds, two},
  If[FailureQ[data], Return[data]];
  table = data["Tables"][angle];
  bounds = ClassicalSimulationBounds[table,
    "Penalty" -> data["Penalty"]["Charges"], "PartitionLimit" -> 100000,
    "Candidates" -> <|"stored" -> rulePlanCode[data["Tickets"][angle]]|>];
  If[FailureQ[bounds], Return[bounds]];
  two = bounds["Evidence"][2]["SuppliedTest"];
  <|"Degrees" -> FromDigits[angle],
    "ClickChances" -> N[table],
    "Lower" -> bounds["Lower"], "Upper" -> bounds["Upper"], "Minimum" -> bounds["Minimum"],
    "TwoSymbols" -> <|"EveryCodeScoresAtLeast" -> two["ClassicalFloor"],
      "ThisTableScores" -> N[two["Target"]], "Excluded" -> two["Excluded"]|>,
    "Code" -> bounds["Construction"],
    "CodeCheck" -> ClassicalSimulationCertificateQ[table, bounds["Construction"], "Report"]|>];

(* The empty word stands for a single pentagon, and every letter adds one pentagon to the open chain.
   In the ring the last letter closes the chain instead. A ring needs at least three pentagons. *)
ruleGluing[word_String] := Module[{n = StringLength[word], prefixes, chains, counts},
  prefixes = StringTake[word, {1, #}] & /@ Range[0, n];
  chains = PentagonRingGraph[#, "Closed" -> False] & /@ prefixes;
  counts[graph_, cells_] := <|"Cells" -> cells, "Events" -> VertexCount[graph], "ExclusivePairs" -> EdgeCount[graph]|>;
  <|"Prefixes" -> prefixes, "Cells" -> Range[n + 1], "Events" -> VertexCount /@ chains,
    "Chain" -> counts[Last[chains], n + 1],
    "ClosedRing" -> If[n < 3, Missing["AtLeastThreeCellsRequired"], counts[PentagonRingGraph[word], n]]|>];

(* ---------- the public function ---------- *)

RuleLab[] := ruleList[];

RuleLab[n_Integer] := ruleSlide[n];

RuleLab["ABC", p_, q_] /; ruleExactQ[{{p, q}}] := ruleABC[p, q];
RuleLab["ABC", ___] := ruleFailure["WrongInput",
  "The form \"ABC\" needs two exact numbers from 0 to 1, as in RuleLab[\"ABC\", 1/2, 2/3]."];

RuleLab["Table", rows_] /; ruleExactQ[rows] && Length[rows] <= 26 := ruleReport[rows];
RuleLab["Table", ___] := ruleFailure["WrongInput",
  "The form \"Table\" needs 1 to 26 rows of equal length with exact numbers from 0 to 1, as in RuleLab[\"Table\", {{0, 1}, {1, 0}, {1/2, 1/2}}]."];

RuleLab["Extra", rows_, row_List] /; ruleExactQ[rows] && ruleExactQ[Append[rows, row]] && Length[rows] <= 25 := ruleExtra[rows, row];
RuleLab["Extra", ___] := ruleFailure["WrongInput",
  "The form \"Extra\" needs 1 to 25 rows and one more row of the same length with exact numbers from 0 to 1, as in RuleLab[\"Extra\", {{0, 1}, {1, 0}}, {1, 1}]."];

RuleLab["Receiver", angle : (30 | 60 | "30" | "60")] := ruleReceiver[ToString[angle]];
RuleLab["Receiver", __] := ruleFailure["WrongInput",
  "The form \"Receiver\" needs the angle 60 or 30, as in RuleLab[\"Receiver\", 60]."];

RuleLab["Gluing", word_String : "ddt"] /; StringMatchQ[word, ("d" | "t") ..] := ruleGluing[word];
RuleLab["Gluing", ___] := ruleFailure["WrongInput",
  "The form \"Gluing\" needs a word of the letters d and t, as in RuleLab[\"Gluing\", \"ddt\"]."];

RuleLab[name_String] := With[{case = Decapitalize[name]},
  If[KeyExistsQ[ruleTopics, case], ruleResult[case],
    ruleFailure["UnknownName", "There is no calculation with the name \"`Name`\"; RuleLab[] lists the names.", <|"Name" -> name|>]]];

RuleLab[___] := ruleFailure["WrongInput",
  "RuleLab needs a slide number, the name of a calculation or one of its interactive forms; RuleLab[] lists them."];

End[];

EndPackage[];
