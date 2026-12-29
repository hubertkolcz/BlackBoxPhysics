(* ::Package:: *)

(* Three copies of the ring of nine with four symbols.

   Get["FullRingCopies.wl"]; FullRingCopies`FullRingCopies[]["FullTableChecked"]

   The copies are finished codes, stored as integers in Data/ring-strategies.json:
   all ten states at 60 degrees, and nine states at 30 degrees in two versions.
   The program rebuilds every click chance from the codes and compares it with
   the exact table of FullRingWitness.wl.

   Words used here. A draw is the random number that sender and receiver share.
   For each draw a word gives every state one of four symbols. The states with
   the same symbol form a group. A state alone in its group is solo. A weight
   counts draws, and the weights of all words sum to the total. *)

BeginPackage["FullRingCopies`"];
FullRingCopies::usage =
  "FullRingCopies[] checks all 3,024 click chances of three classical copies with four symbols. FullRingCopies[w] uses a given result w of FullRingWitness[]. ExactMinima and MinimumTrillionths give the smallest chance left for solo draws, in the order of Cases. ButtonMinima60 lists {state, whole trillionths}. Margin60 gives {state, setting, detector, shared count, solo count, whole trillionths} for the smallest one at 60 degrees. The result is an Association or a Failure.";

Begin["`Private`"];

(* This file stands in Programs, its data in the folder Data beside it. *)
folder = DirectoryName[ExpandFileName[$InputFileName]];
dataFile = FileNameJoin[{DirectoryName[folder], "Data", "ring-strategies.json"}];
(* The states by number. 0 stands for UP, the state psi. *)
buttons = {0, 1, 2, 6, 10, 11, 15, 19, 20, 24};
require[condition_, reason_String] := If[!TrueQ[condition],
  Throw[Failure["FullRingCopies", <|"MessageTemplate" -> reason|>], rejected]];

(* A sender record is {ten digits, weight}. A receiver record is {event pair,
   one reply for each shared group, splits}. The reply 1, 2 or 3 names a detector.
   The reply x is a split: it gives the counts of detectors 1 and 2. *)
readPacket[] := Module[{packet},
  require[FileExistsQ[dataFile], "Missing file Data/ring-strategies.json."];
  packet = Import[dataFile, "RawJSON"];
  require[AssociationQ[packet] && packet["Schema"] === "BlackBoxPhysics.RingStrategies.v1" &&
    packet["StateIDs"] === buttons && AllTrue[{"60", "30"}, AssociationQ[packet[#]] &],
    "Unrecognized content of Data/ring-strategies.json."];
  packet
];

(* The replies follow the shared groups in lexicographic order, UP first.
   The key gives this order: a group comes before its extensions. *)
key[g_List] := FromDigits[PadRight[g + 1, Length[buttons]], 28];
turn[i_Integer, offset_Integer] := If[i === 0, 0, 1 + Mod[i - 1 + offset, 27]];
partition[digits_List] := Table[Pick[buttons, digits, label], {label, 4}];

(* Read the words. offset turns the ring by whole pentagons. A draw counts once
   for each of its groups. Which symbol a group has does not matter. *)
sender[words_List, angle_String, offset_Integer] := Module[
  {large = angle === "60", menu, digits, weights, rows, entries, groups,
   total, mass, singleton, pairs, solos, detail = <||>},
  menu = If[large, buttons, DeleteCases[buttons, turn[6, offset]]];
  require[Length[words] === If[large, 156, 85] &&
    AllTrue[words, MatchQ[#, {{Repeated[0 | 1 | 2 | 3 | 4, {10}]}, _Integer?Positive}] &],
    "Malformed sender words or grouping count."];
  digits = words[[All, 1]];
  weights = words[[All, 2]];
  total = Total[weights];
  rows = Map[Sort, Map[turn[#, offset] &, partition /@ digits, {3}], {2}];
  require[total === If[large, 100000010, 99999999] &&
    AllTrue[rows, Sort[Flatten[#]] === menu &], "Wrong total weight or incomplete list of states."];
  entries = Flatten[Table[{g, weights[[i]]}, {i, Length[rows]},
    {g, DeleteCases[rows[[i]], {}]}], 1];
  mass = GroupBy[entries, (key[First[#]] &) -> Last, Total];
  groups = SortBy[DeleteDuplicates[Select[entries[[All, 1]], Length[#] > 1 &]], key];
  singleton = mass[key[{#}]] & /@ menu;
  require[VectorQ[singleton, IntegerQ] && Min[singleton] > 0,
    "A state lacks a positive solo weight."];
  If[large,
    require[Map[{FromDigits[First[#]], Last[#]} &, words[[{1, 18, 50}]]] ===
      {{4321243434, 4360322}, {2413142344, 10088}, {4313223234, 58272}} &&
      First[rows] === {{6}, {2, 10}, {1, 15, 20}, {0, 11, 19, 24}} &&
      rows[[18, 1]] === {2, 10} && rows[[50, 1]] === {2},
      "One of the words 1, 18 and 50 differs from the expected one."];
    pairs = Select[Range[Length[rows]], MemberQ[rows[[#]], {2, 10}] &];
    solos = Select[Range[Length[rows]], MemberQ[rows[[#]], {2}] &];
    require[Length[pairs] === 25 && mass[key[{2, 10}]] === 32889604 &&
      solos === {50} && mass[key[{2}]] === 58272, "Wrong pair frequency or solo grouping."];
    detail = <|"FirstGrouping" -> (First[rows] /. 0 -> "UP"),
      "PairOccurrences" -> Length[pairs], "SoloGrouping" -> First[solos],
      "SoloTickets" -> mass[key[{2}]]|>
  ];
  <|"Total" -> total, "Groupings" -> Length[rows], "Groups" -> groups, "Mass" -> mass,
    "Menu" -> menu, "Solo" -> singleton, "Detail" -> detail|>
];

(* Turn the replies to the shared groups into counts of the three detectors.
   If a turn of the ring reverses the two events of a setting, detectors 1 and 2
   change places. *)
allocation[line_List, book_Association, groups_List, reverse_] := Module[
  {pattern, parts, cursor = 0, replies, n, counts, used},
  pattern = Characters[line[[2]]];
  require[Length[pattern] === Length[groups] &&
    AllTrue[pattern, MemberQ[{"1", "2", "3", "x"}, #] &],
    "Receiver pattern does not cover the shared groups."];
  parts = line[[3]];
  require[Length[parts] === Count[pattern, "x"] &&
    AllTrue[parts, MatchQ[#, {_Integer?NonNegative, _Integer?NonNegative}] &],
    "A split reply needs exactly two integer counts."];
  replies = Table[
    n = book["Mass"][key[groups[[i]]]];
    counts = If[pattern[[i]] === "x",
      cursor++;
      Append[parts[[cursor]], n - Total[parts[[cursor]]]],
      n UnitVector[3, FromDigits[pattern[[i]]]]];
    require[Min[counts] >= 0 && Total[counts] === n, "A shared group uses more draws than it has."];
    If[reverse, counts[[{2, 1, 3}]], counts], {i, Length[groups]}];
  used = Table[Total[Pick[replies, MemberQ[#, b] & /@ groups, True]], {b, book["Menu"]}];
  require[Dimensions[used] === {Length[book["Menu"]], 3} &&
    (Total /@ used) + book["Solo"] === ConstantArray[book["Total"], Length[used]],
    "Shared and solo draws do not account for every state."];
  <|"Shared" -> used, "Replies" -> replies|>
];

(* The solo draws of a state fill what the shared draws leave open. The part left
   must be at least bound, which is a positive number. Then the solo replies are
   chances that sum to one, and shared and solo draws together give the target. *)
exactZero[q_] := Expand[q] === 0 || RootReduce[q] === 0;
complete[target_List, used_List, total_Integer, solo_Integer, bound_] := Module[
  {missing, conditional, recovered},
  missing = target - used/total;
  require[AllTrue[missing, # >= bound &], "A singleton remainder missed its positive bound."];
  conditional = Expand /@ (missing/(solo/total));
  recovered = Expand /@ ((used + solo conditional)/total);
  require[exactZero[Total[conditional] - 1] &&
    AllTrue[recovered - target, exactZero],
    "The solo probabilities fail normalization or exact recovery."];
  <|"Target" -> target, "SharedCounts" -> used, "Missing" -> missing,
    "GivenSolo" -> conditional, "Recovered" -> recovered|>
];

(* The exact minimum, checked against the whole list. *)
checkedMinimum[values_List] := Module[{least = Min[values]},
  require[MemberQ[values, least] && AllTrue[values, # >= least &],
    "Could not certify an attained minimum of the exact remainders."];
  least
];

(* Whole trillionths of an exact number. The rest is cut off, not rounded. *)
trillionths[gap_] := Module[{scaled = 10^12 gap, units},
  units = Floor[scaled];
  require[IntegerQ[units] && units <= scaled < units + 1,
    "Could not certify the number of whole trillionths."];
  units
];

(* The smallest part left at 60 degrees: state 1, setting (3,5), detector 3.
   The numbers are the expected ones and enter no calculation. *)
margin60[b_Integer, edge_List, port_Integer, solo_Integer, cell_Association] := Module[
  {p = cell["Target"][[port]], shared = cell["SharedCounts"][[port]],
   gap = cell["Missing"][[port]]},
  require[shared === 969667 && solo === 77151 &&
    9736887857/10^12 < p < 9736887858/10^12 &&
    40218827/10^12 < gap < 40218828/10^12,
    "The counts of detector 3 for state 1 at (3,5) changed."];
  {b, edge, port, shared, solo, trillionths[gap]}
];

(* Check one copy for all its states, settings and detectors. The stored lines
   cover one third of the settings at 60 degrees. The offsets 0, 9 and 18 turn
   them into the rest, because the ring repeats after three pentagons. *)
replay[w_Association, angle_String, book_Association, original_List, lines_List,
    offsets_List, bound_] := Module[
  {menu = book["Menu"], edges = w["Edges"], rows, groups, source, ordered, edge, col,
   seen = {}, allocated, cell, count = 0, sample = <||>, left = {}, right = {}, pair,
   gaps, minima, margin = {}},
  rows = First[FirstPosition[buttons, #]] & /@ menu;
  gaps = ConstantArray[Null, {Length[menu], Length[edges]}];
  require[Length[lines] Length[offsets] === Length[edges] &&
    AllTrue[lines, MatchQ[#, {{_Integer, _Integer}, _String, _List}] &],
    "Wrong receiver row inventory."];
  Do[
    groups = Sort /@ Map[turn[#, offset] &, original, {2}];
    require[SortBy[groups, key] === book["Groups"], "Shifted groups do not match the sender."];
    Do[
      source = First[line];
      ordered = turn[#, offset] & /@ source;
      edge = Sort[ordered];
      require[MemberQ[edges, source] && MemberQ[edges, edge] && !MemberQ[seen, edge],
        "Unknown or repeated receiver setting."];
      AppendTo[seen, edge];
      col = First[FirstPosition[edges, edge]];
      allocated = allocation[line, book, groups, ordered =!= edge];
      If[angle === "60" && MemberQ[{{1, 2}, {20, 21}}, edge],
        pair = allocated["Replies"][[First[FirstPosition[groups, {2, 10}]]]];
        If[edge === {1, 2}, left = pair, right = pair]];
      Do[
        cell = complete[w["Tables"][angle][[rows[[i]], col]], allocated["Shared"][[i]],
          book["Total"], book["Solo"][[i]], bound];
        gaps[[i, col]] = cell["Missing"];
        count += Length[cell["Missing"]];
        If[angle === "60" && edge === {3, 5} && menu[[i]] === 1,
          margin = margin60[menu[[i]], edge, 3, book["Solo"][[i]], cell]];
        If[angle === "60" && edge === {20, 21} && menu[[i]] === 2, sample = cell],
        {i, Length[menu]}],
      {line, lines}],
    {offset, offsets}];
  require[Sort[seen] === Sort[edges] && Dimensions[gaps] === {Length[menu], Length[edges], 3},
    "Receiver settings are incomplete."];
  If[angle === "60",
    require[seen[[{6, 18, 30}]] === {{3, 5}, {12, 14}, {21, 23}} && Length[margin] === 6,
      "The sixth stored pair, its shifts or the smallest entry is missing."]];
  minima = checkedMinimum[Flatten[#]] & /@ gaps;
  <|"Count" -> count, "Sample" -> sample, "PairAt1And2" -> left, "PairAt20And21" -> right,
    "ButtonMinima" -> minima, "Minimum" -> checkedMinimum[minima], "Margin60" -> margin|>
];

(* A worked example: state 2 at setting (20,21), detector 3. *)
pictured[book_Association, run_Association] := Module[
  {sample = run["Sample"], left = run["PairAt1And2"], right = run["PairAt20And21"],
   shared, target, missing, conditional, recovered},
  require[left === {10594226, 16004749, 6290629} && right === {13882497, 0, 19007107},
    "Wrong detector counts for the pair of states 2 and 10."];
  shared = sample["SharedCounts"];
  target = sample["Target"];
  missing = sample["Missing"];
  conditional = sample["GivenSolo"];
  recovered = sample["Recovered"];
  require[shared[[3]] === 46200961 && shared[[3]] - right[[3]] === 27193854,
    "Wrong detector 3 total for state 2."];
  require[462203801129/10^12 < target[[3]] < 462203801130/10^12 &&
    333328786209/10^12 <= conditional[[3]] <= 333328786210/10^12 &&
    194237330/10^12 <= missing[[3]] <= 194237331/10^12,
    "The numbers of detector 3 in the example differ."];
  Join[book["Detail"], sample, <|"Button" -> 2, "Setting" -> {20, 21}, "Degrees" -> 60,
    "TotalTickets" -> book["Total"], "PairAt1And2" -> left, "PairAt20And21" -> right,
    "Display" -> <|"SoloGrouping" -> book["Detail"]["SoloGrouping"],
      "SoloTickets" -> book["Detail"]["SoloTickets"], "SharedD3" -> shared[[3]],
      "TargetD3" -> N[target[[3]], 12], "MissingD3" -> N[missing[[3]], 5],
      "D3GivenSolo" -> N[conditional[[3]], 10], "RecoveredD3" -> N[recovered[[3]], 12]|>|>]
];

(* Five controls with one error each. Each must be refused by the check that is
   meant for it. A different failure does not count. *)
SetAttributes[rejects, HoldFirst];
rejects[test_, reason_String] := SameQ[Catch[test, rejected],
  Failure["FullRingCopies", <|"MessageTemplate" -> reason|>]];

controls[words_List, book_Association, lines_List, sample_Association] := Module[
  {badWord, split, broken, counts, result},
  badWord = ReplacePart[words, {1, 1, 1} -> 0];
  split = SelectFirst[lines, #[[3]] =!= {} &];
  broken = ReplacePart[split, {3, 1} -> {book["Total"] + 1, 0}];
  counts = sample["SharedCounts"];
  result = <|
    "OmittedButton" -> rejects[sender[badWord, "60", 0],
      "Wrong total weight or incomplete list of states."],
    "UnspentSplit" -> rejects[allocation[MapAt[Append[{0, 0}], split, 3], book, book["Groups"], False],
      "A split reply needs exactly two integer counts."],
    "NegativeD3" -> rejects[allocation[broken, book, book["Groups"], False],
      "A shared group uses more draws than it has."],
    "WrongOpticalRow" -> rejects[complete[{1, 0, 0}, counts, book["Total"],
      book["Detail"]["SoloTickets"], 40218827/10^12], "A singleton remainder missed its positive bound."],
    "MissingSoloTicket" -> rejects[complete[sample["Target"], counts, book["Total"],
      book["Detail"]["SoloTickets"] - 1, 40218827/10^12],
      "The solo probabilities fail normalization or exact recovery."]|>;
  require[AllTrue[Values[result], TrueQ], "A rejection control failed."];
  result
];

FullRingCopies[w_Association] := Catch[Module[
  {packet, s60, s30, a60, a30, all, no6, no24, runs, counts, sizes, picture, tests,
   minima, units, byButton, margin},
  require[w["Buttons"] === (buttons /. 0 -> "UP") && Dimensions[w["Edges"]] === {36, 2} &&
    DuplicateFreeQ[w["Edges"]] && AllTrue[{"60", "30"},
      Dimensions[w["Tables"][#]] === {10, 36, 3} && FreeQ[w["Tables"][#], _Real] &],
    "Expected both exact full-ring optical tables."];
  packet = readPacket[];
  {s60, a60} = Lookup[packet["60"], {"Sender", "Receiver"}];
  {s30, a30} = Lookup[packet["30"], {"Sender", "Receiver"}];
  require[AllTrue[{s60, s30, a60, a30}, ListQ],
    "Unrecognized content of Data/ring-strategies.json."];
  all = sender[s60, "60", 0];
  no6 = sender[s30, "30", 0];
  no24 = sender[s30, "30", 18];
  runs = {
    replay[w, "60", all, all["Groups"], a60, {0, 9, 18}, 40218827/10^12],
    replay[w, "30", no6, no6["Groups"], a30, {0}, 1599515/10^12],
    replay[w, "30", no24, no6["Groups"], a30, {18}, 1599515/10^12]};
  counts = #["Count"] & /@ runs;
  sizes = #["Groupings"] & /@ {all, no6, no24};
  require[counts === {1080, 972, 972} && sizes === {156, 85, 85},
    "Unexpected number of restored entries or sender words."];
  minima = #["Minimum"] & /@ runs;
  units = trillionths /@ minima;
  byButton = trillionths /@ First[runs]["ButtonMinima"];
  margin = First[runs]["Margin60"];
  require[units === {40218827, 1599515, 1599515} &&
    Min[byButton] === First[units] && Last[margin] === First[units],
    "The exact minima disagree with the expected ones or with the example."];
  picture = pictured[all, First[runs]];
  tests = controls[s60, all, a60, picture];
  Join[picture, <|"PacketOK" -> True, "FullTableChecked" -> True,
    "Cases" -> {"60 all", "30 omit 6", "30 omit 24"}, "Groupings" -> sizes,
    "Remainders" -> counts, "ProbabilitiesRestored" -> Total[counts],
    "ExactMinima" -> minima, "MinimumTrillionths" -> units, "Margin60" -> margin,
    "ButtonMinima60" -> MapThread[List, {w["Buttons"], byButton}],
    "RejectionControls" -> tests|>]
], rejected];

FullRingCopies[] := Module[{source = FileNameJoin[{folder, "FullRingWitness.wl"}], w},
  If[!MemberQ[$Packages, "FullRingWitness`"] && FileExistsQ[source], Get[source]];
  If[!MemberQ[$Packages, "FullRingWitness`"],
    Return[Failure["FullRingCopies",
      <|"MessageTemplate" -> "Expected FullRingWitness.wl in the same folder."|>], Module]];
  w = FullRingWitness`FullRingWitness[];
  If[FailureQ[w], w, FullRingCopies[w]]
];
FullRingCopies[___] := Failure["FullRingCopies",
  <|"MessageTemplate" -> "Expected no argument or the result of FullRingWitness[]."|>];

End[];
EndPackage[];
