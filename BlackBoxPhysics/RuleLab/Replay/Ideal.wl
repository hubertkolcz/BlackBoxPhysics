(* ::Package:: *)

(* Classical copies of the ring of nine pentagons without losses
   (slides 69, 74 to 76 and 81 to 83).

   Data/ring-strategies.json holds two finished codes with four symbols: one for
   ten states at 60 degrees and one for nine states at 30 degrees. This replay
   turns the integers into complete codes, compares every click chance with the
   exact table and puts a matching lower bound beside each number of symbols. A
   fifth symbol restores the state that is missing at 30 degrees. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Ideal`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] checks the copies with four symbols and both extensions to five symbols from the files in the folder root. The key \"OK\" of the result is True if every check holds.";
IdealSimulationCase::usage = "IdealSimulationCase[root, name] gives the target table, the code and the names of its axes for one copy. The name is \"60-full\", \"30-omit6\", \"30-omit24\", \"30-add6\" or \"30-add24\".";

Begin["`Private`"];

need[test_, why_String, details_: <||>] := If[!TrueQ[test],
  Throw[Join[<|"OK" -> False, "Reason" -> why|>, details], rejected]];
zero[x_] := TrueQ[Expand[x] === 0] || TrueQ[RootReduce[x] === 0];

(* The states by number. 0 stands for the state psi, which the program calls "UP". *)
stateIDs = {0, 1, 2, 6, 10, 11, 15, 19, 20, 24};
schema = "BlackBoxPhysics.RingStrategies.v1";
cases = {"60-full", "30-omit6", "30-omit24", "30-add6", "30-add24"};

(* ---------- inputs ---------- *)

inputs[root_] := Module[{program, data, packet, w},
  program = FileNameJoin[{root, "Programs", "FullRingWitness.wl"}];
  data = FileNameJoin[{root, "Data", "ring-strategies.json"}];
  need[FileExistsQ[program] && FileExistsQ[data],
    "Missing Programs/FullRingWitness.wl or Data/ring-strategies.json"];
  packet = Import[data, "RawJSON"];
  need[AssociationQ[packet] && packet["Schema"] === schema && packet["StateIDs"] === stateIDs &&
    AllTrue[{"30", "60"}, AssociationQ[packet[#]] &], "Unrecognized content of Data/ring-strategies.json"];
  If[Length[DownValues[FullRingWitness`FullRingWitness]] === 0,
    Block[{$ContextPath = {"System`"}}, Get[program]]];
  w = FullRingWitness`FullRingWitness[];
  need[AssociationQ[w] && w["Dimensions"] === {10, 36, 3} && w["Buttons"] === (stateIDs /. 0 -> "UP") &&
    DuplicateFreeQ[w["Edges"]] && Dimensions[w["Edges"]] === {36, 2}, "Unexpected states or settings"];
  {w, packet}
];

(* ---------- the sender ---------- *)

(* Turn the ring by d events. The state psi stays. *)
shift[x_Integer, d_Integer] := If[x === 0, 0, 1 + Mod[x - 1 + d, 27]];
(* Lexicographic order of groups. A group comes before its extensions. *)
key[group_List] := FromDigits[PadRight[group + 1, Length[stateIDs]], 28];
index[items_, x_] := Module[{p = FirstPosition[items, x, Missing["Absent"], {1}]},
  need[ListQ[p], "Unknown state, group or setting"];
  First[p]
];

(* A word gives each state a symbol from 1 to 4 and has a weight. The digit 0
   marks a state that is not in the list. It is never sent. States with the same
   symbol form a group. A group with one state is solo. *)
book[words_, offset_, omit_] := Module[
  {ids, menu, digits, weights, order, encoder, groups, entries, mass, shared, solo},
  need[ListQ[words] && Length[words] === If[omit === None, 156, 85] &&
    AllTrue[words, MatchQ[#, {_List, _Integer?Positive}] &], "Invalid sender records"];
  digits = words[[All, 1]];
  weights = words[[All, 2]];
  need[Dimensions[digits] === {Length[weights], Length[stateIDs]} &&
    AllTrue[Flatten[digits], IntegerQ[#] && 0 <= # <= 4 &], "Invalid sender alphabet"];
  ids = shift[#, offset] & /@ stateIDs;
  menu = DeleteCases[stateIDs, omit];
  order = index[ids, #] & /@ menu;
  encoder = digits[[All, order]];
  need[Sort[ids] === stateIDs && Min[encoder] >= 1 &&
    AllTrue[digits, Sort[Pick[ids, Unitize[#], 1]] === menu &], "The words do not name the expected states"];
  groups = Table[Pick[menu, row, k], {row, encoder}, {k, 4}];
  entries = Flatten[Table[{g, weights[[i]]},
    {i, Length[weights]}, {g, DeleteCases[groups[[i]], {}]}], 1];
  mass = GroupBy[entries, (key[First[#]] &) -> Last, Total];
  shared = SortBy[DeleteDuplicates[Select[entries[[All, 1]], Length[#] > 1 &]], key];
  solo = Lookup[mass, key[{#}], 0] & /@ menu;
  need[VectorQ[solo, IntegerQ] && Min[solo] >= 0 && Length[shared] > 0, "Invalid group totals"];
  <|"Menu" -> menu, "Weights" -> weights, "Total" -> Total[weights], "Encoder" -> encoder,
    "Groups" -> groups, "Mass" -> mass, "Shared" -> shared, "Solo" -> solo|>
];

(* ---------- the receiver ---------- *)

(* Counts of the three detectors for every shared group and setting. A stored
   line is {setting, one reply for each group, splits}. The reply x takes its
   counts of detectors 1 and 2 from the splits. The offsets turn the stored
   settings into the other ones. If a turn reverses the two events of a setting,
   detectors 1 and 2 change places. *)
allocations[b_, base_, lines_, offsets_, edges_] := Module[
  {groups = b["Shared"], totals = b["Mass"], counts, seen, turned, positions, origin, ordered, j,
   pattern, pairs, split, n, reply, perm, ng = Length[base], ny = Length[edges]},
  need[ListQ[lines] && Length[lines] Length[offsets] === ny, "Missing receiver records"];
  counts = ConstantArray[-1, {ng, ny, 3}];
  seen = ConstantArray[False, ny];
  Do[
    turned = Sort /@ Map[shift[#, off] &, base, {2}];
    need[SortBy[turned, key] === groups, "The turned groups are not the groups of the sender"];
    positions = index[groups, #] & /@ turned;
    Do[
      need[MatchQ[line, {{_Integer, _Integer}, _String, _List}], "Malformed receiver record"];
      origin = line[[1]];
      pattern = Characters[line[[2]]];
      pairs = line[[3]];
      need[MemberQ[edges, origin] && Length[pattern] === ng &&
        AllTrue[pattern, MemberQ[{"1", "2", "3", "x"}, #] &] &&
        Count[pattern, "x"] === Length[pairs] &&
        AllTrue[pairs, MatchQ[#, {_Integer, _Integer}] && Min[#] >= 0 &], "Invalid receiver pattern"];
      ordered = shift[#, off] & /@ origin;
      j = index[edges, Sort[ordered]];
      need[!seen[[j]], "Repeated setting"];
      seen[[j]] = True;
      split = 0;
      perm = If[OrderedQ[ordered], {1, 2, 3}, {2, 1, 3}];
      Do[
        n = totals[key[turned[[i]]]];
        reply = If[pattern[[i]] === "x",
          split++;
          Append[pairs[[split]], n - Total[pairs[[split]]]],
          n UnitVector[3, FromDigits[pattern[[i]]]]];
        need[Min[reply] >= 0 && Total[reply] === n, "A shared group uses more draws than it has",
          <|"Group" -> turned[[i]], "Setting" -> j|>];
        counts[[positions[[i]], j]] = reply[[perm]],
        {i, ng}],
      {line, lines}],
    {off, offsets}];
  need[And @@ seen && Min[counts] >= 0, "Missing shared response"];
  counts
];

(* ---------- a complete code ---------- *)

(* The expected number of draws and the totals of the three detectors over all
   shared groups and settings, by angle and missing state. They notice a changed
   number in the data and enter no calculation. *)
expectedTotals = <|
  {"60", None} -> {100000010, {4640372723, 4708323766, 3740582967}},
  {"30", 6} -> {99999999, {4479495455, 4440830169, 3700183936}},
  {"30", 24} -> {99999999, {4462152336, 4458173288, 3700183936}}|>;

(* The solo draws of a state give what the shared draws leave open. The result is
   a code in the form of ClassicalSimulationCertificateQ. *)
makeCandidate[w_, packet_, angle_, omit_] := Module[
  {base, b, lines, offsets, menu, idx, edges, shared, solo, unit, target, joint, spent, resid, bad, law,
   single, decoder, code, constant, marginal, s, ratio, sample, weight, minimum, scaled, choice, where},
  base = book[packet[angle]["Sender"], 0, If[angle === "60", None, 6]];
  b = If[omit === 24, book[packet[angle]["Sender"], 18, 24], base];
  lines = packet[angle]["Receiver"];
  offsets = Which[angle === "60", {0, 9, 18}, omit === 24, {18}, True, {0}];
  menu = b["Menu"];
  idx = index[stateIDs, #] & /@ menu;
  edges = w["Edges"];
  shared = b["Shared"];
  solo = b["Solo"];
  unit = b["Total"];
  target = w["Tables"][angle][[idx]];
  joint = allocations[b, base["Shared"], lines, offsets, edges];
  need[{unit, Total[joint, 2]} === expectedTotals[{angle, omit}],
    "A number in Data/ring-strategies.json is not the expected one"];
  spent = Table[Total[Pick[joint, MemberQ[#, x] & /@ shared, True]], {x, menu}];
  need[Dimensions[spent] === Dimensions[target] &&
    And @@ MapThread[Function[{row, m}, AllTrue[row, Total[#] + m === unit &]], {spent, solo}],
    "Shared and solo draws do not account for every state"];
  resid = Map[Expand, target - spent/unit, {3}];
  bad = FirstPosition[Map[TrueQ[# >= 0] &, resid, {3}], False, Missing["NoMismatch"], {3}];
  If[!MissingQ[bad], need[False, "Negative residual", <|"Index" -> bad|>]];
  constant = ConstantArray[{1, 0, 0}, Length[edges]];
  single = Table[
    marginal = solo[[i]]/unit;
    need[AllTrue[resid[[i]], zero[Total[#] - marginal] &], "Singleton mass mismatch"];
    If[marginal === 0,
      need[AllTrue[Flatten[resid[[i]]], zero], "A state without solo draws has a remainder"];
      constant,
      Map[Expand, resid[[i]]/marginal, {2}]],
    {i, Length[menu]}];
  law[g_List] := Which[
    g === {}, constant,
    Length[g] === 1, single[[index[menu, First[g]]]],
    True, joint[[index[shared, g]]]/b["Mass"][key[g]]];
  decoder = Map[law, b["Groups"], {2}];
  code = <|"Alphabet" -> Range[4], "Weights" -> b["Weights"]/unit,
    "Encoder" -> b["Encoder"], "Decoder" -> decoder|>;
  need[Dimensions[decoder] === {Length[b["Weights"]], 4, Length[edges], 3} && FreeQ[decoder, _Real],
    "Malformed conditional distributions"];
  (* The smallest chance left for solo draws. It is positive, so no reply is
     negative. It is given in whole trillionths. *)
  minimum = Min[Flatten[resid]];
  scaled = Floor[10^12 minimum];
  need[IntegerQ[scaled] && scaled <= 10^12 minimum < scaled + 1 &&
    AllTrue[Flatten[resid], TrueQ[# >= minimum] &] && MemberQ[Flatten[resid], minimum],
    "Uncertified minimum joint residual"];
  where = FirstPosition[resid, minimum, Missing["MissingMinimum"], {3}];
  need[ListQ[where], "Cannot locate the minimum"];
  (* One worked entry at 60 degrees: state 2, setting (20,21), detector 3. *)
  sample = <||>;
  If[angle === "60",
    s = index[menu, 2];
    choice = index[edges, {20, 21}];
    weight = solo[[s]];
    ratio = single[[s, choice, 3]];
    need[weight > 0 && zero[Sum[code["Weights"][[d]] code["Decoder"][[d, code["Encoder"][[d, s]], choice, 3]],
        {d, Length[code["Weights"]]}] - target[[s, choice, 3]]],
      "The worked entry does not recover the target"];
    sample = <|"State" -> 2, "Setting" -> {20, 21}, "SharedD3" -> spent[[s, choice, 3]],
      "SoloWeight" -> weight, "ConditionalD3WholeTrillionths" -> Floor[10^12 ratio],
      "TargetD3WholeTrillionths" -> Floor[10^12 target[[s, choice, 3]]]|>];
  <|"Target" -> target, "Code" -> code, "States" -> w["Buttons"][[idx]], "Settings" -> edges,
    "Outputs" -> {"D1", "D2", "D3"}, "Evidence" -> <|"SenderTotal" -> unit, "SharedGroups" -> Length[shared],
      "MinimumJointWholeTrillionths" -> scaled, "MinimumIndex" -> where, "Example" -> sample|>|>
];

(* A fifth symbol is sent only for the missing state. The receiver then replies
   with the exact chances of that state. *)
complete[w_, base_, state_] := Module[{i, table, old, new},
  i = index[stateIDs, state];
  table = w["Tables"]["30"];
  old = base["Code"];
  need[Delete[w["Buttons"], i] === base["States"], "Another state is missing"];
  new = <|"Alphabet" -> Range[5], "Weights" -> old["Weights"],
    "Encoder" -> (Insert[#, 5, i] & /@ old["Encoder"]),
    "Decoder" -> (Append[#, table[[i]]] & /@ old["Decoder"])|>;
  <|"Target" -> table, "Code" -> new, "States" -> w["Buttons"], "Settings" -> w["Edges"],
    "Outputs" -> base["Outputs"], "Evidence" -> <|"RestoredState" -> state, "RestoredIndex" -> i|>|>
];

one[w_, packet_, name_] := Switch[name,
  "60-full", makeCandidate[w, packet, "60", None],
  "30-omit6", makeCandidate[w, packet, "30", 6],
  "30-omit24", makeCandidate[w, packet, "30", 24],
  "30-add6", complete[w, makeCandidate[w, packet, "30", 6], 6],
  "30-add24", complete[w, makeCandidate[w, packet, "30", 24], 24],
  _, need[False, "Unknown case. Use one of " <> StringRiffle[cases, ", "]]];

IdealSimulationCase[root_String, name_String] := Catch[
  Module[{w, packet}, {w, packet} = inputs[root]; one[w, packet, name]], rejected];
IdealSimulationCase[___] := <|"OK" -> False, "Reason" -> "Expected the folder RuleLab and the name of a case"|>;

(* ---------- checks ---------- *)

check[item_, capacity_, lower_] := Module[{target = item["Target"], report},
  report = ClassicalSimulationCertificateQ[target, item["Code"], "Report"];
  need[AssociationQ[report] && TrueQ[report["Valid"]] && report["Checked"] === (Times @@ Dimensions[target]) &&
    report["Used"] === capacity && report["Capacity"] === capacity && lower === capacity,
    "The code or the matching lower bound failed",
    If[AssociationQ[report], KeyTake[report, {"FirstMismatch", "Reason"}], <||>]];
  Join[item["Evidence"], KeyTake[report, {"Valid", "Checked", "Draws", "Used", "Capacity", "MaximumGroups"}],
    <|"States" -> item["States"], "Shape" -> Dimensions[target], "Lower" -> lower,
      "Upper" -> report["Used"], "Minimum" -> lower|>]
];

(* Control: a valid code whose fifth symbol gives a wrong first reply. The check
   must find exactly this entry. *)
negative[item_] := Module[{code = item["Code"], target = item["Target"], i, decoder, probe, report},
  i = item["Evidence"]["RestoredIndex"];
  probe = If[zero[1 - target[[i, 1, 1]]], {0, 1, 0}, {1, 0, 0}];
  decoder = code["Decoder"];
  Do[decoder[[j, 5, 1]] = probe, {j, Length[decoder]}];
  report = ClassicalSimulationCertificateQ[target, Join[code, <|"Decoder" -> decoder|>], "Report"];
  need[AssociationQ[report] && report["Valid"] === False && report["Reason"] === "Mismatch" &&
    report["FirstMismatch"] === {i, 1, 1} && zero[report["Actual"] - First[probe]] &&
    zero[report["Target"] - target[[i, 1, 1]]], "The wrong fifth symbol was not found"];
  KeyTake[report, {"Reason", "FirstMismatch"}]
];

Replay[root_String] := Catch[Module[
  {w, packet, all, restricted, larger, lower, report = <||>, bad, name, out},
  {w, packet} = inputs[root];
  all = one[w, packet, "60-full"];
  AssociateTo[report, "60-full" -> check[all, 4, w["LabelLowerBounds"]["60"]]];
  lower = w["Base"]["30"]["LabelLowerBound"];
  Do[
    name = ToString[omit];
    restricted = makeCandidate[w, packet, "30", omit];
    need[Complement[w["Base"]["30"]["Buttons"], restricted["States"]] === {},
      "A state that the lower bound needs is missing"];
    AssociateTo[report, ("30-omit" <> name) -> check[restricted, 4, lower]];
    larger = complete[w, restricted, omit];
    AssociateTo[report, ("30-add" <> name) -> check[larger, 5, w["LabelLowerBounds"]["30"]]];
    If[omit === 24, bad = negative[larger]],
    {omit, {6, 24}}];
  need[Sort[Keys[report]] === Sort[cases], "A case is missing"];
  out = <|"OK" -> True, "Schema" -> schema, "Settings" -> w["Edges"],
    "Outputs" -> all["Outputs"], "Cases" -> report, "WrongExtension" -> bad,
    "Scope" -> "Tables without losses at 60 and 30 degrees. The lower bounds come from FullRingWitness. Each code is checked against all entries."|>;
  need[FreeQ[out, _Missing | _Failure | _Rational | _Real], "A result is not an integer, a string or a truth value"];
  out
], rejected];
Replay[___] := <|"OK" -> False, "Reason" -> "Expected the folder RuleLab as one string"|>;

End[];
EndPackage[];
