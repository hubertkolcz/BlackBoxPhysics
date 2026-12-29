(* ::Package:: *)

(* The ring of nine pentagons with and without losses (slides 78 to 82).

   Without losses: a list of charged clicks shows that four symbols are too few
   at 30 degrees, and three at 60 degrees. The list and the exact table go to
   ClassicalSimulationBounds, which returns the conflicts and the lower bound.

   With losses: 19 of 20 photons are detected and silence is a fourth outcome.
   The folder Data/loss holds a finished code with four symbols for each angle.
   The replay rebuilds the code and compares all 1,440 chances with the exact
   table. A mixture of two codes covers the smaller losses at 60 degrees. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Loss`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] checks the two lower bounds without losses and the copies with four symbols at 5 percent loss from the files in the folder root. The key \"OK\" of the result is True if every check holds.";

Begin["`Private`"];

require[condition_, message_String, info_: <||>] := If[!TrueQ[condition],
  Throw[Join[<|"OK" -> False, "Reason" -> message|>, info], invalid]];
same[a_, b_] := TrueQ[a === b] || TrueQ[Expand[a - b] === 0] || TrueQ[RootReduce[a - b] === 0];
fraction[x_] := <|"Numerator" -> ToString[Numerator[x], InputForm],
  "Denominator" -> ToString[Denominator[x], InputForm]|>;
(* An exact number between two neighbouring whole numbers of trillionths. *)
interval[x_] := Module[{k = 10^12, u},
  u = Floor[k x];
  require[IntegerQ[u] && u <= k x < u + 1, "Uncertified interval"];
  <|"WholeTrillionths" -> u, "ExclusiveUpperTrillionths" -> u + 1|>
];

(* Load a program or replay once and leave the context path as it was. *)
SetAttributes[loadOnce, HoldFirst];
loadOnce[symbol_, path_] := If[Length[DownValues[symbol]] === 0,
  require[FileExistsQ[path], "Missing file " <> FileNameTake[path, -2]];
  Block[{$ContextPath = {"System`"}}, Get[path]]];

(* ---------- the data files ---------- *)

(* The files hold only whole numbers. No text is evaluated and no decimal read. *)
readRows[folder_, name_, header_, count_] := Module[{path, text, lines, raw},
  path = FileNameJoin[{folder, name}];
  require[FileExistsQ[path], "Missing input", <|"File" -> name|>];
  text = Import[path, "Text", CharacterEncoding -> "UTF8"];
  require[StringQ[text], "Unreadable input", <|"File" -> name|>];
  lines = StringSplit[StringReplace[text, {"\r\n" -> "\n", "\r" -> "\n"}], "\n"];
  require[Length[lines] === count + 1 && First[lines] === header,
    "Unexpected header or row count", <|"File" -> name|>];
  raw = StringSplit[#, ","] & /@ Rest[lines];
  require[Dimensions[raw] === {count, 1 + StringCount[header, ","]} &&
    (StringRiffle[#, ","] & /@ raw) === Rest[lines], "Missing or extra fields", <|"File" -> name|>];
  raw
];
integers[raw_] := (
  require[AllTrue[Flatten[raw], StringMatchQ[#, DigitCharacter ..] &], "Expected unsigned decimal integers"];
  Map[FromDigits, raw, {2}]);

(* A group of states is stored as a binary number. Its lowest bit is the first
   state. Each line of sender.csv is one draw: a weight and the groups that get
   the symbols A to D. The weights in groups.csv are calculated again here. *)
readSender[folder_, buttons_] := Module[
  {src, g, id, counts, weights, denom, marks, bits, words, rows, encoder, mu, shared, singles,
   n = Length[buttons]},
  src = integers[readRows[folder, "sender.csv", "weight,total,A,B,C,D", 198]];
  g = readRows[folder, "groups.csv", "code,members,weight,total", 147];
  counts = integers[g[[All, {1, 3, 4}]]];
  id = counts[[All, 1]];
  denom = Total[src[[All, 1]]];
  require[Min[src[[All, 1]]] > 0 && Union[src[[All, 2]]] === {denom} &&
    Union[counts[[All, 3]]] === {denom}, "Invalid sender weights or denominators"];
  weights = src[[All, 1]]/denom;
  marks = src[[All, 3 ;; 6]];
  require[id === Union[Flatten[marks]] && Min[id] > 0 && Max[id] < 2^n,
    "The groups of the two files differ"];
  bits = Reverse[IntegerDigits[#, 2, n]] & /@ id;
  require[(StringRiffle[ToString /@ Pick[buttons, #, 1], " "] & /@ bits) === g[[All, 2]],
    "The names of the states disagree with the binary numbers"];
  words = Map[First @ FirstPosition[id, #] &, marks, {2}];
  rows = bits[[#]] & /@ words;
  require[AllTrue[rows, Total[#] === ConstantArray[1, n] &], "A draw does not give each state one symbol"];
  encoder = Map[First @ FirstPosition[#, 1] &, Transpose /@ rows, {2}];
  require[Dimensions[encoder] === {Length[weights], n} && AllTrue[encoder, Union[#] === Range[4] &],
    "Every draw must use all four symbols"];
  mu = weights . (Function[word, Total[UnitVector[Length[id], #] & /@ word]] /@ words);
  require[Min[mu] > 0 && mu === counts[[All, 2]]/denom && mu . bits === ConstantArray[1, n],
    "The group weights do not follow from the draws"];
  shared = Select[Range[Length[id]], Total[bits[[#]]] > 1 &];
  require[Complement[2^Range[0, n - 1], id] === {} && Length[shared] === Length[id] - n,
    "Every state must have a symbol of its own on some draw"];
  singles = First @ FirstPosition[id, #] & /@ (2^Range[0, n - 1]);
  <|"Alphabet" -> Range[4], "Weights" -> weights, "Encoder" -> encoder,
    "Words" -> words, "Groups" -> id, "Incidence" -> bits, "Mass" -> mu,
    "Shared" -> shared, "Singles" -> singles, "Denominator" -> denom|>
];

(* ---------- without losses: the lower bounds ---------- *)

(* The table is calculated a second time with PrepareMeasureBehavior from
   normalized vectors. FullRingWitness uses whole-number vectors instead. *)
ideal[w_, angle_] := Module[{rotation, states, bases, t, reference},
  rotation = RotationMatrix[FromDigits[angle] Degree, {0, 0, 1}];
  states = Normalize /@ w["Preparations"];
  bases = Map[Function[v, rotation . Normalize[v]], w["Frames"], {2}];
  t = PrepareMeasureBehavior[states, bases];
  reference = w["Tables"][angle];
  require[Dimensions[t] === {10, 36, 3} && FreeQ[t, _Real] &&
    AllTrue[Flatten[t - reference], same[#, 0] &], "The two tables differ", <|"Angle" -> angle|>];
  (* The two tables are equal. The shorter form is used from here on. *)
  reference
];

(* Put the charges of the program at their places in the full table. The package
   finds the conflicts and the bound without knowing the ones of the program. *)
idealBound[w_, t_, angle_, kind_] := Module[
  {sheet = w[kind][angle], rows, cols, fees, labels, result, clique, found, cost, indices, delta,
   good, bad, firstPair, reported, rowsInClique},
  rows = First @ FirstPosition[w["Buttons"], #] & /@ sheet["Buttons"];
  cols = First @ FirstPosition[w["Edges"], #] & /@ Values[w["Columns"]];
  fees = ConstantArray[0, Dimensions[t]];
  Do[fees[[rows[[i]], cols[[j]], d]] = 1,
    {i, Length[rows]}, {j, Length[cols]}, {d, sheet["Charges"][[i, j]]}];
  require[Total[Flatten[fees]] === sheet["ChargedPorts"], "A charged detector was lost"];
  labels = {w["Buttons"], w["Edges"], {"D1", "D2", "D3"}};
  result = ClassicalSimulationBounds[t, "Names" -> labels, "Penalty" -> fees, "PartitionLimit" -> 0];
  require[AssociationQ[result] && AssociationQ[result["Conflicts"]], "The package found no conflicts"];
  clique = result["Conflicts"];
  rowsInClique = clique["Rows"];
  found = clique["Pairs"];
  delta = clique["MinimumCharge"];
  require[Sort[rowsInClique] === Sort[rows] && delta === 1 && Length[found] > 0 &&
    Sort[Sort /@ Lookup[found, "Rows"]] === Subsets[Sort[rows], {2}],
    "The conflicts do not cover exactly the selected pairs of states"];
  good[tensor_, rec_] := With[{pair = rec["Rows"], j = rec["Setting"]},
    IntegerQ[j] && 1 <= j <= Length[w["Edges"]] && tensor[[pair, j]] === rec["Costs"] &&
      Min[Total[tensor[[pair, j]]]] >= delta];
  require[AllTrue[found, good[fees, #] &], "A conflict does not charge every reply"];
  (* Control: remove the charge of detector 1 from the first conflict. The record
     holds the changed charges, so only the test of all replies can refuse it. *)
  firstPair = First[found];
  bad = fees;
  Do[bad[[i, firstPair["Setting"], 1]] = 0, {i, firstPair["Rows"]}];
  require[!good[bad, Join[firstPair, <|"Costs" -> bad[[firstPair["Rows"], firstPair["Setting"]]]|>]] &&
    Min[Total[bad[[firstPair["Rows"], firstPair["Setting"]]]]] === 0,
    "The broken conflict was not rejected"];
  cost = Flatten[t] . Flatten[fees];
  require[same[cost, clique["Target"]] && same[cost, sheet["Penalty"]] &&
    result["Lower"] === Ceiling[Length[rows] - cost/delta] &&
    result["Lower"] === w["LabelLowerBounds"][angle] &&
    cost < delta (Length[rows] - sheet["LabelsTested"]), "Lower bound or penalty of the light differs"];
  indices = Position[fees, 1, {3}];
  reported = Function[rec, <|"Rows" -> rec["Rows"], "Setting" -> rec["Setting"],
    "OrderedPair" -> w["Edges"][[rec["Setting"]]], "Costs" -> rec["Costs"]|>] /@ found;
  <|"Shape" -> Dimensions[t], "ProjectionEntriesChecked" -> Times @@ Dimensions[t],
    "Sheet" -> kind, "SourceIDs" -> sheet["Buttons"], "ChargedIndices" -> indices,
    "Conflicts" -> reported, "Pairs" -> Length[reported], "Penalty" -> interval[cost],
    "CapacityTested" -> sheet["LabelsTested"], "Floor" -> delta (Length[rows] - sheet["LabelsTested"]),
    "Lower" -> result["Lower"], "SearchStatus" -> result["SearchStatus"],
    "BrokenPairRejected" -> True|>
];

(* ---------- with losses: the copies ---------- *)

(* The expected totals of the three detectors in each file. They notice a changed
   count and enter no calculation. *)
expectedTotals = <|
  "30" -> {438869321157598, 436668040226844, 356242497475286},
  "60" -> {431736849751083, 436161784838125, 358139983170158}|>;

(* The stored counts give the clicks of every group with two or more states. The
   rest of the group weight is silence. One reply law serves the whole group. *)
readShared[folder_, angle_, edges_, book_] := Module[
  {raw, ids, keys, triples, unit, ng, ny = Length[edges]},
  ids = book["Groups"][[book["Shared"]]];
  ng = Length[ids];
  raw = integers[readRows[folder, "portions-" <> angle <> ".csv",
    "setting,first,second,group,D1,D2,D3,unit", ny ng]];
  keys = Flatten[Table[Join[{j}, edges[[j]], {g}], {j, ny}, {g, ids}], 1];
  require[raw[[All, 1 ;; 4]] === keys, "Lines are missing, repeated or out of order", <|"Angle" -> angle|>];
  require[Total[raw[[All, 5 ;; 7]]] === expectedTotals[angle], "A stored count is not the expected one",
    <|"Angle" -> angle|>];
  unit = First[raw][[8]];
  require[unit > 0 && Union[raw[[All, 8]]] === {unit}, "Invalid unit"];
  triples = Transpose[Partition[raw[[All, 5 ;; 7]], ng], {2, 1, 3}]/unit;
  require[Dimensions[triples] === {ng, ny, 3}, "Invalid shape of the stored counts"];
  triples
];

(* A state alone in its group gets what the shared groups leave open. *)
assemble[book_, target_, triples_] := Module[
  {shared = book["Shared"], singles = book["Singles"], m = book["Mass"], inc = book["Incidence"],
   joint, used, remaining, laws, decoder, bad, position},
  joint = ConstantArray[0, Length[m]];
  joint[[shared]] = MapThread[Function[{block, mass},
    Map[Function[v, Append[v, mass - Total[v]]], block]], {triples, m[[shared]]}];
  require[Min[Flatten[joint[[shared]]]] >= 0, "The clicks of a group exceed its weight"];
  used = Table[Total[Pick[joint[[shared]], inc[[shared, x]], 1]], {x, Length[singles]}];
  remaining = Map[Expand, target - used, {3}];
  require[Dimensions[remaining] === Dimensions[target], "Invalid shape of the remainder"];
  bad = FirstPosition[Map[TrueQ[# >= 0] &, remaining, {3}], False, Missing["None"], {3}];
  If[!MissingQ[bad], require[False, "Negative singleton mass", <|"Index" -> bad|>]];
  require[And @@ MapThread[Function[{block, mass}, AllTrue[block, same[Total[#], mass] &]],
    {remaining, m[[singles]]}], "Singleton mass mismatch"];
  joint[[singles]] = remaining;
  laws = MapThread[Function[{block, mass}, block/mass], {joint, m}];
  require[FreeQ[laws, _Real] && AllTrue[Flatten[laws], TrueQ[0 <= # <= 1] &] &&
    AllTrue[Flatten[laws, 1], same[Total[#], 1] &], "Invalid conditional reply"];
  decoder = laws[[#]] & /@ book["Words"];
  require[Dimensions[decoder] === Join[{Length[book["Weights"]], Length[book["Alphabet"]]},
    Rest[Dimensions[target]]], "Invalid shape of the replies"];
  (* Group 5 holds the first and the third state, psi and state 2. *)
  position = First @ FirstPosition[book["Groups"], 5];
  <|"Code" -> Append[KeyTake[book, {"Alphabet", "Weights", "Encoder"}], "Decoder" -> decoder],
    "Group5" -> <|"Mass" -> fraction[m[[position]]],
      "D2Mass" -> fraction[joint[[position, 1, 2]]], "D2Conditional" -> fraction[laws[[position, 1, 2]]],
      "SilenceConditional" -> fraction[laws[[position, 1, 4]]]|>|>
];

lossCase[book_, t_, triples_, other_] := Module[
  {target, data, code, check, bad, wrong, omitted, swapped, expected, control, den = 20},
  target = Map[Append[19 #/den, 1/den] &, t, {2}];
  require[Dimensions[target] === {10, 36, 4}, "Invalid shape of the table with silence"];
  data = assemble[book, target, triples];
  code = data["Code"];
  check = ClassicalSimulationCertificateQ[target, code, "Report"];
  require[AssociationQ[check] && TrueQ[check["Valid"]] &&
    check["Checked"] === Times @@ Dimensions[target] && check["Capacity"] === 4 &&
    check["Used"] === 4 && check["Draws"] === Length[book["Weights"]],
    "The code misses the table with losses",
    If[AssociationQ[check], KeyTake[check, {"Reason", "FirstMismatch"}], <||>]];
  (* Three controls: a fifth symbol, a table without silence and the counts of the
     other angle. The last two must leave a negative chance. Another failure does
     not count. *)
  bad = Join[code, <|"Encoder" -> ReplacePart[code["Encoder"], {1, 1} -> 5]|>];
  wrong = ClassicalSimulationCertificateQ[target, bad, "Report"];
  require[AssociationQ[wrong] && wrong["Valid"] === False && wrong["Reason"] === "InvalidCode",
    "A symbol outside the alphabet was not refused"];
  omitted = Catch[assemble[book, Map[Append[#, 0] &, t, {2}], triples], invalid];
  swapped = Catch[assemble[book, target, other], invalid];
  expected[rec_] := AssociationQ[rec] && rec["OK"] === False &&
    rec["Reason"] === "Negative singleton mass" && Length[rec["Index"]] === 3;
  require[expected[omitted] && expected[swapped], "A wrong table or wrong counts left no negative chance"];
  control = <|"OutOfAlphabet" -> wrong["Reason"], "MissingLoss" -> omitted["Index"],
    "SwappedPortions" -> swapped["Index"]|>;
  <|"Shape" -> Dimensions[target], "Upper" -> check["Used"],
    "Checked" -> check["Checked"], "ClickEntries" -> Times @@ Dimensions[t],
    "SilenceEntries" -> Times @@ Take[Dimensions[t], 2], "Group5Setting1" -> data["Group5"],
    "Controls" -> control|>
];

(* Losses between 0 and 5 percent at 60 degrees. In each trial chance first
   picks one of two codes: the code without losses, which is never silent, or the
   code for 5 percent. x is the chance of the second code. *)
mixedCase[root_, w_, book_, t_, triples_] := Module[
  {x = 1/2, table, item, first, second, loss, target, code, check, cell, wrong},
  table[l_] := Map[Append[(1 - l) #, l] &, t, {2}];
  loadOnce[HubertKolcz`BlackBoxPhysics`RuleLab`Ideal`IdealSimulationCase,
    FileNameJoin[{root, "Replay", "Ideal.wl"}]];
  item = HubertKolcz`BlackBoxPhysics`RuleLab`Ideal`IdealSimulationCase[root, "60-full"];
  require[AssociationQ[item] && item["States"] === w["Buttons"] && item["Settings"] === w["Edges"] &&
    item["Target"] === t && AssociationQ[item["Code"]], "No code without losses for the same table"];
  first = item["Code"];
  second = assemble[book, table[1/20], triples]["Code"];
  require[first["Alphabet"] === second["Alphabet"], "The two codes use different symbols"];
  loss = x/20;
  target = table[loss];
  code = <|"Alphabet" -> first["Alphabet"],
    "Weights" -> Join[(1 - x) first["Weights"], x second["Weights"]],
    "Encoder" -> Join[first["Encoder"], second["Encoder"]],
    "Decoder" -> Join[Map[Append[#, 0] &, first["Decoder"], {3}], second["Decoder"]]|>;
  check = ClassicalSimulationCertificateQ[target, code, "Report"];
  require[AssociationQ[check] && TrueQ[check["Valid"]] &&
    check["Checked"] === Times @@ Dimensions[target] && check["Capacity"] === 4 &&
    check["Used"] === 4 && check["Draws"] === Length[code["Weights"]],
    "The mixed code misses its table",
    If[AssociationQ[check], KeyTake[check, {"Reason", "FirstMismatch"}], <||>]];
  (* Control: the same code misses the table for 5 percent. One state at one
     setting is enough to show it. *)
  cell = Join[code, <|"Encoder" -> code["Encoder"][[All, {1}]], "Decoder" -> code["Decoder"][[All, All, {1}]]|>];
  wrong = ClassicalSimulationCertificateQ[table[1/20][[{1}, {1}]], cell, "Report"];
  require[AssociationQ[wrong] && wrong["Valid"] === False && wrong["Reason"] === "Mismatch" &&
    wrong["FirstMismatch"] === {1, 1, 1}, "The mixed code was not rejected at another loss"];
  <|"Loss" -> fraction[loss], "LossyCodeWeight" -> fraction[x], "Symbols" -> check["Used"],
    "Valid" -> check["Valid"], "Shape" -> Dimensions[target], "Checked" -> check["Checked"],
    "SilenceEntries" -> Times @@ Take[Dimensions[t], 2], "Draws" -> check["Draws"],
    "OtherLossRejected" -> KeyTake[wrong, {"Reason", "FirstMismatch"}],
    "EveryWeight" -> "The mixed table and its target both change linearly with the weight x of the 5% code and agree at x = 1/2 and x = 1, so the same step holds for every x from 0 to 1, with a loss of 5x percent."|>
];

(* ---------- result ---------- *)

Replay[root_String] := Catch[Module[
  {folder = FileNameJoin[{root, "Data", "loss"}], w, book, angles = {"30", "60"}, tables, portions,
   conflicts, loss, result},
  loadOnce[FullRingWitness`FullRingWitness, FileNameJoin[{root, "Programs", "FullRingWitness.wl"}]];
  w = FullRingWitness`FullRingWitness[];
  require[AssociationQ[w] && w["Dimensions"] === {10, 36, 3} &&
    w["Buttons"] === {"UP", 1, 2, 6, 10, 11, 15, 19, 20, 24} &&
    Dimensions[w["Edges"]] === {36, 2} && First[w["Edges"]] === {1, 2} && DuplicateFreeQ[w["Edges"]],
    "Unexpected states or settings"];
  book = readSender[folder, w["Buttons"]];
  tables = AssociationMap[ideal[w, #] &, angles];
  require[First[tables["30"]] === First[tables["60"]], "The chances of psi changed with the angle"];
  conflicts = <|"30" -> idealBound[w, tables["30"], "30", "Six"],
    "60" -> idealBound[w, tables["60"], "60", "Base"]|>;
  portions = AssociationMap[readShared[folder, #, w["Edges"], book] &, angles];
  loss = <|"30" -> lossCase[book, tables["30"], portions["30"], portions["60"]],
    "60" -> Append[lossCase[book, tables["60"], portions["60"], portions["30"]],
      "Mixed" -> mixedCase[root, w, book, tables["60"], portions["60"]]]|>;
  result = <|"OK" -> True,
    "States" -> w["Buttons"], "Settings" -> w["Edges"], "Outcomes" -> {"D1", "D2", "D3", "silence"},
    "Draws" -> Length[book["Weights"]], "SenderDenominator" -> ToString[book["Denominator"], InputForm],
    "Groups" -> Length[book["Groups"]], "SharedGroups" -> Length[book["Shared"]],
    "Efficiency" -> fraction[19/20], "Ideal" -> conflicts, "Erasure" -> loss,
    "Scope" -> "Lower bounds without losses and copies with equal losses at all detectors. With losses no smallest number of symbols is claimed."|>;
  require[FreeQ[result, _Rational | _Real | _Missing | _Failure],
    "A result is not an integer, a string or a truth value"];
  result
], invalid];
Replay[___] := <|"OK" -> False, "Reason" -> "Expected the folder RuleLab as one string"|>;

End[];
EndPackage[];
