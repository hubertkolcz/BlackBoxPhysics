(* ::Package:: *)

(* A test of four symbols for the ring of nine at 30 degrees, with silence.

   Get["FullRingPlan.wl"]; FullRingPlan`FullRingPlan[]["Display"]

   Six states and six settings are used. FullRingWitness.wl gives the charged
   clicks and the exact chances of the light. Here a missing click, silence, is a
   fourth outcome and is charged too. Then four symbols pay at least 2, and light
   pays less than 2 only if enough photons are detected. The program finds this
   smallest efficiency and checks two plans with a fixed number of trials.
   Everything is calculated. Nothing is sampled and no trial is discarded. *)

BeginPackage["FullRingPlan`"];

FullRingPlan::usage =
  "FullRingPlan[] checks a test of four symbols at 30 degrees in which silence is an outcome, the detection efficiency that light needs to pay less than four symbols, and two plans with a fixed number of trials. FullRingPlan[w] uses a given result w of FullRingWitness[]. The result is an Association or a Failure.";

Begin["`Private`"];

folder = DirectoryName[ExpandFileName[$InputFileName]];
require[condition_, reason_String] := If[!TrueQ[condition],
  Throw[Failure["FullRingPlan", <|"MessageTemplate" -> reason|>], rejected]];

(* In each setting silence is charged like the detector listed here. This is a
   rule of the score. It does not say which detector stayed silent. *)
silencePorts = {1, 2, 1, 2, 1, 1};
expectedSilences = {{1, "D"}, {1, "F"}, {2, "B"}, {2, "E"},
                    {11, "A"}, {15, "D"}, {24, "C"}};
disjoint = {{{6, 11}, "A"}, {{2, 6}, "B"}, {{6, 24}, "C"},
            {{1, 6}, "D"}, {{11, 15}, "D"}, {{2, 15}, "E"}, {{1, 2}, "F"}};

(* For each pair of states exactly one setting charges every reply, and it
   must still do so when silence is a reply. The pairs must agree with the
   conflicts of the witness. The seven pairs in disjoint use 14 different cells,
   so at least seven silences have to be charged. *)
pairCheck[six_, names_, sheet_] := Module[
  {ids = six["Buttons"], pairs, found, clickCost, j, cells},
  pairs = Subsets[Range[Length[ids]], {2}];
  found = Table[
    clickCost = Table[Min[Total[sheet[[pair, c, 1 ;; 3]]]], {c, Length[names]}];
    require[Sort[clickCost] === {0, 0, 0, 0, 0, 1}, "A pair lacks a unique one-point conflict."];
    j = First[FirstPosition[clickCost, 1]];
    require[Min[Total[sheet[[pair, j]]]] === 1, "Silence escapes a pair conflict."];
    {ids[[pair]], names[[j]]}, {pair, pairs}];
  require[Length[found] === 15 &&
    found === ({#["Buttons"], #["Column"]} & /@ six["Witnesses"]) &&
    Complement[disjoint, found] === {}, "The pair witnesses differ from the charge sheet."];
  cells = Flatten[Table[Table[{b, entry[[2]]}, {b, entry[[1]]}], {entry, disjoint}], 1];
  require[Length[cells] === 14 && DuplicateFreeQ[cells],
    "The seven required pairs reuse a cell."];
  found
];

(* Four symbols split the six states into at most four groups. For each group
   take the cheapest reply in each setting. Fewer groups are never cheaper, so
   the 65 partitions into exactly four groups are enough. *)
partitionCost[sheet_, groups_] := Total[Flatten[Table[
  Min[Total[sheet[[group, j]]]], {group, groups}, {j, 6}]]];

partitionCheck[sheet_, locations_] := Module[{words, partitions, costs, reduced, minima},
  words = Select[Tuples[Range[4], 6], DeleteDuplicates[#] === Range[4] &];
  partitions = Table[Table[Pick[Range[6], word, label], {label, 4}], {word, words}];
  costs = partitionCost[sheet, #] & /@ partitions;
  require[Length[costs] === 65 && Count[costs, 2] === 55 && Count[costs, 3] === 10,
    "Unexpected cost distribution for four labels."];
  minima = Table[
    reduced = ReplacePart[sheet, Append[where, 4] -> 0];
    Min[partitionCost[reduced, #] & /@ partitions], {where, locations}];
  require[Length[minima] === 7 && AllTrue[minima, # < 2 &],
    "Deleting a charged silence did not break the two-point floor."];
  <|"Partitions" -> Length[partitions], "Floor" -> Min[costs],
    "CostTwo" -> Count[costs, 2], "CostThree" -> Count[costs, 3],
    "AfterOneDeletion" -> minima|>
];

(* The sum that light pays with visibility v and detection efficiency eta. All
   detectors lose the same share of photons. In a test the 20 charged cells are
   chosen with equal chance, fresh in each trial. The sender sees only the state.
   The receiver sees only the setting and one symbol. *)
lossSum[p_, ports_, silence_, v_, eta_] :=
  eta (v p + (1 - v) ports/3) + (1 - eta) silence;

(* Both risks are at most Exp[-n D(a||p)] with the relative entropy D. Between
   p1 and p0 = 1/10 its second derivative is at least 1/(p0 (1-p0)), so
   n (a-p)^2/(2 p0 (1-p0)) is a lower bound on the exponent. Each plan makes
   one decision after its last trial. *)
fixedPlan[design_, optical_, charges_, p_, ports_, silence_, floor_] := Module[
  {v, eta, trials, cutoff, upper, law, cases, loss, rate, a, p0, p1, scale, falseExp, missExp},
  {v, eta, trials, cutoff, upper} = design;
  cases = Length[optical];
  law = Append[eta (v # + (1 - v)/3), 1 - eta] & /@ optical;
  require[Dimensions[law] === {cases, 4} && FreeQ[law, _Real] &&
    AllTrue[law, RootReduce[Total[#] - 1] === 0 &] &&
    AllTrue[Flatten[law], 0 <= # <= 1 &], "Invalid four-outcome probabilities."];
  loss = Total[MapThread[Dot, {law, charges}]];
  require[RootReduce[loss - lossSum[p, ports, silence, v, eta]] === 0,
    "The four-outcome score disagrees with the formula for equal losses."];
  rate = loss/cases;
  p0 = floor/cases;
  p1 = upper/10^12;
  a = cutoff/trials;
  require[0 < rate <= p1 < a < p0 == 1/10 && IntegerQ[trials] && IntegerQ[cutoff],
    "The proposed cutoff does not separate the two charge rates."];
  scale = 2 p0 (1 - p0);
  falseExp = trials (a - p0)^2/scale;
  missExp = trials (a - p1)^2/scale;
  require[scale === 18/100 && falseExp > 16 && missExp > 3,
    "The bounds on the two risks do not hold."];
  <|"Visibility" -> N[v], "Efficiency" -> N[eta], "Triggers" -> trials,
    "RejectAtMost" -> cutoff, "PredictedSum" -> N[loss], "PredictedRate" -> N[rate],
    "AlternativeUpperTrillionths" -> upper, "FalseRejectionExponent" -> ToString[falseExp, InputForm],
    "MissExponent" -> ToString[missExp, InputForm]|>
];

FullRingPlan[w_Association] := Catch[Module[
  {six, ids, names, columns, clicks, ports, active, mask, locations, sheet, menu, found,
   enumeration, rows, cols, optical, charges, p, threshold, designs, plans, risks, display},
  require[AssociationQ[w["Six"]] && AssociationQ[w["Six"]["30"]] && AssociationQ[w["Columns"]],
    "Expected the result of FullRingWitness[]."];
  six = w["Six"]["30"];
  ids = six["Buttons"];
  names = Keys[w["Columns"]];
  columns = Values[w["Columns"]];
  clicks = six["Charges"];
  require[ids === {1, 2, 6, 11, 15, 24} && names === {"A", "B", "C", "D", "E", "F"} &&
    columns === {{2, 3}, {5, 6}, {7, 8}, {18, 19}, {20, 21}, {22, 23}} &&
    Dimensions[clicks, 2] === {6, 6} && six["LabelsTested"] === 4 && six["Floor"] === 2 &&
    AllTrue[Flatten[clicks, 1], ListQ[#] && Length[#] < 3 &&
      Union[#] === # && Complement[#, {1, 2, 3}] === {} &],
    "Expected the charges of six states at 30 degrees."];
  ports = Length[Flatten[clicks]];
  active = Select[Tuples[Range[6], 2], Extract[clicks, #] =!= {} &];
  mask = Table[Boole[MemberQ[clicks[[i, j]], silencePorts[[j]]]], {i, 6}, {j, 6}];
  locations = Position[mask, 1, {2}];
  require[ports === 28 && ports === six["ChargedPorts"] && Length[active] === 20 &&
    ({ids[[First[#]]], names[[Last[#]]]} & /@ locations) === expectedSilences,
    "The charged cells, clicks or silences differ from the expected ones."];
  sheet = Table[Append[Table[Boole[MemberQ[clicks[[i, j]], z]], {z, 3}], mask[[i, j]]],
    {i, 6}, {j, 6}];
  menu = Table[<|"Button" -> ids[[First[pos]]], "Column" -> names[[Last[pos]]],
    "Setting" -> columns[[Last[pos]]], "ChargedClicks" -> Extract[clicks, pos],
    "ChargeSilence" -> (Extract[mask, pos] === 1)|>, {pos, active}];
  found = pairCheck[six, names, sheet];
  enumeration = partitionCheck[sheet, locations];
  require[DuplicateFreeQ[w["Buttons"]] && DuplicateFreeQ[w["Edges"]] &&
    Complement[ids, w["Buttons"]] === {} && Complement[columns, w["Edges"]] === {} &&
    Dimensions[w["Tables"]["30"]] === {10, 36, 3}, "Missing optical row or setting."];
  rows = First[FirstPosition[w["Buttons"], #]] & /@ ids;
  cols = First[FirstPosition[w["Edges"], #]] & /@ columns;
  optical = Extract[w["Tables"]["30"][[rows, cols]], active];
  charges = Extract[sheet, active];
  p = Total[MapThread[Dot, {optical, charges[[All, 1 ;; 3]]}]];
  require[FreeQ[p, _Real] && RootReduce[p - six["Penalty"]] === 0 &&
    1942395974731/10^12 <= p <= 1942395974732/10^12,
    "Unexpected ideal charge total."];
  threshold = (Length[locations] - enumeration["Floor"])/(Length[locations] - p);
  require[p < enumeration["Floor"] < Length[locations] &&
    RootReduce[lossSum[p, ports, Length[locations], 1, threshold] - enumeration["Floor"]] === 0 &&
    988610412167/10^12 <= threshold <= 988610412168/10^12,
    "The efficiency boundary differs from the expected interval."];
  designs = {{1, 1, 800000, 78400, 97119798737},
             {999/1000, 995/1000, 5000000, 495500, 98751898877}};
  plans = fixedPlan[#, optical, charges, p, ports, Length[locations], enumeration["Floor"]] & /@ designs;
  risks = <|"FalseRejectionBelow" -> "exp(-16)", "MissBelow" -> "exp(-3)",
    "PowerAbove" -> "1 - exp(-3)",
    "Scope" -> "One final decision per plan, fixed in advance. The bounds on the chances must hold after every history."|>;
  display = <|"Cases" -> Length[active], "Silences" -> Length[locations],
    "FourLabelRateFloor" -> N[enumeration["Floor"]/Length[active]],
    "EfficiencyBoundaryAtUnitVisibility" -> N[threshold],
    "Exclusion" -> "Strictly above this efficiency, if all detectors lose the same share.",
    "Trials" -> (#["Triggers"] & /@ plans), "Cutoffs" -> (#["RejectAtMost"] & /@ plans),
    "Risks" -> risks|>;
  Join[display, <|"OK" -> True, "Display" -> display, "ChargedPorts" -> ports, "Menu" -> menu,
    "SilenceMask" -> mask, "PairConflicts" -> found, "DisjointRequirements" -> disjoint,
    "PartitionCheck" -> enumeration, "Plans" -> plans, "IdealSum" -> N[p],
    "EfficiencyBoundaryTrillionths" -> {988610412167, 988610412168},
    "Decision" -> "Count every trial. Reject four or fewer symbols at or below the cutoff of the plan."|>]
], rejected];

FullRingPlan[] := Module[{source = FileNameJoin[{folder, "FullRingWitness.wl"}], w},
  If[!MemberQ[$Packages, "FullRingWitness`"] && FileExistsQ[source], Get[source]];
  If[!MemberQ[$Packages, "FullRingWitness`"],
    Return[Failure["FullRingPlan",
      <|"MessageTemplate" -> "Expected FullRingWitness.wl in the same folder."|>], Module]];
  w = FullRingWitness`FullRingWitness[];
  If[FailureQ[w], w, FullRingPlan[w]]
];
FullRingPlan[___] := Failure["FullRingPlan",
  <|"MessageTemplate" -> "Expected no argument or the result of FullRingWitness[]."|>];

End[];
EndPackage[];
