(* ::Package:: *)

(* The ring of nine pentagons: its light, its detectors and two lower bounds.

   Get["FullRingWitness.wl"]; FullRingWitness`FullRingWitness[]

   Ten states of light are sent and 36 pairs of touching events are measured.
   The receiver is turned by 60 or 30 degrees about the axis of the state psi,
   which the code calls "UP". The program calculates the exact chance of every
   click and then bounds from below the number of symbols of a classical copy.
   All arithmetic is exact. No file is read and nothing is searched for.

   The bounds use a list of charged clicks. With too few symbols every copy pays
   at least a whole number, the floor. If the light pays less, no such copy
   exists. If the light pays more, this list decides nothing. Codes that reach
   the bounds are checked in FullRingCopies.wl. *)

BeginPackage["FullRingWitness`"];

FullRingWitness::usage =
  "FullRingWitness[] builds the 27 directions and 36 settings of the ring of nine pentagons from nine integer vectors, checks the score of the state UP (psi), and returns the exact click chances at 60 and 30 degrees with lower bounds on the number of symbols of a classical copy. It returns a Failure if a check fails. It does not check any copy.";

Begin["`Private`"];

require[condition_, reason_String] := If[!TrueQ[condition],
  Throw[Failure["FullRingWitness", <|"MessageTemplate" -> reason|>], rejected]];

(* Nine directions as integer vectors. The other 18 follow from right angles.
   The vectors are not normalized. Lengths are divided out in probability. *)
seeds[] := <|
   1 -> {28070831998003, -74736400653059, -60220418533628},
   6 -> {36788192927385, 48688978847739, 79221286280279},
   7 -> {48023278883637, -53736760814751, -69326223194421},
  10 -> {50688205553959, 61678253942166, -60220418533628},
  15 -> {-60559989030158, 7515020210568, 79221286280279},
  16 -> {22525760540844, 68457759893630, -69326223194421},
  19 -> {-78759037551963, 13058146710893, -60220418533628},
  24 -> {23771796102773, -56203999058308, 79221286280279},
  25 -> {-70549039424481, -14720999078879, -69326223194421}|>;

(* Three pentagons, turned three times by nine events, give the ring. *)
shift[ids_, offset_] := 1 + Mod[ids - 1 + offset, 27];
cycleEdges[cycle_] := Sort /@ Partition[Append[cycle, First[cycle]], 2, 1];
ringEdges[] := Module[{section, faces, edges},
  section = {{1, 2, 3, 5, 4}, {4, 5, 6, 8, 7}, {7, 8, 9, 10, 11}};
  faces = Flatten[Table[shift[face, offset],
    {offset, {0, 9, 18}}, {face, section}], 1];
  edges = Union[Flatten[cycleEdges /@ faces, 1]];
  require[Length[faces] === 9 && Dimensions[edges] === {36, 2} &&
    Union[Flatten[edges]] === Range[27], "Wrong vertex or edge inventory."];
  edges
];

(* Disjoint cover: one pentagon and two edges in each third of the ring.
   Summing the edge constraints on a pentagon gives twice the number of
   marks at most five. Each separate edge permits at most one mark. *)
listCertificate[edges_] := Module[{cover, marks, bound, valid},
  cover = Flatten[Table[shift[part, offset], {offset, {0, 9, 18}},
    {part, {{4, 5, 6, 8, 7}, {2, 3}, {9, 10}}}], 1];
  valid[part_] := MemberQ[{2, 5}, Length[part]] &&
    Complement[cycleEdges[part], edges] === {};
  require[Sort[Flatten[cover]] === Range[27] && AllTrue[cover, valid],
    "The fixed-list cover is incomplete or uses a nonexistent edge."];
  bound = Total[Floor[Length[#]/2] & /@ cover];
  marks = Sort[Flatten[Table[shift[{3, 4, 6, 9}, offset], {offset, {0, 9, 18}}]]];
  require[bound === 12 && Length[marks] === bound && DuplicateFreeQ[marks] &&
    Intersection[Subsets[marks, {2}], edges] === {}, "The proposed marks do not attain the cover."];
  <|"Cover" -> cover, "Marks" -> marks, "Limit" -> bound|>
];

perpendicular[a_, b_] := Module[{v = Cross[a, b]},
  require[v =!= {0, 0, 0}, "Two parallel rays cannot define a unique perpendicular."];
  v/(GCD @@ v)
];

(* A direction with two known neighbours is their common perpendicular. At the
   end the right angles must be the 36 edges of the ring and no others. *)
completeRays[edges_, initial_] := Module[
  {v, neighbours, prior, known, allPairs, orthogonal},
  require[Keys[initial] === {1, 6, 7, 10, 15, 16, 19, 24, 25} &&
    Dimensions[Values[initial]] === {9, 3} && MatrixQ[Values[initial], IntegerQ] &&
    AllTrue[Values[initial], # . # > 0 &], "Malformed integer seeds."];
  v = ConstantArray[{}, 27];
  Do[v[[i]] = initial[i], {i, Keys[initial]}];
  neighbours = Table[DeleteCases[Union[Flatten[Select[edges, MemberQ[#, i] &]]], i],
    {i, 27}];
  While[MemberQ[v, {}],
    prior = Count[v, {}];
    Do[If[v[[i]] === {},
      known = Select[neighbours[[i]], v[[#]] =!= {} &];
      If[Length[known] >= 2, v[[i]] = perpendicular[v[[known[[1]]]], v[[known[[2]]]]]]
    ], {i, 27}];
    require[Count[v, {}] < prior, "The seed reconstruction stalled."]
  ];
  require[Dimensions[v] === {27, 3} && MatrixQ[v, IntegerQ], "A reconstructed ray is invalid."];
  allPairs = Subsets[Range[27], {2}];
  require[AllTrue[allPairs, Cross[v[[First[#]]], v[[Last[#]]]] =!= {0, 0, 0} &],
    "Two names represent the same ray."];
  orthogonal = Select[allPairs, v[[First[#]]] . v[[Last[#]]] === 0 &];
  require[Sort[orthogonal] === edges, "The perpendicular pairs do not equal the ring edges."];
  v
];

(* The three detectors of a setting: its two events and "neither". *)
makeFrames[rays_, edges_] := Module[{frames, good},
  frames = Table[With[{a = rays[[First[e]]], b = rays[[Last[e]]]},
    {a, b, perpendicular[a, b]}], {e, edges}];
  good[f_] := With[{g = f . Transpose[f]},
    g === DiagonalMatrix[Diagonal[g]] && AllTrue[Diagonal[g], # > 0 &]];
  require[Dimensions[frames] === {36, 3, 3} && AllTrue[frames, good],
    "Expected 36 nondegenerate perpendicular detector frames."];
  frames
];

(* Exact numbers a + b Sqrt[3] are kept as pairs {a, b}. If the two signs
   differ, the squares of the two parts are compared. No decimal is compared. *)
value[{a_, b_}] := a + b Sqrt[3];
fieldSign[{a_, b_}] := If[a b >= 0, Sign[a + b], Sign[a] Sign[a^2 - 3 b^2]];
inUnit[{a_, b_}] := fieldSign[{a, b}] >= 0 && fieldSign[{1 - a, -b}] >= 0;
inTrillionth[pair_, lower_] :=
  fieldSign[pair - {lower/10^12, 0}] === 1 &&
  fieldSign[{(lower + 1)/10^12, 0} - pair] === 1;

(* Only the receiver turns about UP. Twice the amplitude is u + v Sqrt[3].
   Detector 3 is projected like the others, not taken as the rest. *)
probability[s_, t_, angle_] := Module[{h, a, b, u, v},
  h = 2 s[[3]] t[[3]];
  a = s[[1]] t[[1]] + s[[2]] t[[2]];
  b = s[[2]] t[[1]] - s[[1]] t[[2]];
  {u, v} = Switch[angle, "30", {h + b, a}, "60", {h + a, b}];
  {u^2 + 3 v^2, 2 u v}/(4 (s . s) (t . t))
];

opticalTable[preparations_, frames_, angle_] := Module[{p},
  p = Table[probability[s, t, angle], {s, preparations}, {f, frames}, {t, f}];
  require[Dimensions[p] === {10, 36, 3, 2} && FreeQ[p, _Real] &&
    AllTrue[Flatten[p, 1], Total[#] === {1, 0} &] && AllTrue[Flatten[p, 2], inUnit],
    "Invalid optical probabilities or a triple does not sum to one."];
  p
];

(* The chances of UP do not change when the receiver turns. They may differ
   between settings. The score counts each of the 27 events once. *)
checkUP[rays_, edges_, frames_, tables_] := Module[
  {height, reference, named, score, up},
  height[t_] := t[[3]]^2/(t . t);
  reference = Table[{height[t], 0}, {f, frames}, {t, f}];
  named = height /@ rays;
  Do[
    up = First[tables[angle]];
    require[up === reference, "A turned UP cell differs from its unturned triple."];
    require[Flatten[up[[All, {1, 2}, 1]]] === named[[Flatten[edges]]],
      "A repeated event has a different UP probability."],
    {angle, {"60", "30"}}];
  score = Total[named];
  require[inTrillionth[{score, 0}, 12627522254131], "Unexpected 27-event UP sum."];
  score
];

(* The ten states, named after the event whose direction they share.
   The keys "Buttons" and "Labels" mean states and symbols. *)
buttons = {"UP", 1, 2, 6, 10, 11, 15, 19, 20, 24};
columns = {{2, 3}, {5, 6}, {7, 8}, {18, 19}, {20, 21}, {22, 23}};
names = {"A", "B", "C", "D", "E", "F"};
sixRows = {1, 2, 6, 11, 15, 24};
baseRows = {1, 2, 11, 15};

(* Rows are states and columns are the settings A to F. The digits in a cell
   are the charged detectors: 13 charges detectors 1 and 3, and 0 charges none. *)
sixSheet = {
  {0,  0,  0, 12,  0, 13},
  {0, 23,  0,  0, 12,  2},
  {3,  1,  2, 13,  0,  0},
  {12, 1,  0,  1,  0,  2},
  {0,  0,  2, 23,  3,  0},
  {3,  0, 13,  0,  3,  2}};
triangle = {"F", "D", "F", "D", "F", "B", "B", "E", "E", "A", "D", "C", "D", "A", "C"};
baseSheets = <|
  "30" -> {{0, 0, 0, 1, 0, 13}, {0, 23, 0, 0, 1, 2},
           {0, 1, 0, 1, 0, 2}, {0, 0, 0, 23, 23, 0}},
  "60" -> {{0, 13, 1, 0, 0, 0}, {0, 23, 0, 0, 0, 0},
           {0, 12, 1, 0, 0, 0}, {0, 1, 23, 0, 0, 0}}|>;

indices[inventory_, requested_] := Module[{},
  require[DuplicateFreeQ[inventory] && AllTrue[requested, MemberQ[inventory, #] &],
    "Unknown or ambiguous state or setting."];
  First[FirstPosition[inventory, #]] & /@ requested
];

(* For each pair of states, find a setting where every reply is charged for at
   least one of the two. If a list of settings is given, check that list. *)
conflicts[ids_, charges_, proposed_] := Module[
  {pairs, pair, available, j},
  pairs = Subsets[Range[Length[ids]], {2}];
  require[proposed === Automatic || Length[proposed] === Length[pairs],
    "Incomplete list of conflicts."];
  Table[
    pair = pairs[[i]];
    available = Select[Range[6], Union[Flatten[charges[[pair, #]]]] === {1, 2, 3} &];
    require[available =!= {}, "A pair of states shares a free reply in every column."];
    j = If[proposed === Automatic, First[available], First[indices[names, {proposed[[i]]}]]];
    require[MemberQ[available, j], "The indicated column does not separate this pair."];
    <|"Buttons" -> ids[[pair]], "Column" -> names[[j]], "Setting" -> columns[[j]],
      "Charged" -> charges[[pair, j]]|>,
    {i, Length[pairs]}]
];

(* The rules of a copy: sender and receiver share a random draw made before the
   choices. The sender knows the state but not the setting. The receiver knows
   the setting and one symbol but not the state. For a fixed draw a symbol
   selects a list of replies, and no list is free of charge for two states.
   So with k symbols at least n - k of the n states pay, also on average. *)
checkSheet[p_, edges_, ids_, sheet_, proposed_, labels_, lower_] := Module[
  {n = Length[ids], charges, found, cells, rows, cost, floor, lowerBound},
  require[Dimensions[sheet] === {n, 6} && DuplicateFreeQ[ids] &&
    AllTrue[Flatten[sheet], MemberQ[{0, 1, 2, 3, 12, 13, 23}, #] &],
    "Invalid detector charges."];
  charges = Map[If[# === 0, {}, IntegerDigits[#]] &, sheet, {2}];
  found = conflicts[ids, charges, proposed];
  cells = p[[indices[buttons, ids], indices[edges, columns]]];
  rows = Table[Total[Flatten[Table[
    If[MemberQ[charges[[i, j]], z], cells[[i, j, z]], {0, 0}],
    {j, 6}, {z, 3}], 1]], {i, n}];
  cost = Total[rows];
  require[inTrillionth[cost, lower], "Optical penalty is outside the expected interval."];
  floor = n - labels;
  lowerBound = SelectFirst[Range[0, n], fieldSign[cost - {n - #, 0}] >= 0 &];
  <|"Buttons" -> ids, "Charges" -> charges, "Witnesses" -> found,
    "ChargedPorts" -> Length[Flatten[charges]], "RowMeans" -> (value /@ rows),
    "Penalty" -> value[cost], "LabelsTested" -> labels, "Floor" -> floor,
    "Excluded" -> (fieldSign[cost - {floor, 0}] === -1), "LabelLowerBound" -> lowerBound|>
];

FullRingWitness[] := Catch[Module[
  {edges, fixed, rays, frames, sources, angles = {"60", "30"}, tables,
   score, six, base, bounds, sixEnds, baseEnds, visible, eventEight},
  edges = ringEdges[];
  fixed = listCertificate[edges];
  rays = completeRays[edges, seeds[]];
  frames = makeFrames[rays, edges];
  sources = Prepend[rays[[Rest[buttons]]], {0, 0, 1}];
  tables = AssociationMap[opticalTable[sources, frames, #] &, angles];
  score = checkUP[rays, edges, frames, tables];
  require[score > fixed["Limit"], "UP did not clear the fixed-list limit."];

  (* The settings (6,8) and (7,8) share event 8 at detector 2. Its chance must
     not depend on the partner, for all ten states at both angles. *)
  eventEight = indices[edges, {{6, 8}, {7, 8}}];
  require[AllTrue[Values[tables], #[[All, First[eventEight], 2]] ===
    #[[All, Last[eventEight], 2]] &], "Event 8 changed with its partner."];

  (* Expected sums in whole trillionths. They test the result and enter no
     calculation. *)
  sixEnds = <|"60" -> 3598795493950, "30" -> 1942395974731|>;
  baseEnds = <|"60" -> 922706449668, "30" -> 624603092755|>;
  six = AssociationMap[checkSheet[tables[#], edges, sixRows, sixSheet,
    triangle, 4, sixEnds[#]] &, angles];
  base = AssociationMap[checkSheet[tables[#], edges, baseRows, baseSheets[#],
    Automatic, 3, baseEnds[#]] &, angles];
  require[AllTrue[Values[six], Length[#["Witnesses"]] === 15 &&
    #["ChargedPorts"] === 28 && #["Floor"] === 2 &] &&
    six["30"]["Excluded"] && !six["60"]["Excluded"],
    "The six-row comparison does not give the expected exclusion."];
  require[AllTrue[Values[base], Length[#["Witnesses"]] === 6 &&
    #["Floor"] === 1 && #["Excluded"] &], "One of the two four-row exclusions failed."];
  bounds = AssociationMap[Max[base[#]["LabelLowerBound"], six[#]["LabelLowerBound"]] &, angles];
  require[bounds === <|"60" -> 4, "30" -> 5|>, "Unexpected label lower bounds."];
  visible = Map[Map[value, #, {3}] &, tables];
  <|"Buttons" -> buttons, "Edges" -> edges, "Seeds" -> seeds[], "Rays" -> rays, "Frames" -> frames,
    "Preparations" -> sources, "Tables" -> visible, "Dimensions" -> Dimensions[visible["60"]],
    "UPInvariant" -> (First[visible["60"]] === First[visible["30"]]),
    "UPScore" -> score, "FixedList" -> fixed, "Event8Settings" -> edges[[eventEight]],
    "Columns" -> AssociationThread[names, columns], "Six" -> six, "Base" -> base,
    "LabelLowerBounds" -> bounds, "UpperConstructionsChecked" -> False|>
], rejected];
FullRingWitness[__] := Failure["FullRingWitness",
  <|"MessageTemplate" -> "FullRingWitness takes no argument."|>];

End[];
EndPackage[];
