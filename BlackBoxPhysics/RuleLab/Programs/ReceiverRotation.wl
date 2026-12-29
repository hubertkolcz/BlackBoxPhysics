(* ::Package:: *)

(* Four states of light, two settings and a receiver that turns.

   Get["ReceiverRotation.wl"]; ReceiverRotation`ReceiverRotation[]["MinimumLabels"]

   The states are UP (the state psi), 19, 6 and 24 of the ring of nine pentagons.
   The settings are L = (6,8) and R = (24,26). At 60 degrees a classical copy
   needs two symbols, at 30 degrees three. The program calculates the exact click
   chances, checks a copy for each case and shows why fewer symbols fail.
   No file is read.

   Words used here. Tickets are the shared random draws, all equally likely. A
   ticket sorts the states into groups, one symbol for each group. *)

BeginPackage["ReceiverRotation`"];

ReceiverRotation::usage =
  "ReceiverRotation[] calculates the exact click chances of four states and two settings at 60 and 30 degrees, checks classical copies with 115, 66 and 11 shared draws, and gives the smallest number of symbols at each angle. It returns an Association or a Failure.";
OneThirdComparison::usage =
  "OneThirdComparison[] compares two kinds of help at 30 degrees, each given on one third of the draws: a third symbol, or a display that tells the receiver which three states are possible. It checks a copy with 150 draws for the first and shows that the second is not enough. It returns an Association or a Failure.";

Begin["`Private`"];

(* The rules of a copy: the sender sees the state, never the setting. The receiver
   sees the setting and one symbol. The shared draw is made before the choices.
   Every photon is detected. The code calls a state a button and a symbol a
   label. *)

require[test_, reason_String] := If[!TrueQ[test],
  Throw[Failure["ReceiverRotation", <|"MessageTemplate" -> reason|>], rejected]];
same[x_, y_] := ((!ListQ[x] && !ListQ[y]) || Dimensions[x] === Dimensions[y]) &&
  AllTrue[Flatten[{x - y}], RootReduce[#] === 0 &];
positive[x_] := Sign[RootReduce[x]] === 1;
nonnegative[x_] := MemberQ[{0, 1}, Sign[RootReduce[x]]];
validCells[p_, rows_] := Dimensions[p] === {rows, 2, 3} && FreeQ[p, _Real] &&
  AllTrue[Flatten[p], nonnegative] &&
  AllTrue[Flatten[p, 1], same[Total[#], 1] &];

(* Integer directions of UP, 19, 6 and 24. The last two vectors, 7 and 25, only
   help to find the second detector of L and of R. *)
seeds[] := {
  {0, 0, 1},
  {-78759037551963, 13058146710893, -60220418533628},
  {36788192927385, 48688978847739, 79221286280279},
  {23771796102773, -56203999058308, 79221286280279},
  {48023278883637, -53736760814751, -69326223194421},
  {-70549039424481, -14720999078879, -69326223194421}};

frame[a_, helper_] := With[{b = Cross[a, helper]}, {a, b, Cross[a, b]}];
orthogonal[f_] := With[{g = f . Transpose[f]},
  g === DiagonalMatrix[Diagonal[g]] && AllTrue[Diagonal[g], # > 0 &]];

optics[vectors_] := Module[
  {source, frames, project, tableAt, sixty, thirty},
  require[Dimensions[vectors] === {6, 3} && MatrixQ[vectors, IntegerQ] &&
    First[vectors] === {0, 0, 1} && AllTrue[vectors, # . # > 0 &],
    "Expected six nonzero integer vectors with UP on the vertical axis."];
  source = Take[vectors, 4];
  frames = {frame[vectors[[3]], vectors[[5]]], frame[vectors[[4]], vectors[[6]]]};
  require[AllTrue[frames, orthogonal], "A detector frame collapsed."];

  (* A rotation keeps lengths, so the squared amplitude is divided by the two
     squared lengths. *)
  project[s_, t_, rot_] := Expand[(s . (rot . t))^2/((s . s) (t . t))];
  tableAt[angle_] := Module[{turn, p, inverse, pair},
    turn = RotationMatrix[angle, {0, 0, 1}];
    require[same[Transpose[turn] . turn, IdentityMatrix[3]] &&
      same[turn . First[source], First[source]] && same[Det[turn], 1],
      "Expected a proper rotation about UP."];
    p = Table[project[s, t, turn], {s, source}, {f, frames}, {t, f}];
    require[validCells[p, 4], "Invalid optical conditional table."];

    (* A second way: turn the state back instead, and take detector 3 as the
       rest. Both ways must agree. *)
    inverse = RotationMatrix[-angle, {0, 0, 1}];
    pair = Table[project[t, s, inverse], {s, source}, {f, frames}, {t, Take[f, 2]}];
    require[same[p, Map[Append[#, 1 - Total[#]] &, pair, {2}]],
      "Forward detector and inverse preparation calculations disagree."];
    p
  ];
  sixty = tableAt[Pi/3];
  thirty = tableAt[Pi/6];
  require[same[First[sixty], First[thirty]], "The UP row changed."];
  require[AllTrue[{sixty, thirty}, positive[#[[1, 1, 1]] - #[[2, 1, 1]]] &],
    "The first two states do not differ, so one label would do."];
  <|"60" -> sixty, "30" -> thirty|>
];

(* A plan lists {multiplicity, partition}. Each group uses one label.
   The numbers 1, 2, 3, 4 always mean UP, 19, 6, 24, also if a state is missing.
   A payment is {group, {counts at L, counts at R}} for the three detectors. *)
control[] := {
  {{7, {{1, 2}, {3, 4}}}, {42, {{1, 3}, {2, 4}}}, {11, {{2, 3}, {1, 4}}},
   {6, {{1, 2, 3}, {4}}}, {23, {{1, 2, 4}, {3}}},
   {7, {{1, 3, 4}, {2}}}, {19, {{2, 3, 4}, {1}}}},
  {
   {{1, 2},    {{0, 5, 2}, {7, 0, 0}}},
   {{1, 3},    {{42, 0, 0}, {42, 0, 0}}},
   {{2, 3},    {{0, 8, 3}, {11, 0, 0}}},
   {{1, 2, 3}, {{5, 0, 1}, {6, 0, 0}}},
   {{1, 4},    {{0, 7, 4}, {0, 11, 0}}},
   {{2, 4},    {{0, 42, 0}, {42, 0, 0}}},
   {{1, 2, 4}, {{0, 23, 0}, {17, 6, 0}}},
   {{3, 4},    {{0, 0, 7}, {0, 0, 7}}},
   {{1, 3, 4}, {{7, 0, 0}, {0, 0, 7}}},
   {{2, 3, 4}, {{0, 13, 6}, {17, 0, 2}}}}
};

withSix[] := {
  {{31, {{1, 2}, {3}}}, {23, {{1, 3}, {2}}}, {12, {{2, 3}, {1}}}},
  {{{1, 2}, {{7, 20, 4}, {24, 7, 0}}},
   {{1, 3}, {{23, 0, 0}, {17, 2, 4}}},
   {{2, 3}, {{6, 2, 4}, {8, 0, 4}}}}
};

withTwentyFour[] := {
  {{2, {{1, 2}, {4}}}, {4, {{1, 4}, {2}}}, {5, {{2, 4}, {1}}}},
  {{{1, 2}, {{2, 0, 0}, {1, 1, 0}}},
   {{1, 4}, {{1, 3, 0}, {4, 0, 0}}},
   {{2, 4}, {{0, 5, 0}, {5, 0, 0}}}}
};

(* Add a missing state with a label of its own. It is then alone on every
   ticket. *)
extend[{plan_, payments_}, button_] := {
  ({First[#], Append[Last[#], {button}]} & /@ plan), payments};

(* Check a copy: the tickets sort the states completely, every payment uses its
   tickets exactly once, and the chances left for a state that is alone are not
   negative. Then every click chance is reproduced. *)
checkTickets[table_, rows_, size_, allowed_, recipe_] := Module[
  {plan, payments, partitions, groups, shared, mass, spent, alone, targets,
   residuals, singles, rebuilt, marked, legal, correct},
  require[MatchQ[recipe, {_List, _List}], "Missing plan or payments."];
  {plan, payments} = recipe;
  require[MatchQ[plan, {{_Integer, {__List}} ..}] &&
    AllTrue[First /@ plan, # > 0 &] && Total[First /@ plan] === size,
    "Ticket multiplicities must be positive and give the stated total."];
  partitions = Last /@ plan;
  legal[parts_] := 2 <= Length[parts] <= allowed &&
    Sort[Flatten[parts]] === rows &&
    AllTrue[parts, VectorQ[#, IntegerQ] && Length[#] > 0 && OrderedQ[#] &];
  require[AllTrue[partitions, legal], "Partition misses or repeats a button, or exceeds the alphabet."];
  groups = DeleteDuplicates[Flatten[partitions, 1]];
  shared = Select[groups, Length[#] > 1 &];
  require[MatchQ[payments, {{_List, _List} ..}] &&
    Sort[First /@ payments] === Sort[shared],
    "Each non-singleton group needs precisely one allocation."];
  mass[group_] := Total[First /@ Select[plan, MemberQ[Last[#], group] &]];
  correct[{group_, counts_}] := Dimensions[counts] === {2, 3} &&
    MatrixQ[counts, IntegerQ] && Min[Flatten[counts]] >= 0 &&
    (Total /@ counts) === ConstantArray[mass[group], 2];
  require[AllTrue[payments, correct], "A group uses more or fewer tickets than it has."];

  (* spent counts the shared tickets of each state by setting and detector.
     alone counts the tickets on which a state has a label for itself. *)
  spent = Table[ConstantArray[0, {2, 3}] +
    Total[Last /@ Select[payments, MemberQ[First[#], i] &]], {i, rows}];
  alone = Table[mass[{i}], {i, rows}];
  require[Min[alone] > 0, "Every state must be alone on at least one ticket."];
  targets = table[[rows]];
  residuals = size targets - spent;
  require[AllTrue[Flatten[residuals], nonnegative],
    "The shared tickets give a click more often than the light does."];
  singles = MapThread[Divide, {residuals, alone}];
  require[validCells[singles, Length[rows]], "Singleton replies are not probability distributions."];
  rebuilt = (spent + MapThread[Times, {alone, singles}])/size;
  require[same[rebuilt, targets], "A reconstructed click probability differs."];
  marked = Total[First /@ Select[plan, Length[Last[#]] == 3 &]];
  <|"Rows" -> rows, "Total" -> size, "Plan" -> plan, "Allocations" -> payments,
    "Labels" -> Max[Length /@ partitions], "Marked" -> marked,
    "Spent" -> spent, "FloorBudgets" -> Map[Floor[RootReduce[#]] &, size targets, {3}],
    "Alone" -> alone, "SingletonProbabilities" -> singles,
    "Entries" -> Length[Flatten[rebuilt]]|>
];

sharing[tables_, copy_] := Module[{counts, fraction, cap},
  counts = First /@ Select[copy["Plan"],
    Function[line, AnyTrue[Last[line], MemberQ[#, 3] && MemberQ[#, 4] &]]];
  fraction = Total[counts]/copy["Total"];
  (* States 6 and 24 on one ticket give the same reply at L. It is detector 2,
     which is rare for 6, or another one, which is rare for 24. The two rare
     chances add up to a cap on the share of such tickets. *)
  cap = Map[Expand[#[[3, 1, 2]] + 1 - #[[4, 1, 2]]] &, tables];
  require[Sort[counts] === {7, 7, 19} && fraction === 33/115 &&
    positive[cap["60"] - fraction] && positive[fraction - cap["30"]],
    "The shared fraction must fit at 60 degrees and fail at 30 degrees."];
  <|"Counts" -> counts, "Share" -> fraction, "Cap" -> cap|>
];

(* The charged detectors of the four states at L and R. A slip is a pair of
   replies, one for L and one for R, and its fee is the sum of both charges. *)
fourSheet[] := {
  {{0, 0, 1}, {1, 0, 1}}, {{1, 1, 0}, {0, 0, 0}},
  {{0, 1, 1}, {0, 1, 0}}, {{1, 0, 1}, {0, 1, 0}}};
slips = Tuples[Range[3], 2];
pairs = Join[Subsets[slips, {2}], {#, #} & /@ slips];
fee[row_, slip_] := row[[1, First[slip]]] + row[[2, Last[slip]]];
cheapest[sheet_, offers_] := Total[Table[Min[fee[row, #] & /@ offers], {row, sheet}]];
rowMeans[sheet_, p_] := MapThread[Expand[Flatten[#1] . Flatten[#2]] &, {sheet, p}];

fourBins[p_, sheet_] := Module[{bins, costs, means, penalty, floor},
  require[Dimensions[sheet] === {4, 2, 3} && AllTrue[Flatten[sheet], MemberQ[{0, 1}, #] &],
    "The charges of the four states must be 0 or 1."];
  bins = Table[Select[slips, fee[row, #] == 0 &], {row, sheet}];
  require[Sort[Flatten[bins, 1]] === slips && AllTrue[bins, Length[#] > 0 &],
    "Every slip must be free for exactly one state."];
  (* With two labels a draw offers two slips. The sender takes the cheaper one
     for each state. The two slips may be equal. *)
  costs = cheapest[sheet, #] & /@ pairs;
  floor = Min[costs];
  require[Length[costs] == 45 && floor === 2, "Unexpected two-label minimum penalty."];
  means = rowMeans[sheet, p];
  penalty = Expand[Total[means]];
  require[positive[floor - penalty], "The optical penalty does not rule out two labels."];
  (* With k labels at least Length[bins] - k states pay, also on average. *)
  <|"Charges" -> sheet, "FreeSlips" -> bins, "PairCount" -> Length[costs],
    "TwoLabelFloor" -> floor, "RowMeans" -> means, "OpticalPenalty" -> penalty,
    "LabelLowerBound" -> Ceiling[RootReduce[Length[bins] - penalty]]|>
];

ReceiverRotation[] := Catch[Module[
  {tables, plain, six, twentyFour, three, transition, witness, lower, upper},
  tables = optics[seeds[]];
  plain = checkTickets[tables["60"], Range[4], 115, 2, control[]];
  transition = sharing[tables, plain];
  witness = fourBins[tables["30"], fourSheet[]];
  six = checkTickets[tables["30"], {1, 2, 3}, 66, 2, withSix[]];
  twentyFour = checkTickets[tables["30"], {1, 2, 4}, 11, 2, withTwentyFour[]];
  three = checkTickets[tables["30"], Range[4], 11, 3, extend[withTwentyFour[], 3]];

  (* One label fails at both angles, because the first two states differ. The
     charges exclude two labels at 30 degrees. *)
  lower = <|"60" -> 1 + Boole[positive[tables["60"][[1, 1, 1]] - tables["60"][[2, 1, 1]]]],
    "30" -> witness["LabelLowerBound"]|>;
  upper = <|"60" -> plain["Labels"], "30" -> three["Labels"]|>;
  require[lower === upper, "The lower and upper alphabet bounds do not meet."];
  <|"Buttons" -> {"UP", "19", "6", "24"}, "Settings" -> {"L", "R"},
    "Tables" -> tables, "Sharing" -> transition, "Penalty" -> witness,
    "Tickets" -> <|"60" -> plain, "With6" -> six, "With24" -> twentyFour,
      "30" -> three|>, "Lower" -> lower, "Upper" -> upper, "MinimumLabels" -> upper|>
], rejected];
ReceiverRotation[__] := Failure["ReceiverRotation",
  <|"MessageTemplate" -> "ReceiverRotation takes no argument."|>];

(* The second question. Two labels are allowed on most draws and some draws are
   marked. With permission a marked draw may use a third label. With a display
   there are always two labels, but on a marked draw the receiver also learns
   whether the state is one of UP, 19, 6 or one of UP, 19, 24. *)
permission[] := {
  {{6, {{1}, {2, 3, 4}}}, {4, {{1, 3}, {2, 4}}}, {31, {{1, 2, 3}, {4}}},
   {46, {{1, 2, 4}, {3}}}, {13, {{1, 3, 4}, {2}}}, {8, {{1}, {2, 3}, {4}}},
   {14, {{1}, {2, 4}, {3}}}, {9, {{1, 2}, {3}, {4}}}, {19, {{1, 3}, {2}, {4}}}},
  {
   {{1, 2},    {{0, 0, 9}, {0, 9, 0}}},
   {{1, 3},    {{23, 0, 0}, {9, 5, 9}}},
   {{2, 3},    {{0, 0, 8}, {0, 0, 8}}},
   {{1, 2, 3}, {{31, 0, 0}, {31, 0, 0}}},
   {{2, 4},    {{0, 18, 0}, {16, 0, 2}}},
   {{1, 2, 4}, {{0, 46, 0}, {41, 5, 0}}},
   {{1, 3, 4}, {{13, 0, 0}, {13, 0, 0}}},
   {{2, 3, 4}, {{0, 5, 1}, {6, 0, 0}}}}
};

displaySheet[] := {
  {{0, 0, 1}, {1, 0, 2}}, {{1, 1, 0}, {0, 1, 1}}, {{0, 1, 1}, {1, 2, 0}},
  {{0, 1, 1}, {0, 0, 1}}, {{1, 1, 0}, {0, 0, 0}}, {{2, 0, 2}, {0, 1, 0}}};

displayBound[p_, sheet_] := Module[
  {costs, minima, blank, shown, optical, bound, bestPairs},
  require[Dimensions[sheet] === {6, 2, 3} &&
    AllTrue[Flatten[sheet], MemberQ[{0, 1, 2}, #] &], "Invalid charges for the display."];
  (* With a blank display one pair of slips serves both menus. If the menu is
     shown, each menu has its own pair. *)
  costs = Table[cheapest[menu, pair], {menu, Partition[sheet, 3]}, {pair, pairs}];
  minima = Min /@ costs;
  bestPairs = MapThread[Pick[pairs, #1, #2] &, {costs, minima}];
  blank = Min[Total[costs]];
  shown = Total[minima];
  require[Dimensions[costs] === {2, 45} && minima === {2, 1} &&
    (Length /@ bestPairs) === {13, 9} && (Intersection @@ bestPairs) === {} &&
    {blank, shown} === {4, 3}, "The display pair test failed."];
  optical = Expand[Total[rowMeans[sheet, p[[{1, 2, 3, 1, 2, 4}]]]]];
  bound = (2 blank + shown)/3;
  require[positive[bound - optical], "One-third display exclusion failed."];
  <|"Sheet" -> sheet, "PairCount" -> Length[pairs], "MenuMinima" -> minima,
    "Minimizers" -> bestPairs, "Blank" -> blank, "Shown" -> shown,
    "AtOneThird" -> bound, "OpticalPenalty" -> optical|>
];

OneThirdComparison[] := Catch[Module[{p, copy, bound},
  p = optics[seeds[]]["30"];
  copy = checkTickets[p, Range[4], 150, 3, permission[]];
  require[copy["Marked"] === 50, "Expected 50 marked tickets out of 150."];
  bound = displayBound[p, displaySheet[]];
  <|"Permission" -> copy, "Display" -> bound,
    "PermissionRate" -> copy["Marked"]/copy["Total"],
    "DisplayRateLowerBound" -> Expand[(bound["Blank"] - bound["OpticalPenalty"])/
      (bound["Blank"] - bound["Shown"])]|>
], rejected];
OneThirdComparison[__] := Failure["ReceiverRotation",
  <|"MessageTemplate" -> "OneThirdComparison takes no argument."|>];

End[];
EndPackage[];
