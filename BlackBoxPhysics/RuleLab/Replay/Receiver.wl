(* ::Package:: *)

(* The copies that a turned receiver needs (slides 29, 76, 77 and 82).

   Sixty   four states and two settings at 60 degrees: a copy with two symbols and
           115 shared draws, and the cap that it breaks at 30 degrees (slide 77)
   Copies  the copy of all ten states with four symbols at 60 degrees, checked with
           the call of slide 76, and the exact chances of one pentagon (slide 29)
   Ring    four symbols at 30 degrees when photons are lost: the smallest detection
           efficiency that still excludes them (slide 82)

   The programs in the folder Programs do the calculation. This replay calls them
   and compares the results. A check whose name contains "Page" compares a result
   with a number that is written here. A check whose name starts with "negative"
   changes an input that must then be refused or give another result. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Receiver`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the values of the slides about copies for a turned receiver. root is the folder RuleLab of the paclet. The key \"OK\" of the result is True if every group is valid.";

Begin["`Private`"];

(* ---------- helpers ---------- *)

need[test_, why_String] := If[!TrueQ[test], Throw[why, stop]];
zeroQ[x_] := AllTrue[Flatten[{x}], TrueQ[Expand[#] === 0 || RootReduce[#] === 0] &];
sameQ[a_, b_] := Dimensions[a] === Dimensions[b] && zeroQ[Flatten[{a - b}]];
positive[x_] := Sign[RootReduce[x]] === 1;
exact[x_] := ToString[x, InputForm];
(* Nearest whole number and whole part of x in units of 10^-d. *)
units[x_, d_] := Round[N[10^d RootReduce[x], 40]];
trunc[x_, d_] := Floor[RootReduce[10^d x]];
(* Thirty digits first. Machine numbers cannot hold the long integers of some roots. *)
decimal[x_] := N[N[RootReduce[x], 30]];
number[x_] := <|"Exact" -> exact[RootReduce[x]], "Decimal" -> decimal[x]|>;

group[checks_Association, data_Association] := Join[
  <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, !TrueQ[#] &]],
    "Checks" -> Map[TrueQ, checks]|>, data];
SetAttributes[guard, HoldFirst];
guard[x_] := Module[{r = Catch[x, stop]},
  If[AssociationQ[r] && KeyExistsQ[r, "Valid"], r,
    <|"Valid" -> False, "Checks" -> <||>,
      "Failed" -> {If[StringQ[r], r, "Unexpected result"]}|>]];

(* Exact numbers become strings, so that the result can be written as JSON. *)
plain[x_Association] := Association[KeyValueMap[
  (If[StringQ[#1], #1, exact[#1]] -> plain[#2]) &, x]];
plain[x_List] := plain /@ x;
plain[x : (True | False | Null)] := x;
plain[x_String] := x;
plain[x_Integer] := If[Abs[x] < 10^15, x, ToString[x]];
plain[x_Real] := x;
plain[x_] := exact[x];

(* A program refuses a changed input by throwing a Failure to its own tag. *)
SetAttributes[{rotationRejects, copiesRejects, planRejects}, HoldFirst];
rotationRejects[x_] := FailureQ[Catch[x, ReceiverRotation`Private`rejected]];
copiesRejects[x_] := FailureQ[Catch[x, FullRingCopies`Private`rejected]];
planRejects[x_] := FailureQ[Catch[x, FullRingPlan`Private`rejected]];

tickets[table_, rows_, size_, allowed_, recipe_] :=
  ReceiverRotation`Private`checkTickets[table, rows, size, allowed, recipe];
changedReply[{plan_, payments_}, g_, counts_] :=
  {plan, If[First[#] === g, {g, counts}, #] & /@ payments};

(* ---------- inputs ---------- *)

fileIn[root_, parts__] := Module[{path = FileNameJoin[{root, parts}]},
  need[FileExistsQ[path], "Missing file " <> StringRiffle[{parts}, "/"]];
  path];
readData[root_, name_, schema_] := Module[{data},
  data = Import[fileIn[root, "Data", name], "RawJSON"];
  need[AssociationQ[data] && data["Schema"] === schema, "Unexpected content of Data/" <> name];
  data];

(* Load each program once and leave the context path as it was. *)
load[root_] := Block[{$ContextPath = {"System`"}},
  Scan[If[!MemberQ[$Packages, # <> "`"], Get[fileIn[root, "Programs", # <> ".wl"]]] &,
    {"ReceiverRotation", "FullRingWitness", "FullRingPlan", "FullRingCopies"}]];

(* ---------- slide 77: two symbols at 60 degrees ---------- *)

(* The states 1 to 4 are psi, 19, 6 and 24. In the plan the seven kinds of draws
   sort them into two groups, called a and b. *)
sixty[r_] := Module[
  {t60, t30, plan, pay, control, reply, symbol, rowOf, card, weight, words, pageWords,
   p, cells, pageCells, shared, alone, q, together, share, cap60, cap30, limit6, limit24},
  need[AssociationQ[r], "The program ReceiverRotation.wl returned a failure"];
  t60 = r["Tickets"]["60"];
  t30 = r["Tables"]["30"];
  plan = t60["Plan"];
  pay = Association[Rule @@@ t60["Allocations"]];
  control = ReceiverRotation`Private`control[];
  (* The replies of a group at both settings, if each uses a single detector. *)
  reply[g_] := With[{a = pay[g]},
    If[AllTrue[a, Count[#, 0] === 2 &],
      First[FirstPosition[#, _?Positive, {0}, {1}, Heads -> False]] & /@ a, {}]];
  rowOf = SelectFirst[plan, Sort[Last[#]] === {{1, 3}, {2, 4}} &];
  weight = First[rowOf];
  card = <|"V6" -> <|"Symbol" -> "a", "Reply" -> reply[{1, 3}]|>,
    "V24" -> <|"Symbol" -> "b", "Reply" -> reply[{2, 4}]|>|>;
  (* Symbol a is the group of psi. The other three states read a or b. *)
  symbol[parts_] := With[{g = SelectFirst[parts, MemberQ[#, 1] &]},
    Table[If[MemberQ[g, k], "a", "b"], {k, 2, 4}]];
  words = symbol /@ (Last /@ plan);
  pageWords = DeleteCases[Tuples[{"a", "b"}, 3], {"a", "a", "a"}];
  (* State 24 at setting (6,8), detector 2: 85 shared draws and 6 of its own. *)
  p = r["Tables"]["60"][[4, 1, 2]];
  cells = Table[With[{g = SelectFirst[Last[line], MemberQ[#, 4] &]},
    If[Length[g] > 1, pay[g][[1, 2]], "solo " <> ToString[First[line]]]], {line, plan}];
  pageCells = {0, 42, 7, "solo 6", 23, 0, 13};
  shared = Total[Select[cells, IntegerQ]];
  alone = t60["Alone"][[4]];
  q = t60["SingletonProbabilities"][[4, 1, 2]];
  (* The share of draws on which states 6 and 24 have the same symbol. *)
  together = First /@ Select[plan,
    Function[line, AnyTrue[Last[line], SubsetQ[#, {3, 4}] &]]];
  share = Total[together]/t60["Total"];
  limit6 = t30[[3, 1, 2]];
  limit24 = 1 - t30[[4, 1, 2]];
  cap30 = r["Sharing"]["Cap"]["30"];
  cap60 = r["Sharing"]["Cap"]["60"];
  group[<|
    "v6SendsAAndReadsOneOne" -> MemberQ[SelectFirst[Last[rowOf], MemberQ[#, 3] &], 1] &&
      card["V6"]["Reply"] === {1, 1},
    "v24SendsBAndReadsTwoOne" -> !MemberQ[SelectFirst[Last[rowOf], MemberQ[#, 4] &], 1] &&
      card["V24"]["Reply"] === {2, 1},
    "fortyTwoOfOneHundredFifteen" -> {weight, t60["Total"], t60["Total"] - weight} === {42, 115, 73},
    "negative: moving one draw to detector three breaks a budget" -> rotationRejects[
      tickets[r["Tables"]["60"], Range[4], 115, 2,
        changedReply[control, {1, 3}, {{41, 0, 1}, {42, 0, 0}}]]],
    "sevenSplits" -> Length[Tuples[{"a", "b"}, 3]] === 8 && Length[pageWords] === 7 &&
      Sort[words] === Sort[pageWords],
    "floorIs89" -> {units[p, 6], Floor[RootReduce[115 p]], t60["FloorBudgets"][[4, 1, 2]]} ===
      {781908, 89, 89},
    "negative: the 30 degree value gives another floor" -> Floor[RootReduce[115 t30[[4, 1, 2]]]] === 103,
    "weightsMatchPage" -> (First /@ plan) === {7, 42, 11, 6, 23, 7, 19},
    "detectorTwoLedgerMatchesPage" -> cells === pageCells,
    "eightyFiveSharedSixSolo" -> {shared, alone} === {85, 6} &&
      t60["Spent"][[4, 1, 2]] === shared && shared <= Floor[RootReduce[115 p]],
    "sharedRepliesOfV24" -> t60["Spent"][[4, 1]] === {7, 85, 17} &&
      t60["FloorBudgets"][[4, 1]] === {7, 89, 17},
    "soloChance" -> zeroQ[q - (115 p - 85)/6] && zeroQ[(85 + 6 q)/115 - p] &&
      units[q, 4] === 8199 && positive[q] && positive[1 - q],
    "allEntriesWithTwoSymbols" -> t60["Entries"] === 24 && t60["Labels"] === 2,
    "negative: the plan fails at 30 degrees" -> rotationRejects[
      tickets[r["Tables"]["30"], Range[4], 115, 2, control]],
    "thirtyThreeShared" -> together === {7, 7, 19} && share === 33/115 &&
      t60["Total"] - Total[together] === 82 && units[share, 6] === 286957,
    "capAt30" -> zeroQ[cap30 - limit6 - limit24] && units[limit6, 6] === 33363 &&
      units[limit24, 6] === 100455 && units[cap30, 6] === 133818 && positive[share - cap30],
    "negative: the 60 degree cap allows the grouping" -> positive[cap60 - share]|>,
    <|"Card" -> card, "SharedWeight" -> weight, "Numbers" -> t60["Total"],
      "OtherNumbers" -> t60["Total"] - weight, "RuleChance" -> exact[weight/t60["Total"]],
      "Splits" -> Length[words], "SplitWords" -> words,
      "V24DetectorTwo" -> number[p], "V24Floor" -> Floor[RootReduce[115 p]],
      "Weights" -> First /@ plan,
      "LedgerD2" -> (cells /. "solo 6" -> "6q"), "SharedD2" -> shared, "SoloNumbers" -> alone,
      "V24SharedL" -> t60["Spent"][[4, 1]], "SoloChance" -> number[q], "Entries" -> t60["Entries"],
      "SharedWithV6" -> together, "SharedShare" -> exact[share], "SharedShareDecimal" -> N[share],
      "NotShared" -> t60["Total"] - Total[together],
      "CapParts" -> {number[limit6], number[limit24]}, "Cap30" -> number[cap30],
      "Cap60" -> number[cap60]|>]];

(* ---------- slide 29: the exact chances of one pentagon ---------- *)

(* Six states, five settings, three detectors. State 1 is the axis psi. The other
   five are the event directions v1 to v5 at equal height around it. Neighbours
   are at right angles, and setting k measures events k and k + 1.
   PrepareMeasureBehavior gives the same table, but takes far longer with these roots. *)
onePentagon[] := Module[{rays, states, next, chance},
  rays = Table[RotationMatrix[4 Pi j/5, {0, 0, 1}] . {Sqrt[1 - 1/Sqrt[5]], 0, 5^(-1/4)}, {j, 0, 4}];
  states = Prepend[rays, {0, 0, 1}];
  next[k_] := Mod[k, 5] + 1;
  chance[a_, b_] := RootReduce[(a . b)^2];
  Table[With[{a = chance[x, rays[[k]]], b = chance[x, rays[[next[k]]]]},
    {a, b, RootReduce[1 - a - b]}], {x, states}, {k, 5}]];

(* ---------- slide 76: four symbols for all ten states ---------- *)

copiesGroup[w_, c_, root_] := Module[
  {data, senders, digits, weights, pairs, pairWeight, solo, names, first, page, part,
   moved, k, broken, n, p, sharedD3, missing, rounded, row, col, target, miss, given, s,
   stored, images, pageStored, edge, m, t35, gap, row1, share, call, changed, pentagon},
  need[AssociationQ[w] && AssociationQ[c], "The program FullRingCopies.wl returned a failure"];
  data = readData[root, "ring-strategies.json", "BlackBoxPhysics.RingStrategies.v1"]["60"];
  senders = data["Sender"];
  digits = senders[[All, 1]];
  weights = senders[[All, 2]];
  (* Digits 3 and 5 of a word are the symbols of states 2 and 10. *)
  pairs[d_] := Select[Range[Length[d]],
    d[[#, 3]] === d[[#, 5]] && Count[d[[#]], d[[#, 3]]] === 2 &];
  pairWeight = Total[weights[[pairs[digits]]]];
  solo = Select[Range[Length[digits]], Count[digits[[#]], digits[[#, 3]]] === 1 &];
  names = {"a", "b", "c", "d"};
  part[d_] := FullRingCopies`Private`partition[d] /. 0 -> "UP";
  first = part[digits[[1]]];
  page = {{6}, {2, 10}, {1, 15, 20}, {"UP", 11, 19, 24}};
  (* Control: give state 10 another symbol in the first word. *)
  moved = ReplacePart[digits[[1]], 5 -> 1 + Mod[digits[[1, 5]], 4]];
  (* Control: move state 10 out of one further group with state 2. *)
  k = First[Complement[pairs[digits], {1, 18, 50}]];
  broken = ReplacePart[digits, {k, 5} -> 1 + Mod[digits[[k, 5]], 4]];
  (* The worked entry: state 2 at setting (20,21), detector 3. *)
  n = c["TotalTickets"];
  p = c["Target"][[3]];
  sharedD3 = c["SharedCounts"][[3]];
  missing = p - sharedD3/n;
  rounded = units[p, 6]/10^6 - sharedD3/n;
  row = First[FirstPosition[w["Buttons"], 2]];
  col = First[FirstPosition[w["Edges"], {20, 21}]];
  target = c["Target"];
  miss = c["Missing"];
  given = c["GivenSolo"];
  s = c["SoloTickets"]/n;
  (* Twelve stored settings, turned by 9 and 18 events, give all 36. *)
  stored = Sort /@ data["Receiver"][[All, 1]];
  edge[pair_, off_] := Sort[FullRingCopies`Private`turn[#, off] & /@ pair];
  images = Table[edge[x, off], {off, {0, 9, 18}}, {x, stored}];
  pageStored = {{1, 2}, {1, 4}, {1, 27}, {2, 3}, {2, 25}, {3, 5}, {4, 5}, {4, 7}, {5, 6},
    {6, 8}, {7, 8}, {8, 9}};
  (* The entry with the smallest part left: state 1, setting (3,5), detector 3. *)
  m = c["Margin60"];
  row1 = First[FirstPosition[w["Buttons"], 1]];
  t35 = w["Tables"]["60"][[row1, First[FirstPosition[w["Edges"], {3, 5}]], 3]];
  gap = t35 - 969667/n;
  share = weights[[1]]/n;
  (* The check of the code of slide 76, then the same check with one changed cell. *)
  call = FullRingCopies`FullRingCopies[];
  changed = w;
  changed[["Tables", "60", 1, 1]] = Reverse[changed[["Tables", "60", 1, 1]]];
  pentagon = onePentagon[];
  group[<|
    "firstGroupingMatchesPage" -> c["FirstGrouping"] === page && first === page,
    "negative: another digit changes the grouping" -> part[moved] =!= page,
    "firstPlanAboutFourPercent" -> weights[[1]] === 4360322 && Total[weights] === n &&
      units[share, 2] === 4,
    "negative: the weight of plan 50 gives another percentage" -> units[weights[[50]]/n, 2] =!= 4,
    "printedCallReturnsTrue" -> TrueQ[call["FullTableChecked"]] && call === c &&
      First[call["Remainders"]] === 1080,
    "negative: a changed cell stops the printed check" ->
      copiesRejects[FullRingCopies`FullRingCopies[changed]],
    "twentyFivePairGroupings" -> Length[pairs[digits]] === 25 && pairWeight === 32889604 &&
      c["PairOccurrences"] === 25,
    "pairSymbols" -> names[[digits[[{1, 18}, 3]]]] === {"b", "a"},
    "pairSplits" -> c["PairAt1And2"] === {10594226, 16004749, 6290629} &&
      c["PairAt20And21"] === {13882497, 0, 19007107} &&
      Total[c["PairAt1And2"]] === pairWeight && Total[c["PairAt20And21"]] === pairWeight,
    "negative: a broken pair grouping is rejected" -> Length[pairs[broken]] === 24 &&
      copiesRejects[FullRingCopies`Private`sender[
        ReplacePart[senders, {k, 1} -> broken[[k]]], "60", 0]],
    "soloGroupingFifty" -> solo === {50} && weights[[50]] === 58272 && c["SoloTickets"] === 58272,
    "targetIsTheRingDevice" -> sameQ[target, w["Tables"]["60"][[row, col]]],
    "missingD3" -> units[p, 6] === 462204 && sharedD3 === 46200961 &&
      sharedD3 === 19007107 + 27193854 && n === 100000010 && positive[missing] &&
      units[missing, 8] === 19424 && units[given[[3]], 5] === 33333,
    "negative: a rounded target gives another remainder" -> units[rounded, 8] =!= units[missing, 8],
    "ninePrintedTruncations" ->
      (trunc[#, 9] & /@ target) === {464203674, 73592524, 462203801} &&
      (trunc[#, 10] & /@ miss) === {1942408, 1942417, 1942373} &&
      (trunc[#, 9] & /@ given) === {333334802, 333336410, 333328786},
    "soloRepliesSumToOne" -> AllTrue[miss, positive] && zeroQ[Total[miss] - s] &&
      zeroQ[Total[given] - 1],
    "negative: a smaller divisor passes one" -> positive[Total[miss] n/58271 - 1],
    "twelvePairsCover36" -> Length[stored] === 12 && Sort[stored] === pageStored &&
      Sort[Flatten[images, 1]] === Sort[w["Edges"]] && Length[senders] === 156,
    "shiftedExamples" -> {images[[1, 6]], images[[2, 6]], images[[3, 6]]} ===
      {{3, 5}, {12, 14}, {21, 23}} &&
      (FullRingCopies`Private`turn[#, 9] & /@ {1, 27}) === {10, 9},
    "negative: shifts by 0, 8 and 16 do not cover the settings" ->
      Sort[Flatten[Table[edge[x, off], {off, {0, 8, 16}}, {x, stored}], 1]] =!= Sort[w["Edges"]],
    "marginEntry" -> m === {1, {3, 5}, 3, 969667, 77151, 40218827} &&
      trunc[t35, 12] === 9736887857 && trunc[gap, 12] === Last[m] &&
      c["MinimumTrillionths"][[1]] === Last[m] && c["Remainders"][[1]] === 1080,
    "negative: one more shared draw moves the gap" -> trunc[gap - 1/n, 12] =!= Last[m],
    "sourceRejectionControls" -> AllTrue[Values[c["RejectionControls"]], TrueQ],
    "pentagonChancesOfTheAxis" -> Dimensions[pentagon] === {6, 5, 3} &&
      AllTrue[First[pentagon], sameQ[#, {1/Sqrt[5], 1/Sqrt[5], 1 - 2/Sqrt[5]}] &],
    "pentagonStatesGiveTheirOwnEvent" ->
      AllTrue[Range[5], pentagon[[# + 1, #]] === {1, 0, 0} &]|>,
    <|"FirstGrouping" -> c["FirstGrouping"], "FirstWeight" -> weights[[1]],
      "FirstShare" -> number[share], "FirstSharePercent" -> units[share, 2],
      "FullTableChecked" -> call["FullTableChecked"], "Groupings" -> Length[senders],
      "Settings" -> Length[w["Edges"]],
      "PairGroupings" -> Length[pairs[digits]], "PairWeight" -> pairWeight,
      "PairSymbolGrouping1" -> names[[digits[[1, 3]]]],
      "PairSymbolGrouping18" -> names[[digits[[18, 3]]]],
      "PairAt1And2" -> c["PairAt1And2"], "PairAt20And21" -> c["PairAt20And21"],
      "SoloGrouping" -> First[solo], "SoloDraws" -> c["SoloTickets"], "Numbers" -> n,
      "SharedD3" -> sharedD3, "TargetD3" -> number[p], "MissingD3" -> decimal[missing],
      "MissingD3HundredMillionths" -> units[missing, 8],
      "Target" -> (decimal /@ target), "Missing" -> (decimal /@ miss),
      "GivenSolo" -> (decimal /@ given),
      "TargetTruncated9" -> (trunc[#, 9] & /@ target),
      "MissingTruncated10" -> (trunc[#, 10] & /@ miss),
      "GivenSoloTruncated9" -> (trunc[#, 9] & /@ given),
      "GivenSoloSum" -> exact[RootReduce[Total[given]]],
      "StoredPairs" -> stored, "Shift9" -> images[[2]], "Shift18" -> images[[3]],
      "Margin60" -> m, "MarginTargetTrillionths" -> trunc[t35, 12],
      "IdealTable" -> N[pentagon]|>]];

(* ---------- slide 82: four symbols at 30 degrees when photons are lost ---------- *)

planGroup[w_, pl_] := Module[
  {six, ids, names, silent, sheet, build, noOne, noSilence, cost, k, rate, expo, designs,
   sums, rates, floor, eta, sumAt, plans, falseExp, missUpper, missExact, pageRate},
  need[AssociationQ[w] && AssociationQ[pl] && TrueQ[pl["OK"]],
    "The program FullRingPlan.wl returned a failure"];
  six = w["Six"]["30"];
  ids = six["Buttons"];
  names = Keys[w["Columns"]];
  silent = {#["Button"], #["Column"]} & /@ Select[pl["Menu"], TrueQ[#["ChargeSilence"]] &];
  (* Build the charges again from the returned menu. keep selects the silences that
     stay charged. The controls remove one or all of them. *)
  build[keep_] := Table[
    With[{e = SelectFirst[pl["Menu"], #["Button"] === ids[[i]] && #["Column"] === names[[j]] &]},
      If[MissingQ[e], {0, 0, 0, 0},
        Append[Boole[MemberQ[e["ChargedClicks"], #]] & /@ {1, 2, 3},
          Boole[TrueQ[e["ChargeSilence"]] && keep[{ids[[i]], names[[j]]}]]]]],
    {i, 6}, {j, 6}];
  sheet = build[True &];
  noOne = build[# =!= {24, "C"} &];
  noSilence = build[False &];
  k = six["Penalty"];
  floor = pl["PartitionCheck"]["Floor"];
  cost = Length[pl["Menu"]];
  rate = k/cost;
  plans = pl["Plans"];
  (* The exponent of the bound on each risk: n (a - q)^2/0.18 for the rate q and
     the cutoff rate a. *)
  expo[n_, cut_, q_] := n (cut/n - q)^2/(18/100);
  (* Visibility, efficiency, number of trials and cutoff of the two plans. *)
  designs = {{1, 1, 800000, 78400}, {999/1000, 995/1000, 5000000, 495500}};
  sumAt[v_, e_] := e (v k + (1 - v) pl["ChargedPorts"]/3) + Length[silent] (1 - e);
  sums = sumAt[#[[1]], #[[2]]] & /@ designs;
  rates = sums/cost;
  falseExp = expo[#[[3]], #[[4]], floor/cost] & /@ designs;
  missUpper = MapThread[expo[#1[[3]], #1[[4]], #2["AlternativeUpperTrillionths"]/10^12] &,
    {designs, plans}];
  missExact = MapThread[expo[#1[[3]], #1[[4]], #2] &, {designs, rates}];
  pageRate = {97120/10^6, 98752/10^6};
  (* At this efficiency light with full visibility pays exactly the floor. *)
  eta = (Length[silent] - floor)/(Length[silent] - k);
  group[<|
    "twentyCellsSevenSilences" -> {cost, Length[silent], pl["ChargedPorts"]} === {20, 7, 28} &&
      Sort[silent] === {{1, "D"}, {1, "F"}, {2, "B"}, {2, "E"}, {11, "A"}, {15, "D"}, {24, "C"}},
    "fifteenConflictsRemain" -> Length[pl["PairConflicts"]] === 15 &&
      !planRejects[FullRingPlan`Private`pairCheck[six, names, sheet]],
    "negative: one silence removed breaks a conflict" ->
      planRejects[FullRingPlan`Private`pairCheck[six, names, noOne]],
    "negative: all silences removed breaks the proof" ->
      planRejects[FullRingPlan`Private`pairCheck[six, names, noSilence]],
    "floorTwoOver65Partitions" -> {pl["PartitionCheck"]["Partitions"], floor} === {65, 2} &&
      AllTrue[pl["PartitionCheck"]["AfterOneDeletion"], # < 2 &],
    "idealRateMatchesPage" -> floor/cost === 1/10 && units[k, 6] === 1942396 &&
      units[rate, 5] === 9712 && positive[97119798737/10^12 - rate],
    "planCountsMatchSource" -> ({#["Triggers"], #["RejectAtMost"]} & /@ plans) ===
      designs[[All, 3 ;; 4]] &&
      plans[[1]]["RejectAtMost"]/plans[[1]]["Triggers"] === 49/500,
    "falseRejectionExponents" -> falseExp === {160/9, 45/2} && AllTrue[falseExp, # > 16 &] &&
      (exact /@ falseExp) === (#["FalseRejectionExponent"] & /@ plans),
    "missExponents" -> (exact /@ missUpper) === (#["MissExponent"] & /@ plans) &&
      AllTrue[missExact, positive[# - 3] &] && units[missUpper[[1]], 2] === 344 &&
      positive[missExact[[1]] - 3443352284574/10^12] &&
      positive[missExact[[2]] - 3365955337571/10^12],
    "secondRiskBelowFivePercent" -> TrueQ[Exp[-Floor[missUpper[[1]]]] < 1/20],
    "negative: a cutoff of 80000 gives no bound" -> !TrueQ[expo[800000, 80000, floor/cost] > 16],
    "efficiencyBoundary" -> positive[eta - 988610412167/10^12] &&
      positive[988610412168/10^12 - eta] && positive[98862/10^5 - eta] &&
      positive[floor - sumAt[1, 98862/10^5]],
    "negative: just below the boundary excludes nothing" -> positive[sumAt[1, 98860/10^5] - floor],
    "ratesBelowPageBounds" -> AllTrue[Range[2], positive[pageRate[[#]] - rates[[#]]] &&
      positive[plans[[#]]["AlternativeUpperTrillionths"]/10^12 - rates[[#]]] &],
    "negative: the noisy rate passes the first cutoff" -> positive[rates[[2]] - 49/500]|>,
    <|"Cells" -> cost, "SilentCells" -> Length[silent], "Silences" -> silent,
      "ChargedClickOutcomes" -> pl["ChargedPorts"], "Conflicts" -> Length[pl["PairConflicts"]],
      "Partitions" -> pl["PartitionCheck"]["Partitions"], "Floor" -> floor,
      "FloorRate" -> exact[floor/cost], "IdealSum" -> number[k], "IdealRate" -> number[rate],
      "Triggers" -> designs[[All, 3]], "Cutoffs" -> designs[[All, 4]],
      "PlanRates" -> (number /@ rates),
      "FalseRejectionExponents" -> (number /@ falseExp),
      "MissExponents" -> (number /@ missExact),
      "MissExponentsFromRateBounds" -> (number /@ missUpper),
      "EfficiencyBoundary" -> number[eta]|>]];

(* ---------- result ---------- *)

Replay[root_String] := Module[{loaded, r, w, pl, c, groups},
  loaded = Catch[load[root]; True, stop];
  If[!TrueQ[loaded],
    Return[<|"OK" -> False, "Groups" -> {},
      "Reason" -> If[StringQ[loaded], loaded, "Loading failed"]|>, Module]];
  r = ReceiverRotation`ReceiverRotation[];
  w = FullRingWitness`FullRingWitness[];
  pl = If[AssociationQ[w], FullRingPlan`FullRingPlan[w], $Failed];
  c = If[AssociationQ[w], FullRingCopies`FullRingCopies[w], $Failed];
  groups = <|
    "Sixty" -> guard[sixty[r]],
    "Copies" -> guard[copiesGroup[w, c, root]],
    "Ring" -> guard[planGroup[w, pl]]|>;
  plain[Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &],
    "Groups" -> Keys[groups]|>, groups]]
];
Replay[___] := <|"OK" -> False, "Reason" -> "Expected the folder RuleLab as one string"|>;

End[];
EndPackage[];
