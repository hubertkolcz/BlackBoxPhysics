(* Slides 7 to 9: 31 directions without a consistent list of answers.
   Slide 30: the sum of the five lower published readings.
   Slides 30 and 59 to 68: joined rings, long rings and white noise.

   Replay[root] reads below root:
     Data/pentagon-2011.json        published readings of one pentagon
     Data/ddt-limit-interval.json   an interval for the quantum limit per pentagon of long ddt rings
     Data/ring-certificates.json    exact states and directions of two ddt rings
   A check whose name starts with "negative" or "control" changes an input and confirms that the result changes too. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Reference`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the values of the slides about the 31 directions, the published readings and the joined rings. root is the folder RuleLab of the paclet. \"OK\" is True if every group is valid.";
Directions::usage = "Directions is the list of the 31 Conway-Kochen directions as integer vectors (A. Peres, Quantum Theory: Concepts and Methods, 1993, p. 114).";

Begin["`Private`"];

Directions = {
   {0, 0, 1}, {0, 1, -2}, {0, 1, -1}, {0, 1, 0}, {0, 1, 1}, {0, 1, 2}, {0, 2, -1}, {0, 2, 1},
   {1, -2, -1}, {1, -2, 0}, {1, -2, 1}, {1, -1, -2}, {1, -1, -1}, {1, -1, 0}, {1, -1, 1}, {1, -1, 2},
   {1, 0, -2}, {1, 0, -1}, {1, 0, 0}, {1, 0, 1}, {1, 0, 2}, {1, 1, -2}, {1, 1, -1}, {1, 1, 0},
   {1, 1, 1}, {1, 1, 2}, {2, 0, -1}, {2, 0, 1}, {2, 1, -1}, {2, 1, 0}, {2, 1, 1}};

(* ---------- helpers ---------- *)

group[checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks]|>, data];
(* x rounds to n units of 10^-d. *)
at[x_, n_, d_] := TrueQ[Round[10^d x] == n];
zeroQ[x_] := TrueQ[RootReduce[x] === 0];

(* A missing or unreadable file makes the group invalid and gives the reason. *)
stop[why_] := Throw[<|"Valid" -> False, "Failed" -> {why}, "Reason" -> why|>, "input"];
SetAttributes[guard, HoldFirst];
guard[x_] := Catch[x, "input"];
file[root_, name_] := With[{path = FileNameJoin[{root, "Data", name}]},
   If[! FileExistsQ[path], stop["Missing input Data/" <> name]]; path];
data[root_, name_] := With[{x = Import[file[root, name], "RawJSON"]},
   If[! AssociationQ[x] && ! ListQ[x], stop["Unreadable input Data/" <> name]]; x];

(* Exact values that are not integers are returned as text, so that a result can be written as JSON. *)
plain[x_Association] := plain /@ x;
plain[x_List] := plain /@ x;
plain[x : (True | False)] := x;
plain[x_String] := x;
plain[x_Integer] := x;
plain[x_Real] := N[x];
plain[x_] := ToString[x, InputForm];

(* ---------- slides 7 to 9: the 31 directions ---------- *)

(* A list of answers must give no two "yes" at a right angle and one "yes" in every triple at right angles. *)
ks31[] := Module[{r = Directions, axes = {1, 4, 19}, pentagon = {3, 5, 29, 10, 31},
    rightAngles, pairs, triples, yes, x, atMost, required, possible, partial, solutions, ones, blockers, edges, outside,
    list, partners, rules, shown, controls, checks},
   (* No four directions in space are pairwise at right angles, so every triple is a maximal clique. *)
   rightAngles = RelationGraph[r[[#1]] . r[[#2]] === 0 &, Range[31], DirectedEdges -> False];
   pairs = sortedEdges[rightAngles];
   triples = Sort[Sort /@ FindClique[rightAngles, {3}, All]];
   outside = Complement[pairs, Flatten[Subsets[#, {2}] & /@ triples, 1]];
   x = Array[yes, 31];
   atMost = And @@ (Not[And @@ x[[#]]] & /@ pairs);
   required[ts_] := And @@ (Or @@ x[[#]] & /@ ts);
   possible = SatisfiableQ[atMost && required[triples], x];
   (* All lists that fail only on the triple of the three axes, with "no" on each axis. *)
   partial = atMost && required[DeleteCases[triples, axes]] && And @@ (Not /@ x[[axes]]);
   solutions = Sort[Map[Boole, SatisfiabilityInstances[partial, x, All], {2}]];
   If[solutions === {}, stop["No list fails on the axes alone."]];
   ones = Flatten[Position[First[solutions], 1, {1}]];
   blockers = Table[Select[ones, MemberQ[pairs, Sort[{axis, #}]] &], {axis, axes}];
   edges = Intersection[pairs, Subsets[Sort[pentagon], {2}]];

   (* The list drawn on slide 8, as numbers of directions. Each partner is at a right angle to its axis.
      The slide names the axes P, Q and R. *)
   list = {2, 3, 7, 17, 18, 22, 23, 24, 27, 29, 30};
   partners = <|"P" -> {24, 1}, "Q" -> {3, 19}, "R" -> {18, 4}|>;
   rules[chosen_] := Module[{v = Table[Boole[MemberQ[chosen, n]], {n, 31}], open},
     open = Select[triples, Total[v[[#]]] =!= 1 &];
     <|"Yes" -> chosen, "PairsWithTwoYes" -> Count[Total[v[[#]]] & /@ pairs, 2],
      "TriplesWithOneYes" -> Count[Total[v[[#]]] & /@ triples, 1],
      "FailingTriples" -> open, "FailingDirections" -> (r[[#]] & /@ open),
      "IsPartialSolution" -> MemberQ[solutions, v],
      "BlockingPairs" -> Map[<|"Partner" -> First[#], "Axis" -> Last[#], "PartnerYes" -> MemberQ[chosen, First[#]],
          "AxisYes" -> MemberQ[chosen, Last[#]], "Product" -> r[[First[#]]] . r[[Last[#]]]|> &, partners]|>];
   shown = rules[list];
   (* The drawn partner is only one of the "yes" directions at a right angle to its axis.
      The axis can say "yes" only after all of them have changed to "no". *)
   controls = Map[Function[pair, Module[{partner = First[pair], axis = Last[pair], near, forced, free},
       near = Select[list, MemberQ[pairs, Sort[{axis, #}]] &];
       forced = rules[Append[list, axis]];
       free = rules[Append[Complement[list, near], axis]];
       <|"Axis" -> axis, "YesAtRightAngles" -> near, "LeftWithoutPartner" -> DeleteCases[near, partner],
        "FailingTriplesWithoutPartner" -> rules[DeleteCases[list, partner]]["FailingTriples"],
        "AxisYes" -> <|"FillsTheTriple" -> FreeQ[forced["FailingTriples"], axes],
          "PairsWithTwoYes" -> forced["PairsWithTwoYes"]|>,
        "AxisYesTheOthersNo" -> <|"FillsTheTriple" -> FreeQ[free["FailingTriples"], axes],
          "PairsWithTwoYes" -> free["PairsWithTwoYes"]|>|>]], partners];
   checks = <|
     "twentyPairsOutsideTheTriples" -> Length[outside] === 20,
     "controlPartnerIsNotTheOnlyOne" -> AllTrue[Values[controls], Length[#["LeftWithoutPartner"]] > 0 &],
     "controlPartnerNoSpoilsOtherTriples" -> AllTrue[Values[controls],
       MemberQ[#["FailingTriplesWithoutPartner"], axes] && Length[#["FailingTriplesWithoutPartner"]] > 1 &],
     "controlAxisYesMakesDoubleYes" -> AllTrue[Values[controls], #["AxisYes"]["FillsTheTriple"] &&
         #["YesAtRightAngles"] =!= {} && #["AxisYes"]["PairsWithTwoYes"] === Length[#["YesAtRightAngles"]] &],
     "controlAxisIsFreeWithoutAllOfThem" -> AllTrue[Values[controls],
       #["AxisYesTheOthersNo"]["FillsTheTriple"] && #["AxisYesTheOthersNo"]["PairsWithTwoYes"] === 0 &],
     "controlPairRuleAloneCanBeMet" -> SatisfiableQ[atMost, x],
     "drawnListHasNoDoubleYes" -> shown["PairsWithTwoYes"] === 0,
     "drawnListFillsSixteenTriples" -> shown["TriplesWithOneYes"] === 16,
     "drawnListFailsOnTheAxes" -> shown["FailingTriples"] === {axes} && shown["FailingDirections"] === {r[[axes]]},
     "drawnListIsAPartialSolution" -> shown["IsPartialSolution"],
     "drawnPartnersBlockTheAxes" -> Sort[Lookup[Values[shown["BlockingPairs"]], "Axis"]] === axes &&
       AllTrue[Values[shown["BlockingPairs"]], #["PartnerYes"] && ! #["AxisYes"] && #["Product"] === 0 &],
     "negative: any yes turned into no spoils a triple" ->
      AllTrue[list, rules[DeleteCases[list, #]]["TriplesWithOneYes"] < 16 &],
     "negative: any added yes makes a pair with two" ->
      AllTrue[Complement[Range[31], list], rules[Append[list, #]]["PairsWithTwoYes"] > 0 &]|>;
   Join[group[checks, <|"Pairs" -> Length[pairs], "Triples" -> Length[triples], "PairsOutsideTriples" -> Length[outside],
      "Satisfiable" -> possible, "Axes" -> axes, "PartialSolutions" -> Length[solutions],
      "RepresentativeYes" -> ones, "BlockingYesByAxis" -> blockers, "InducedPentagon" -> pentagon,
      "DrawnList" -> Append[shown, "AxisControls" -> controls]|>],
    (* Valid also needs the numbers of slide 8 and the pentagon of slide 9. *)
    <|"Valid" -> TrueQ[Length[pairs] === 71 && Length[triples] === 17 && possible === False &&
        AllTrue[blockers, Length[#] > 0 &] && AllTrue[Values[checks], TrueQ] &&
        edges === Sort[Sort /@ Transpose[{pentagon, RotateLeft[pentagon]}]]]|>]];

(* ---------- slide 30: published readings ---------- *)

published[root_] := Module[{raw, readings, settings, places, lower, pick, minima, used, total, error, excess, changed},
   raw = Lookup[data[root, "pentagon-2011.json"], "Readings", <||>];
   raw = If[AssociationQ[raw], Lookup[raw, ToString /@ Range[5]], {}];
   If[! ArrayQ[raw, 3, NumberQ] || Dimensions[raw] =!= {5, 2, 2}, stop["Unexpected form of the published readings."]];
   (* The paper prints three decimals, so every number is a whole number of thousandths. *)
   readings = Rationalize[raw, 10^-9];
   (* Setting k asks events k and k + 1. Each event is read in two settings. *)
   settings = {{1, 5}, {1, 2}, {2, 3}, {3, 4}, {4, 5}};
   (* The lower reading of each event, then the sum and the quadrature of their errors. *)
   places[all_] := Table[First[Ordering[all[[k, All, 1]], 1]], {k, 5}];
   lower[all_] := With[{five = MapThread[Part, {all, places[all]}]},
     {Total[five[[All, 1]]], Sqrt[Total[five[[All, 2]]^2]]}];
   pick = places[readings];
   minima = Table[readings[[k, pick[[k]], 1]], {k, 5}];
   used = Table[settings[[k, pick[[k]]]], {k, 5}];
   {total, error} = lower[readings];
   excess = total - 2;
   (* Controls: {event, reading, 1 for the rate or 2 for its error} -> new value.
      Event 1 uses its second reading, 0.414(2). Event 2 leaves out its second reading, 0.473(4). *)
   changed = lower[ReplacePart[readings, #]] & /@ <|
      "SelectedUncertaintyTo3" -> ({1, 2, 2} -> 3/1000), "SelectedRateTo415" -> ({1, 2, 1} -> 415/1000),
      "LargerRateTo480" -> ({2, 2, 1} -> 480/1000), "ItsUncertaintyTo5" -> ({2, 2, 2} -> 5/1000),
      "LargerRateTo470" -> ({2, 2, 1} -> 470/1000)|>;
   group[
    <|"tenReadingsMatchTheSlide" -> 1000 readings === {{{432, 3}, {414, 2}}, {{471, 3}, {473, 4}},
        {{429, 4}, {426, 2}}, {{429, 2}, {439, 2}}, {{466, 2}, {469, 2}}},
     "errorsFromTwoToFourThousandths" -> 1000 {Min[readings[[All, All, 2]]], Max[readings[[All, All, 2]]]} === {2, 4},
     "quadratureError" -> error === 5/1000,
     "controlSelectedUncertaintyChangesTheError" -> First[changed["SelectedUncertaintyTo3"]] === total &&
       Last[changed["SelectedUncertaintyTo3"]]^2 === 30/10^6,
     "controlSelectedRateChangesTheSum" -> First[changed["SelectedRateTo415"]] === 2207/1000,
     "controlLargerReadingChangesNeither" ->
      Union[Lookup[changed, {"LargerRateTo480", "ItsUncertaintyTo5"}]] === {{total, error}},
     "controlLargerReadingBelowTheOtherChangesTheSum" -> First[changed["LargerRateTo470"]] === 2205/1000,
     "fiveLowerReadings" -> minima === {414, 471, 426, 429, 466}/1000,
     "sum" -> total === 2206/1000,
     "excess" -> excess === 206/1000,
     "settingThreeShared" -> used[[3]] === 3 && used[[4]] === 3,
     "negative: upper readings give another sum" -> Total[Max /@ readings[[All, All, 1]]] =!= total,
     "eventTwoAboveMeanBound" -> AllTrue[readings[[2, All, 1]], TrueQ[# > 1/Sqrt[5]] &],
     "eventOneDifference" -> Abs[readings[[1, 1, 1]] - readings[[1, 2, 1]]] === 18/1000,
     "closingReadingLower" -> readings[[1, 2, 1]] < readings[[1, 1, 1]]|>,
    <|"Evidence" -> "published measurements and arithmetic on them",
     "ReadingsThousandths" -> 1000 readings, "Settings" -> settings,
     "AfterOneChange" -> Map[<|"Sum" -> First[#], "Error" -> N[Last[#]]|> &, changed],
     "Minima" -> minima, "Sum" -> total, "Excess" -> excess,
     "QuadratureError" -> error, "ExcessInQuadratureErrors" -> N[excess/error],
     "Note" -> "The quadrature treats the five errors as independent and the choice of the lower readings as fixed. It is no test of significance."|>]];

(* ---------- joined rings ---------- *)

listLimit[g_] := Length[First[FindIndependentVertexSet[g]]];
sortedEdges[g_] := Sort[Sort /@ (List @@@ EdgeList[g])];
orthogonalQ[r_, g_] := AllTrue[sortedEdges[g], r[[First[#]]] . r[[Last[#]]] === 0 &];
(* The sum of the "yes" chances of the directions r for the state psi. No vector has length one. The chance is the
   squared cosine of the angle between state and direction. *)
rayScore[psi_, r_] := Total[Cos[VectorAngle[psi, #]]^2 & /@ r];

(* State and directions of a ring. Their integers have more digits than a JSON reader keeps,
   so each integer is put in quotes before the import. *)
integer[s_String] := If[StringStartsQ[s, "-"], -FromDigits[StringDrop[s, 1]], FromDigits[s]];
certificates[root_] := Module[{raw = Import[file[root, "ring-certificates.json"], "Text", CharacterEncoding -> "UTF-8"], all},
   If[! StringQ[raw], stop["Unreadable input Data/ring-certificates.json"]];
   all = ImportString[StringReplace[raw,
      RegularExpression["(?<=[\\[,:])\\s*(-?[0-9]+)\\s*(?=[,\\]}])"] -> "\"$1\""], "RawJSON"];
   If[! AssociationQ[all] || ! SubsetQ[Keys[all], {"ddtddtddt", "ddtddt"}], stop["Unreadable input Data/ring-certificates.json"]];
   Map[{integer /@ #["state"], Map[integer, #["rays"], {2}]} &, KeyTake[all, {"ddtddtddt", "ddtddt"}]]];

(* Slides 65 to 67: closing a ring can raise its list limit. *)
rings[root_] := Module[{joined, c5, c7, winner = "ddddttttt", doubled, cell, found, matching, pentagons, cover,
    upper, exact, psi9, r9, r18, psi6, r6, sum6, theta6, eighteen, joinCount, counted},
   (* A ring of 3 r cycles of length n with the joins ddt. PentagonRingGraph knows only pentagons, so separate cycles
      are glued here: the edge of the vertices n and n - 1 of each cycle to the edge of 1 and 2 of the next one,
      crosswise after every third cycle. *)
   joined[n_, r_] := SimpleGraph[VertexContract[GraphDisjointUnion @@ ConstantArray[CycleGraph[n], 3 r],
      Flatten[Table[Transpose[{n (i - 1) + {n, n - 1}, n Mod[i, 3 r] + If[Mod[i, 3] === 0, {2, 1}, {1, 2}]}], {i, 3 r}], 1]]];
   c5 = joined[5, 3];
   c7 = joined[7, 2];
   (* The largest gap of all rings of nine belongs to this word. It is written twice here: one ring of eighteen. *)
   doubled = PentagonRingGraph[winner, 2];
   cell[i_] := {3 i + 1, 3 i + 2, 3 i + 3, 3 Mod[i + 1, 18] + 1, 3 Mod[i + 1, 18] + 2};
   (* A join is an edge that two pentagons share. Each entry is {joins, list limit}. *)
   joinCount[g_] := Count[Values[Counts[Flatten[Map[Sort[List @@ #] &, FindCycle[g, {5}, All], {2}], 1]]], 2];
   counted = {joinCount[#], listLimit[#]} & /@ <|"Short" -> PentagonRingGraph[winner], "Doubled" -> doubled|>;
   (* Four disjoint pentagons and a perfect matching of the rest cover every event once.
      A pentagon adds at most Sqrt[5] and a pair at most 1, for any number of paths. *)
   found = SelectFirst[Subsets[Range[0, 17], {4}],
     Function[s, With[{v = Flatten[cell /@ s]}, DuplicateFreeQ[v] &&
        Length[FindIndependentEdgeSet[VertexDelete[doubled, v]]] === 17]], {}];
   pentagons = cell /@ found;
   matching = List @@@ FindIndependentEdgeSet[VertexDelete[doubled, Flatten[pentagons]]];
   cover = Join[pentagons, matching];
   upper = Length[matching] + Length[pentagons] Sqrt[5];
   exact = certificates[root];
   {psi9, r9} = exact["ddtddtddt"];
   {psi6, r6} = exact["ddtddt"];
   r18 = Join[r9, r9];
   eighteen = PentagonRingGraph["ddt", 6];
   sum6 = rayScore[psi6, r6];
   theta6 = ExclusivityBounds[PentagonRingGraph["ddt", 2], "Quantum"];
   <|"Checks" -> <|
      "C5pairsAndList" -> {EdgeCount[c5], listLimit[c5]} === {36, 12},
      "C7pairsAndList" -> {EdgeCount[c7], listLimit[c7]} === {36, 14},
      "sixPairsPerSevenCycle" -> EdgeCount[c7]/6 === 6,
      "negative: a third repeat of seven-cycles needs more pairs" -> EdgeCount[joined[7, 3]] === 54,
      "sameNinePentagonRing" -> IsomorphicGraphQ[c5, PentagonRingGraph["ddt", 3]],
      "negative: direct ring differs" -> ! IsomorphicGraphQ[c5, PentagonRingGraph["d", 9]],
      "winnerListTwelve" -> listLimit[PentagonRingGraph[winner]] === 12,
      "closedOnceTwentyFive" -> listLimit[doubled] === 25,
      "doubledRingEighteenJoins" -> counted["Doubled"] === {18, 25},
      "oneMarkMoreThanTwoShortRings" -> counted["Doubled"] - 2 counted["Short"] === {0, 1},
      "negative: the short ring has nine joins" -> First[counted["Short"]] === 9,
      "disjointCover" -> Length[pentagons] === 4 && Length[matching] === 17 && Sort[Flatten[cover]] === Range[54] &&
        AllTrue[pentagons, IsomorphicGraphQ[Subgraph[doubled, #], CycleGraph[5]] &] &&
        AllTrue[matching, EdgeQ[doubled, UndirectedEdge @@ #] &],
      "doubledGapBelowOne" -> TrueQ[upper - counted["Doubled"][[2]] < 1],
      "negative: with the list limit of repeated ddt the bound exceeds one" -> TrueQ[upper - listLimit[eighteen] > 1],
      "periodicDirectionsRepeat" -> orthogonalQ[r18, eighteen],
      "ddtListAtEighteen" -> listLimit[eighteen] === 24,
      "ddtGapAboveOnePointTwoFive" -> TrueQ[rayScore[psi9, r18] - 24 > 5/4],
      "oneBlockList" -> listLimit[PentagonRingGraph["ddt"]] === 4,
      "sixCellList" -> listLimit[PentagonRingGraph["ddt", 2]] === 8,
      "sixCellDirections" -> orthogonalQ[r6, PentagonRingGraph["ddt", 2]],
      "sixCellAchieved" -> at[sum6, 8344867, 6] && TrueQ[sum6 > 8],
      "sixCellGraphEstimate" -> TrueQ[Abs[theta6 - 8347042/10^6] < 10^-5 && sum6 < theta6]|>,
    "Data" -> <|"PairsAndList" -> <|"C5" -> {EdgeCount[c5], listLimit[c5]}, "C7" -> {EdgeCount[c7], listLimit[c7]}|>,
      "JoinsAndList" -> counted, "DoubledQuantumUpper" -> upper, "DoubledGapUpper" -> N[upper - counted["Doubled"][[2]]],
      "DdtEighteenGapLower" -> N[rayScore[psi9, r18] - 24],
      "SixCellQutritScore" -> N[sum6], "SixCellGraphEstimate" -> theta6|>|>];

(* The ring ddt of three pentagons beats its list limit 4 only in more than three dimensions. It has one square
   A, B, C, D of exclusive neighbours. In three dimensions two directions have only one common line at right angles,
   so A and C or B and D lie on one line. In both cases four groups of exclusive events hold all nine events. *)
square[] := Module[{g = PentagonRingGraph["ddt"], squares, letters, joined, coveredQ},
   squares = FindCycle[g, {4}, All];
   letters = Graph[Characters["ABCDEFGHJ"], UndirectedEdge @@@ Characters /@
      {"AB", "BE", "AD", "EF", "DF", "FG", "DC", "GH", "CH", "HJ", "CB", "JA"}];
   (* Two events on one line inherit each other's exclusive partners. *)
   joined[{p_, q_}] := EdgeAdd[letters, Select[Join[UndirectedEdge[p, #] & /@ AdjacencyList[letters, q],
       UndirectedEdge[q, #] & /@ AdjacencyList[letters, p]], ! EdgeQ[letters, #] &]];
   coveredQ[h_, parts_] := Sort[Flatten[Characters /@ parts]] === Characters["ABCDEFGHJ"] &&
     AllTrue[parts, AllTrue[Subsets[Characters[#], {2}], EdgeQ[h, UndirectedEdge @@ #] &] &];
   <|"Checks" -> <|
      "nineEventsOneSquare" -> VertexCount[g] === 9 && Length[squares] === 1,
      "lettersFormThisBlock" -> IsomorphicGraphQ[letters, g],
      "coverWhenAandCShareALine" -> coveredQ[joined[{"A", "C"}], {"AHJ", "BE", "CD", "FG"}],
      "coverWhenBandDShareALine" -> coveredQ[joined[{"B", "D"}], {"BEF", "AJ", "CD", "GH"}],
      "negative: neither cover works without a coincidence" ->
       ! coveredQ[letters, {"AHJ", "BE", "CD", "FG"}] && ! coveredQ[letters, {"BEF", "AJ", "CD", "GH"}],
      "negative: the first cover fails for the other coincidence" ->
       ! coveredQ[joined[{"B", "D"}], {"AHJ", "BE", "CD", "FG"}],
      "listReachesFour" -> listLimit[g] === 4|>,
    "Data" -> <|"Square" -> If[squares === {}, {}, First /@ (List @@@ First[squares])],
      "QutritBound" -> "4 = one triangle and three pairs in either case"|>|>];

(* Slides 59 and 65: the gap g per pentagon in long ddt rings.
   Rate is the stated lower end of 0.069897535903 <= g <= 0.069897535907. It is not derived here. The checks compare
   it with the interval of the data file and with the numerical limit that the package finds. *)
longRings[root_] := Module[{gap = limitInterval[root] - 4/3, rate = 69897535903/10^12},
   <|"Checks" -> <|
      "rateInsideInterval" -> TrueQ[First[gap] < rate < Last[gap]],
      "packageLimitAgrees" -> TrueQ[Abs[GluingAdvantage["ddt"]["Advantage"] - rate] < 10^-6]|>,
    "Data" -> <|"Rate" -> rate|>|>];
limitInterval[root_] := With[{x = data[root, "ddt-limit-interval.json"]},
   If[! MatchQ[x, {_String, _String}], stop["Unexpected form of Data/ddt-limit-interval.json"]];
   (Divide @@ (FromDigits /@ StringSplit[#, "/"])) & /@ x];

(* At most four marks per ddt: the list limit 4/3 per pentagon of long rings. GluingAdvantage gives the same limit.
   Here it is derived a second time, as a check, by adding one pentagon after the other.
   The state of a shared edge is 1 empty, 2 far end marked, 3 near end marked. *)
listRule[] := Module[{states = {{0, 0}, {1, 0}, {0, 1}}, matrix, m, after, h, adjusted, moves, common, joinsQ, value, best, triples},
   (* Entry i, j: the most new marks of one pentagon between the edge states i and j. *)
   matrix[letter_] := matrix[letter] = Table[Max[Flatten[Table[
         With[{u = states[[i, 1]], v = states[[i, 2]]},
          If[! (u === 1 && s1 === 1) && ! (s1 === 1 && s2 === 1) && ! (s2 === 1 && s3 === 1) && ! (s3 === 1 && v === 1) &&
            If[letter === "d", {s1, s2}, {s2, s1}] === states[[j]], s1 + s2 + s3, Nothing]],
         {s1, 0, 1}, {s2, 0, 1}, {s3, 0, 1}]], -Infinity], {i, 3}, {j, 3}];
   m = matrix /@ {"d", "d", "t"};
   after[p_] := Mod[p, 3] + 1;
   (* The least corrections h >= 0 with 3 marks - h(before) + h(after) <= 4 for every step. *)
   h = FixedPoint[Function[old, Table[Max[old[[p, i]],
        Max[Table[3 m[[p, i, j]] - 4 + old[[after[p], j]], {j, 3}]]], {p, 3}, {i, 3}]], ConstantArray[0, {3, 3}], 50];
   adjusted = Table[3 m[[p, i, j]] - h[[p, i]] + h[[after[p], j]], {p, 3}, {i, 3}, {j, 3}];
   (* One ddt with 2 + 1 + 1 marks, as steps {place in ddt, state before, state after, new marks}. *)
   common = SelectFirst[Range[3], m[[3, 1, #]] === 1 && m[[3, 2, #]] === 1 &, 0];
   moves = {{1, 1, 2, 2}, {2, 2, 1, 1}, {3, 1, common, 1}};
   joinsQ[steps_] := AllTrue[Partition[steps, 2, 1], #[[1, 3]] === #[[2, 2]] &];
   value[s_] := 3 s[[4]] - h[[s[[1]], s[[2]]]] + h[[after[s[[1]]], s[[3]]]];
   triples = Tuples[{"d", "t"}, 3];
   best[w_, start_] := Max[Table[matrix[w[[1]]][[start, i]] + matrix[w[[2]]][[i, j]] + matrix[w[[3]]][[j, 1]], {i, 3}, {j, 3}]];
   <|"Checks" -> <|
      "marksTwoOneOne" -> AnyTrue[Tuples[Range[3], 2],
        m[[1, 1, #[[1]]]] === 2 && m[[2, #[[1]], #[[2]]]] === 1 && m[[3, #[[2]], 1]] === 1 &],
      "potentialFinite" -> MatrixQ[h, IntegerQ],
      "neverAboveFour" -> AllTrue[Flatten[adjusted], TrueQ[# <= 4] &],
      "fourAttained" -> Max[adjusted] === 4,
      "firstDirectStepExample" -> m[[1, 1, 2]] === 2 && h[[1, 1]] === 3 && h[[2, 2]] === 1 && adjusted[[1, 1, 2]] === 4,
      "equalThirdPhaseCorrections" -> h[[3, 1]] === h[[3, 2]],
      "actualMovesJoin" -> common > 0 && joinsQ[moves],
      "negative: substituted move keeps the numbers but does not join" ->
       With[{other = ReplacePart[moves, 3 -> {3, 2, common, 1}]},
        Total[value /@ moves] === Total[value /@ other] && ! joinsQ[other]],
      "anyThreeJoinsAllowFour" -> AllTrue[triples, best[#, 1] === 4 &],
      "negative: a marked near end loses a mark" -> AllTrue[triples, best[#, 3] < 4 &],
      "limitingListDensity" -> Max[adjusted]/3 === 4/3|>,
    "Data" -> <|"Corrections" -> h, "AdjustedGains" -> (adjusted /. -Infinity -> "-"), "ListDensity" -> 4/3|>|>];

(* Slide 68: the visibility that light needs against white noise. Per pentagon the noise gives a sum of one,
   because every event has the chance 1/3. *)
noiseLimits[root_] := Module[{interval, high, gap, v = 3/4, single, five, alpha5, noise5, theta5, cross5, long, twist, rate, twistGap, twistCross},
   interval = limitInterval[root];
   high = Last[interval];
   gap = interval - 4/3;
   single = (2 - 5/3)/(Sqrt[5] - 5/3);
   five = PentagonRingGraph["ttttt"];
   alpha5 = listLimit[five];
   noise5 = VertexCount[five]/3;
   theta5 = ExclusivityBounds[five, "Quantum"];
   cross5 = (alpha5 - noise5)/(theta5 - noise5);
   long = (4/3 - 1)/(# + 4/3 - 1) & /@ gap;
   (* Long rings of twists only: exact list limit and numerical quantum limit per pentagon. *)
   twist = GluingAdvantage["t"];
   rate = twist["Classical"];
   twistGap = twist["Quantum"] - rate;
   twistCross = (rate - 1)/(twistGap + rate - 1);
   <|"Checks" -> <|
      "retainedFraction" -> AllTrue[gap, TrueQ[29/100 < #/(Sqrt[5] - 2) < 31/100] &],
      "singleAboveListAt75" -> TrueQ[v Sqrt[5] + (1 - v) 5/3 > 2],
      "longDdtBelowListAt75" -> TrueQ[v high + (1 - v) < 4/3],
      "singleCrossing" -> at[single, 5854, 4] && at[single, 585, 3],
      "twoFifthsAtCrossing" -> zeroQ[single/Sqrt[5] + (1 - single)/3 - 2/5],
      "fiveTwistListAndNoise" -> alpha5 === 6 && noise5 === 5,
      "fiveTwistMixture" -> at[v theta5 + (1 - v) noise5, 633, 2] && TrueQ[v theta5 + (1 - v) noise5 > alpha5],
      "fiveTwistCrossing" -> at[cross5, 565, 3] && TrueQ[cross5 < single],
      "longDdtCrossing" -> AllTrue[long, at[#, 827, 3] &],
      "longTwistListRate" -> rate === 4/3,
      "twistRingsFollowTheRate" -> AllTrue[{5, 10, 15}, listLimit[PentagonRingGraph["t", #]] === Floor[# rate] &],
      "longTwistGap" -> at[twistGap, 434, 4],
      "longTwistCrossing" -> at[twistCross, 885, 3] && TrueQ[twistCross > Max[long]],
      "negative: the list rate of five twists gives another crossing" ->
       ! at[(alpha5/noise5 - 1)/(twistGap + alpha5/noise5 - 1), 885, 3],
      "negative: 75 percent is below the long ring threshold" -> TrueQ[v < Min[long]]|>,
    "Data" -> <|"SingleThreshold" -> single, "FiveTwistThetaEstimate" -> theta5, "FiveTwistThreshold" -> cross5,
      "LongDdtThreshold" -> N[long], "LongTwistThreshold" -> N[twistCross],
      "LongTwistListRate" -> rate, "LongTwistGap" -> N[twistGap]|>|>];

(* Slide 30: Sqrt[5] is the exact quantum limit of one pentagon. Five directions reach it, and a matrix without
   negative eigenvalues shows that no sum is larger. *)
gram[] := Module[{r, axis = {0, 0, 1}, vectors, products, z = (5 - Sqrt[5])/2, neighbours, matrix, dual, eigenvalues},
   r = Table[RotationMatrix[4 Pi k/5, axis] . {Sqrt[1 - 1/Sqrt[5]], 0, 5^(-1/4)}, {k, 0, 4}];
   vectors = Prepend[(axis . #) # & /@ r, axis];
   products = Map[RootReduce, vectors . Transpose[vectors], {2}];
   neighbours = Normal[AdjacencyMatrix[CycleGraph[5]]];
   matrix[bound_] := bound IdentityMatrix[5] - ConstantArray[1, {5, 5}] + z neighbours;
   dual = matrix[Sqrt[5]];
   (* Each row is the row above, moved by one place. The eigenvalues are then cosine sums, one for each step k around
      the ring. Eigenvalues sorts by size, so the sums are written out to keep this order. *)
   eigenvalues[mat_] := Table[RootReduce[Sum[mat[[1, j + 1]] Cos[2 Pi k j/5], {j, 0, 4}]], {k, 0, 4}];
   <|"Checks" -> <|
      "unitDiagonal" -> AllTrue[r, zeroQ[# . # - 1] &],
      "stateEntry" -> products[[1, 1]] === 1,
      "rowZeroEqualsDiagonal" -> AllTrue[Range[2, 6], zeroQ[products[[1, #]] - products[[#, #]]] &],
      "neighbourZeros" -> AllTrue[Range[5], products[[# + 1, Mod[#, 5] + 2]] === 0 &],
      "feasibleSumRootFive" -> zeroQ[Total[Diagonal[products][[2 ;;]]] - Sqrt[5]],
      "dualPositiveSemidefinite" -> dual === Table[dual[[1, Mod[j - i, 5] + 1]], {i, 5}, {j, 5}] &&
        AllTrue[eigenvalues[dual], TrueQ[# >= 0] &],
      "negative: a lower bound is not certified" -> AnyTrue[eigenvalues[matrix[11/5]], TrueQ[# < 0] &]|>,
    "Data" -> <|"DualEdgeWeight" -> z, "DualEigenvalues" -> eigenvalues[dual], "Maximum" -> Sqrt[5]|>|>];

gluing[root_] := Module[{parts = {rings[root], square[], longRings[root], listRule[], noiseLimits[root], gram[]}},
   group[Join @@ Lookup[parts, "Checks"], <|"Values" -> Join @@ Lookup[parts, "Data"]|>]];

(* ---------- entry point ---------- *)

Replay::root = "Replay needs one argument, the folder RuleLab of the paclet.";
Replay[root_String?DirectoryQ] := Module[{groups},
   groups = <|"KS" -> guard[ks31[]], "Published" -> guard[published[root]], "Gluing" -> guard[gluing[root]]|>;
   plain[Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &]|>, groups, <|"Groups" -> Keys[groups]|>]]];
Replay[___] := (Message[Replay::root]; $Failed);

End[];
EndPackage[];
