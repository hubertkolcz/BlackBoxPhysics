(* Slides 14 to 29: the limits of one pentagon, the five directions around the light state, noise and beam splitters.

   Replay[root] calculates everything from built-in functions, from the package and from the numbers written here.
   It reads no data file.
   Checks compare the results with the numbers printed on the slides. A check whose name starts with "negative"
   changes an input and confirms that the result changes too. A hold is one still picture of a moving slide. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Opening`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the values of the opening slides. root is the folder RuleLab of the paclet. \"OK\" is True if every check of every group holds.";

Begin["`Private`"];

(* ---------- helpers ---------- *)

group[checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks]|>, data];
near[x_, y_] := TrueQ[Max[Abs[Flatten[{N[x - y]}]]] < 10^-9];
zeroQ[x_] := TrueQ[RootReduce[x] === 0];
thousandths[x_] := Round[1000 N[x, 30]];
text[x_] := ToString[x, InputForm];
(* The five directions around the state {0, 0, 1}. Neighbours on the ring are 144 degrees, two rim steps, apart. *)
arrows = Table[RotationMatrix[4 Pi k/5, {0, 0, 1}] . {Sqrt[1 - 1/Sqrt[5]], 0, 5^(-1/4)}, {k, 0, 4}];

(* ---------- slide 14: which events can be marked together ---------- *)

independent[] := Module[{g = CycleGraph[5], first, all, rotations, seven, four},
   first = First[FindIndependentVertexSet[g]];
   all = FindIndependentVertexSet[g, {2}, All];
   rotations = Sort[Table[Sort[Mod[{1, 3} + k - 1, 5] + 1], {k, 0, 4}]];
   seven = Length[First[FindIndependentVertexSet[CycleGraph[7]]]];
   four = FindIndependentVertexSet[CycleGraph[4], {2}, All];
   group[
    <|"largestSizeTwo" -> Length[first] === 2,
     "packageBound" -> ExclusivityBounds[g, "Classical"] === 2,
     "fiveSets" -> Length[all] === 5,
     "rotationsOfOnePair" -> Sort[Sort /@ all] === rotations,
     "negative: the seven-cycle allows three" -> seven === 3,
     "negative: the square has two sets" -> Length[four] === 2|>,
    <|"Size" -> Length[first], "Sets" -> Sort[Sort /@ all], "Count" -> Length[all],
     "SevenCycleSize" -> seven, "SquareCount" -> Length[four]|>]];

(* ---------- slide 16: chance one half for every event ---------- *)

halfRow[] := Module[{row = {0, 1/2, 1/2, 0}, valid, first, second, sum},
   (* Answers 00, 01, 10, 11 of one pair. Two exclusive events never give 11. *)
   valid[r_] := Total[r] === 1 && AllTrue[r, # >= 0 &] && Last[r] === 0;
   first = row[[3]] + row[[4]];
   second = row[[2]] + row[[4]];
   sum = 5 first;
   group[
    <|"validRow" -> valid[row],
     "bothRatesOneHalf" -> first === 1/2 && second === 1/2,
     "fiveHalves" -> sum === 5/2,
     "aboveQuantumLimit" -> TrueQ[sum > Sqrt[5]],
     "negative: weights not summing to one are rejected" -> ! valid[{0, 1/2, 1/4, 0}]|>,
    <|"Row" -> N[row], "Rate" -> N[first], "Sum" -> N[sum], "SumExact" -> text[sum], "QuantumLimit" -> N[Sqrt[5]]|>]];

(* ---------- slides 16 to 18: three limits of the pentagon ---------- *)

threeBounds[] := Module[{five, six, seven, exact, gap, sevenGap, close},
   (* The package finds the quantum limit numerically. *)
   close[x_, y_] := TrueQ[Abs[N[x - y]] < 10^-5];
   {five, six, seven} = ExclusivityBounds[CycleGraph[#]] & /@ {5, 6, 7};
   (* The call of slide 17. Its first use in a session loads the graph data of the system, which can take half a minute. *)
   exact = GraphData[{"Cycle", 5}, "LovaszNumber"];
   gap = exact - 2;
   sevenGap = 7 Cos[Pi/7]/(1 + Cos[Pi/7]) - 3;
   group[
    <|"fixedLists" -> five["Classical"] === 2,
     "graphDataRootFive" -> zeroQ[exact - Sqrt[5]],
     "packageQuantum" -> close[five["Quantum"], Sqrt[5]],
     "edgeConstraints" -> close[five["Exclusivity"], 5/2],
     "gapDisplay" -> thousandths[gap] === 236,
     "negative: the six-cycle gives three three times" ->
      AllTrue[Lookup[six, {"Classical", "Quantum", "Exclusivity"}], close[#, 3] &],
     "negative: the seven-cycle has another gap" ->
      close[seven["Quantum"] - seven["Classical"], sevenGap] && thousandths[sevenGap] =!= thousandths[gap]|>,
    <|"Classical" -> five["Classical"], "Quantum" -> N[five["Quantum"]], "QuantumExact" -> text[exact],
     "Exclusivity" -> N[five["Exclusivity"]], "Gap" -> N[gap], "GapExact" -> text[gap], "SevenCycleGap" -> N[sevenGap]|>]];

(* ---------- slides 22 to 25: five directions around the state ---------- *)

umbrella[] := Module[{v, flat, steps, angles, h2, turns, poses, heights, gram, tilted, swapped, orthogonal,
    symbolic, a, x, y, z, drawn = {35/100, 9/10}, at, dots, drawnAngles, cosine, solved, s},
   v = arrows;
   flat = v[[All, {1, 2}]];
   steps = MapThread[VectorAngle, N[{flat, RotateLeft[flat]}, 30]]/Degree;
   angles = (VectorAngle[#, {0, 0, 1}] & /@ N[v, 30])/Degree;
   h2 = RootReduce[v[[1, 3]]^2];
   orthogonal[w_] := AllTrue[Range[5], zeroQ[w[[#]] . w[[Mod[#, 5] + 1]]] &];
   swapped = v[[{2, 1, 3, 4, 5}]];
   (* Slide 24 has 75 holds. Hold h shows the view angle 2 Pi (h - 3)/70, clipped to one full turn. *)
   turns = 2 Pi Clip[(Range[75] - 3)/70, {0, 1}];
   poses = Table[With[{m = N[RotationMatrix[angle, {0, 0, 1}], 30]}, m . # & /@ N[v, 30]], {angle, turns}];
   heights = poses[[All, 1, 3]];
   gram = N[v, 30] . Transpose[N[v, 30]];
   tilted = Table[With[{m = N[RotationMatrix[angle, {1, 0, 1}], 30]}, (m . N[v[[1]], 30])[[3]]], {angle, turns}];
   symbolic = Simplify[(RotationMatrix[a, {0, 0, 1}] . {x, y, z})[[3]]];
   (* Slide 23 also draws the directions at a lower and at a greater height. Direction k keeps its length one
      and its angle around the axis. *)
   at[height_, k_] := Append[Sqrt[(1 - height^2)/(1 - h2)] flat[[k]], height];
   dots = N[at[#, 1] . at[#, 2], 30] & /@ drawn;
   drawnAngles = ArcCos[dots]/Degree;
   (* The equation on slide 23, solved for s = h^2. *)
   cosine = RootReduce[flat[[1]] . flat[[2]]/(1 - h2)];
   solved = s /. Solve[s + (1 - s) cosine == 0, s];
   group[
    <|"stepsOf144" -> AllTrue[steps, near[#, 144] &],
     "twoRimSteps" -> 2 360/5 === 144,
     "angleToState" -> AllTrue[angles, Round[#] === 48 &],
     "goldLengthSquared" -> zeroQ[h2 - 1/Sqrt[5]],
     "vectorsOneAndTwoAtRightAngle" -> zeroQ[v[[1]] . v[[2]]],
     "neighboursOrthogonal" -> orthogonal[v],
     "heightFixedSymbolically" -> symbolic === z,
     "heightFixedOnEveryHold" -> AllTrue[heights, near[#^2, h2] &],
     "shapeFixedOnEveryHold" -> AllTrue[poses, near[# . Transpose[#], gram] &],
     "sameRuleGivesPackageVectors" -> near[{at[Sqrt[h2], 1], at[Sqrt[h2], 2]}, v[[{1, 2}]]],
     "drawnVectorsHaveLengthOne" ->
      AllTrue[drawn, near[at[#, 1] . at[#, 1], 1] && near[at[#, 2] . at[#, 2], 1] &],
     "drawnHeightsOnBothSides" -> TrueQ[First[drawn]^2 < h2 < Last[drawn]^2],
     "lowHeightOpensMoreThan90" -> TrueQ[First[dots] < 0 && First[drawnAngles] > 90],
     "highHeightOpensLessThan90" -> TrueQ[Last[dots] > 0 && Last[drawnAngles] < 90],
     "cosineOf144" -> near[cosine, Cos[144 Degree]],
     "equationGivesTheHeight" -> Length[solved] === 1 && zeroQ[First[solved] - 1/Sqrt[5]] && zeroQ[First[solved] - h2],
     "initialViewHolds1To3" -> AllTrue[Take[turns, 3], # === 0 &],
     "returnedHolds73To75" -> AllTrue[Take[turns, -3], # === 2 Pi &] && AllTrue[Take[poses, -3], near[#, First[poses]] &],
     "negative: swapped vectors break orthogonality" -> ! orthogonal[swapped],
     "negative: another height gives 54.7 degrees" ->
      With[{d = ArcCos[N[1/Sqrt[3], 30]]/Degree}, Round[d] =!= 48 && Round[10 d] === 547],
     "negative: at the low height vectors 1 and 3, 72 degrees apart, stay below 90 degrees" ->
      TrueQ[N[at[First[drawn], 1] . at[First[drawn], 3], 30] > 0],
     "negative: a tilted axis moves the height" -> TrueQ[Max[tilted] - Min[tilted] > 1/20],
     "negative: a short turn does not return" ->
      ! near[N[RotationMatrix[2 Pi 69/70, {0, 0, 1}], 30] . N[v[[1]], 30], First[poses][[1]]]|>,
    <|"StepDegrees" -> N[steps], "AngleToStateDegrees" -> N[angles], "AngleDisplay" -> Round[First[angles]],
     "GoldLengthSquared" -> N[h2], "GoldLengthSquaredExact" -> text[h2],
     "DotOfVectorsOneAndTwo" -> text[RootReduce[v[[1]] . v[[2]]]],
     "DrawnHeights" -> N[drawn], "DrawnDots" -> N[dots], "DrawnAngleDegrees" -> N[drawnAngles],
     "SolvedHeightSquaredExact" -> text[RootReduce[First[solved]]],
     "ViewAngleDegrees" -> N[turns/Degree], "HeightSquaredByHold" -> N[heights^2]|>]];

(* ---------- slide 26: white noise ---------- *)

noise[] := Module[{p = 1/Sqrt[5], visibility, yes, neither, y, n, exact85, half, small},
   (* The visibility on the eleven holds. The rest of the pulses goes to a random detector. *)
   visibility = {100, 98, 96, 94, 92, 90, 89, 87, 85, 85, 85}/100;
   yes[v_, w_] := v p + (1 - v) w;
   neither[v_] := v (1 - 2 p) + (1 - v)/3;
   y = yes[#, 1/3] & /@ visibility;
   n = neither /@ visibility;
   exact85 = yes[85/100, 1/3];
   half = yes[#, 1/2] & /@ visibility;
   small = 5 yes[1/2, 1/3];
   group[
    <|"yesByHold" -> (thousandths /@ y) === {447, 445, 443, 440, 438, 436, 435, 432, 430, 430, 430},
     "neitherByHold" -> (thousandths /@ n) === {106, 110, 115, 119, 124, 128, 131, 135, 140, 140, 140},
     "rowsSumToOne" -> AllTrue[2 y + n - 1, zeroQ],
     "noiseSharesOnHolds7And8" -> 100 (1 - visibility[[{7, 8}]]) === {11, 13},
     "exactAt85" -> zeroQ[exact85 - (17/(20 Sqrt[5]) + 1/20)],
     "eachYesAboveTwoFifths" -> TrueQ[exact85 > 2/5],
     "sumAboveTwo" -> TrueQ[5 exact85 > 2],
     (* Hold 1 has no noise, so another noise weight can change only holds 2 to 11. *)
     "negative: another noise weight changes holds 2 to 11" ->
      And @@ MapThread[Unequal, {Rest[thousandths /@ half], Rest[thousandths /@ y]}],
     "negative: visibility one half falls below two" -> TrueQ[small < 2]|>,
    <|"VisibilityPercent" -> 100 visibility, "Yes" -> N[y], "Neither" -> N[n], "YesThousandths" -> thousandths /@ y,
     "NeitherThousandths" -> thousandths /@ n, "YesAt85" -> N[exact85], "YesAt85Exact" -> text[exact85],
     "SumAt85" -> N[5 exact85], "SumAtOneHalf" -> N[small], "VisibilityForSumTwo" -> N[(2/5 - 1/3)/(p - 1/3)]|>]];

(* ---------- slide 27: two paths and one balanced beam splitter ---------- *)

phase[] := Module[{steps, ports, mix = HadamardMatrix[2], table, labels, formula, unequal, third, at,
    holds = {1, 8, 9, 23, 24, 34, 35, 49, 50, 57}},
   (* The slide has 57 holds. The phase moves from 0 to Pi in steps of Pi/32 and rests at 0, Pi/2 and Pi. *)
   steps = Join[ConstantArray[0, 8], Range[15], ConstantArray[16, 11], 16 + Range[15], ConstantArray[32, 8]];
   ports[phi_, input_] := N[Abs[mix . (input {1, Exp[I phi]})]^2, 30];
   table = Table[ports[k Pi/32, {1, 1}/Sqrt[2]], {k, steps}];
   labels = Round[180 #/32] & /@ steps;
   formula = Table[{(1 + Cos[k Pi/32])/2, (1 - Cos[k Pi/32])/2}, {k, steps}];
   unequal = {ports[0, {2, 1}/Sqrt[5]], ports[Pi, {2, 1}/Sqrt[5]]};
   third = ports[Pi/3, {1, 1}/Sqrt[2]];
   at = thousandths /@ table[[holds]];
   group[
    <|"fiftySevenHolds" -> Length[steps] === 57,
     "splitterMatchesFormula" -> near[table, formula],
     "valuesAtBoundaryHolds" -> at === {{1000, 0}, {1000, 0}, {998, 2}, {549, 451}, {500, 500}, {500, 500},
        {451, 549}, {2, 998}, {0, 1000}, {0, 1000}},
     "labelsAtBoundaryHolds" -> labels[[holds]] === {0, 0, 6, 84, 90, 90, 96, 174, 180, 180},
     "quarterTurn" -> AllTrue[thousandths /@ table[[24 ;; 34]], # === {500, 500} &],
     "zeroAndHalfTurn" -> AllTrue[thousandths /@ table[[1 ;; 8]], # === {1000, 0} &] &&
       AllTrue[thousandths /@ table[[50 ;; 57]], # === {0, 1000} &],
     "negative: unequal inputs leave both ports lit" -> TrueQ[unequal[[1, 2]] > 1/20 && unequal[[2, 1]] > 1/20],
     "negative: one third of a half turn gives three to one" -> thousandths[third] === {750, 250},
     "negative: swapped ports differ" -> thousandths[Reverse[table[[9]]]] =!= thousandths[table[[9]]]|>,
    <|"PhaseIndex" -> steps, "LabelDegrees" -> labels, "SumPort" -> N[table[[All, 1]]],
     "DifferencePort" -> N[table[[All, 2]]], "BoundaryHolds" -> holds, "BoundaryThousandths" -> at|>]];

(* ---------- slides 28 and 29: three beam splitters measure two events ---------- *)

splitters[] := Module[{axis = {1, 1, 1}/Sqrt[3], turn, d, angles, settings, chances},
   (* The five directions are turned so that the state {0, 0, 1} becomes the axis, light with equal amplitudes
      on the three paths. The optical model in Programs/OneBox.wl uses the same directions. *)
   turn = N[RotationMatrix[{{0, 0, 1}, axis}], 40];
   d = turn . # & /@ N[arrows, 40];
   (* The rows of the turn are two events and the third detector. EulerAngles lists the splitter that light meets
      last first, so the order is reversed. {x, y, z} and {x + Pi, -y, z + Pi} are the same turn. The slide shows
      the one with a middle angle between 0 and 180 degrees. *)
   angles[{i_, j_}] := With[{e = Reverse[EulerAngles[{d[[i]], d[[j]], Cross[d[[i]], d[[j]]]}, {3, 1, 3}]]},
     Mod[Round[If[e[[2]] < 0, {1, -1, 1} e + {Pi, 0, Pi}, e]/Degree], 360]];
   settings = angles /@ {{1, 2}, {2, 3}, {5, 1}};
   chances = (# . N[axis, 40])^2 & /@ d;
   group[
    <|"stateHasEqualAmplitudes" -> near[turn . {0, 0, 1}, axis],
     "eventChances" -> AllTrue[chances, near[#, 1/Sqrt[5]] &],
     "settingOneAngles" -> settings[[1]] === {162, 29, 185},
     "settingTwoAngles" -> settings[[2]] === {55, 125, 144},
     "settingFiveAngles" -> settings[[3]] === {346, 99, 87},
     "negative: other directions give other angles" -> settings[[2]] =!= settings[[1]]|>,
    <|"SettingOneDegrees" -> settings[[1]], "SettingTwoDegrees" -> settings[[2]], "SettingFiveDegrees" -> settings[[3]],
     "EventChance" -> N[First[chances]]|>]];

(* ---------- entry point ---------- *)

Replay::root = "Replay needs one argument, the folder RuleLab of the paclet.";
Replay[root_String?DirectoryQ] := Module[{groups},
   groups = <|"Independent" -> independent[], "HalfRow" -> halfRow[], "ThreeBounds" -> threeBounds[],
     "Umbrella" -> umbrella[], "Noise" -> noise[], "Phase" -> phase[], "Splitters" -> splitters[]|>;
   Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &]|>, groups, <|"Groups" -> Keys[groups]|>]];
Replay[___] := (Message[Replay::root]; $Failed);

End[];
EndPackage[];
