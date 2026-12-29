(* ::Package:: *)

(* The tables of click chances of the ring of nine pentagons: ten states, 36
   settings, three detectors (slides 69 to 82).

   All chances are calculated from whole-number directions. Two files are only
   compared with them: Data/slide-table-60.json holds the 1,080 numbers of the
   drawing on slide 75, Data/one-pentagon-runs.json the 27 drawn directions of
   slide 71.

   A check whose name contains "Page" compares a result with a number from the
   slides that is written here. A check whose name starts with "control" changes
   an input and confirms that the result changes too. A hold is one still picture
   of a moving slide. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Tables`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the values of the slides about the tables of click chances. root is the folder RuleLab of the paclet. The key \"OK\" of the result is True if every check of every group holds.";

Begin["`Private`"];

(* ---------- helpers ---------- *)

need[test_, why_String] := If[!TrueQ[test], Throw[why, stop]];
zeroQ[x_] := AllTrue[Flatten[{x}], TrueQ[Expand[#] === 0] &];
sameQ[a_, b_] := Dimensions[a] === Dimensions[b] && zeroQ[Flatten[{a - b}]];
exact[x_] := ToString[x, InputForm];
(* Nearest whole number of units of 10^-d. *)
units[x_, d_] := Round[N[10^d x, 40]];
dec[x_, d_] := N[units[x, d]/10^d];
entry[x_] := <|"Exact" -> exact[x], "Millionths" -> units[x, 6], "Decimal" -> dec[x, 6]|>;

(* A turn about the axis of psi, by an angle in degrees or with symbols for its cosine and sine. *)
turnedBy[degrees_, v_] := RotationMatrix[degrees Degree, {0, 0, 1}] . v;
turned[angle_String, v_] := turnedBy[FromDigits[angle], v];
rz[c_, s_] := RotationMatrix[turn, {0, 0, 1}] /. {Cos[turn] -> c, Sin[turn] -> s};
(* Expand a polynomial in a symbolic cosine and sine of degree at most two. *)
reduce[x_, c_, s_] := Expand[Expand[x] /. c^2 -> 1 - s^2];
(* The Born rule for vectors that are not normalized. It needs no square roots of lengths, so whole-number
   directions give plain fractions. Two checks compare it with the angles that VectorAngle gives. *)
chance[s_, t_] := (s . t)^2/((s . s) (t . t));

group[checks_Association, data_Association] := Join[
  <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, !TrueQ[#] &]],
    "Checks" -> Map[TrueQ, checks]|>, data];
SetAttributes[guard, HoldFirst];
guard[x_] := Module[{r = Catch[x, stop]},
  If[AssociationQ[r] && KeyExistsQ[r, "Valid"], r,
    <|"Valid" -> False, "Reason" -> If[StringQ[r], r, "Unexpected result"]|>]];

(* Exact numbers become strings, so that the result can be written as JSON. *)
plain[x_Association] := Association[KeyValueMap[
  (If[StringQ[#1], #1, exact[#1]] -> plain[#2]) &, x]];
plain[x_List] := plain /@ x;
plain[x : (True | False | Null)] := x;
plain[x_String] := x;
plain[x_Integer] := If[Abs[x] < 10^15, x, ToString[x]];
plain[x_Real] := x;
plain[x_] := exact[x];

(* ---------- inputs ---------- *)

idealCase = HubertKolcz`BlackBoxPhysics`RuleLab`Ideal`IdealSimulationCase;

fileIn[root_, parts__] := Module[{path = FileNameJoin[{root, parts}]},
  need[FileExistsQ[path], "Missing file " <> StringRiffle[{parts}, "/"]];
  path];

load[root_] := Module[{w, full},
  Block[{$ContextPath = {"System`"}},
    If[Length[DownValues[FullRingWitness`FullRingWitness]] === 0,
      Get[fileIn[root, "Programs", "FullRingWitness.wl"]]];
    If[Length[DownValues[HubertKolcz`BlackBoxPhysics`RuleLab`Ideal`IdealSimulationCase]] === 0,
      Get[fileIn[root, "Replay", "Ideal.wl"]]]];
  w = FullRingWitness`FullRingWitness[];
  need[AssociationQ[w] && w["Dimensions"] === {10, 36, 3} &&
    w["Buttons"] === {"UP", 1, 2, 6, 10, 11, 15, 19, 20, 24}, "Unexpected states or settings"];
  full = idealCase[root, "60-full"];
  need[AssociationQ[full] && KeyExistsQ[full, "Code"], "No complete code at 60 degrees"];
  {w, full}];

pos[list_, x_] := Module[{p = FirstPosition[list, x, Missing["Absent"], {1}]},
  need[ListQ[p], "Unknown name " <> exact[x]];
  First[p]];
state[w_, id_] := pos[w["Buttons"], If[id === 0, "UP", id]];
setting[w_, pair_] := pos[w["Edges"], pair];

(* ---------- slides 69, 74 and 82: the row of psi ---------- *)

(* The cosine c and sine s of the turn stay symbols. The row of psi is then free
   of both, so it is the same at every angle. *)
psiRow[w_] := Module[
  {c, s, up, frames, row, reference, holds, labels, pageLabels, triple, j,
   tilted, sum, sumAt45, tilt},
  up = First[w["Preparations"]];
  frames = w["Frames"];
  row = Table[
    With[{r = rz[c, s] . t},
      reduce[up . r, c, s]^2/(reduce[r . r, c, s] (up . up))],
    {f, frames}, {t, f}];
  reference = First[w["Tables"]["60"]];
  j = setting[w, {6, 8}];
  labels = Table[Round[60 - 30 (k - 1)/14], {k, 2, 14}];
  pageLabels = {58, 56, 54, 51, 49, 47, 45, 43, 41, 39, 36, 34, 32};
  triple = row[[j]];
  holds = Table[
    <|"Hold" -> k, "Angle" -> exact[60 - 30 (k - 1)/14],
      "Label" -> labels[[k - 1]],
      "PsiAtSixEight" -> (units[#, 6] & /@ (chance[up, turnedBy[60 - 30 (k - 1)/14, #]] & /@
        frames[[j]]))|>, {k, 2, 14}];
  (* Control: turn the detectors about the first axis instead. *)
  tilt = RotationMatrix[15 Degree, {1, 0, 0}];
  tilted = units[chance[up, tilt . #], 6] & /@ frames[[j]];
  sum = Total[Table[
    With[{r = rz[c, s] . v},
      reduce[up . r, c, s]^2/(reduce[r . r, c, s] (up . up))], {v, w["Rays"]}]];
  sumAt45 = Total[chance[up, turnedBy[45, #]] & /@ w["Rays"]];
  group[<|
    "rowFreeOfAngle" -> FreeQ[row, c | s],
    "rowEqualsUnturnedRow" -> sameQ[row, reference],
    "labelsMatchPage" -> labels === pageLabels,
    "holdTriplesConstant" -> Length[Union[#["PsiAtSixEight"] & /@ holds]] === 1 &&
      First[holds]["PsiAtSixEight"] === (units[#, 6] & /@ reference[[j]]),
    "ringSumFreeOfAngle" -> FreeQ[sum, c | s] && zeroQ[sum - w["UPScore"]] &&
      units[sumAt45, 6] === units[sum, 6],
    "ringSumMatchesPage" -> units[sum, 6] === 12627522,
    "controlOtherAxisChangesRow" -> And @@ MapThread[UnsameQ,
      {tilted, units[#, 6] & /@ reference[[j]]}],
    "controlOtherAxisChangesSum" ->
      units[Total[chance[up, tilt . #] & /@ w["Rays"]], 6] =!= units[sum, 6]|>,
    <|"Labels" -> labels, "Holds" -> holds, "RowEntries" -> Length[Flatten[row]],
      "PsiAtSixEight" -> (entry /@ triple), "OtherAxisMillionths" -> tilted,
      "RingSum" -> entry[sum]|>]];

(* ---------- slide 74: states and detectors that point the same way ---------- *)

coincidences[w_] := Module[{sources, rays, count, largest, c0, c30, c60},
  sources = Rest[w["Preparations"]];
  rays = w["Rays"];
  (* Exact test for parallel vectors that are not normalized. *)
  count[vs_] := Count[
    Flatten[Table[Expand[(u . v)^2 - (u . u) (v . v)], {u, sources}, {v, vs}]], 0];
  largest[vs_] := Max[Table[N[Sqrt[Expand[(u . v)^2]/Expand[(u . u) (v . v)]], 20],
    {u, sources}, {v, vs}]];
  c0 = count[rays];
  c30 = count[turned["30", #] & /@ rays];
  c60 = count[turned["60", #] & /@ rays];
  group[<|
    "nineSourcesTwentySevenRays" -> Length[sources] === 9 && Length[rays] === 27,
    "nineAtZero" -> c0 === 9,
    "noneAt30" -> c30 === 0,
    "noneAt60" -> c60 === 0,
    "controlForeignSourceHasNoMatch" -> Count[
      Expand[(({1, 1, 1} . #)^2 - 3 (# . #))] & /@ rays, 0] === 0,
    "entriesInQSqrt3" -> AllTrue[Flatten[Values[w["Tables"]]] /. Power[3, Rational[_, 2]] -> 1,
      MatchQ[#, _Integer | _Rational] &]|>,
    <|"At0" -> c0, "At30" -> c30, "At60" -> c60, "Pairs" -> Length[sources] Length[rays],
      "LargestAbsCosineAt30" -> N[largest[turned["30", #] & /@ rays]],
      "LargestAbsCosineAt60" -> N[largest[turned["60", #] & /@ rays]]|>]];

(* ---------- slide 71: 27 directions from nine ---------- *)

(* There are two sets of directions. The rays of the program are exact. The arrows
   on the slide are rounded numbers from a calculation of their own. The two sets
   agree up to the sign of each ray and one common turn about the axis of psi. *)
directions[root_, w_] := Module[
  {seeds, rays, edges, pairs, r6, r7, r8, orthogonal, offGrid, separate, lost, rebuild,
   repeated, otherDigit, stored, up, a, b, flat, turn, apart, distance, mirror},
  seeds = w["Seeds"];
  rays = w["Rays"];
  edges = w["Edges"];
  pairs = Subsets[Range[27], {2}];
  {r6, r7} = Lookup[seeds, {6, 7}];
  r8 = Cross[r6, r7];
  orthogonal = Select[pairs, rays[[First[#]]] . rays[[Last[#]]] === 0 &];
  offGrid = Max[Abs[N[Sqrt[# . #]/10^14 - 1, 20]] & /@ Values[seeds]];
  (* Control: round all 27 rays to 14 digits instead of the nine given ones. *)
  separate = Round[10^14 N[#/Sqrt[# . #], 40]] & /@ rays;
  lost = Count[edges, {i_, j_} /; separate[[i]] . separate[[j]] =!= 0];
  (* Controls: give direction 6 also to 7, and change the last digit of 6. Each of
     the other 18 rays needs only two right angles, so another digit still gives a
     ring. Only the comparison with the printed digits notices it. *)
  rebuild[changed_] := Catch[FullRingWitness`Private`completeRays[edges, changed],
    FullRingWitness`Private`rejected];
  repeated = rebuild[Join[seeds, <|7 -> r6|>]];
  otherDigit = rebuild[Join[seeds, <|6 -> r6 + {1, 0, 0}|>]];
  stored = Import[fileIn[root, "Data", "one-pentagon-runs.json"], "RawJSON"]["ringOfNine"]["directions"];
  need[MatrixQ[stored, NumberQ] && Dimensions[stored] === {27, 3}, "Unexpected stored directions"];
  (* Point every ray up and write its part across the axis as a complex number. *)
  up[v_] := With[{u = N[v/Sqrt[v . v], 20]}, Sign[Last[u]] u];
  a = up /@ rays;
  b = up /@ stored;
  flat[m_] := m[[All, 1]] + I m[[All, 2]];
  turn[p_, q_] := Sign[Conjugate[p] . q];
  apart[p_, q_] := N[Max[Sqrt[Abs[turn[p, q] p - q]^2 + (a[[All, 3]] - b[[All, 3]])^2]]];
  distance = apart[flat[a], flat[b]];
  mirror = apart[Conjugate[flat[a]], flat[b]];
  group[<|
    "nineSeedsMatchPage" -> Keys[seeds] === {1, 6, 7, 10, 15, 16, 19, 24, 25},
    "seedsAreUnitVectorsOnTheGrid" -> TrueQ[offGrid < 10^-14],
    "raySixAndSevenMatchPage" -> {r6, r7} === {
      {36788192927385, 48688978847739, 79221286280279},
      {48023278883637, -53736760814751, -69326223194421}},
    "crossChecksMatchPage" -> {r6 . r8, r7 . r8, r8 . r8 > 0} === {0, 0, True},
    "crossIsRayEight" -> r8 === (GCD @@ r8) rays[[8]],
    "allDirectionsDiffer" -> Length[rays] === 27 && AllTrue[pairs,
      Cross[rays[[First[#]]], rays[[Last[#]]]] =!= {0, 0, 0} &],
    "perpendicularPairsAreTheEdges" -> orthogonal === edges && Length[edges] === 36,
    "controlRepeatedSeedIsRefused" -> MatchQ[repeated, _Failure],
    "controlOtherDigitGivesAnotherRing" -> MatrixQ[otherDigit, IntegerQ] &&
      otherDigit[[8]] =!= rays[[8]],
    "controlRoundingAllRaysLosesRightAngles" -> lost > 0,
    "drawnDirectionsAgreeWithRays" -> TrueQ[distance < 10^-5],
    "controlMirrorImageDoesNotAgree" -> TrueQ[mirror > 1]|>,
    <|"Seeds" -> seeds, "R6" -> r6, "R7" -> r7, "R8" -> r8, "R8CommonFactor" -> GCD @@ r8,
      "CrossChecks" -> {r6 . r8, r7 . r8, r8 . r8 > 0},
      "Directions" -> Length[rays], "PerpendicularPairs" -> Length[orthogonal],
      "RightAnglesLostByRoundingAll" -> lost,
      "RepeatedSeed" -> If[MatchQ[repeated, _Failure], Last[repeated]["MessageTemplate"], "not refused"],
      "Drawn" -> <|"LargestDistance" -> distance, "Tolerance" -> N[10^-5],
        "CommonTurnDegrees" -> Mod[N[Arg[turn[flat[a], flat[b]]]/Degree], 360],
        "MirrorImageDistance" -> mirror|>|>]];

(* ---------- slides 75 and 76: the table as drawn ---------- *)

(* The 360 bars of the slide have three parts each. The file holds these numbers.
   They are compared with the chances of the exact directions at 60 degrees. *)
drawnTable[root_, w_] := Module[{packet, drawn, project, target, apart, changed, tolerance = 10^-12},
  packet = Import[fileIn[root, "Data", "slide-table-60.json"], "RawJSON"];
  need[AssociationQ[packet] && packet["Schema"] === "BlackBoxPhysics.SlideTable.v1" &&
    ArrayQ[packet["Values"], 3, NumberQ] && Dimensions[packet["Values"]] === {10, 36, 3},
    "Unexpected content of Data/slide-table-60.json"];
  drawn = SetPrecision[packet["Values"], 30];
  project[degrees_] := Table[N[chance[s, turnedBy[degrees, t]], 30],
    {s, w["Preparations"]}, {f, w["Frames"]}, {t, f}];
  target = project[60];
  apart[table_] := N[Max[Abs[Flatten[table - target]]]];
  (* Controls: the same comparison after one change. *)
  changed = Map[apart, <|
    "ReceiverAt30" -> project[30],
    "StatesOneAndTwoExchanged" -> drawn[[Join[{1, 3, 2}, Range[4, 10]]]],
    "FirstTwoSettingsExchanged" -> drawn[[All, Join[{2, 1}, Range[3, 36]]]],
    "DetectorsOneAndTwoExchanged" -> drawn[[All, All, {2, 1, 3}]],
    "LastNumberPlusOneBillionth" -> ReplacePart[drawn,
      {10, 36, 3} -> drawn[[10, 36, 3]] + 10^-9]|>];
  group[<|
    "sameStatesInOrder" -> packet["States"] === w["Buttons"],
    "sameSettingsInOrder" -> packet["Settings"] === w["Edges"],
    "targetAgreesWithWitness" -> TrueQ[apart[N[w["Tables"]["60"], 30]] < 10^-25],
    "all1080NumbersAgree" -> Length[Flatten[drawn]] === 1080 && TrueQ[apart[drawn] < tolerance],
    "controlEachChangeIsNoticed" -> AllTrue[Values[changed], TrueQ[# > tolerance] &]|>,
    <|"Bars" -> Times @@ Most[Dimensions[drawn]], "NumbersCompared" -> Length[Flatten[drawn]],
      "LargestDifference" -> apart[drawn], "Tolerance" -> N[tolerance],
      "LargestDifferenceAfterAChange" -> changed|>]];

(* ---------- slides 74 and 77: event 8 while the receiver turns ---------- *)

eventEight[w_] := Module[
  {j68, j78, psi, v6, v24, frame, row24, rowPsi, direct, holds, at,
   pageHolds, partner, d2, tilt},
  j68 = setting[w, {6, 8}];
  j78 = setting[w, {7, 8}];
  psi = w["Preparations"][[state[w, 0]]];
  v6 = w["Preparations"][[state[w, 6]]];
  v24 = w["Preparations"][[state[w, 24]]];
  frame = w["Frames"][[j68]];
  row24 = AssociationMap[w["Tables"][#][[state[w, 24], j68]] &, {"60", "30"}];
  rowPsi = AssociationMap[w["Tables"][#][[state[w, 0], j68]] &, {"60", "30"}];
  (* The same chances as squared cosines of the angles between state and directions. *)
  direct = AssociationMap[Function[a, Cos[VectorAngle[v24, turned[a, #]]]^2 & /@ frame], {"60", "30"}];
  (* 21 holds from 60 to 30 degrees in steps of 1.5 degrees. *)
  at[k_] := Module[{angle = 60 - 3 (k - 1)/2, ray, p},
    ray = turnedBy[angle, frame[[2]]];
    p = chance[#, ray] & /@ {psi, v6, v24};
    <|"Hold" -> k, "Angle" -> exact[angle], "AngleDecimal" -> N[angle],
      "Psi" -> units[p[[1]], 6], "V6" -> units[p[[2]], 6], "V24" -> units[p[[3]], 6],
      "PsiDecimal" -> dec[p[[1]], 6], "V6Decimal" -> dec[p[[2]], 6],
      "V24Decimal" -> dec[p[[3]], 6], "V24NotEight" -> 10^6 - units[p[[3]], 6]|>];
  holds = Table[at[k], {k, 21}];
  pageHolds = {{1, 311467, 189083, 781908}, {2, 311467, 177734, 793107},
    {20, 311467, 37685, 899578}, {21, 311467, 33363, 899545}};
  d2 = Map[w["Tables"]["30"][[state[w, 24], #, 2]] &, {j68, j78}];
  partner = AllTrue[{"30", "60"},
    sameQ[w["Tables"][#][[All, j68, 2]], w["Tables"][#][[All, j78, 2]]] &];
  tilt = chance[v24, turnedBy[45, frame[[2]]]];
  group[<|
    "bornAgreesWithTables" -> AllTrue[{"60", "30"},
      (units[#, 12] & /@ direct[#]) === (units[#, 12] & /@ row24[#]) &],
    "percentAt60MatchPage" -> (units[#, 3] & /@ row24["60"]) === {65, 782, 153},
    "percentAt30MatchPage" -> (units[#, 3] & /@ row24["30"]) === {93, 900, 7},
    "millionthsMatchPage" -> (units[#, 6] & /@ row24["60"]) === {65128, 781908, 152964} &&
      (units[#, 6] & /@ row24["30"]) === {93083, 899545, 7372},
    "lightHoldsMatchPage" -> AllTrue[pageHolds,
      Function[p, {holds[[p[[1]]]]["Psi"], holds[[p[[1]]]]["V6"],
        holds[[p[[1]]]]["V24"]} === Rest[p]]],
    "lightAngles" -> holds[[1]]["Angle"] === "60" && holds[[21]]["Angle"] === "30",
    "psiFixedInAllHolds" -> Length[Union[#["Psi"] & /@ holds]] === 1,
    "eventEightSamePartner" -> partner && (units[#, 6] & /@ d2) === {899545, 899545},
    "controlPsiRowSameAtBothAngles" -> sameQ[rowPsi["60"], rowPsi["30"]] &&
      !sameQ[row24["60"], row24["30"]],
    "controlOtherAngleChangesBar" -> units[tilt, 6] =!= holds[[1]]["V24"],
    "controlOtherAngleChangesV6" -> units[chance[v6, turnedBy[45, frame[[2]]]], 6] =!= holds[[1]]["V6"],
    "controlDetectorOneDiffers" -> !sameQ[
      w["Tables"]["30"][[All, j68, 1]], w["Tables"]["30"][[All, j78, 1]]]|>,
    <|"Hook" -> <|"At60" -> (entry /@ row24["60"]), "At30" -> (entry /@ row24["30"]),
        "PercentTenthsAt60" -> (units[#, 3] & /@ row24["60"]),
        "PercentTenthsAt30" -> (units[#, 3] & /@ row24["30"]),
        "Psi" -> (entry /@ rowPsi["60"])|>,
      "Light" -> holds,
      (* L is the setting (6,8) and C the setting (7,8). *)
      "Partner" -> <|"L" -> entry[d2[[1]]], "C" -> entry[d2[[2]]],
        "SameForAllTenStates" -> partner|>|>]];

(* ---------- slides 78 and 80: what six states pay at 30 degrees ---------- *)

charges[w_] := Module[
  {sheet, rows, cols, table, costs, means, total, j78, jA, p, pA, changed, altered, i, j, z},
  sheet = w["Six"]["30"];
  table = w["Tables"]["30"];
  rows = state[w, #] & /@ sheet["Buttons"];
  cols = setting[w, #] & /@ Values[w["Columns"]];
  costs[ch_] := Table[
    Expand[Total[Table[Total[table[[rows[[i]], cols[[j]], ch[[i, j]]]]], {j, 6}]]],
    {i, 6}];
  means = costs[sheet["Charges"]];
  total = Total[means];
  j78 = setting[w, {7, 8}];
  jA = First[cols];
  p = table[[state[w, 24], j78]];
  pA = table[[state[w, 24], jA]];
  (* Control: drop one charged detector of state 24, the last row. *)
  i = 6;
  j = First[Select[Range[6], sheet["Charges"][[i, #]] =!= {} &]];
  z = First[sheet["Charges"][[i, j]]];
  changed = costs[ReplacePart[sheet["Charges"], {i, j} -> Rest[sheet["Charges"][[i, j]]]]];
  altered = Total[changed];
  group[<|
    "rowsAreSixNamedStates" -> sheet["Buttons"] === {1, 2, 6, 11, 15, 24},
    "rowCostsAgreeWithWitness" -> sameQ[means, Expand /@ sheet["RowMeans"]],
    "rowCostsMatchPage" -> (units[#, 6] & /@ means) ===
      {333883, 401512, 328168, 402308, 219041, 257484},
    "totalMatchesPage" -> units[total, 6] === 1942396,
    "totalBelowFloorTwo" -> TrueQ[total < 2] && sheet["Floor"] === 2,
    "chargesAtC" -> sheet["Charges"][[6, 3]] === {1, 3},
    "oneMinusD2MatchesPage" -> units[1 - p[[2]], 6] === 100455,
    "d1AndD3MatchPage" -> units[p[[1]], 6] === 67533 && units[p[[3]], 6] === 32922,
    "d1PlusD3EqualsOneMinusD2" -> zeroQ[p[[1]] + p[[3]] - (1 - p[[2]])],
    "controlRemovedChargeChangesTotal" -> units[altered, 12] < units[total, 12],
    "controlRemovedChargeLowersV24Only" -> units[changed[[6]], 12] < units[means[[6]], 12] &&
      sameQ[Most[changed], Most[means]],
    "controlSettingAGivesOtherValue" -> units[1 - pA[[2]], 6] =!= 100455|>,
    <|"Buttons" -> sheet["Buttons"], "RowCosts" -> (entry /@ means),
      "RowCostMillionths" -> (units[#, 6] & /@ means), "Total" -> entry[total],
      "RemovedCharge" -> <|"Button" -> sheet["Buttons"][[i]], "Column" -> Keys[w["Columns"]][[j]],
        "Detector" -> z, "RowCost" -> entry[changed[[6]]], "Total" -> entry[altered]|>,
      "AtC" -> <|"D1" -> entry[p[[1]]], "D3" -> entry[p[[3]]],
        "OneMinusD2" -> entry[1 - p[[2]]]|>|>]];

(* ---------- slide 82: the smallest number of symbols for shorter lists ---------- *)

(* The settings in which every reply is charged for state i or state k. *)
covering[sheet_, i_, k_] := Select[Range[6],
  Union[sheet[[i, #]], sheet[[k, #]]] === {1, 2, 3} &];

bases[root_, w_, full60_] := Module[
  {b60, b30, up9, bounds60, bounds30, pageGrid, names, pairs, cover30, pageColumns,
   total60, total30, no6, restrict, results, altered, baseIDs, lowerOf,
   light56, born56, tenths56},
  b60 = w["Base"]["60"];
  b30 = w["Base"]["30"];
  (* What each state pays, rounded up at nine decimals. *)
  up9[x_] := Ceiling[N[10^9 x, 40]];
  bounds60 = up9 /@ b60["RowMeans"];
  bounds30 = up9 /@ b30["RowMeans"];
  total60 = Total[b60["RowMeans"]];
  total30 = Total[b30["RowMeans"]];
  pageGrid = {{{}, {}, {}, {1}, {}, {1, 3}}, {{}, {2, 3}, {}, {}, {1}, {2}},
    {{}, {1}, {}, {1}, {}, {2}}, {{}, {}, {}, {2, 3}, {2, 3}, {}}};
  names = {"A", "B", "C", "D", "E", "F"};
  pairs = Subsets[Range[4], {2}];
  cover30 = names[[covering[b30["Charges"], #[[1]], #[[2]]]]] & /@ pairs;
  (* One such setting for each of the six pairs of states. *)
  pageColumns = {"F", "F", "D", "B", "E", "D"};
  (* Control: remove the first charge of state 1. *)
  altered = up9 /@ {Total[Flatten[
    Table[w["Tables"]["30"][[state[w, 1], setting[w, w["Columns"][names[[j]]]], z]],
      {j, 6}, {z, If[j === 4, {}, b30["Charges"][[1, j]]]}]]]};
  (* The chances of event 5, event 6 and neither for states 1 and 2 at setting (5,6). *)
  light56[angle_] := w["Tables"][angle][[{state[w, 1], state[w, 2]}, setting[w, {5, 6}]]];
  born56 = Table[Cos[VectorAngle[w["Preparations"][[state[w, id]]], turned["60", t]]]^2,
    {id, {1, 2}}, {t, w["Frames"][[setting[w, {5, 6}]]]}];
  tenths56 = Map[units[#, 3] &, light56["60"], {2}];
  (* Four symbols are enough for fewer states: leave states out of a checked code. *)
  no6 = idealCase[root, "30-omit6"];
  need[AssociationQ[no6] && KeyExistsQ[no6, "Code"], "No code for nine states at 30 degrees"];
  restrict[item_, list_] := Module[{idx, code, report},
    idx = pos[item["States"], If[# === 0, "UP", #]] & /@ list;
    code = item["Code"];
    code = Join[code, <|"Encoder" -> code["Encoder"][[All, idx]]|>];
    report = ClassicalSimulationCertificateQ[item["Target"][[idx]], code, "Report"];
    need[AssociationQ[report], "No report about the shorter code"];
    <|"States" -> list, "Valid" -> TrueQ[report["Valid"]], "Upper" -> report["Used"],
      "Checked" -> report["Checked"]|>];
  baseIDs = {0, 1, 2, 10, 11, 15, 19, 20};
  (* The lower bound holds for every list with the states 1, 2, 11 and 15. *)
  lowerOf[name_, states_] := If[SubsetQ[states, {1, 2, 11, 15}],
    If[StringEndsQ[name, "30"], b30, b60]["LabelLowerBound"], Missing["NotImplied"]];
  results = <|
    "Base60" -> restrict[full60, baseIDs],
    "Add6At60" -> restrict[full60, Sort[Append[baseIDs, 6]]],
    "Add24At60" -> restrict[full60, Sort[Append[baseIDs, 24]]],
    "Base30" -> restrict[no6, baseIDs]|>;
  results = Association[KeyValueMap[Function[{name, r},
    Module[{lower = lowerOf[name, r["States"]]},
      name -> Join[r, <|"Lower" -> lower,
        "Minimum" -> If[r["Valid"] && lower === r["Upper"], lower, "open"]|>]]],
    results]];
  group[<|
    "rowsAreFourNamedStates" -> b60["Buttons"] === {1, 2, 11, 15} &&
      b30["Buttons"] === {1, 2, 11, 15},
    "bounds60MatchPage" -> bounds60 === {326523041, 156653276, 182431218, 257098917},
    "bounds60SumBelow0923" -> Total[bounds60] < 923 10^6 && TrueQ[total60 < 923/1000],
    "floorOneAt60" -> b60["Floor"] === 1 && Length[b60["Witnesses"]] === 6,
    "grid30MatchesPage" -> b30["Charges"] === pageGrid,
    "bounds30MatchPage" -> bounds30 === {202368103, 135013276, 4293971, 282927744},
    "light30Below0625" -> TrueQ[total30 < 625/1000],
    "floorOneAt30" -> b30["Floor"] === 1,
    "allSixPairsCovered" -> AllTrue[cover30, # =!= {} &],
    "statedColumnsCover" -> And @@ MapThread[MemberQ[#2, #1] &, {pageColumns, cover30}],
    "fourBaseCellsAreFour" -> AllTrue[Values[results], #["Minimum"] === 4 &],
    "chancesAtFiveSixMatchPage" -> tenths56 === {{65, 929, 6}, {843, 47, 110}},
    "chancesAtFiveSixSumToOne" -> AllTrue[light56["60"], zeroQ[Total[#] - 1] &],
    "chancesAtFiveSixAgreeWithBorn" -> Map[units[#, 12] &, light56["60"], {2}] ===
      Map[units[#, 12] &, born56, {2}],
    "controlReceiverAt30ChangesChances" -> And @@ MapThread[UnsameQ,
      {Map[units[#, 3] &, light56["30"], {2}], tenths56}],
    "controlOtherAngleSheetChangesBounds" -> bounds60 =!= bounds30,
    "controlMissingChargeChangesBound" -> First[altered] =!= First[bounds30],
    "controlMenuWithoutV1NotImplied" -> MatchQ[lowerOf["Base60", {0, 2, 10, 11, 15, 19, 20}], _Missing]|>,
    <|"Bounds60Billionths" -> bounds60, "BoundSum60Billionths" -> Total[bounds60],
      "FiveSixAt60" -> <|"Outcomes" -> {"event 5", "event 6", "neither"},
        "V1" -> (entry /@ light56["60"][[1]]), "V2" -> (entry /@ light56["60"][[2]]),
        "PercentTenthsV1" -> tenths56[[1]], "PercentTenthsV2" -> tenths56[[2]]|>,
      "Grid30" -> b30["Charges"], "Bounds30Billionths" -> bounds30,
      "Light30" -> entry[total30],
      "Cover30" -> Table[<|"Pair" -> b30["Buttons"][[pairs[[i]]]],
        "Columns" -> cover30[[i]]|>, {i, 6}],
      "Menus" -> results|>]];

(* ---------- result ---------- *)

Replay[root_String] := Module[{loaded, w, full, groups},
  loaded = Catch[load[root], stop];
  If[!MatchQ[loaded, {_Association, _Association}],
    Return[<|"OK" -> False, "Reason" -> If[StringQ[loaded], loaded, "Loading failed"]|>, Module]];
  {w, full} = loaded;
  groups = <|
    "psiRow" -> guard[psiRow[w]],
    "coincidences" -> guard[coincidences[w]],
    "directions" -> guard[directions[root, w]],
    "drawnTable" -> guard[drawnTable[root, w]],
    "eventEight" -> guard[eventEight[w]],
    "charges" -> guard[charges[w]],
    "bases" -> guard[bases[root, w, full]]|>;
  plain[Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &]|>, groups,
    <|"Groups" -> Keys[groups]|>]]
];
Replay[___] := <|"OK" -> False, "Reason" -> "Expected the folder RuleLab as one string"|>;

End[];
EndPackage[];
