(* Exact checks of the matrix and policy tables. *)
base = DirectoryName[DirectoryName[$InputFileName]];
matrixPath = FileNameJoin[{base, "Data", "global-matrices.json"}];
policyPath = FileNameJoin[{base, "Data", "global-policy.json"}];
matrixData = Import[matrixPath, "RawJSON"];
policyData = Import[policyPath, "RawJSON"];
checks = {};
SetAttributes[recordCheck, HoldRest];
recordCheck[name_, expression_] := Module[{seconds, result},
  {seconds, result} = AbsoluteTiming[
    TimeConstrained[Check[expression, $Failed], 180, Missing["TimeLimit"]]];
  AppendTo[checks, <|"Name" -> name, "Passed" -> TrueQ[result],
    "Result" -> ToString[result, InputForm], "Seconds" -> seconds|>];
  Print[name, ": ", result]];

wordKey[u_, length_] := StringJoin[IntegerDigits[u, 2, length] /. {0 -> "d", 1 -> "t"}];
nodeKeys = Table[wordKey[u, 12], {u, 0, 4095}];
interfaceKeys = Table[wordKey[u, 11], {u, 0, 2047}];
scale = 10^12; policyScale = 10^18;
recordCheck["Complete, uniquely keyed integer matrix tables",
  matrixData["k"] === 12 && matrixData["denominator"] === scale &&
  Sort[Keys[matrixData["q_free"]]] === Sort[nodeKeys] &&
  Sort[Keys[matrixData["r_free"]]] === Sort[nodeKeys] &&
  Sort[Keys[matrixData["interfaces"]]] === Sort[interfaceKeys]];
qFree = Lookup[matrixData["q_free"], nodeKeys];
rFree = Lookup[matrixData["r_free"], nodeKeys];
interfaces = Lookup[matrixData["interfaces"], interfaceKeys];
recordCheck["Exact dimensions and integer entries",
  Dimensions[qFree] === {4096, 4} && Dimensions[rFree] === {4096, 8} &&
  Dimensions[interfaces] === {2048, 4} &&
  AllTrue[Flatten[{qFree, rFree, interfaces}], IntegerQ]];

cycleNodes = {585, 1170, 2340};
anchorInterfaces = {292, 585, 1170};
anchorNumerators = Get[FileNameJoin[{base, "Kernel", "Anchors.wl"}]];
tileBuilder = Get[FileNameJoin[{base, "Kernel", "GlobalTile.wl"}]];
centerInterfaces = interfaces;
centerInterfaces[[293]] = anchorNumerators[[2, 1 ;; 4]];
centerInterfaces[[586]] = anchorNumerators[[3, 1 ;; 4]];
centerInterfaces[[1171]] = anchorNumerators[[1, 1 ;; 4]];
exceptionalQNodes = Select[Complement[Range[0, 4095], cycleNodes],
  MemberQ[anchorInterfaces, Quotient[#, 2]] || MemberQ[anchorInterfaces, Mod[#, 2048]] &];
recordCheck["Exhaustive classification of the six exceptional Q nodes",
  exceptionalQNodes === {292, 584, 1171, 2341, 2633, 3218}];

(* Integer numerator of the rational Q matrix or of its anchor centre. *)
qNumerator[u_] := tileBuilder["NodeQ"][scale, qFree[[u + 1]], rFree[[u + 1]],
  centerInterfaces[[# + 1]] &, u];
rNumerator[u_] := tileBuilder["R"][scale, rFree[[u + 1]]];
regularQNodes = Complement[Range[0, 4095], cycleNodes, exceptionalQNodes];
regularRNodes = Complement[Range[0, 4095], cycleNodes];
qMatrices = qNumerator /@ regularQNodes;
rMatrices = rNumerator /@ regularRNodes;
safeQMatrices = (qNumerator[#] - 100 IdentityMatrix[5]) & /@ exceptionalQNodes;
recordCheck["All rational and safe-centre matrices are exactly symmetric",
  AllTrue[Join[qMatrices, rMatrices, safeQMatrices], # === Transpose[#] &]];
recordCheck["All 4087 regular Q blocks have positive leading minors",
  Length[qMatrices] === 4087 &&
  And @@ Flatten[Table[Det[m[[1 ;; j, 1 ;; j]]] > 0, {m, qMatrices}, {j, 5}]]];
recordCheck["All 4093 regular R blocks have positive leading minors",
  Length[rMatrices] === 4093 &&
  And @@ Flatten[Table[Det[m[[1 ;; j, 1 ;; j]]] > 0, {m, rMatrices}, {j, 4}]]];
recordCheck["All six shifted safe Q centres have positive leading minors",
  Length[safeQMatrices] === 6 &&
  And @@ Flatten[Table[Det[m[[1 ;; j, 1 ;; j]]] > 0, {m, safeQMatrices}, {j, 5}]]];
recordCheck["Anchor perturbation fits strictly inside the safe-centre margin",
  5*(2/scale) < 100/scale];

phi = policyData["phi"]; moveCodes = policyData["codes"];
rates = policyData["rates"]; potentials = policyData["potential"];
lower = policyData["parameter_lower"]; upper = policyData["parameter_upper"];
recordCheck["Complete exact policy tables and declared parameter box",
  Dimensions[phi] === {4096, 3} && Dimensions[moveCodes] === {4096, 6} &&
  Dimensions[rates] === {4096, 2} && Dimensions[potentials] === {4096} &&
  AllTrue[Flatten[{phi, moveCodes, rates, potentials}], IntegerQ] &&
  AllTrue[Flatten[moveCodes], 0 <= # <= 7 &] &&
  lower === Join[{10^12, 4209692600000}, anchorNumerators[[All, 5]] - 2] &&
  upper === Join[{10^12, 4209692700000}, anchorNumerators[[All, 5]] + 2]];
recordCheck["Every one of 24576 chosen moves is legal and satisfies its rate bound",
  And @@ Flatten@Table[Module[{v, bits, a, b, x, pair, nextState, gain, allowed},
    v = Mod[2 u + letter, 4096];
    bits = Reverse[IntegerDigits[moveCodes[[u + 1, 3 letter + state + 1]], 2, 3]];
    {a, b, x} = bits;
    allowed = !(state == 1 && a == 1) && !(a == 1 && b == 1) &&
      !(b == 1 && x == 1) && !(x == 1 && state == 2);
    pair = If[EvenQ[u], {a, b}, {b, a}];
    nextState = pair[[1]] + 2 pair[[2]]; gain = Total[bits];
    allowed && nextState <= 2 &&
      rates[[u + 1, letter + 1]] <= policyScale*gain +
        phi[[v + 1, nextState + 1]] - phi[[u + 1, state + 1]]],
    {u, 0, 4095}, {letter, 0, 1}, {state, 0, 2}]];

(* Coefficients in z={1,T,D0,D1,D2}; psi3 represents 3*10^18*psi. *)
psi3[u_] := Switch[u,
  585, {0, 0, 0, 0, 0},
  1170, {3 rates[[586, 1]] - 4 policyScale, policyScale, -3 policyScale, 0, 0},
  2340, {3 (rates[[586, 1]] + rates[[1171, 1]]) - 8 policyScale,
    2 policyScale, -3 policyScale, -3 policyScale, 0},
  _, {3 potentials[[u + 1]], 0, 0, 0, 0}];
apex3[u_] := Switch[u,
  585, {0, 0, 0, 0, 3 policyScale},
  1170, {0, 0, 3 policyScale, 0, 0},
  2340, {0, 0, 0, 3 policyScale, 0},
  _, {3 (policyScale/scale) (qFree[[u + 1, 4]] + rFree[[u + 1, 8]]), 0, 0, 0, 0}];
edgeCoefficients[u_, bit_] := With[{v = Mod[2 u + bit, 4096]},
  apex3[v] + psi3[v] - psi3[u] +
    {4 policyScale - 3 rates[[u + 1, bit + 1]], -policyScale, 0, 0, 0}];
cycleEdges = {{585, 0}, {1170, 0}, {2340, 1}};
recordCheck["Three cycle rates sum exactly to four",
  rates[[586, 1]] + rates[[1171, 1]] + rates[[2341, 2]] === 4 policyScale];
recordCheck["Every cycle affine gap vanishes under T=D0+D1+D2",
  AllTrue[cycleEdges, Expand[Apply[edgeCoefficients, #] .
    {1, d0 + d1 + d2, d0, d1, d2}] === 0 &]];
offcycleEdges = Complement[Tuples[{Range[0, 4095], {0, 1}}], cycleEdges];
offcycleUpper = (With[{e = Apply[edgeCoefficients, #]},
  Total[MapThread[#1 If[#1 >= 0, #3, #2] &, {e, lower, upper}]]]) & /@ offcycleEdges;
recordCheck["All 8189 noncycle edges have exact slack at least 1/200000",
  Length[offcycleEdges] === 8189 &&
  AllTrue[offcycleUpper, 200000 # + 3 policyScale scale <= 0 &]];


<|"Checks" -> checks, "AllChecksPassed" -> AllTrue[checks, TrueQ[#["Passed"]] &],
  "Scope" -> "Native exact arithmetic and symbolic checks; universal analytic and inductive proof is separately documented."|>
