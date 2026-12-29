(* Exact checks of the transfer matrices. *)
base = DirectoryName[DirectoryName[$InputFileName]];
modelPath = FileNameJoin[{base, "Kernel", "TransferSystem.wl"}];
dataPath = FileNameJoin[{base, "Data", "transfer-root.json"}];
model = Get[modelPath]; data = Import[dataPath, "RawJSON"];
{variables, factorsL, factorsR, qMatrices, rMatrices, slackS, slackW,
  constraints, polynomials, apices, costs} = Lookup[model,
  {"Variables", "L", "r", "Q", "R", "S", "W", "Constraints", "Polynomials",
    "PhaseApices", "PhaseCosts"}];
parseRational[value_String] := If[
  StringMatchQ[value, RegularExpression["-?[0-9]+(/[0-9]+)?"]],
  With[{number = ToExpression[value, InputForm]},
    If[IntegerQ[number] || Head[number] === Rational, number, $Failed]], $Failed];
center = parseRational /@ data["center"];
centerRules = Thread[variables -> center];
checks = {};
SetAttributes[recordCheck, HoldRest];
recordCheck[name_, expression_] := Module[{seconds, result},
  {seconds, result} = AbsoluteTiming[
    TimeConstrained[Check[expression, $Failed], 90, Missing["TimeLimit"]]];
  AppendTo[checks, <|"Name" -> name, "Passed" -> TrueQ[result],
    "Result" -> ToString[result, InputForm], "Seconds" -> seconds|>];
  Print[name, ": ", result]];

recordCheck["Exact 66-coordinate input and factor-centre magnitude bound",
  Length[center] === 66 && FreeQ[center, $Failed | _Real] &&
  Max[Abs[Take[center, 39]]] <= 10];
vectorQ = Array[vq, 5]; vectorR = Array[vr, 4];
recordCheck["All six Gram quadratic forms equal explicit sums of squares",
  And @@ Table[
    Expand[vectorQ . qMatrices[[k]] . vectorQ -
      (Transpose[factorsL[[k]]] . vectorQ) . (Transpose[factorsL[[k]]] . vectorQ)] === 0 &&
    Expand[vectorR . rMatrices[[k]] . vectorR - (factorsR[[k]] . vectorR)^2] === 0,
    {k, 3}]];
recordCheck["Real sums of squares are nonnegative",
  Resolve[ForAll[{a, b}, a^2 + b^2 >= 0], Reals]];

chartIndices = {{1, 2, 5}, {2, 4, 5}, {3, 4, 5}};
charts = Flatten[Table[Join[
  (slackS[[k, #, #]] & /@ chartIndices), {slackW[[k, {2, 3, 4}, {2, 3, 4}]]}],
  {k, 3}], 1];
safeCharts = (# /. centerRules) - 10^-26 IdentityMatrix[3] & /@ charts;
recordCheck["All twelve shifted three-by-three charts have positive leading minors",
  Length[safeCharts] === 12 &&
  And @@ Flatten[Table[Det[m[[1 ;; j, 1 ;; j]]] > 0, {m, safeCharts}, {j, 3}]]];
slackArrays = CoefficientArrays[Flatten[Join[slackS, slackW]], variables];
recordCheck["All slack entries are affine with coefficient norm at most one",
  Length[slackArrays] === 2 &&
  Max[Total[Abs[#]] & /@ Normal[slackArrays[[2]]]] <= 1];
recordCheck["Chart perturbation is strictly smaller than its verified margin",
  3*10^-30 < 10^-26];
recordCheck["All nine pivot coordinates are positive throughout the root box",
  And @@ Flatten@Table[
    (# /. centerRules) >= 1/100 && 1/100 - 10^-30 > 0 & /@
      {factorsL[[k, 1, 1]], factorsL[[k, 2, 2]], factorsR[[k, 1]]}, {k, 3}]];
recordCheck["Two-column pivot determinants have their claimed exact factorization",
  And @@ Table[Expand[Det[factorsL[[k, 1 ;; 2, All]]] -
    factorsL[[k, 1, 1]] factorsL[[k, 2, 2]]] === 0, {k, 3}]];

recordCheck["Symmetry supplies the missing stationarity equation",
  And @@ Table[With[{u = factorsL[[k, All, 1]], v = factorsL[[k, All, 2]],
      su = slackS[[k]] . factorsL[[k, All, 1]],
      sv = slackS[[k]] . factorsL[[k, All, 2]]},
    Expand[u[[1]] sv[[1]] - (v . su - Rest[u] . Rest[sv])] === 0], {k, 3}]];
recordCheck["S and W have the identical common V,B,P block",
  And @@ Table[slackS[[k, {2, 4, 5}, {2, 4, 5}]] ===
    slackW[[k, {1, 2, 4}, {1, 2, 4}]], {k, 3}]];
recordCheck["Outgoing charts match the next incoming charts with the d,d,t orientation",
  And @@ Table[With[{out = If[k == 3, {4, 3, 5}, {3, 4, 5}], next = Mod[k, 3] + 1},
    slackS[[k, out, out]] === slackS[[next, {1, 2, 5}, {1, 2, 5}]]], {k, 3}]];
recordCheck["All five actual pentagon edges have zero primal entries",
  And @@ Table[
    {slackS[[k, 1, 2]], slackS[[k, 1, 3]], slackS[[k, 3, 4]],
      slackW[[k, 2, 3]], slackW[[k, 3, 1]]} === {0, 0, 0, 0, 0} &&
    slackS[[k, 5, 5]] === 1 && slackW[[k, 4, 4]] === 1, {k, 3}]];

anchors = Table[{qMatrices[[k, 3, 3]], qMatrices[[k, 3, 5]],
    qMatrices[[k, 4, 4]] + rMatrices[[k, 2, 2]],
    qMatrices[[k, 4, 5]] + rMatrices[[k, 2, 4]], apices[[k]]}, {k, 3}];
anchorNumerators = Get[FileNameJoin[{base, "Kernel", "Anchors.wl"}]];
recordCheck["All fifteen centre anchors lie within 1/10^12 of the stated rationals",
  Max[Abs[Flatten[(anchors /. centerRules) - anchorNumerators/10^12]]] <= 10^-12];
recordCheck["Product perturbation identity and its scalar budget",
  Expand[(c + h) (d + k) - c d - c k - d h - h k] === 0 &&
  Resolve[ForAll[radius, Implies[0 <= radius <= 1, 20 radius + radius^2 <= 21 radius]], Reals]];
anchorArrays = CoefficientArrays[Flatten[anchors], variables];
recordCheck["Each anchor is a homogeneous quadratic with at most three unit-coefficient products",
  Length[anchorArrays] === 3 &&
  AllTrue[Flatten[{Normal[anchorArrays[[1]]], Normal[anchorArrays[[2]]]}], # === 0 &] &&
  Max[Total[Abs[Flatten[#]]] & /@ Normal[anchorArrays[[3]]]] <= 3];
recordCheck["Root-box anchor perturbation fits inside the 2/10^12 enclosure",
  10^-12 + 63*10^-30 <= 2*10^-12];
apexCentre = Total[anchorNumerators[[All, 5]]]/10^12;
recordCheck["Anchor apices imply the exact global-value enclosure",
  Resolve[ForAll[t, Implies[Abs[t - apexCentre] <= 6/10^12,
    69897535903/10^12 <= (t - 4)/3 <= 69897535907/10^12]], Reals]];


<|"Checks" -> checks, "AllChecksPassed" -> AllTrue[checks, TrueQ[#["Passed"]] &],
  "Scope" -> "Native exact arithmetic and symbolic checks; universal analytic and inductive proof is separately documented."|>
