(* Exact checks of the isolated transfer root. *)
checks = {};
SetAttributes[recordCheck, HoldRest];
recordCheck[name_, expression_] := Module[{seconds, result},
  {seconds, result} = AbsoluteTiming[
    TimeConstrained[Check[expression, $Failed], 90, Missing["TimeLimit"]]];
  AppendTo[checks, <|"Name" -> name, "Passed" -> TrueQ[result],
    "Result" -> ToString[result, InputForm], "Seconds" -> seconds|>];
  Print[name, ": ", result]];

model = Get[FileNameJoin[{DirectoryName[DirectoryName[$InputFileName]], "Kernel", "TransferSystem.wl"}]];
{variables, multiplierVariables, factorsL, factorsR, qMatrices, rMatrices, slackS, slackW, constraints, polynomials, phaseApices, phaseCosts} = Lookup[model, {"Variables", "Multipliers", "L", "r", "Q", "R", "S", "W", "Constraints", "Polynomials", "PhaseApices", "PhaseCosts"}];
recordCheck["66 equations and 66 variables", Length[polynomials] == 66 && Length[variables] == 66];
recordCheck["Exact primal-dual objective contact identity",
  Expand[Total[phaseApices] - Total[phaseCosts] -
    Take[variables, 39] . Drop[polynomials, 27] -
    Flatten[multiplierVariables] . Take[polynomials, 27]] === 0];

dataPath = FileNameJoin[{DirectoryName[DirectoryName[$InputFileName]], "Data", "transfer-root.json"}];
rootData = Import[dataPath, "RawJSON"];
parseRational[value_String] := If[
  StringMatchQ[value, RegularExpression["-?[0-9]+(/[0-9]+)?"]],
  With[{number = ToExpression[value, InputForm]},
    If[IntegerQ[number] || Head[number] === Rational, number, $Failed]], $Failed];
center = parseRational /@ rootData["center"];
preconditioner = Map[parseRational, rootData["preconditioner"], {2}];
recordCheck["Exact rational input only with the full stated dimensions", Dimensions[center] === {66} &&
  Dimensions[preconditioner] === {66,66} && FreeQ[{center, preconditioner}, $Failed | _Real]];
recordCheck["Stated root-ball radius in the data equals 1/10^30",
  parseRational[rootData["radius"]] === 10^-30];
centerRules = Thread[variables -> center];
jacobian = Table[D[polynomials[[i]], variables[[j]]], {i, 66}, {j, 66}];
recordCheck["Root residual budget", Norm[polynomials /. centerRules, Infinity] <= 10^-80];
recordCheck["Preconditioner norm budget", Norm[preconditioner, Infinity] <= 62];
recordCheck["Inverse residual budget",
  Norm[IdentityMatrix[66] - preconditioner . (jacobian /. centerRules), Infinity] <= 10^-20];
coefficientArrays = CoefficientArrays[polynomials, variables];
recordCheck["Every defining polynomial has degree at most two", Length[coefficientArrays] === 3];
quadraticCoefficients = coefficientArrays[[3]];
recordCheck["Quadratic bilinear budget",
  Max[Total[Abs[Flatten[#]]] & /@ Normal[quadraticCoefficients]] <= 6];
recordCheck["Contraction and self-map scalar budgets",
  10^-20 + 2*62*6*10^-30 <= 10^-18 < 1 &&
    62*10^-80 + 10^-18*10^-30 <= 10^-30];

recordCheck["Native symbolic telescoping",
  FullSimplify[Sum[p[k + 1] - p[k], {k, 0, n - 1}] == p[n] - p[0],
    Assumptions -> Element[n, Integers] && n >= 1]];
recordCheck["Exact quantified epsilon-bound algebra",
  Resolve[ForAll[{c, epsilon, n},
    Implies[c >= 0 && epsilon > 0 && n > 0 && n >= c/epsilon,
      c/n <= epsilon]], Reals]];
recordCheck["Vanishing boundary term", Limit[c/n, n -> Infinity] === 0];


<|"Checks" -> checks, "AllChecksPassed" -> AllTrue[checks, TrueQ[#["Passed"]] &],
  "Scope" -> "Native exact arithmetic and symbolic checks; universal analytic and inductive proof is separately documented."|>
