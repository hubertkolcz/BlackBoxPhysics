(* Definition of the specific period-three transfer system, not a new proof method.
   This expression returns an Association and calls only built-in WL functions. *)
Module[{z, mu, factorVariables, multiplierVariables, variables, factorsL, factorsR, qMatrices, rMatrices, diagonals, handles, constraints, incoming, slackS, slackW, stationarityEntries, polynomials, phaseApices, phaseCosts},
factorVariables = Array[z, {3, 13}, 0];
multiplierVariables = Array[mu, {3, 9}, 0];
variables = Join[Flatten[factorVariables], Flatten[multiplierVariables]];
factorsL = Table[With[{v = factorVariables[[k]]},
  {{v[[1]], 0}, {v[[2]], v[[3]]}, {v[[4]], v[[5]]},
   {v[[6]], v[[7]]}, {v[[8]], v[[9]]}}], {k, 3}];
factorsR = factorVariables[[All, 10 ;; 13]];
qMatrices = # . Transpose[#] & /@ factorsL;
rMatrices = Outer[Times, #, #] & /@ factorsR;
diagonals = Table[With[{q = qMatrices[[k]], r = rMatrices[[k]]},
  {q[[1, 1]], q[[2, 2]] + r[[1, 1]], q[[3, 3]],
   q[[4, 4]] + r[[2, 2]], r[[3, 3]]}], {k, 3}];
handles = Table[With[{q = qMatrices[[k]], r = rMatrices[[k]]},
  {q[[1, 5]], q[[2, 5]] + r[[1, 4]], q[[3, 5]],
   q[[4, 5]] + r[[2, 4]], r[[3, 4]]}], {k, 3}];
constraints = Table[With[{q = qMatrices[[k]], r = rMatrices[[k]],
  next = Mod[k, 3] + 1, order = If[k == 3, {2, 1}, {1, 2}]},
  {r[[3, 3]] - 1, r[[3, 4]] - 1, q[[2, 3]], q[[1, 4]],
   q[[2, 4]] + r[[1, 2]],
   diagonals[[k, 3]] + diagonals[[next, order[[1]]]] - 1,
   diagonals[[k, 4]] + diagonals[[next, order[[2]]]] - 1,
   handles[[k, 3]] + handles[[next, order[[1]]]] - 1,
   handles[[k, 4]] + handles[[next, order[[2]]]] - 1}], {k, 3}];
incoming = Table[With[{v = multiplierVariables[[Mod[k - 2, 3] + 1]]},
  If[k == 1, v[[{7, 6, 9, 8}]], v[[{6, 7, 8, 9}]]]], {k, 3}];
slackS = Table[With[{v = multiplierVariables[[k]], h = incoming[[k]]},
  {{-h[[1]], 0, 0, -v[[4]]/2, -h[[3]]/2},
   {0, -h[[2]], -v[[3]]/2, -v[[5]]/2, -h[[4]]/2},
   {0, -v[[3]]/2, -v[[6]], 0, -v[[8]]/2},
   {-v[[4]]/2, -v[[5]]/2, 0, -v[[7]], -v[[9]]/2},
   {-h[[3]]/2, -h[[4]]/2, -v[[8]]/2, -v[[9]]/2, 1}}], {k, 3}];
slackW = Table[With[{v = multiplierVariables[[k]], h = incoming[[k]]},
  {{-h[[2]], -v[[5]]/2, 0, -h[[4]]/2},
   {-v[[5]]/2, -v[[7]], 0, -v[[9]]/2},
   {0, 0, -v[[1]], -v[[2]]/2},
   {-h[[4]]/2, -v[[9]]/2, -v[[2]]/2, 1}}], {k, 3}];
stationarityEntries = {{1, 1}, {2, 1}, {2, 2}, {3, 1}, {3, 2},
  {4, 1}, {4, 2}, {5, 1}, {5, 2}};
polynomials = Expand@Join[Flatten[constraints], Flatten@Table[
  Join[Extract[slackS[[k]] . factorsL[[k]], stationarityEntries],
    slackW[[k]] . factorsR[[k]]], {k, 3}]];
phaseApices = Table[qMatrices[[k, 5, 5]] + rMatrices[[k, 4, 4]], {k, 3}];
phaseCosts = Table[-slackS[[k, 3, 3]] - slackS[[k, 4, 4]] - slackW[[k, 3, 3]] -
  2 (slackS[[k, 3, 5]] + slackS[[k, 4, 5]] + slackW[[k, 3, 4]]), {k, 3}];
<|"Variables" -> variables,
  "Multipliers" -> multiplierVariables,
  "L" -> factorsL,
  "r" -> factorsR,
  "Q" -> qMatrices,
  "R" -> rMatrices,
  "Diagonals" -> diagonals,
  "Handles" -> handles,
  "Constraints" -> constraints,
  "S" -> slackS,
  "W" -> slackW,
  "Polynomials" -> polynomials,
  "PhaseApices" -> phaseApices,
  "PhaseCosts" -> phaseCosts|>
]
