(* Simulated devices for one pentagon, and one photon for the ring ddtddtddt.

   Optical model: a source of single photons, three paths, one mesh of beam splitters that prepares the state,
   a second mesh that measures two exclusive events, an independent error on every phase, and three detectors
   that only tell whether they clicked.

   Score of one run: every event counts with the lower of its rates. The list limit and the rates of double
   "yes" answers are subtracted (Kujala, Dzhafarov, Larsson, Phys. Rev. Lett. 115, 150401 (2015)).

   Data/one-pentagon-runs.json keeps the result of one complete run of DeviceSummary for all devices. *)

BeginPackage["OneBox`", {"HubertKolcz`BlackBoxPhysics`"}];

DeviceNames::usage = "DeviceNames is the list of the simulated devices: \"photon\" (optical model of one pentagon), \"list\" (fixed answers, each event with chance 2/5), \"separateLists\" (a separate table for every pair, each event with chance 1/Sqrt[5]), \"exclusivityOnly\" (the same with chance 1/2) and \"ringOfNine\" (optical model of the ring ddtddtddt).";
SimulationSeed::usage = "SimulationSeed is the seed that DeviceSummary sets before each device.";
RunsPerDevice::usage = "RunsPerDevice is the number of runs behind each mean of DeviceSummary.";
PulsesPerSetting::usage = "PulsesPerSetting is the number of pulses with a click that every run collects in every setting.";
PhaseErrorLimit::usage = "PhaseErrorLimit is the largest error of a phase, in radians. Errors are uniform between minus and plus this limit.";
DeviceRuns::usage = "DeviceRuns[name, runs, error, pulses] simulates a device and gives {surplus over the list limit, standard error} for each run. The last three arguments can be left out.";
DeviceSummary::usage = "DeviceSummary[name] simulates a device from the fixed seed and gives the mean surplus over the list limit, the spread between the runs, the mean standard error of one run and the number of pulses for a surplus of five standard errors.";

Begin["`Private`"];

DeviceNames = {"photon", "list", "separateLists", "exclusivityOnly", "ringOfNine"};
SimulationSeed = 20261224;
RunsPerDevice = 1000;
PulsesPerSetting = 10^5;
PhaseErrorLimit = 0.02;

(* ---------- settings and directions ---------- *)

(* Five directions of the pentagon around the state {0, 0, 1}. Neighbours are at right angles. *)
pentagonDirections = With[{c2 = Cos[Pi/5]/(1 + Cos[Pi/5])},
   N[Table[{Sqrt[1 - c2] Cos[4 Pi k/5], Sqrt[1 - c2] Sin[4 Pi k/5], Sqrt[c2]}, {k, 0, 4}]]];
pentagonPairs = Table[{k, Mod[k, 5] + 1}, {k, 5}];
pentagonLimit = 2;

ringPairs = Sort[Sort /@ (List @@@ EdgeList[PentagonRingGraph["ddt", 3]])];
ringLimit = 12;

(* State and directions of a ring from its semidefinite program. The optimum of this ring has rank three,
   so three paths are enough. Result: sum of the chances, state, directions, fourth eigenvalue over first. *)
optimum[n_, pairs_] := Module[{x, matrix, solved, values, vectors, gram, state, directions},
   matrix = Table[If[MemberQ[pairs, Sort[{i, j}]], 0, x @@ Sort[{i, j}]], {i, n}, {j, n}];
   solved = matrix /. SemidefiniteOptimization[-Total[matrix, 2],
      {Tr[matrix] == 1, VectorGreaterEqual[{matrix, 0}, {"SemidefiniteCone", n}]},
      DeleteCases[DeleteDuplicates[Flatten[matrix]], 0]];
   {values, vectors} = Eigensystem[(solved + Transpose[solved])/2];
   gram = Transpose[Sqrt[Abs[values[[1 ;; 3]]]] vectors[[1 ;; 3]]];
   state = Normalize[Total[gram]];
   directions = Normalize /@ gram;
   {Total[solved, 2], state, (# Sign[# . state] &) /@ directions, values[[4]]/values[[1]]}];
ringOptimum := ringOptimum = optimum[27, ringPairs];

(* ---------- the two meshes ---------- *)

(* The state is turned to {1, 1, 1}/Sqrt[3], so that its preparation is a circuit too. *)
axis = N[{1, 1, 1}/Sqrt[3]];
turned[directions_, state_] := directions . Transpose[RotationMatrix[{state, axis}]];

(* The two events of a setting and the third direction at right angles to both, and the three angles of this turn.
   EulerAngles is not used here: it refuses a matrix that is a rotation only to about seven digits, and the
   directions of the ring come from a numerical program with that accuracy. *)
frame[u_, v_] := Normalize /@ {u, v, Cross[u, v]};
frameAngles[f_] := {ArcTan[f[[3, 2]], f[[3, 1]]], ArcCos[Clip[f[[3, 3]], {-1, 1}]], ArcTan[-f[[2, 3]], f[[1, 3]]]};

(* Nine phases of a mesh: three on the inputs, then one inside and one behind each of three interferometers. *)
meshPhases[{a_, b_, c_}] := {a - b, Pi, 0, 2 a - Pi, Pi - b, 2 b - Pi, 0, 2 c - Pi, 0};
splitter[a_, b_] := With[{r = 1/Sqrt[2.]}, {r (a + I b), r (I a + b)}];
interferometer[a_, b_, inside_, behind_] := Module[{u, v},
   {u, v} = splitter[a, b];
   {u, v} = splitter[u, v Exp[I inside]];
   {u, v Exp[I behind]}];
mesh[{x0_, y0_, z0_}, phase_] := Module[{x = x0 Exp[I phase[[3]]], y = y0 Exp[I phase[[2]]], z = z0 Exp[I phase[[1]]]},
   {x, y} = interferometer[x, y, phase[[4]], phase[[5]]];
   {y, z} = interferometer[y, z, phase[[6]], phase[[7]]];
   {x, y} = interferometer[x, y, phase[[8]], phase[[9]]];
   {x, y, z}];

(* The preparing mesh sends a photon of path 1 to the state axis. The last phases make the amplitudes equal. *)
preparation = Module[{g = Transpose[frame[axis, Normalize[{1, -1, 0.}]]], phase, a},
   phase = meshPhases[frameAngles[If[Det[g] < 0, -g, g]]];
   a = Arg[mesh[{1., 0, 0}, phase]];
   phase + {0, 0, 0, 0, 0, 0, a[[1]] - a[[3]], 0, a[[1]] - a[[2]]}];

(* ---------- source and detectors ---------- *)

(* Figures of a published processor (N. Maring et al., Nature Photonics 18, 603 (2024)): brightness 0.55,
   g2 = 0.0073, transmission 0.70 0.75 0.70 0.45, detector efficiency 0.92. *)
transmission = 0.70 0.75 0.70 0.45;
efficiency = 0.92;
pairChance = q /. FindRoot[q == 0.0073 (0.55 + q)^2/2, {q, 0.001}];
twoPhotons = pairChance transmission^2;
onePhoton = (0.55 - pairChance) transmission + 2 pairChance transmission (1 - transmission);

(* Chances of a click at 1, 2 or 3 alone, then of clicks at 1 and 2, 1 and 3, 2 and 3. *)
clicks[p_] := Join[
   Table[onePhoton efficiency p[[k]] + twoPhotons (2 efficiency (1 - efficiency) p[[k]] + efficiency^2 p[[k]]^2), {k, 3}],
   Table[2 twoPhotons efficiency^2 p[[k[[1]]]] p[[k[[2]]]], {k, {{1, 2}, {1, 3}, {2, 3}}}]];

(* Counts of n pulses with a click, drawn outcome by outcome. *)
draw[n_, p_] := Module[{left = n, rest = Total[p], k},
   Table[
    k = Which[left == 0 || p[[i]] <= 0, 0, p[[i]] >= rest, left,
      True, RandomVariate[BinomialDistribution[left, p[[i]]/rest]]];
    left -= k; rest -= p[[i]]; k, {i, Length[p]}]];

(* ---------- score of one run ---------- *)

(* rates: the two "yes" rates of every setting. double: the rate of two "yes" answers. n: pulses per setting.
   The error treats the choice of the lower rate as fixed. *)
surplus[pairs_, limit_, rates_, double_, n_] := Module[{places, chosen = ConstantArray[0, Dimensions[pairs]], lower},
   places = GroupBy[Flatten[MapIndexed[#1 -> #2 &, pairs, {2}]], First -> Last];
   lower = Total[Table[With[{p = First[SortBy[list, Extract[rates, #] &]]},
        chosen[[p[[1]], p[[2]]]] = 1; Extract[rates, p]], {list, Values[places]}]];
   {lower - limit - Total[double],
    Sqrt[Total[MapThread[Function[{q, e, t},
        (t . (q (1 - q)) + e (1 - e) + 2 t[[1]] t[[2]] (e - q[[1]] q[[2]]) - 2 e t . (1 - q))/n],
       {rates, double, chosen}]]]}];

(* The phase errors are drawn once for a run and stay for all its pulses. *)
photonRuns[directions_, state_, pairs_, limit_, runs_, error_, n_] := Module[{d = turned[directions, state], phase, input, chances},
   phase = meshPhases[frameAngles[frame[d[[#1]], d[[#2]]]]] & @@@ pairs;
   input = mesh[{ConstantArray[1. + 0. I, runs], ConstantArray[0. I, runs], ConstantArray[0. I, runs]},
     preparation + RandomReal[{-error, error}, {9, runs}]];
   chances = Table[Transpose[clicks[Abs[mesh[input, p + RandomReal[{-error, error}, {9, runs}]]]^2]], {p, phase}];
   Table[With[{c = N[draw[n, chances[[All, r]][[#]]] & /@ Range[Length[pairs]]]/n},
     surplus[pairs, limit, Transpose[{c[[All, 1]] + c[[All, 4]] + c[[All, 5]], c[[All, 2]] + c[[All, 4]] + c[[All, 6]]}],
      c[[All, 4]], n]], {r, runs}]];

(* A program that gives exactly one answer per pulse. Every event has the same chance p in every setting. *)
tableRuns[p_, runs_, n_] := Table[
   surplus[pentagonPairs, pentagonLimit, N[Table[draw[n, {p, p, 1 - 2 p}], {5}][[All, {1, 2}]]]/n, ConstantArray[0, 5], n], {runs}];

(* ---------- the devices ---------- *)

DeviceRuns::arg = "DeviceRuns needs a name from DeviceNames, then a positive number of runs, a phase error of at least 0 and a positive number of pulses.";
DeviceRuns[name_, runs_Integer?Positive, error_?NonNegative, n_Integer?Positive] /; MemberQ[DeviceNames, name] := Switch[name,
   "photon", photonRuns[pentagonDirections, {0, 0, 1.}, pentagonPairs, pentagonLimit, runs, error, n],
   "ringOfNine", photonRuns[ringOptimum[[3]], ringOptimum[[2]], ringPairs, ringLimit, runs, error, n],
   "list", tableRuns[2/5, runs, n],
   "separateLists", tableRuns[1/Sqrt[5.], runs, n],
   "exclusivityOnly", tableRuns[1/2, runs, n]];
DeviceRuns[name_] := DeviceRuns[name, RunsPerDevice, PhaseErrorLimit, PulsesPerSetting];
DeviceRuns[___] := (Message[DeviceRuns::arg]; $Failed);

summary[z_, settings_, n_] := <|"mean" -> Mean[z[[All, 1]]], "spread" -> StandardDeviation[z[[All, 1]]],
   "standardError" -> Mean[z[[All, 2]]],
   "photonsForFiveStandardErrors" -> settings Ceiling[n (5 Mean[z[[All, 2]]]/Mean[z[[All, 1]]])^2]|>;

(* What the semidefinite program found for the ring of nine. *)
ringGeometry[] := With[{theta = ringOptimum[[1]], state = ringOptimum[[2]], d = ringOptimum[[3]]},
   <|"theta" -> theta, "sum" -> Total[(d . state)^2],
    "largestOverlapOfExclusivePairs" -> Max[Abs[d[[#1]] . d[[#2]]] & @@@ ringPairs],
    "fourthEigenvalue" -> Abs[ringOptimum[[4]]],
    "anglesFromTheState" -> Union[Round[ArcCos[d . state]/Degree, 0.01]], "directions" -> d,
    "closestNonExclusiveDegrees" ->
     Min[ArcCos[Min[1, Abs[d[[#[[1]]]] . d[[#[[2]]]]]]]/Degree & /@ Complement[Subsets[Range[27], {2}], ringPairs]]|>];

DeviceSummary::name = "DeviceSummary needs one name from DeviceNames.";
DeviceSummary["ringOfNine"] := BlockRandom[SeedRandom[SimulationSeed];
   Join[summary[DeviceRuns["ringOfNine"], Length[ringPairs], PulsesPerSetting], ringGeometry[]]];
DeviceSummary[name_] /; MemberQ[DeviceNames, name] := BlockRandom[SeedRandom[SimulationSeed];
   summary[DeviceRuns[name], Length[pentagonPairs], PulsesPerSetting]];
DeviceSummary[___] := (Message[DeviceSummary::name]; $Failed);

End[];
EndPackage[];
