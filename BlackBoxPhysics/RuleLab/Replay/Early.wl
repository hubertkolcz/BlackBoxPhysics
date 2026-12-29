(* Slides 25 and 33: the answer tables of the ideal devices. Slides 29 and 30: published readings.
   Slides 31 and 32: two simulated devices, each the mean of 1,000 runs. Slides 70 to 75: one setting of the ring of nine.

   Replay[root] simulates three devices again from a fixed seed and takes about half a minute. It loads
     Programs/OneBox.wl             the simulated devices
     Programs/FullRingWitness.wl    exact directions of the ring ddtddtddt
   and reads
     Data/one-pentagon-runs.json    a stored run of the same devices
     Data/pentagon-2011.json        published readings of one pentagon
     Data/ring-survey.json          quantum limits of ddt rings *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Early`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the answer tables of the ideal devices, simulates the devices of slide 31 again and reads the published readings of slide 30. root is the folder RuleLab of the paclet. \"ok\" is True if every check holds. If an input is missing, \"error\" gives the reason.";

Begin["`Private`"];

(* ---------- helpers ---------- *)

stop[why_] := Throw[<|"ok" -> False, "error" -> why, "checks" -> <||>|>, "input"];
need[condition_, why_] := If[! TrueQ[condition], stop[why]];
data[root_, name_] := Module[{path = FileNameJoin[{root, "Data", name}], x},
   need[FileExistsQ[path], "Missing input Data/" <> name];
   x = Import[path, "RawJSON"];
   need[AssociationQ[x], "Unreadable input Data/" <> name];
   x];
(* A program is loaded once, in a scope of its own, so that its names stay out of the context path. *)
load[root_, name_] := If[! MemberQ[$Packages, name <> "`"],
   With[{path = FileNameJoin[{root, "Programs", name <> ".wl"}]},
    need[FileExistsQ[path], "Missing program Programs/" <> name <> ".wl"];
    Block[{$ContextPath = {"System`"}}, Get[path, CharacterEncoding -> "UTF-8"]]]];
close[a_, b_] := TrueQ[Max[Abs[Flatten[{N[a - b]}]]] < 10^-12];

(* ---------- slides 31 and 32: simulated devices ---------- *)

(* On this system the third decimals of the slide come out again. On another one the same seed can draw other
   counts. There the means must agree with the stored run within four standard errors. *)
slideKernel = "15.0.1 for Microsoft Windows (64-bit) (July 2, 2026)";

simulation[root_] := Module[{names = {"photon", "separateLists", "ringOfNine"}, stored, live, runs, numbersQ,
    liveZ, storedZ, means, storedMeans, ring, idealGap, percent, storedPercent, spreads, errors, distance,
    controlRuns = 100, control, controlZ, controlDistance},
   load[root, "OneBox"];
   runs = OneBox`RunsPerDevice;
   need[OneBox`SimulationSeed === 20261224 && runs === 1000 && OneBox`PulsesPerSetting === 100000 && OneBox`PhaseErrorLimit === 0.02,
    "The slides use the seed 20261224, 1,000 runs, 100,000 pulses per setting and phase errors up to 0.02."];
   numbersQ[x_] := AssociationQ[x] && NumberQ[x["mean"]] && NumberQ[x["spread"]] && x["spread"] > 0;
   stored = Lookup[data[root, "one-pentagon-runs.json"], names];
   need[AllTrue[stored, numbersQ], "The stored run has no means."];
   live = OneBox`DeviceSummary /@ names;
   need[AllTrue[live, numbersQ], "The simulation returned no means."];
   {liveZ, storedZ} = Lookup[#, "mean"] & /@ {live, stored};
   means = 2 + Most[liveZ];
   storedMeans = 2 + Most[storedZ];
   (* The ideal gap of the ring: its quantum limit minus its list limit 12. *)
   ring = Cases[Lookup[data[root, "ring-survey.json"], "rings", {}], {"ddt", 9, 12, _?NumberQ}];
   need[Length[ring] === 1, "The ring of nine is missing in Data/ring-survey.json."];
   idealGap = ring[[1, 4]] - 12;
   {percent, storedPercent} = 100 {Last[liveZ], Last[storedZ]}/idealGap;
   (* The standard error of a mean is the spread between the runs over the root of their number. *)
   spreads = Transpose[Lookup[#, "spread"] & /@ {live, stored}];
   errors = spreads[[All, 1]]/Sqrt[runs];
   distance = Abs[liveZ - storedZ]/Sqrt[(Total[#^2] & /@ spreads)/runs];
   (* Control: twice the phase error and 100 runs. Both optical devices must then miss the stored run. *)
   control = BlockRandom[SeedRandom[OneBox`SimulationSeed];
     OneBox`DeviceRuns[#, controlRuns, 0.04, OneBox`PulsesPerSetting] & /@ {"photon", "ringOfNine"}];
   need[AllTrue[control, MatrixQ[#, NumberQ] && Dimensions[#] === {controlRuns, 2} &], "The control returned no runs."];
   controlZ = Mean[#[[All, 1]]] & /@ control;
   controlDistance = MapThread[Function[{surplus, k}, Abs[Mean[surplus] - storedZ[[k]]]/
       Sqrt[Variance[surplus]/controlRuns + spreads[[k, 2]]^2/runs]], {control[[All, All, 1]], {1, 3}}];
   <|"Checks" -> <|
      "storedOpeningDisplay" -> Round[1000 storedMeans] === {2217, 2232},
      "openingDisplay" -> $Version =!= slideKernel || Round[1000 means] === {2217, 2232},
      "storedRingDisplay" -> Round[1000 Last[storedZ]] === 493 && Round[storedPercent] === 79,
      "simulationAgreement" -> Max[distance] < 4,
      "ringDisplay" -> Round[100 Last[liveZ]] === 49 && Round[percent] === 79,
      "ringStandardError" -> 0.0005 < Last[errors] < 0.0007,
      "openingStandardErrors" -> Max[Most[errors]] < 1/1000,
      "controlDoubledPhaseError" -> Min[controlDistance] > 4|>,
    "Data" -> <|"seedPerEntry" -> OneBox`SimulationSeed, "runsPerEntry" -> runs, "recordsPerSetting" -> OneBox`PulsesPerSetting,
      "labels" -> names, "meanExcess" -> liveZ, "storedMeanExcess" -> storedZ, "difference" -> liveZ - storedZ,
      "differenceInStandardErrors" -> distance, "runSpread" -> spreads[[All, 1]], "standardErrorOfMean" -> errors,
      "openingMeanScores" -> means, "storedOpeningMeanScores" -> storedMeans,
      "idealNineGap" -> idealGap, "retainedPercent" -> percent, "storedRetainedPercent" -> storedPercent,
      "displayedPercent" -> Round[percent],
      "phaseControl" -> <|"phaseErrorHalfWidthRadians" -> 0.04, "runsPerEntry" -> controlRuns,
        "labels" -> {"photon", "ringOfNine"}, "meanExcess" -> controlZ, "differenceInStandardErrors" -> controlDistance|>,
      "scope" -> "A record is a pulse with at least one click. The directions of the ring of nine are found again by a semidefinite program."|>|>];

(* ---------- slides 25 and 33: answer tables of ideal devices ---------- *)

tables[] := Module[{p = 1/Sqrt[5], fixed = {1, 0, 1, 0, 0}, fixedRows, exclusive, half, weights, example, arrows},
   (* The five directions around the state {0, 0, 1}. Neighbours are 144 degrees apart and at right angles. *)
   arrows = Table[RotationMatrix[4 Pi k/5, {0, 0, 1}] . {Sqrt[1 - p], 0, Sqrt[p]}, {k, 0, 4}];
   (* Answers 00, 01, 10, 11 of one pair of neighbours. *)
   fixedRows = Partition[Append[fixed, First[fixed]], 2, 1];
   exclusive = {1 - 2 p, p, p, 0};
   half = {0, 1/2, 1/2, 0};
   (* A program that sees both questions needs only one random draw: "yes" for the first, for the second, or for neither. *)
   weights = {p, p, 1 - 2 p};
   example = BlockRandom[SeedRandom[42]; RandomChoice[weights -> {1, 2, 0}]];
   <|"Checks" -> <|
      "fixedListAndPairSampler" -> First[fixedRows] === {1, 0} && AllTrue[fixedRows, Total[#] <= 1 &] &&
        Total[exclusive] == 1 && Total[half] == 1 && Min[weights] > 0 && Total[weights] == 1 &&
        MemberQ[{0, 1, 2}, example] && 5 p == Sqrt[5] && 5/2 > Sqrt[5] &&
        AllTrue[MapThread[Dot, {arrows, RotateLeft[arrows]}], RootReduce[#] === 0 &] &&
        AllTrue[arrows, RootReduce[# . # - 1] === 0 && RootReduce[Abs[Conjugate[#] . {0, 0, 1}]^2 - p] === 0 &]|>,
    "Data" -> <|"answerOrder" -> {"00", "01", "10", "11"}, "fixedReplies" -> fixedRows,
      "exclusiveRow" -> N[exclusive], "halfRow" -> N[half], "idealSum" -> N[5 p], "exclusivityOnlySum" -> 2.5,
      "samplerSeed" -> 42, "samplerExample" -> example,
      "samplerLegend" -> "1 or 2 names the yes event. 0 means neither."|>|>];

(* ---------- slides 29 and 30: published readings ---------- *)

published[root_] := Module[{readings, thousandths, paired, cyclic, picked, excess, quadrature},
   readings = Lookup[Lookup[data[root, "pentagon-2011.json"], "Readings", <||>], ToString /@ Range[5]];
   need[Dimensions[readings] === {5, 2, 2} && ArrayQ[readings, 3, NumberQ],
    "Expected two published rates with standard errors for each of five events."];
   (* The paper prints three decimals. *)
   thousandths = Round[1000 readings];
   need[close[readings, thousandths/1000] && 0 <= Min[thousandths] && Max[thousandths] <= 1000,
    "The published readings must be rates with three decimals."];
   (* The first reading of event 1 comes from setting 1 and the second from setting 5.
      For the events 2 to 5 the first reading comes from the setting before. *)
   paired = Prepend[Reverse /@ Rest[thousandths], First[thousandths]];
   cyclic = Transpose[{paired[[All, 1, 1]], RotateLeft[paired[[All, 2, 1]]]}];
   picked = First[SortBy[#, First]] & /@ thousandths;
   excess = Total[picked[[All, 1]]]/1000 - 2;
   quadrature = Sqrt[Total[picked[[All, 2]]^2]]/1000;
   <|"Checks" -> <|
      "publishedPairs" -> cyclic === {{432, 471}, {473, 429}, {426, 429}, {439, 466}, {469, 414}} &&
        First[thousandths] === {{432, 3}, {414, 2}},
      "publishedReanalysis" -> picked[[All, 1]] === {414, 471, 426, 429, 466} && excess === 206/1000 && quadrature === 5/1000|>,
    "Data" -> <|"source" -> "Lapkiewicz et al. (2011), Table 1a, doi:10.1038/nature10119",
      "cyclicPairsThousandths" -> cyclic, "eventRateAndErrorThousandths" -> thousandths,
      "firstMismatchThousandths" -> Abs[Subtract @@ thousandths[[1, All, 1]]],
      "selectedThousandths" -> picked[[All, 1]], "excess" -> N[excess], "illustrativeError" -> N[quadrature],
      "scope" -> "Detected data, corrected for efficiency. The excess assumes fair sampling and the largest possible overlap in all settings at once. The error treats the five readings as independent and the choice of the lower ones as fixed. No claim of significance."|>|>];

(* ---------- slides 70 to 75: one setting of the ring of nine ---------- *)

ideal[root_] := Module[{witness, place, frame, row},
   load[root, "FullRingWitness"];
   witness = FullRingWitness`FullRingWitness[];
   need[AssociationQ[witness], "Programs/FullRingWitness.wl returned no directions."];
   place = FirstPosition[witness["Edges"], {6, 8}, None, {1}];
   need[ListQ[place], "The setting (6, 8) is missing."];
   (* Three directions at right angles: event 6, event 8 and neither. They are whole-number vectors of any length.
      The chance is the squared cosine of the angle to the state. *)
   frame = witness["Frames"][[First[place]]];
   row = Cos[VectorAngle[{0, 0, 1}, #]]^2 & /@ frame;
   <|"Checks" -> <|
      "axisAtSixEight" -> Total[row] === 1 && Round[1000 row] === {628, 311, 61} &&
        AllTrue[{"30", "60"}, Function[angle,
          AllTrue[row - witness["Tables"][angle][[1, First[place]]], RootReduce[#] === 0 &]]]|>,
    "Data" -> <|"setting" -> {6, 8}, "axisRow" -> N[row], "exactFractions" -> (ToString[#, InputForm] & /@ row),
      "angles" -> {30, 60}, "scope" -> "Detector 3 clicks for neither event. All three detectors belong to one ideal measurement."|>|>];

(* ---------- entry point ---------- *)

Replay::root = "Replay needs one argument, the folder RuleLab of the paclet.";
Replay[root_String?DirectoryQ] := Catch[Module[{parts, checks},
    parts = <|"tables" -> tables[], "published" -> published[root], "ideal" -> ideal[root], "simulation" -> simulation[root]|>;
    checks = Map[TrueQ, Join @@ Lookup[Values[parts], "Checks"]];
    Join[<|"ok" -> AllTrue[Values[checks], TrueQ], "checks" -> checks|>, Lookup["Data"] /@ parts]], "input"];
Replay[___] := (Message[Replay::root]; $Failed);

End[];
EndPackage[];
