If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* The two tables of the program ReceiverRotation: four states of light, two
   settings and three detectors, with the receiver turned by 60 or 30 degrees.
   The package has to find the same smallest number of symbols as the program, and
   a direct search over all senders and receivers has to give the same penalties.
   The program is taken from the folder RuleLab of the package that is loaded. *)

Get[FileNameJoin[{DirectoryName[FindFile["HubertKolcz`BlackBoxPhysics`"], 2], "RuleLab", "Programs", "ReceiverRotation.wl"}]];
receiver = ReceiverRotation`ReceiverRotation[];
angles = {"60", "30"};

(* The smallest penalty with k symbols. A sender gives each state a symbol. A
   receiver gives each symbol one detector for every setting. *)
smallestPenalty[c_, k_] := Module[{n, m, o, senders, receivers, bySymbol},
   {n, m, o} = Dimensions[c];
   senders = Tuples[Range[k], n];
   receivers = Tuples[Tuples[Range[o], m], k];
   If[Length[senders] Length[receivers] =!= k^n o^(k m), Return[$Failed]];
   (* one number for every receiver at once, for each state and symbol *)
   bySymbol = Table[Total[Table[c[[x, y, receivers[[All, s, y]]]], {y, m}]], {x, n}, {s, k}];
   Min[Table[Min[Total[Table[bySymbol[[x, sender[[x]]]], {x, n}]]], {sender, senders}]]];

(* The program lists shared plans: a number of draws and a grouping of the states,
   one symbol per group. Write such a list as a code with sender and receiver. *)
planCode[copy_] := Module[{plan, rows, shared, single, groupings, reply},
   {plan, rows, shared, single} = Lookup[copy, {"Plan", "Rows", "Allocations", "SingletonProbabilities"}];
   groupings = Last /@ plan;
   reply[group_] := If[Length[group] == 1,
     single[[First[FirstPosition[rows, First[group]]]]],
     Last[SelectFirst[shared, First[#] === group &]]/Total[First /@ Select[plan, MemberQ[Last[#], group] &]]];
   <|"Alphabet" -> Range[copy["Labels"]], "Weights" -> (First /@ plan)/copy["Total"],
     "Encoder" -> Table[First[FirstPosition[groups, state]], {groups, groupings}, {state, rows}],
     "Decoder" -> Table[reply /@ groups, {groups, groupings}]|>];

penalty = receiver["Penalty"]["Charges"];
smallest = Table[smallestPenalty[penalty, k], {k, 4}];
codes = AssociationMap[planCode[receiver["Tickets"][#]] &, angles];
bounds = AssociationMap[
   ClassicalSimulationBounds[receiver["Tables"][#], "Penalty" -> penalty, "PartitionLimit" -> 100000,
     "Candidates" -> <|"plan" -> codes[#]|>] &, angles];

penaltiesAgree[angle_] := Module[{t = receiver["Tables"][angle], own},
   own = Total[Flatten[t penalty]];
   And @@ Table[With[{q = bounds[angle]["Evidence"][k]["SuppliedTest"], low = smallest[[k]]},
      AssociationQ[q] && IntegerQ[low] && q["ClassicalFloor"] === low &&
       FreeQ[q["Target"], _Real] && RootReduce[q["Target"] - own] === 0 && q["Excluded"] === TrueQ[own < low]], {k, Length[t]}]];

codeGivesTable[angle_] := Module[{t = receiver["Tables"][angle], code, report},
   code = bounds[angle]["Construction"];
   report = ClassicalSimulationCertificateQ[t, code, "Report"];
   TrueQ[bounds[angle]["Candidates"]["plan"]["Valid"] && report["Valid"] && report["Checked"] == Times @@ Dimensions[t] &&
     Length[code["Alphabet"]] == bounds[angle]["Minimum"] && ClassicalSimulationCertificateQ[t, codes[angle]] &&
     AllTrue[Flatten[PrepareMeasureBehavior[code] - t], RootReduce[#] === 0 &]]];

VerificationTest[
 {Dimensions[receiver["Tables"]["60"]], Dimensions[receiver["Tables"]["30"]], Dimensions[penalty]},
 ConstantArray[{4, 2, 3}, 3], TestID -> "four states, two settings, three detectors"]

VerificationTest[penaltiesAgree /@ angles, {True, True}, TestID -> "the smallest penalties agree with a direct search"]

VerificationTest[
 {bounds["60"]["Minimum"], codeGivesTable["60"], bounds["60"]["Evidence"][2]["SuppliedTest"]["Excluded"]},
 {2, True, False}, TestID -> "two symbols copy the table at 60 degrees"]

VerificationTest[
 {bounds["30"]["Minimum"], codeGivesTable["30"], bounds["30"]["Evidence"][2]["SuppliedTest"]["Excluded"]},
 {3, True, True}, TestID -> "the table at 30 degrees needs three symbols"]

VerificationTest[Lookup[receiver["MinimumLabels"], angles], Lookup[Lookup[bounds, angles], "Minimum"],
 TestID -> "program and package give the same numbers of symbols"]

(* One reply moved to the next detector has to be noticed at the first entry. *)
VerificationTest[
 Table[Module[{code = codes[angle], d, report},
   d = code["Decoder"];
   d[[1, 1, 1]] = RotateLeft[d[[1, 1, 1]]];
   report = ClassicalSimulationCertificateQ[receiver["Tables"][angle], Append[code, "Decoder" -> d], "Report"];
   {report["Valid"], report["Reason"], report["FirstMismatch"]}], {angle, angles}],
 ConstantArray[{False, "Mismatch", {1, 1, 1}}, 2], TestID -> "a code with one wrong detector is refused"]
