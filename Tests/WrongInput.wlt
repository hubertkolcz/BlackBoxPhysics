If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* Wrong input. Each of the nine functions has at least one test here. A function refuses wrong input with a message
   under its own name and $Failed, or with False if its name ends in Q. PrepareMeasureBehavior, ClassicalSimulationBounds
   and SmallestAlphabet return a Failure that says what is wrong. QutritRealization returns a Failure when the graph is
   fine but has no realization on three levels. *)

table = {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}, {{2/3, 1/3}, {1/3, 2/3}}};

(* ---------------- rings and graphs ---------------- *)

VerificationTest[PentagonRingGraph["dxt"], $Failed, {PentagonRingGraph::word}, TestID -> "PentagonRingGraph: another letter"]
VerificationTest[PentagonRingGraph["dd"], $Failed, {PentagonRingGraph::short}, TestID -> "PentagonRingGraph: two pentagons"]
VerificationTest[PentagonRingGraph["ddt", 0], $Failed, {PentagonRingGraph::args}, TestID -> "PentagonRingGraph: no repetition"]
VerificationTest[PentagonRingGraph[5, "Closed" -> False], $Failed, {PentagonRingGraph::word}, TestID -> "PentagonRingGraph: a number in place of the word of an open chain"]
VerificationTest[PentagonRingGraph["ddt", 2, "Closed" -> 3], $Failed, {PentagonRingGraph::closed}, TestID -> "PentagonRingGraph: neither open nor closed"]
VerificationTest[PentagonRingGraph["ddt", "Open" -> True], $Failed, {PentagonRingGraph::option}, TestID -> "PentagonRingGraph: an unknown option"]

(* GluedGraph and the forms of GluingAdvantage with a gluing; AnyCell.wlt has the further refusals *)
gluing = <|"Cell" -> CycleGraph[5], "Joins" -> <|"v" -> {3 -> 1}|>|>;
VerificationTest[GluedGraph[gluing, "x"], $Failed, {GluedGraph::name}, TestID -> "GluedGraph: an unknown join name"]
VerificationTest[GluedGraph[gluing, "vv"], $Failed, {GluedGraph::short}, TestID -> "GluedGraph: a ring of two cells"]
VerificationTest[GluedGraph[<||>, "v"], $Failed, {GluedGraph::gluing}, TestID -> "GluedGraph: an empty association"]
VerificationTest[GluingAdvantage[gluing, ""], $Failed, {GluingAdvantage::letters}, TestID -> "GluingAdvantage: the empty word with a gluing"]
VerificationTest[{GluingAdvantage::word, PentagonRingGraph::word},
 ConstantArray["`1` is not a word over the letters d and t, or it is too short.", 2],
 TestID -> "the message about words in d and t still speaks of the letters d and t"]
VerificationTest[GluingAdvantage["abc"], $Failed, {GluingAdvantage::word}, TestID -> "GluingAdvantage: other letters without a gluing"]

(* ---------------- limits ---------------- *)

VerificationTest[ExclusivityBounds[{1, 2}], $Failed, {ExclusivityBounds::graph}, TestID -> "ExclusivityBounds: a list in place of a graph"]
VerificationTest[ExclusivityBounds[Graph[{DirectedEdge[1, 2]}]], $Failed, {ExclusivityBounds::graph}, TestID -> "ExclusivityBounds: a directed graph"]
VerificationTest[ExclusivityBounds[CycleGraph[5], "Largest"], $Failed, {ExclusivityBounds::key}, TestID -> "ExclusivityBounds: an unknown bound"]
VerificationTest[ExclusivityBounds["pentagon", "Quantum"], $Failed, {ExclusivityBounds::graph}, TestID -> "ExclusivityBounds: a string that is no word"]
VerificationTest[ExclusivityBounds[5, "Inequality"], $Failed, {ExclusivityBounds::graph}, TestID -> "ExclusivityBounds: a number in place of the graph of an inequality"]
VerificationTest[GluingAdvantage[""], $Failed, {GluingAdvantage::word}, TestID -> "GluingAdvantage: the empty word"]
VerificationTest[GluingAdvantage["d", 2], $Failed, {GluingAdvantage::short}, TestID -> "GluingAdvantage: a ring of two pentagons"]

(* ---------------- three levels ---------------- *)

VerificationTest[QutritRealization["dd"], $Failed, {QutritRealization::graph}, TestID -> "QutritRealization: a word that is too short for a ring"]
VerificationTest[QutritRealization["ttttt"]["Tag"], "MoreThanThreeLevels", TestID -> "QutritRealization: a ring that needs more than three levels"]
VerificationTest[QutritRealization[CompleteGraph[2]]["Tag"], "TooFewEvents", TestID -> "QutritRealization: a graph of two events"]

(* ---------------- copies ---------------- *)

VerificationTest[PrepareMeasureBehavior[{{0, 2}}, {IdentityMatrix[2]}], _Failure, SameTest -> MatchQ, TestID -> "PrepareMeasureBehavior: a state that is not normalized"]
VerificationTest[
 {ClassicalSimulationCertificateQ[table, 5], ClassicalSimulationCertificateQ[table, 5, "Report"]["Reason"]}, {False, "InvalidCode"},
 TestID -> "ClassicalSimulationCertificateQ: a number in place of a code"]
VerificationTest[ClassicalSimulationCertificateQ[table, 5, "Reason"], False, {ClassicalSimulationCertificateQ::args}, TestID -> "ClassicalSimulationCertificateQ: an unknown third argument"]
VerificationTest[
 {ClassicalSimulationBounds[N[table]], ClassicalSimulationBounds[table, "Limit" -> 1], ClassicalSimulationBounds[table, "PartitionLimit" -> -1]},
 {_Failure, _Failure, _Failure}, SameTest -> MatchQ, TestID -> "ClassicalSimulationBounds: machine numbers, an unknown option, a negative limit"]
VerificationTest[
 {SmallestAlphabet[N[table]], SmallestAlphabet[{{{1/2, 1/3}}}], SmallestAlphabet[{{1, 0}, {1}}], SmallestAlphabet[]},
 {_Failure, _Failure, _Failure, _Failure}, SameTest -> MatchQ, TestID -> "SmallestAlphabet: machine numbers, a wrong sum, no full table, no arguments"]
VerificationTest[
 {SmallestAlphabet[table, "Time" -> 3], SmallestAlphabet[table, "TimeLimit" -> -1], SmallestAlphabet[table, "StateLimit" -> 0], SmallestAlphabet[table, "Tickets" -> 1/2]},
 {_Failure, _Failure, _Failure, _Failure}, SameTest -> MatchQ, TestID -> "SmallestAlphabet: an unknown option and wrong values of three options"]
