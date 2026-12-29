If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* Tables of chances from states and measurements, and their classical copies.
   A table lists, for every state and every setting, the chances of the answers.
   In the small examples the states are A, B and C, the settings are L and R and
   the answers are 0 and 1. A and B answer with certainty. *)

table[c_] := Map[{1 - #, #} &, {{0, 1}, {1, 0}, c}, {2}];
between = table[{1/3, 2/3}]; (* C is a mixture of A and B: two symbols *)
outside = table[{1/3, 1/3}]; (* C is no mixture of A and B: three symbols *)
penalty = Map[{#, 1 - #} &, {{0, 1}, {1, 0}, {0, 0}}, {2}];
twoSymbols[p_] := <|"Alphabet" -> {"a", "b"}, "Weights" -> {1 - p, p},
   "Encoder" -> {{"a", "b", "a"}, {"a", "b", "b"}}, "Decoder" -> ConstantArray[Take[between, 2], 2]|>;
oneSymbolPerRow[t_] := <|"Alphabet" -> Range[3], "Weights" -> {1}, "Encoder" -> {Range[3]}, "Decoder" -> {t}|>;

(* ---------------- the least number of symbols ---------------- *)

VerificationTest[
 With[{r = ClassicalSimulationBounds[between, "Penalty" -> penalty,
     "Candidates" -> <|"best" -> twoSymbols[1/3], "larger" -> oneSymbolPerRow[between], "wrong" -> oneSymbolPerRow[outside]|>]},
  {r["Minimum"], Lookup[Values[r["Candidates"]], "Valid"], Lookup[r["Evidence"][2]["SuppliedTest"], {"ClassicalFloor", "Target", "Excluded"}]}],
 {2, {True, True, False}, {1, 1, False}}, TestID -> "a penalty equal to the smallest one excludes nothing"]

VerificationTest[
 With[{r = ClassicalSimulationBounds[outside, "Penalty" -> penalty]},
  {r["Minimum"], Lookup[r["Evidence"][2]["SuppliedTest"], {"ClassicalFloor", "Target", "Excluded"}]}],
 {3, {1, 2/3, True}}, TestID -> "a penalty below the smallest one excludes two symbols"]

VerificationTest[
 With[{r = ClassicalSimulationBounds[between]}, {r["Minimum"], ClassicalSimulationCertificateQ[between, r["Construction"]]}],
 {2, True}, TestID -> "a two-symbol code is found without a hint"]

VerificationTest[ClassicalSimulationBounds[outside]["Minimum"], 3, TestID -> "two symbols are excluded without a hint"]

VerificationTest[
 With[{r = ClassicalSimulationBounds[outside, "PartitionLimit" -> 0, "Penalty" -> penalty,
     "Names" -> {{"A", "B", "C"}, {"L", "R"}, {"off", "on"}}]},
  {r["Minimum"], r["Conflicts"]["Names"], Length[r["Conflicts"]["Pairs"]], r["SearchStatus"]}],
 {3, {"A", "B", "C"}, 3, "OutsideBudget"}, TestID -> "three rows in conflict need no search"]

VerificationTest[
 With[{r = ClassicalSimulationBounds[outside, "PartitionLimit" -> 0, "Candidates" -> <|"wrong" -> twoSymbols[1/3]|>]},
  {r["Lower"], r["Upper"], MissingQ[r["Minimum"]]}],
 {2, 3, True}, TestID -> "a wrong code does not move the bounds"]

VerificationTest[
 With[{t = Reverse[between], code = twoSymbols[1/3]},
  ClassicalSimulationBounds[t, "Candidates" -> <|"reversed" -> Append[code, "Encoder" -> Reverse[code["Encoder"], 2]]|>]["Candidates"]["reversed"]["Valid"]],
 True, TestID -> "states in another order"]

VerificationTest[
 {ClassicalSimulationBounds[Append[outside, First[outside]], "Penalty" -> Append[penalty, First[penalty]]]["Minimum"],
  ClassicalSimulationBounds[Take[outside, 2]]["Minimum"], ClassicalSimulationBounds[ConstantArray[First[outside], 3]]["Minimum"]},
 {3, 2, 1}, TestID -> "a repeated state, two states and equal states"]

VerificationTest[
 Module[{code = twoSymbols[1/3], r},
  code = Join[code, <|"Alphabet" -> {"a", "c", "b"}, "Decoder" -> (Insert[#, Last[#], 2] & /@ code["Decoder"])|>];
  r = ClassicalSimulationBounds[between, "Candidates" -> <|"padded" -> code|>]["Construction"];
  {r["Alphabet"], ClassicalSimulationCertificateQ[between, r]}],
 {{"a", "b"}, True}, TestID -> "a symbol that is never sent is dropped"]

VerificationTest[
 Module[{code, r},
  code = <|"Alphabet" -> {"a", "b", "c", "d"}, "Weights" -> {2/3, 1/3}, "Encoder" -> {{"a", "b", "a"}, {"c", "d", "d"}},
    "Decoder" -> ConstantArray[Join[Take[between, 2], Take[between, 2]], 2]|>;
  r = ClassicalSimulationBounds[between, "PartitionLimit" -> 0, "Candidates" -> <|"fourNames" -> code|>];
  {Lookup[r["Candidates"]["fourNames"], {"Used", "MaximumGroups"}], r["Minimum"],
   Length[r["Construction"]["Alphabet"]], ClassicalSimulationCertificateQ[between, r["Construction"]]}],
 {{4, 2}, 2, 2, True}, TestID -> "four names with two of them on each draw count as two symbols"]

(* six certain rows that differ in pairs, then four rows without a penalty *)
VerificationTest[
 Module[{t = Table[UnitVector[3, 1 + Boole[i == j]], {i, 10}, {j, 36}], cost, r},
  cost = Map[1 - # &, t, {2}]; cost[[7 ;; 10]] = ConstantArray[0, {4, 36, 3}];
  r = ClassicalSimulationBounds[t, "Penalty" -> cost];
  {r["Lower"], r["Upper"], Length[r["Conflicts"]["Pairs"]], r["SearchStatus"]}],
 {6, 10, 15, "OutsideBudget"}, TestID -> "bounds for ten states and 36 settings"]

VerificationTest[
 Module[{t = Map[Append[#, 0] &, Append[outside, First[outside]], {2}], cost, r},
  cost = Map[Append[#, 1] &, Append[penalty, First[penalty]], {2}];
  r = ClassicalSimulationBounds[t, "Penalty" -> cost, "PartitionLimit" -> 0];
  {r["Minimum"], r["SearchStatus"]}],
 {3, "OutsideBudget"}, TestID -> "a third answer that never occurs"]

VerificationTest[
 With[{r = ClassicalSimulationBounds[outside, "VariableLimit" -> 0]},
  {r["Lower"], r["Upper"], MissingQ[r["Minimum"]], r["SearchStatus"]}],
 {2, 3, True, "VariableLimit"}, TestID -> "a stopped search leaves the question open"]

VerificationTest[
 With[{r = ClassicalSimulationBounds[between, "Penalty" -> ConstantArray[0, Dimensions[between]]]},
  {r["PartitionCounts"], Length[r["Evidence"][2]["SuppliedTest"]["TiedPartitions"]]}],
 {{1, 3, 1}, 3}, TestID -> "all groupings with the same penalty are listed"]

VerificationTest[
 With[{t = {{{1, 0}}}, cost = {{{1, -Sqrt[2]}}}},
  Lookup[ClassicalSimulationBounds[t, "Penalty" -> cost]["Evidence"][1]["SuppliedTest"], {"ClassicalFloor", "Reply"}]],
 {-Sqrt[2], {{2}}}, TestID -> "the listed answer reaches the smallest penalty"]

VerificationTest[
 With[{r = ClassicalSimulationBounds[table[{1/Sqrt[3], 1/3}]]}, {MissingQ[r["Minimum"]], r["SearchStatus"]}],
 {True, "ExactAlgebraicChecksOnly"}, TestID -> "chances with square roots are checked, not searched"]

(* ---------------- the check of a code ---------------- *)

VerificationTest[
 ClassicalSimulationCertificateQ[outside, twoSymbols[1/3], "Report"]["FirstMismatch"],
 {3, 2, 1}, TestID -> "the first wrong entry is named"]

VerificationTest[
 AllTrue[{0, 1/7, 1/3, 1/2, 1}, ClassicalSimulationCertificateQ[table[{#, 1 - #}], twoSymbols[#]] &],
 True, TestID -> "one code for a whole family of tables"]

VerificationTest[
 ClassicalSimulationCertificateQ[between, Append[twoSymbols[1/3], "Encoder" -> ConstantArray["a", {2, 3, 2}]]],
 False, TestID -> "a sender that knows the setting is refused"]

VerificationTest[
 ClassicalSimulationCertificateQ[between, Append[twoSymbols[1/3], "Weights" -> {38848, 19424}/58271]],
 False, TestID -> "weights that do not sum to one are refused"]

VerificationTest[
 {FailureQ[ClassicalSimulationBounds[N[between]]], FailureQ[ClassicalSimulationBounds[table[{Pi/4, Pi/4}]]],
  FailureQ[ClassicalSimulationBounds[table[{2, 0}]]]},
 {True, True, True}, TestID -> "rounded, transcendental and impossible chances are refused"]

(* a third answer for "no click", with the chance 1/20 *)
VerificationTest[
 Module[{t = Map[Append[19 #/20, 1/20] &, Map[Append[#, 0] &, between, {2}], {2}], changed},
  changed = ReplacePart[t, {2, 1} -> {1/20, 19/20, 0, 0}];
  {ClassicalSimulationCertificateQ[t, oneSymbolPerRow[t], "Report"]["Checked"],
   ClassicalSimulationCertificateQ[t, oneSymbolPerRow[changed]]}],
 {24, False}, TestID -> "trials without a click are compared too"]

VerificationTest[
 With[{cost = ReplacePart[penalty, {3, 2} -> {0, 0}]},
  {Flatten[cost] . Flatten[between] == Flatten[cost] . Flatten[outside], ClassicalSimulationCertificateQ[between, oneSymbolPerRow[outside]]}],
 {True, False}, TestID -> "an entry without a penalty is compared too"]

VerificationTest[
 With[{code = oneSymbolPerRow[between]},
  {ClassicalSimulationCertificateQ[between, Append[code, "Encoder" -> {{_Integer, 2, 3}}]],
   FailureQ[PrepareMeasureBehavior[Append[code, "Setting" -> 1]]],
   ClassicalSimulationCertificateQ[Most[between], code, "Report"]["Reason"],
   ClassicalSimulationCertificateQ[N[between], code, "Report"]["Reason"]}],
 {False, True, "Shape", "InvalidTarget"}, TestID -> "a pattern, a second signal, a wrong shape and rounded chances"]

(* ---------------- chances from states and measurements ---------------- *)

VerificationTest[
 With[{t = PrepareMeasureBehavior[{{0, 0, 1}, {1, 0, 0}}, {IdentityMatrix[3], IdentityMatrix[3][[{2, 1, 3}]]}]},
  {t[[1, 1]], Total[t[[1, 1, {1, 2}]]], t[[2]], ClassicalSimulationCertificateQ[t, oneSymbolPerRow[t]]}],
 {{0, 0, 1}, 0, {{1, 0, 0}, {0, 1, 0}}, False}, TestID -> "two swapped outputs swap the chances"]

VerificationTest[
 {PrepareMeasureBehavior[{{1, I}/Sqrt[2]}, {{{1, I}, {1, -I}}/Sqrt[2]}],
  FailureQ[PrepareMeasureBehavior[{{0, 2}}, {IdentityMatrix[2]}]],
  FailureQ[PrepareMeasureBehavior[{{0, 1}}, {{{1, 0}, {1, 0}}}]]},
 {{{{1, 0}}}, True, True}, TestID -> "complex states, a wrong length and a repeated direction"]

(* states with large integers and a measurement turned by 30 degrees *)
VerificationTest[
 Module[{rows = {{1, 2, 2}, {2, 1, -2}, {2, -2, 1}}/3, s, b, p},
  s = Normalize /@ {{0, 0, 1}, {3, -5, 7}, {28070831998003, -74736400653059, -60220418533628}};
  b = {Map[RotationMatrix[Pi/6, {0, 0, 1}] . # &, rows]};
  p = PrepareMeasureBehavior[s, b];
  {Dimensions[p], FreeQ[p, _Real], AllTrue[Flatten[p - Table[Abs[Conjugate[v] . x]^2, {x, s}, {y, b}, {v, y}]], RootReduce[#] === 0 &],
   AllTrue[Flatten[p, 1], RootReduce[Total[#]] === 1 &]}],
 {{3, 1, 3}, True, True, True}, TestID -> "every entry is the squared overlap of a state and a direction"]

(* The phase (-1)^(1/4) is a complex number although it contains no I. *)
VerificationTest[
 With[{p = PrepareMeasureBehavior[{{(-1)^(1/4), 1}/Sqrt[2]}, {{{1, 1}, {1, -1}}/Sqrt[2]}]},
  AllTrue[Flatten[p - {{{(2 + Sqrt[2])/4, (2 - Sqrt[2])/4}}}], RootReduce[#] === 0 &]],
 True, TestID -> "a complex phase written as a root"]

(* A state v of integers with the length Sqrt[v.v]. In the basis of the axes the
   chances are the squares of its entries divided by v.v. *)
VerificationTest[
 With[{v = {28070831998003, -74736400653059, -60220418533628}},
  {PrepareMeasureBehavior[{Normalize[v]}, {IdentityMatrix[3]}], PrepareMeasureBehavior[{Expand[Sqrt[v . v] v]/(v . v)}, {IdentityMatrix[3]}]} -
   ConstantArray[{{v^2/(v . v)}}, 2]],
 ConstantArray[0, {2, 1, 1, 3}], TestID -> "a common square root in a state cancels"]

(* chances with one square root, with two different ones in the vectors, and with a nested one *)
VerificationTest[
 Module[{turned, p},
  turned[c_, s_] := {{{c, s}, {-s, c}}};
  p = {PrepareMeasureBehavior[{{1, 0}}, turned[(Sqrt[6] + Sqrt[2])/4, (Sqrt[6] - Sqrt[2])/4]],
    PrepareMeasureBehavior[{{1/Sqrt[3], Sqrt[2/3]}}, turned[1/Sqrt[2], 1/Sqrt[2]]],
    PrepareMeasureBehavior[{{1, 0}}, turned[Cos[Pi/5], Sin[Pi/5]]]};
  RootReduce[Flatten[p] - {(2 + Sqrt[3])/4, (2 - Sqrt[3])/4, 1/2 + Sqrt[2]/3, 1/2 - Sqrt[2]/3, (3 + Sqrt[5])/8, (5 - Sqrt[5])/8}]],
 {0, 0, 0, 0, 0, 0}, TestID -> "chances with square roots are exact"]

VerificationTest[
 FailureQ /@ {PrepareMeasureBehavior[{{1, 1}/Sqrt[3]}, {IdentityMatrix[2]}],
   PrepareMeasureBehavior[{{1, 0}}, {{{1, 0}, {1, 1}/Sqrt[2]}}],
   PrepareMeasureBehavior[{{1, 0}}, {{{1, 1}/Sqrt[2], {1, -1}/Sqrt[3]}}],
   PrepareMeasureBehavior[{{1, 1}/Sqrt[2]}, {{{1, 1}, {1, -1}}/Sqrt[2]}]},
 {True, True, True, False}, TestID -> "directions of a wrong length or not at right angles are refused"]
