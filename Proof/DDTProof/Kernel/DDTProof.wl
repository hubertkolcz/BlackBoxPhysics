(* Exact certificate checks for the ddt theorem on open pentagon chains.
   Generic real-analysis and induction arguments are supplied in Proof/.
   Passing finite checks is never labelled a complete WL formal proof. *)
BeginPackage["DDTProof`"];
DDTChain::usage = "DDTChain[letters] constructs the seeded open pentagon chain, one pentagon per letter d or t. The final letter only fixes its outgoing orientation.";
DDTIndependenceNumber::usage = "DDTIndependenceNumber[letters] computes the exact independence number by the three-state recurrence derived from the four new-edge constraints (A22) of each pentagon; agreement with the literal graph is L4 and is regression-tested.";
DDTTransferSystem::usage = "DDTTransferSystem[] returns the exact 66-variable polynomial system and transfer matrices.";
DDTValueInterval::usage = "DDTValueInterval[] returns the exact rational enclosure stated in the proof. VerifyDDTCertificate[] checks its certificate.";
VerifyDDTCertificate::usage = "VerifyDDTCertificate[] recomputes all native exact certificate, identification and symbolic checks and writes per-stage records to \"ResultsDirectory\". \"UseCache\" -> True instead trusts matching successful records already in that directory. It does not claim full native formalization of the analytic/inductive proof.";
DDTProofFiles::usage = "DDTProofFiles[] returns paths to the complete standalone PL/EN mathematical proofs and the evidence-scope document.";
DDTProofInformation::usage = "DDTProofInformation[] reports the mathematical scope and computational trust boundary.";
Begin["`Private`"];
$packageRoot = DirectoryName[DirectoryName[$InputFileName]];
$nativeFormalObligations = {
  "Interpreted native proof of contraction, completeness and the isolated root's existence and uniqueness",
  "Interpreted arbitrary-dimension PSD, theta and positive-definite-block completion arguments",
  "Interpreted induction linking the literal graphs and all finite certificate paths for every length",
  "Native composition of these universal arguments into the all-word theorem and attainment"
};
validLettersQ[letters_] := ListQ[letters] && AllTrue[letters, MemberQ[{"d", "t"}, #] &];
DDTChain[letters_?validLettersQ] := Module[{u = 0, v = 1, a, b, x, edges = {{0, 1}}, k},
  Do[{a, b, x} = 3 k + {2, 3, 4};
    edges = Join[edges, {{u, a}, {a, b}, {b, x}, {x, v}}];
    {u, v} = If[letters[[k + 1]] === "d", {a, b}, {b, a}],
    {k, 0, Length[letters] - 1}];
  Graph[Range[0, 3 Length[letters] + 1], UndirectedEdge @@@ edges]
];
DDTChain[___] := Failure["InvalidWord", <|"MessageTemplate" -> "Supply a list containing only the strings d and t."|>];
allowedMoveQ[state_, {a_, b_, x_}] := ! (state == 1 && a == 1) &&
  ! (a == 1 && b == 1) && ! (b == 1 && x == 1) && ! (x == 1 && state == 2);
outState[letter_, {a_, b_, x_}] := If[letter === "d", a + 2 b, b + 2 a];
transitionMatrix[letter_] := Table[
  With[{moves = Select[Tuples[{0, 1}, 3], allowedMoveQ[state, #] && outState[letter, #] == target &]},
    If[moves === {}, -Infinity, Max[Total /@ moves]]], {state, 0, 2}, {target, 0, 2}];
DDTIndependenceNumber[letters_?validLettersQ] := Module[{values = {0, 1, 1}, matrix},
  Do[matrix = transitionMatrix[letter];
    values = Table[Max[values + matrix[[All, target]]], {target, 3}], {letter, letters}];
  Max[values]
];
DDTIndependenceNumber[___] := Failure["InvalidWord", <|"MessageTemplate" -> "Supply a list containing only the strings d and t."|>];
DDTTransferSystem[] := Get[FileNameJoin[{$packageRoot, "Kernel", "TransferSystem.wl"}]];
DDTValueInterval[] := Interval[{69897535903/10^12, 69897535907/10^12}];
DDTProofFiles[] := AssociationMap[FileNameJoin[{$packageRoot, "Proof", #}] &,
  {"Proof-EN.html", "Proof-PL.html", "Proof-EN.md", "Proof-PL.md", "NativeScope.md"}];
DDTProofInformation[] := <|
  "Scope" -> "Seeded open pentagon chains, real trace-one Lovasz theta, normalization per pentagon",
  "Statement" -> "There is a finite C>=0 independent of w,n with theta(G_n(w))-alpha(G_n(w))<=n*g+C. The resulting epsilon threshold is uniform over all words. The gap density of (ddt)^infinity tends to g.",
  "ValueEnclosure" -> DDTValueInterval[],
  "MathematicalProof" -> "Standalone PL/EN mathematical argument (Proof/) whose finite certificate parts are checked natively here; see Proof/NativeScope.md for the evidence map",
  "ReviewStatus" -> "No person outside the project has reviewed the proof; reviews so far were made by AI tools",
  "TrustBoundary" -> {"Wolfram Language exact arithmetic and the built-ins Det, Norm, CoefficientArrays, Resolve, Limit, FullSimplify, Expand, Import[RawJSON] and ToExpression",
    "Correspondence of the WL encodings and stated constants with D1-D8 of the proof, established by reading",
    "Records reused with \"UseCache\" -> True are trusted files, not recomputations"},
  "FullNativeFormalProofVerified" -> False,
  "OpenNativeFormalObligations" -> $nativeFormalObligations,
  "ExternalProofDependencies" -> {},
  "NotClaimed" -> {"Uniqueness of the maximizing word", "Closed rings", "Physical device certification", "A full Wolfram ProofObject for the global theorem"}
|>;
Options[VerifyDDTCertificate] = {"UseCache" -> False, "Stages" -> All, "ResultsDirectory" -> Automatic};
(* Expected checks of every stage, in order, with their evidence kind:
   certificate = exact finite data or certificate inequality; identification = encoding
   versus literal objects of the proof; scalar-lemma = generic real algebra, limit or
   induction-step identity on a few symbols; construction = true by construction or
   constant budget arithmetic (sanity only). A stage passes only with exactly these checks. *)
$stageManifest = <|
  "Root" -> {
    "66 equations and 66 variables" -> "construction",
    "Exact primal-dual objective contact identity" -> "certificate",
    "Exact rational input only with the full stated dimensions" -> "certificate",
    "Stated root-ball radius in the data equals 1/10^30" -> "certificate",
    "Root residual budget" -> "certificate",
    "Preconditioner norm budget" -> "certificate",
    "Inverse residual budget" -> "certificate",
    "Every defining polynomial has degree at most two" -> "certificate",
    "Quadratic bilinear budget" -> "certificate",
    "Contraction and self-map scalar budgets" -> "construction",
    "Native symbolic telescoping" -> "scalar-lemma",
    "Exact quantified epsilon-bound algebra" -> "scalar-lemma",
    "Vanishing boundary term" -> "scalar-lemma"},
  "Certificate" -> {
    "Complete, uniquely keyed integer matrix tables" -> "certificate",
    "Exact dimensions and integer entries" -> "certificate",
    "Exhaustive classification of the six exceptional Q nodes" -> "identification",
    "All rational and safe-centre matrices are exactly symmetric" -> "construction",
    "All 4087 regular Q blocks have positive leading minors" -> "certificate",
    "All 4093 regular R blocks have positive leading minors" -> "certificate",
    "All six shifted safe Q centres have positive leading minors" -> "certificate",
    "Anchor perturbation fits strictly inside the safe-centre margin" -> "construction",
    "Complete exact policy tables and declared parameter box" -> "certificate",
    "Every one of 24576 chosen moves is legal and satisfies its rate bound" -> "certificate",
    "Three cycle rates sum exactly to four" -> "certificate",
    "Every cycle affine gap vanishes under T=D0+D1+D2" -> "certificate",
    "All 8189 noncycle edges have exact slack at least 1/200000" -> "certificate"},
  "Transfer" -> {
    "Exact 66-coordinate input and factor-centre magnitude bound" -> "certificate",
    "All six Gram quadratic forms equal explicit sums of squares" -> "construction",
    "Real sums of squares are nonnegative" -> "scalar-lemma",
    "All twelve shifted three-by-three charts have positive leading minors" -> "certificate",
    "All slack entries are affine with coefficient norm at most one" -> "certificate",
    "Chart perturbation is strictly smaller than its verified margin" -> "construction",
    "All nine pivot coordinates are positive throughout the root box" -> "certificate",
    "Two-column pivot determinants have their claimed exact factorization" -> "construction",
    "Symmetry supplies the missing stationarity equation" -> "identification",
    "S and W have the identical common V,B,P block" -> "identification",
    "Outgoing charts match the next incoming charts with the d,d,t orientation" -> "identification",
    "All five actual pentagon edges have zero primal entries" -> "construction",
    "All fifteen centre anchors lie within 1/10^12 of the stated rationals" -> "certificate",
    "Product perturbation identity and its scalar budget" -> "scalar-lemma",
    "Each anchor is a homogeneous quadratic with at most three unit-coefficient products" -> "certificate",
    "Root-box anchor perturbation fits inside the 2/10^12 enclosure" -> "construction",
    "Anchor apices imply the exact global-value enclosure" -> "certificate"},
  "Structure" -> {
    "Package transition matrices (from the four new-edge constraints (A22)) equal the D5 matrices" -> "identification",
    "Every allowed ddt move satisfies the periodic upper potential bound" -> "certificate",
    "The periodic lower path closes with gains 2,1,1 and equality at every step" -> "certificate",
    "Uniform state-potential bounds and seed cardinality budget" -> "construction",
    "Generic global tile has exactly the required diagonal and handle masses" -> "identification",
    "All five local nonedge entries vanish and apex has the claimed value" -> "identification",
    "All memory edges identify the shared interface and the next letter" -> "identification",
    "Seed memories have interface zero and the correct current letter" -> "construction",
    "Cycle transfer masses equal global-interface masses modulo the literal root equations" -> "identification",
    "Cycle support identities are exactly defining constraints" -> "construction",
    "All 8192 memory edges: shared-vertex diagonal and handle masses of consecutive tiles sum to one in the orientation of the literal graph" -> "identification",
    "All phase apex enclosures imply the policy parameter box" -> "certificate",
    "Universal scalar perturbation estimate used in the row-sum proof" -> "scalar-lemma",
    "Universal augmented-primal scalar inequality" -> "scalar-lemma",
    "Scalar identity used in the positive-apex Schur-complement step" -> "scalar-lemma",
    "Interval affine upper-bound rule for either coefficient sign" -> "scalar-lemma",
    "Combining the two local inequalities eliminates the intermediate rate" -> "scalar-lemma",
    "Telescoping increment induction step and base" -> "scalar-lemma",
    "Universal word-independent epsilon algebra" -> "scalar-lemma",
    "Periodic sums have mean one third of their total in every residue class" -> "scalar-lemma",
    "Independence upper and lower bounds have the same limit" -> "scalar-lemma",
    "Difference of the periodic means is the stated gap" -> "construction",
    "Portable data consist of exactly 110918 integers in the nine printed-table conventions" -> "certificate",
    "All nine EN exposition tables equal the actual portable native input data" -> "identification",
    "All nine PL exposition tables equal the actual portable native input data" -> "identification"}
|>;
stageFiles[stage_] := Join[{"Checks/" <> stage <> ".wl", "Kernel/DDTProof.wl"},
  Switch[stage,
    "Root", {"Kernel/TransferSystem.wl", "Data/transfer-root.json"},
    "Transfer", {"Kernel/TransferSystem.wl", "Kernel/Anchors.wl", "Data/transfer-root.json"},
    "Certificate", {"Kernel/GlobalTile.wl", "Kernel/Anchors.wl", "Data/global-matrices.json", "Data/global-policy.json"},
    "Structure", {"Kernel/TransferSystem.wl", "Kernel/GlobalTile.wl", "Kernel/Anchors.wl", "Data/transfer-root.json", "Data/global-matrices.json", "Data/global-policy.json", "Proof/Proof-EN.md", "Proof/Proof-PL.md"}, _, {}]];
fingerprints[files_] := AssociationMap[FileHash[FileNameJoin[{$packageRoot, #}], "SHA256", "HexString"] &, files];
utcNow[] := DateString[TimeZoneConvert[Now, 0], "ISODateTime"] <> "Z";
runStage[stage_, useCache_, directory_] := Module[{inputs, cachePath, cached, context, result, elapsed, record, expected, names, manifestMatched},
  inputs = fingerprints[stageFiles[stage]];
  cachePath = FileNameJoin[{directory, stage <> ".json"}];
  If[TrueQ[useCache] && FileExistsQ[cachePath],
    cached = Quiet[Check[Import[cachePath, "RawJSON"], $Failed]];
    If[AssociationQ[cached] && Lookup[cached, "Version", ""] === $Version &&
       Lookup[cached, "InputSHA256", <||>] === inputs && TrueQ[Lookup[cached, "ManifestMatched", False]] &&
       TrueQ[Lookup[cached, "AllChecksPassed", False]],
      Return[Append[cached, "Reused" -> True]]]];
  context = "DDTProof`Run" <> StringReplace[CreateUUID[], "-" -> ""] <> "`";
  {elapsed, result} = AbsoluteTiming[Block[{$Context = context, $ContextPath = {"System`", "DDTProof`"}},
    CheckAbort[Get[FileNameJoin[{$packageRoot, "Checks", stage <> ".wl"}]], $Aborted]]];
  If[! AssociationQ[result] || ! ListQ[Lookup[result, "Checks", None]],
    result = <|"Checks" -> {}, "Failure" -> ToString[result, InputForm]|>];
  expected = $stageManifest[stage];
  names = Lookup[#, "Name", Missing[]] & /@ result["Checks"];
  manifestMatched = names === Keys[expected];
  result["Checks"] = Append[#, "Kind" -> Lookup[expected, Lookup[#, "Name", ""], "unlisted"]] & /@ result["Checks"];
  record = Join[result, <|"ExpectedChecks" -> Length[expected], "ManifestMatched" -> manifestMatched,
    "AllChecksPassed" -> (manifestMatched && AllTrue[result["Checks"], TrueQ[#["Passed"]] &]),
    "KindCounts" -> Counts[Lookup[result["Checks"], "Kind"]], "ExpectedKindCounts" -> Counts[Values[expected]],
    "Stage" -> stage, "Version" -> $Version, "SystemID" -> $SystemID,
    "InputSHA256" -> inputs, "Seconds" -> elapsed, "Reused" -> False, "CheckedAt" -> utcNow[]|>];
  If[! DirectoryQ[directory], CreateDirectory[directory, CreateIntermediateDirectories -> True]];
  Export[cachePath, record, "RawJSON"];
  Remove[Evaluate[context <> "*"]];
  record
];
VerifyDDTCertificate[OptionsPattern[]] := Module[{stages, results, passed, report, directory},
  stages = Replace[OptionValue["Stages"], All -> {"Root", "Certificate", "Transfer", "Structure"}];
  If[! ListQ[stages] || stages === {} || ! DuplicateFreeQ[stages] ||
    ! AllTrue[stages, MemberQ[{"Root", "Certificate", "Transfer", "Structure"}, #] &],
    Return[Failure["InvalidStages", <|"MessageTemplate" -> "Invalid or repeated verification stage."|>]]];
  directory = Replace[OptionValue["ResultsDirectory"], Automatic -> FileNameJoin[{$packageRoot, "Results"}]];
  If[! StringQ[directory], Return[Failure["InvalidResultsDirectory", <|"MessageTemplate" -> "ResultsDirectory must be a directory path."|>]]];
  results = AssociationMap[runStage[#, OptionValue["UseCache"], directory] &, stages];
  passed = AllTrue[Values[results], TrueQ[Lookup[#, "AllChecksPassed", False]] &];
  report = <|"PackageVersion" -> "0.2.1", "Version" -> $Version,
    "CertificateChecksPassed" -> (passed && Sort[stages] === Sort[{"Root", "Certificate", "Transfer", "Structure"}]),
    "RequestedChecksPassed" -> passed,
    "AllStagesRecomputedThisRun" -> AllTrue[Values[results], ! TrueQ[#["Reused"]] &],
    "CheckCounts" -> Merge[Lookup[Values[results], "KindCounts", <||>], Total],
    "Stages" -> results,
    "FullNativeFormalProofVerified" -> False,
    "OpenNativeFormalObligations" -> $nativeFormalObligations,
    "TrustScope" -> "Exact WL computations plus separately supplied analytic and inductive mathematical arguments. Finite success does not certify the complete theorem as a native proof object. Reused stage records are trusted files, not recomputations."|>;
  Export[FileNameJoin[{directory, "Verification.json"}], report, "RawJSON"];
  report
];
End[];
EndPackage[];
