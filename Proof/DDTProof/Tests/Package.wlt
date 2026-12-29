(* Negative controls: run one stage's actual check file on a temporary copy of the package
   with exactly one injected defect; the named gate must fail. *)
negativeControl[mutate_, stage_] := Module[{dir = CreateDirectory[], copy, context, result},
  copy = FileNameJoin[{dir, "DDTProof"}];
  CopyDirectory[DDTProof`Private`$packageRoot, copy];
  mutate[copy];
  context = "DDTProofNegativeControl" <> StringReplace[CreateUUID[], "-" -> ""] <> "`";
  result = Block[{$Context = context, $ContextPath = {"System`", "DDTProof`"}},
    Get[FileNameJoin[{copy, "Checks", stage <> ".wl"}]]];
  Quiet[DeleteDirectory[dir, DeleteContents -> True]];
  If[AssociationQ[result], result, <|"Checks" -> {}, "AllChecksPassed" -> False|>]];
failedChecks[result_] := Lookup[Select[result["Checks"], ! TrueQ[#["Passed"]] &], "Name"];
editJSON[copy_, file_, edit_] := With[{path = FileNameJoin[{copy, "Data", file}]},
  Export[path, edit[Import[path, "RawJSON"]], "RawJSON"]];
breakQ[copy_] := editJSON[copy, "global-matrices.json",
  Function[m, ReplacePart[m, {"q_free", "dddddddddddd", 1} -> 10^15]]];
breakRate[copy_] := editJSON[copy, "global-policy.json",
  Function[p, ReplacePart[p, {"rates", 1, 1} -> p["rates"][[1, 1]] + 10^19]]];
breakRoot[copy_] := editJSON[copy, "transfer-root.json",
  Function[r, ReplacePart[r, {"center", 1} ->
    ToString[ToExpression[r["center"][[1]], InputForm] + 10^-40, InputForm]]]];
breakOrientation[copy_] := With[{path = FileNameJoin[{copy, "Kernel", "GlobalTile.wl"}]},
  Export[path, StringReplace[Import[path, "Text"],
    "If[TrueQ[swapped], record[[{3, 4, 1, 2}]], record]" -> "record"], "Text"]];
{
TestCreate[VertexCount[DDTProof`DDTChain[{}]], 2, TestID -> "empty-chain-two-seed-vertices"],
TestCreate[EdgeCount[DDTProof`DDTChain[{}]], 1, TestID -> "empty-chain-seed-edge"],
TestCreate[Sort[Sort /@ (List @@@ EdgeList[DDTProof`DDTChain[{"d"}]])],
  {{0,1},{0,2},{1,4},{2,3},{3,4}}, TestID -> "literal-one-pentagon-edges"],
(* D1 with w(0)=t: (U1,V1)=(B0,A0)=(3,2), so the second pentagon is 3-5-6-7-2. *)
TestCreate[Sort[Sort /@ (List @@@ EdgeList[DDTProof`DDTChain[{"t","d"}]])],
  {{0,1},{0,2},{1,4},{2,3},{2,7},{3,4},{3,5},{5,6},{6,7}}, TestID -> "literal-t-orientation-edges"],
TestCreate[And @@ Flatten[Table[
  With[{graph=DDTProof`DDTChain[word]},
    DDTProof`DDTIndependenceNumber[word] === Max[Length /@ Select[Subsets[VertexList[graph]],
      Function[vertices, AllTrue[EdgeList[graph], ! SubsetQ[vertices,List @@ #] &]]]]],
  {n,0,3},{word,Tuples[{"d","t"},n]}]], True, TestID -> "recurrence-versus-independent-subset-enumeration"],
TestCreate[And @@ Flatten[Table[
  DDTProof`DDTIndependenceNumber[word] === Length[First[FindIndependentVertexSet[DDTProof`DDTChain[word]]]],
  {n,0,8},{word,Tuples[{"d","t"},n]}]], True, TestID -> "recurrence-versus-maximum-independent-set-n-le-8"],
TestCreate[FailureQ[DDTProof`DDTChain[{"x"}]], True, TestID -> "invalid-letter-rejected"],
TestCreate[FailureQ[DDTProof`DDTIndependenceNumber[{0}]], True, TestID -> "invalid-encoded-input-rejected"],
TestCreate[FailureQ[DDTProof`VerifyDDTCertificate["Stages" -> {}]], True, TestID -> "empty-verification-does-not-pass"],
TestCreate[Length[DDTProof`DDTTransferSystem[]["Variables"]], 66, TestID -> "transfer-system-size"],
TestCreate[FreeQ[DDTProof`DDTTransferSystem[]["Polynomials"], _Real], True, TestID -> "transfer-input-exact"],
TestCreate[DDTProof`DDTProofInformation[]["FullNativeFormalProofVerified"], False, TestID -> "finite-checks-not-full-formal-claim"],
TestCreate[With[{i=DDTProof`DDTValueInterval[]}, {Head[i], Min[i], Max[i]}],
  {Interval, 69897535903/10^12, 69897535907/10^12}, TestID -> "exact-rational-value-enclosure"],
TestCreate[PositiveSemidefiniteMatrixQ[{{1, 1}, {1, 1}}] && ! PositiveSemidefiniteMatrixQ[DiagonalMatrix[{1, -10^-80}]],
  True, TestID -> "built-in-psd-test-detects-tiny-negative-eigenvalue"],
(* Fresh temporary results directory: the first call must recompute every stage and pass;
   only an explicit UseCache -> True second call may reuse, and only its own records. *)
TestCreate[With[{dir = CreateDirectory[]},
  With[{first = DDTProof`VerifyDDTCertificate["ResultsDirectory" -> dir],
        second = DDTProof`VerifyDDTCertificate["ResultsDirectory" -> dir, "UseCache" -> True]},
    TrueQ[first["CertificateChecksPassed"]] && TrueQ[first["AllStagesRecomputedThisRun"]] &&
    AllTrue[Values[first["Stages"]], TrueQ[#["ManifestMatched"]] &] &&
    TrueQ[second["CertificateChecksPassed"]] && AllTrue[Values[second["Stages"]], TrueQ[#["Reused"]] &]]],
  True, TestID -> "default-run-recomputes-and-explicit-cache-reuses-own-records"],
TestCreate[With[{c = negativeControl[breakQ, "Certificate"], s = negativeControl[breakQ, "Structure"]},
    ! TrueQ[c["AllChecksPassed"]] && failedChecks[c] === {"All 4087 regular Q blocks have positive leading minors"} &&
    Complement[{"All nine EN exposition tables equal the actual portable native input data",
      "All nine PL exposition tables equal the actual portable native input data"}, failedChecks[s]] === {}],
  True, TestID -> "negative-control-broken-Q-entry-fails-positivity-and-table-checks"],
TestCreate[With[{c = negativeControl[breakRate, "Certificate"]},
    ! TrueQ[c["AllChecksPassed"]] && MemberQ[failedChecks[c], "Every one of 24576 chosen moves is legal and satisfies its rate bound"]],
  True, TestID -> "negative-control-raised-rate-fails-policy-inequality"],
TestCreate[With[{c = negativeControl[breakRoot, "Root"]},
    ! TrueQ[c["AllChecksPassed"]] && MemberQ[failedChecks[c], "Root residual budget"]],
  True, TestID -> "negative-control-shifted-root-centre-fails-residual-budget"],
TestCreate[With[{s = negativeControl[breakOrientation, "Structure"]},
    failedChecks[s] === {"All 8192 memory edges: shared-vertex diagonal and handle masses of consecutive tiles sum to one in the orientation of the literal graph"}],
  True, TestID -> "negative-control-removed-orientation-swap-fails-edge-mass-check"]
}
