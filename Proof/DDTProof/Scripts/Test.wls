base = DirectoryName[DirectoryName[$InputFileName]];
PacletDirectoryLoad[base];
Needs["DDTProof`"];
expectedTests = 19;
testedFiles = Join[{"PacletInfo.wl", "Scripts/Test.wls", "Tests/Package.wlt", "Proof/Proof-EN.md", "Proof/Proof-PL.md"},
  FileNameDrop[#, FileNameDepth[base]] & /@ Join[FileNames["*.wl", FileNameJoin[{base, "Kernel"}]], FileNames["*.m", FileNameJoin[{base, "Kernel"}]],
    FileNames["*.wl", FileNameJoin[{base, "Checks"}]], FileNames["*.json", FileNameJoin[{base, "Data"}]]]];
testedFiles = StringReplace[#, "\\" -> "/"] & /@ testedFiles;
inputs = AssociationMap[FileHash[FileNameJoin[{base, #}], "SHA256", "HexString"] &, Sort[testedFiles]];
tests = TestReport[Get[FileNameJoin[{base,"Tests","Package.wlt"}]]];
(* A test file that does not parse yields no TestReportObject; record that as a failure. *)
results = If[Head[tests] === TestReportObject, Replace[tests["Results"], a_Association :> Values[a]], {}];
If[! ListQ[results], results = {}];
outcomes = ToString[#["Outcome"]] & /@ results;
passed = Length[outcomes] === expectedTests && AllTrue[outcomes, # === "Success" &];
report = <|"Version" -> $Version, "AllTestsPassed" -> passed,
  "TestsExpected" -> expectedTests,
  "TestIDs" -> (ToString[#["TestID"]] & /@ results),
  "TestsSucceeded" -> Count[outcomes,"Success"],
  "TestsFailed" -> expectedTests-Count[outcomes,"Success"],
  "Outcomes" -> outcomes,
  "InputSHA256" -> inputs,
  "CheckedAt" -> DateString[TimeZoneConvert[Now, 0], "ISODateTime"] <> "Z",
  "ResultDetails" -> (ToString[#,InputForm]& /@ results),
  "ReportFailure" -> If[results === {}, ToString[tests, InputForm], ""],
  "Scope" -> "Package behavior and small-graph regression tests; not a universal mathematical proof"|>;
Export[FileNameJoin[{base,"Results","Tests.json"}],report,"RawJSON"];
Print[KeyDrop[report, "ResultDetails"]];
Quit[If[TrueQ[passed],0,1]];
