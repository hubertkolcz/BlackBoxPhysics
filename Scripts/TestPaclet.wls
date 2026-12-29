#!/usr/bin/env wolframscript
(* Test a paclet archive.

     wolframscript -file Scripts/TestPaclet.wls [archive]

   Without an argument the script takes the archive that Scripts/BuildPaclet.wls wrote
   into build/ for the version in BlackBoxPhysics/PacletInfo.wl.

   The archive is unpacked into a new temporary folder and loaded from there. It is not
   installed. PacletInstall would write into the user folder of the kernel, which is fixed
   when a kernel starts, and could replace a version that you use. Unpacking tests the
   same files and leaves your installation alone. The tests are copied beside the unpacked
   package, so that nothing is read from the folder BlackBoxPhysics of this clone. The
   script stops if the package is loaded from any other place.

   It runs all files Tests/*.wlt, then every calculation of RuleLab with its time, then
   every slide. It prints a table and writes build/test-report.json. The exit code is 0
   only if everything passed. The calculation Survey solves 297 semidefinite programs and
   takes most of the time. One test in BuiltIns.wlt reads GraphData, which may need the
   internet the first time. *)

root = ParentDirectory[DirectoryName[ExpandFileName[$InputFileName]]];
build = FileNameJoin[{root, "build"}];
context = "HubertKolcz`BlackBoxPhysics`";
temporary = CreateDirectory[];

finish[code_Integer] := (SetDirectory[root]; Quiet[DeleteDirectory[temporary, DeleteContents -> True]]; Exit[code]);
stop[reason_String] := (Print["Not tested: ", reason]; finish[1]);

(* ---------------- the archive ---------------- *)

archive = If[Length[$ScriptCommandLine] > 1,
   ExpandFileName[$ScriptCommandLine[[2]]],
   FileNameJoin[{build, "HubertKolcz__BlackBoxPhysics-" <> PacletObject[File[FileNameJoin[{root, "BlackBoxPhysics"}]]]["Version"] <> ".paclet"}]];
If[! FileExistsQ[archive], stop["there is no archive " <> archive <> ". Run Scripts/BuildPaclet.wls first."]];

(* The archive holds one folder. Give it the name that it has in the repository. *)
ExtractArchive[archive, FileNameJoin[{temporary, "unpacked"}], CreateIntermediateDirectories -> True];
folders = Select[FileNames[All, FileNameJoin[{temporary, "unpacked"}]], DirectoryQ];
If[Length[folders] =!= 1, stop["the archive does not hold exactly one folder."]];
package = FileNameJoin[{temporary, "BlackBoxPhysics"}];
RenameDirectory[First[folders], package];
CopyDirectory[FileNameJoin[{root, "Tests"}], FileNameJoin[{temporary, "Tests"}]];
SetDirectory[temporary];

PacletDirectoryLoad[package];
insideQ[file_] := StringQ[file] && StringStartsQ[ExpandFileName[file], package <> $PathnameSeparator, IgnoreCase -> True];
If[! insideQ[FindFile[context]], stop["another version of the package comes first on this computer. Remove it or test in a clean installation."]];
loaded = Check[Needs["HubertKolcz`BlackBoxPhysics`"]; True, False];
If[! loaded, stop["the package gives a message when it is loaded."]];

Print["Archive: ", FileNameTake[archive]];
Print["SHA-256: ", FileHash[archive, "SHA256", All, "HexString"]];
Print["Wolfram Language ", $Version];

(* ---------------- the test files ---------------- *)

row[cells_List, widths_List] := StringRiffle[MapThread[
    If[#2 > 0, StringPadRight[ToString[#1], #2], StringPadLeft[ToString[#1], -#2]] &, {cells, widths}], "  "];
seconds[t_] := NumberForm[N[t], {8, 1}];

(* Each file gets a context of its own, so that its helper functions meet no others. A file
   that breaks off early has fewer results than tests, which counts as a failure. *)
runFile[file_String] := Module[{name = FileBaseName[file], report, results, failures, written, time},
   {time, report} = AbsoluteTiming[Block[{$Context = "Tests`" <> name <> "`", $ContextPath = {context, "System`"}}, TestReport[file]]];
   results = If[Head[report] === TestReportObject, Values[report["TestResults"]], {}];
   failures = Select[results, #["Outcome"] =!= "Success" &];
   written = StringCount[Import[file, "Text"], StartOfLine ~~ "VerificationTest["];
   <|"File" -> name, "Passed" -> Length[results] - Length[failures], "Failed" -> Length[failures],
     "Seconds" -> N[Round[10 time]/10], "OK" -> (results =!= {} && failures === {} && Length[results] >= written),
     "Failures" -> (ToString[#["TestID"]] & /@ failures), "NotRun" -> Max[0, written - Length[results]]|>];

files = FileNames["*.wlt", FileNameJoin[{temporary, "Tests"}]];
tests = {};
widths = {18, -7, -7, -9};
Print[]; Print[row[{"Test file", "Passed", "Failed", "Seconds"}, widths]];
Do[
  AppendTo[tests, runFile[file]];
  With[{t = Last[tests]},
   Print[row[{t["File"], t["Passed"], t["Failed"], seconds[t["Seconds"]]}, widths]];
   Scan[Print["    failed: ", #] &, t["Failures"]];
   If[t["NotRun"] > 0, Print["    not run: ", t["NotRun"]]]],
  {file, files}];

(* ---------------- the slides ---------------- *)

(* RuleLab keeps a result for the session. So every calculation is timed once by its name,
   and the slides then only pick their numbers. *)
calculations = {};
slides = {};
labFile = FindFile[context <> "RuleLab`"];
lab = If[! insideQ[labFile], "the archive has no RuleLab.",
   If[Check[Needs["HubertKolcz`BlackBoxPhysics`RuleLab`"]; True, False], None, "RuleLab gives a message when it is loaded."]];
ruleLab = Symbol[context <> "RuleLab`RuleLab"];
list = If[lab === None, ruleLab[], $Failed];
If[lab === None && ! AssociationQ[list], lab = "RuleLab[] gives no list of the slides."];

reason[result_] := Which[
   FailureQ[result], ToString[result["Tag"]],
   ! AssociationQ[result], "no result",
   True, "a check failed"];

If[lab === None,
  Print[]; Print[row[{"Calculation", "Result", "Seconds"}, {18, 16, -9}]];
  Do[
   Module[{time, result, ok},
    {time, result} = AbsoluteTiming[ruleLab[name]];
    ok = AssociationQ[result];
    AppendTo[calculations, <|"Name" -> name, "OK" -> ok, "Seconds" -> N[Round[10 time]/10]|>];
    Print[row[{name, If[ok, "calculated", reason[result]], seconds[time]}, {18, 16, -9}]]],
   {name, Keys[list["Calculations"]]}];

  (* A slide passes if all checks of its calculations pass. *)
  Do[
   With[{result = ruleLab[n]},
    AppendTo[slides, <|"Slide" -> n, "OK" -> TrueQ[AssociationQ[result] && result["OK"]],
      "Result" -> If[TrueQ[AssociationQ[result] && result["OK"]], "all checks passed", reason[result]]|>]],
   {n, list["Slides"]}];
  Print[]; Print["Slides with numbers: ", Length[list["Slides"]], ", of them all checks passed: ",
   Count[slides, KeyValuePattern[{"OK" -> True, "Result" -> "all checks passed"}]]];
  Scan[If[! #["OK"], Print["    slide ", #["Slide"], ": ", #["Result"]]] &, slides],
  Print[]; Print["Slides not tested: ", lab]];

(* ---------------- the report ---------------- *)

ok = tests =!= {} && AllTrue[tests, #["OK"] &] && lab === None &&
   calculations =!= {} && AllTrue[calculations, #["OK"] &] && slides =!= {} && AllTrue[slides, #["OK"] &];
report = <|
   "Schema" -> "BlackBoxPhysics.TestReport.v1",
   "OK" -> ok,
   "Archive" -> <|"Name" -> FileNameTake[archive], "Bytes" -> FileByteCount[archive], "SHA256" -> FileHash[archive, "SHA256", All, "HexString"]|>,
   "WolframLanguage" -> $Version,
   "TestsPassed" -> Total[Lookup[tests, "Passed", 0]],
   "TestsFailed" -> Total[Lookup[tests, "Failed", 0]] + Total[Lookup[tests, "NotRun", 0]],
   "Tests" -> tests, "Calculations" -> calculations, "Slides" -> slides|>;
If[! DirectoryQ[build], CreateDirectory[build]];
Export[FileNameJoin[{build, "test-report.json"}], report, "RawJSON"];

Print[]; Print["Tests: ", report["TestsPassed"], " passed, ", report["TestsFailed"], " failed."];
Print[If[ok, "Everything passed.", "Something failed."], " Report: build/test-report.json"];
finish[If[ok, 0, 1]]
