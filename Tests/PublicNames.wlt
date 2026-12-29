If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* The public names of the package: nine functions, and RuleLab in a context of its own.
   The list below is written by hand. The kernel, PacletInfo.wl and the folder of the
   reference pages have to agree with it. *)

nine = Sort[{
    "PentagonRingGraph", "ExclusivityBounds", "GluingAdvantage", "QutritRealization",
    "PrepareMeasureBehavior", "ClassicalSimulationBounds", "ClassicalSimulationCertificateQ", "SmallestAlphabet", "GluedGraph"}];
packageFolder = DirectoryName[FindFile["HubertKolcz`BlackBoxPhysics`"], 2];
shortNames[context_] := Sort[Last[StringSplit[#, "`"]] & /@ Names[context <> "*"]];

VerificationTest[{Length[nine], shortNames["HubertKolcz`BlackBoxPhysics`"]}, {9, nine},
 TestID -> "the package has exactly the nine public functions"]

VerificationTest[
 Needs["HubertKolcz`BlackBoxPhysics`RuleLab`"];
 {shortNames["HubertKolcz`BlackBoxPhysics`RuleLab`"], shortNames["HubertKolcz`BlackBoxPhysics`"]},
 {{"RuleLab"}, nine}, TestID -> "RuleLab is the only name of its context and adds none to the package"]

VerificationTest[
 Module[{kernel = SelectFirst[PacletObject[File[packageFolder]]["Extensions"], First[#] === "Kernel" &]},
  Sort[Lookup[Cases[kernel, _Rule], "Symbols"]]],
 Sort[Append[("HubertKolcz`BlackBoxPhysics`" <> # &) /@ nine, "HubertKolcz`BlackBoxPhysics`RuleLab`RuleLab"]],
 TestID -> "PacletInfo.wl names the same functions"]

VerificationTest[
 Select[nine, Function[n, With[{u = ToExpression["HubertKolcz`BlackBoxPhysics`" <> n <> "::usage"]},
    ! (StringQ[u] && StringStartsQ[u, n <> "["])]]],
 {}, TestID -> "every function has a usage message that begins with its name"]

VerificationTest[
 Complement[FileBaseName /@ FileNames["*.nb", FileNameJoin[{packageFolder, "Documentation", "English", "ReferencePages", "Symbols"}]], {"RuleLab"}],
 nine, TestID -> "every function has a reference page, and no page is left over"]
