#!/usr/bin/env wolframscript
(* Build the paclet archive.

     wolframscript -file Scripts/BuildPaclet.wls

   The folder BlackBoxPhysics is copied to a temporary folder without system files
   such as .DS_Store, and the copy is packed into build/ with CreatePacletArchive.
   PacletBuild is not used, because it is made for unfinished documentation pages.
   The pages in this repository are finished: Scripts/BuildDocumentation.wls writes them.

   Then the archive is unpacked again. It must hold exactly the files of the folder,
   with the same contents. The script prints the path, the size and the SHA-256 of the
   archive. It ends with exit code 0 if everything agrees and with 1 otherwise. *)

root = ParentDirectory[DirectoryName[ExpandFileName[$InputFileName]]];
source = FileNameJoin[{root, "BlackBoxPhysics"}];
build = FileNameJoin[{root, "build"}];

(* the files of a folder: name with forward slashes -> SHA-256 of the contents *)
fileHashes[folder_] := KeySort[Association[
    (StringRiffle[FileNameSplit[FileNameDrop[#, FileNameDepth[folder]]], "/"] -> FileHash[#, "SHA256", All, "HexString"]) & /@
     Select[FileNames[All, folder, Infinity], FileType[#] === File &]]];

(* files that systems and editors leave behind; .gitignore names the same ones *)
leftoverQ[name_String] := With[{last = Last[StringSplit[name, "/"]]},
   StringStartsQ[last, "."] || StringEndsQ[last, "~" | ".mx"] || last === "Thumbs.db"];

stop[reason_String] := (Print["Not built: ", reason]; Exit[1]);

info = Quiet[PacletObject[File[source]]];
If[Head[info] =!= PacletObject, stop["BlackBoxPhysics/PacletInfo.wl does not describe a paclet."]];

wanted = KeySelect[fileHashes[source], ! leftoverQ[#] &];
temporary = CreateDirectory[];
copy = FileNameJoin[{temporary, "BlackBoxPhysics"}];
Do[
  With[{target = FileNameJoin[Prepend[StringSplit[name, "/"], copy]]},
   If[! DirectoryQ[DirectoryName[target]], CreateDirectory[DirectoryName[target]]];
   CopyFile[FileNameJoin[Prepend[StringSplit[name, "/"], source]], target]],
  {name, Keys[wanted]}];

If[! DirectoryQ[build], CreateDirectory[build]];
archive = CreatePacletArchive[copy, build];
If[! StringQ[archive] || ! FileExistsQ[archive], stop["CreatePacletArchive gave no archive."]];

(* the archive holds one folder with the name and the version of the paclet *)
unpacked = FileNameJoin[{temporary, "unpacked"}];
CreateDirectory[unpacked];
ExtractArchive[archive, unpacked];
folders = Select[FileNames[All, unpacked], DirectoryQ];
packed = If[Length[folders] === 1, fileHashes[First[folders]], <||>];
DeleteDirectory[temporary, DeleteContents -> True];

missing = Complement[Keys[wanted], Keys[packed]];
added = Complement[Keys[packed], Keys[wanted]];
changed = Select[Intersection[Keys[wanted], Keys[packed]], wanted[#] =!= packed[#] &];

Print["Paclet:  ", info["Name"], " ", info["Version"]];
Print["Archive: ", archive];
Print["Size:    ", FileByteCount[archive], " bytes, ", Length[packed], " files"];
Print["SHA-256: ", FileHash[archive, "SHA256", All, "HexString"]];
Scan[Print["Missing in the archive: ", #] &, missing];
Scan[Print["Only in the archive: ", #] &, added];
Scan[Print["Changed in the archive: ", #] &, changed];

ok = Length[wanted] > 0 && missing === {} && added === {} && changed === {};
Print[If[ok, "The archive holds exactly the files of the folder.", "The archive differs from the folder."]];
Exit[If[ok, 0, 1]]
