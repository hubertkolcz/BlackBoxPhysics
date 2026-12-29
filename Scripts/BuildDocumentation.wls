#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Writes the documentation from its sources.

     wolframscript -file Scripts/BuildDocumentation.wls

   Sources
     Scripts/Documentation/Functions.wl    one entry for every public function
     Scripts/Documentation/Guide.md        text of docs/Guide.md, without outputs
     Scripts/Documentation/MainResult.md   text of docs/MainResult.md, without outputs
     Scripts/Documentation/Joins.wl        the drawing docs/joins.png
     the usage messages and options of the package
   Results
     docs/Functions.md, docs/Guide.md, docs/MainResult.md, docs/joins.png, docs/images
     BlackBoxPhysics/Documentation/English
     build/documentation.json              what was evaluated, and "ok"

   Every example is evaluated here, in one fresh kernel. No output is typed by hand.
   The script needs a notebook front end, because the pages of the Documentation
   Center are made by PacletDocumentationBuild of the Wolfram Language. It takes
   some minutes. *)

started = AbsoluteTime[];
root = ParentDirectory[DirectoryName[ExpandFileName[$InputFileName]]];
paclet = FileNameJoin[{root, "BlackBoxPhysics"}];
sources = FileNameJoin[{root, "Scripts", "Documentation"}];
docs = FileNameJoin[{root, "docs"}];
images = FileNameJoin[{docs, "images"}];
build = FileNameJoin[{root, "build"}];

name = "HubertKolcz/BlackBoxPhysics";
main = "HubertKolcz`BlackBoxPhysics`";
lab = main <> "RuleLab`";
guide = "BlackBoxPhysics";
address = "https://github.com/hubertkolcz/BlackBoxPhysics";

(* Problems are collected, so that one run shows all of them. *)
problems = {};
problem[text_] := (AppendTo[problems, text]; Print["PROBLEM  ", text]);

makeEmpty[folder_] := (If[DirectoryQ[folder], DeleteDirectory[folder, DeleteContents -> True]];
  CreateDirectory[folder, CreateIntermediateDirectories -> True]);
writeText[file_, text_] := With[{stream = OpenWrite[file, BinaryFormat -> True]},
  BinaryWrite[stream, StringToByteArray[StringReplace[text, "\r\n" -> "\n"], "UTF-8"]]; Close[stream]];
readText[file_] := StringReplace[ByteArrayToString[ReadByteArray[file], "UTF-8"], "\r\n" -> "\n"];

Needs["PacletTools`"];
Off[General::stop];
PacletDirectoryLoad[paclet];
If[FailureQ[Check[Needs[main]; Needs[lab], $Failed]], problem["The package gave a message while loading."]];

entries = Get[FileNameJoin[{sources, "Functions.wl"}]];
publicNames = Join[Names[main <> "*"], Names[lab <> "*"]];
publicNames = Last[StringSplit[#, "`"]] & /@ publicNames;
If[Sort[Keys[entries]] =!= Sort[publicNames],
  problem["Functions.wl and the package have different functions: " <>
    StringRiffle[SymmetricDifference[Keys[entries], publicNames], ", "]]];
symbolOf[f_] := Symbol[If[f === "RuleLab", lab, main] <> f];
usageOf[f_] := With[{s = symbolOf[f]}, s::usage];
groups = DeleteDuplicates[Values[entries][[All, "Group"]]];


(* ---------------------------------------------------------------- examples *)

(* Evaluate input text as a notebook would: a context of its own for every page, so that
   the names of one page do not meet those of another. The result keeps the output, its
   boxes and the texts of all messages. *)
inPage[page_, body_] := Block[
  {$Context = "Documentation`" <> page <> "`", $ContextPath = {lab, main, "System`"}}, body];
SetAttributes[inPage, HoldRest];

evaluate[page_, input_String] := inPage[page, Module[{data, seconds, result},
  {seconds, data} = AbsoluteTiming[EvaluationData[ToExpression[input, InputForm]]];
  result = data["Result"];
  <|"Input" -> input, "Result" -> result, "Messages" -> Map[messageText, data["MessagesText"]],
    "Text" -> If[result === Null, "", plain[result]],
    "Boxes" -> If[result === Null, None, ToBoxes[result, StandardForm]],
    "Seconds" -> seconds|>]];
messageText[text_] := StringTrim[StringReplace[ToString[text], {" : " -> ": ", Whitespace -> " "}]];

(* An output as plain text: decimal numbers with six digits, graphs and pictures in short. *)
sixDigits[x_Real] := With[{y = N[x]}, If[Abs[y] < 10^-300, 0.,
   With[{k = Ceiling[Log10[Abs[y]]] - 6}, ToExpression[ToString[Round[y/10^k]] <> ".*^" <> ToString[k]]]]];
plain[expr_] := StringReplace[
  ToString[expr /. {x_Real :> With[{y = sixDigits[x]}, y /; True], _Graphics -> graphicsShown[],
     g_Graph :> With[{n = VertexCount[g], m = EdgeCount[g]}, graphShown[n, m] /; True]}, InputForm, PageWidth -> Infinity],
  {RegularExpression["[A-Za-z`]*graphShown\\[(\\d+), (\\d+)\\]"] :> "Graph[<$1>, <$2>]",
   RegularExpression["[A-Za-z`]*graphicsShown\\[\\]"] :> "-Graphics-",
   "Documentation`" ~~ (WordCharacter ..) ~~ "`" -> "", lab -> "", main -> ""}];

(* A comment is at most 96 characters wide. An output is broken after a comma, but not inside a pair
   such as {2, 3}. A message is broken between words. *)
wrap[text_, separator_] := Module[{line = "(* ", lines = {},
    parts = StringSplit[text, If[separator === ", ", RegularExpression[", (?!\\d+\\})"], separator]]},
  parts = Join[(# <> separator) & /@ Most[parts], {Last[parts, ""]}];
  Do[If[StringLength[line <> part] > 96 && line =!= "(* ",
     AppendTo[lines, StringTrim[line, RegularExpression["\\s+$"]]]; line = "   " <> part, line = line <> part], {part, parts}];
  StringRiffle[Append[lines, line], "\n"] <> " *)"];

(* The Markdown form of evaluated inputs: a block of code with the outputs as comments. *)
codeBlock[items_List] := StringRiffle[Flatten[{"```wl",
   Map[{#["Input"], wrap[#, " "] & /@ #["Messages"], If[Head[#["Result"]] === Failure, wrap["Failure: " <> ToString[#["Result"]["Message"]], " "],
      If[#["Text"] === "" || MatchQ[#["Result"], _Graphics], Nothing, wrap[#["Text"], ", "]]]} &, items],
   "```"}], "\n"];

(* A PNG file is a list of chunks: length, type, data, checksum. Export adds the time of the build.
   Without these chunks an unchanged picture stays the same file. *)
cleanPicture[file_] := Module[{bytes = Normal[ReadByteArray[file]], at = 9, kept, size, stream},
  kept = {bytes[[;; 8]]};
  While[at < Length[bytes],
    size = FromDigits[bytes[[at ;; at + 3]], 256] + 12;
    If[! MemberQ[{"tEXt", "zTXt", "iTXt", "tIME", "eXIf"}, FromCharacterCode[bytes[[at + 4 ;; at + 7]]]],
      AppendTo[kept, bytes[[at ;; at + size - 1]]]];
    at += size];
  stream = OpenWrite[file, BinaryFormat -> True]; BinaryWrite[stream, ByteArray[Join @@ kept]]; Close[stream]];

pictureCount = <||>;
picture[page_, title_, expr_] := Module[{k, file},
  k = Lookup[pictureCount, page, 0] + 1; pictureCount[page] = k;
  file = page <> If[k == 1, "", "-" <> ToString[k]] <> ".png";
  Export[FileNameJoin[{images, file}], If[GraphQ[expr], Graph[expr, ImageSize -> 360], expr], "PNG",
    ImageResolution -> 144, Background -> White];
  cleanPicture[FileNameJoin[{images, file}]];
  "![" <> title <> "](images/" <> file <> ")"];
picturesOf[page_, title_, items_] := picture[page, title, #["Result"]] & /@
  Select[items, GraphQ[#["Result"]] || Head[#["Result"]] === Graphics &];

makeEmpty[images];
examples = Association[KeyValueMap[Function[{f, entry},
    f -> <|"Examples" -> Map[{First[#], evaluate[f, #] & /@ Last[#]} &, entry["Examples"]],
      "Refused" -> Map[{First[#], {evaluate[f, Last[#]]}} &, entry["Refused"]]|>], entries]];

(* An example gives no message. A refused input gives $Failed, a Failure, False or a report of what is wrong. *)
KeyValueMap[Function[{f, group},
   Scan[If[#["Messages"] =!= {}, problem[f <> ": the example " <> #["Input"] <> " gives " <> First[#["Messages"]]]] &,
     Flatten[group["Examples"][[All, 2]]]];
   Scan[If[! (#["Result"] === $Failed && #["Messages"] =!= {} || MatchQ[#["Result"], _Failure | False | {__Association}]),
      problem[f <> ": the input " <> #["Input"] <> " is not refused clearly: " <> #["Text"]]] &,
     Flatten[group["Refused"][[All, 2]]]];
   Scan[If[StringContainsQ[StringJoin[#["Messages"]], "--"], problem[f <> ": the message of " <> #["Input"] <> " holds a fraction that text cannot show."]] &,
     Flatten[group["Refused"][[All, 2]]]];
   Scan[If[StringLength[#["Text"]] > 1500, problem[f <> ": the output of " <> #["Input"] <> " is too long to read."]] &,
     Flatten[{group["Examples"][[All, 2]], group["Refused"][[All, 2]]}]]],
  examples];

(* Every page starts with a plain sentence, names the built-in functions that do the work, and has two to five
   examples and a refused input. *)
KeyValueMap[Function[{f, entry},
   If[! AllTrue[{entry["Summary"], entry["Inside"]}, StringQ] || ! 2 <= Length[entry["Examples"]] <= 5 || entry["Refused"] === {} || entry["SeeAlso"] === {},
     problem[f <> ": the page needs a first sentence, a note on what is inside, two to five examples, a refused input and related functions."]]],
  entries];

(* Names in an entry must exist, and every option must be explained, except those of Graph. *)
KeyValueMap[Function[{f, entry},
   With[{unknown = Complement[entry["SeeAlso"], Keys[entries]]},
     If[unknown =!= {}, problem[f <> ": unknown related functions " <> StringRiffle[unknown, ", "]]]];
   With[{unknown = Select[entry["BuiltIn"], Names["System`" <> #] === {} &]},
     If[unknown =!= {}, problem[f <> ": not in the Wolfram Language " <> StringRiffle[unknown, ", "]]]];
   With[{given = Sort[Keys[Lookup[entry, "Options", <||>]]], real = Sort[ToString /@ Complement[Keys[Options[symbolOf[f]]], Keys[Options[Graph]]]]},
     If[given =!= real, problem[f <> ": options in the package {" <> StringRiffle[real, ", "] <> "}, in Functions.wl {" <> StringRiffle[given, ", "] <> "}"]]]],
  entries];
optionDefault[f_, option_] := FirstCase[Options[symbolOf[f]], (r : (Rule | RuleDelayed))[o_, v_] /; ToString[o] === option :> plain[v], "?"];
symbolOptionQ[f_, option_] := MemberQ[ToString /@ Cases[Keys[Options[symbolOf[f]]], _Symbol], option];


(* ---------------------------------------------------------------- the usage text *)

(* The bracket that closes the first bracket of a text. *)
callEnd[text_] := Module[{depth = 0, chars = Characters[text]},
  Do[Switch[chars[[i]], "[" | "{", depth++, "]" | "}", depth--; If[depth == 0, Return[i, Module]]], {i, Length[chars]}]; 0];
(* The same for a call with several brackets, such as f[g, "key"][p]. *)
callsEnd[text_] := Module[{k = callEnd[text], more},
  While[k > 0 && StringLength[text] > k && StringTake[text, {k + 1}] === "[",
    more = callEnd[StringDrop[text, k]]; If[more == 0, Break[]]; k += more]; k];

(* A usage text as rows {call, rest}. A row starts where a sentence starts with a call of the function. *)
usageRows[f_] := Module[{text = usageOf[f], starts, parts},
  starts = StringPosition[text, RegularExpression["(?:^|(?<=[.] )|(?<=\\n))" <> f <> "\\["]][[All, 1]];
  parts = StringTrim /@ StringTake[text, Transpose[{starts, Append[Rest[starts] - 1, StringLength[text]]}]];
  Map[With[{k = callsEnd[#]}, {StringTake[#, k], StringTrim[StringDrop[#, k]]}] &, parts]];

(* Text as a list of strings and code[...]: what stands between backquotes, and calls such as VertexList[g]. *)
splitCode[text_] := StringSplit[text, "`" ~~ c : Except["`"] .. ~~ "`" :> code[c]];
splitCalls[text_String] := Module[{at = StringPosition[text, RegularExpression["\\b[A-Z][A-Za-z]+\\["], 1], k},
  If[at === {}, Return[{text}]];
  k = callsEnd[StringDrop[text, at[[1, 1]] - 1]];
  If[k == 0, Return[{text}]];
  Join[{StringTake[text, at[[1, 1]] - 1], code[StringTake[text, {at[[1, 1]], at[[1, 1]] + k - 1}]]},
    splitCalls[StringDrop[text, at[[1, 1]] + k - 2 + 1]]]];


(* ---------------------------------------------------------------- docs/Functions.md *)

escape[text_String] := StringReplace[text, {"<" -> "\\<", "*" -> "\\*", "_" -> "\\_", "\n" -> " "}];
markdown[parts_List] := StringJoin[Replace[parts, {code[c_] :> "`" <> c <> "`", s_String :> escape[s]}, {1}]];
functionLink[f_] := "[" <> f <> "](#" <> ToLowerCase[f] <> ")";
systemLink[f_] := "[" <> f <> "](https://reference.wolfram.com/language/ref/" <> f <> ".html)";

exampleText[f_, {sentence_, items_}] := StringRiffle[
  Flatten[{markdown[splitCode[sentence]], codeBlock[items], picturesOf[f, f, items]}], "\n\n"];

functionText[f_] := Module[{entry = entries[f], options},
  options = Lookup[entry, "Options", <||>];
  StringRiffle[Flatten[{
    "### " <> f,
    markdown[splitCode[entry["Summary"]]],
    Map["`" <> First[#] <> "` " <> markdown[splitCalls[Last[#]]] &, usageRows[f]],
    "**Input**\n\n" <> StringRiffle["* " <> markdown[splitCode[#]] & /@ entry["Input"], "\n"],
    "**Output**\n\n" <> StringRiffle["* " <> markdown[splitCode[#]] & /@ entry["Output"], "\n"],
    "**Inside** " <> markdown[splitCode[entry["Inside"]]],
    If[options === <||>, Nothing, "**Options**\n\n| Option | Default | Meaning |\n|---|---|---|\n" <>
      StringRiffle[KeyValueMap["| `" <> If[symbolOptionQ[f, #1], #1, "\"" <> #1 <> "\""] <> "` | `" <> optionDefault[f, #1] <> "` | " <> markdown[splitCode[#2]] <> " |" &, options], "\n"]],
    "**Examples**",
    exampleText[f, #] & /@ examples[f]["Examples"],
    "**Wrong input**",
    exampleText[f, #] & /@ examples[f]["Refused"],
    "**Limits**\n\n" <> StringRiffle["* " <> markdown[splitCode[#]] & /@ entry["Limits"], "\n"],
    "**See also** " <> StringRiffle[Join[functionLink /@ entry["SeeAlso"], systemLink /@ entry["BuiltIn"],
       "[" <> #[[1]] <> "](" <> #[[2]] <> ")" & /@ entry["Links"]], " \[CenterDot] "]}], "\n\n"]];

functionsText = StringRiffle[Flatten[{
  "<!-- Written by Scripts/BuildDocumentation.wls. Change Scripts/Documentation/Functions.wl or the usage messages. -->",
  "# All functions",
  "The package has " <> ToString[Length[entries] - 1] <> " functions, and `RuleLab` for the slides. Load them with",
  "```wl\nNeeds[\"" <> main <> "\"]\nNeeds[\"" <> lab <> "\"]\n```",
  "Outputs stand in comments `(* ... *)`. They were calculated with Wolfram Language " <> First[StringSplit[$Version]] <> ". Decimal numbers are shown with six digits, a `Failure` with its message.",
  "New here? The [guide](Guide.md) leads through the same functions step by step and explains the words.",
  "The package holds only what the Wolfram Language does not have in one function. The line **Inside** names the built-in functions that do the work and says what the function adds.",
  Map[Function[group, "**" <> group <> "**\n\n| Function | What it gives |\n|---|---|\n" <>
      StringRiffle[KeyValueMap["| " <> functionLink[#1] <> " | " <> #2["Short"] <> " |" &, Select[entries, #["Group"] === group &]], "\n"]], groups],
  Map[Function[group, {"## " <> group, functionText /@ Keys[Select[entries, #["Group"] === group &]]}], groups]}], "\n\n"] <> "\n";
writeText[FileNameJoin[{docs, "Functions.md"}], functionsText];


(* ---------------------------------------------------------------- docs/Guide.md and docs/MainResult.md *)

(* In the sources a block "wl" is evaluated and gets its outputs. "wl picture=title" also shows a
   picture of every graph and drawing in it. "wl text" is copied as it is. Every line of a block is one input. *)
evaluated = <||>;
fillPage[page_] := Module[{text = readText[FileNameJoin[{sources, page <> ".md"}]], fence, items},
  evaluated[page] = {};
  text = StringReplace[text, RegularExpression["(?ms)^```wl( picture=[^\\n]*| text)?\\n(.*?)^```$"] :> fence["$1", "$2"]];
  text = StringRiffle[Replace[If[Head[text] === StringExpression, List @@ text, {text}], {
      fence[" text", body_] :> "```wl\n" <> body <> "```",
      fence[kind_, body_] :> (
        items = evaluate[page, #] & /@ StringSplit[StringTrim[body], "\n"];
        evaluated[page] = Join[evaluated[page], items];
        StringRiffle[Prepend[If[kind === "", {}, picturesOf[page, StringDelete[kind, " picture="], items]], codeBlock[items]], "\n\n"])}, {1}], ""];
  Scan[If[#["Messages"] =!= {}, problem[page <> ": " <> #["Input"] <> " gives " <> First[#["Messages"]]]] &, evaluated[page]];
  writeText[FileNameJoin[{docs, page <> ".md"}], text]];
pages = Select[{"Guide", "MainResult"}, FileExistsQ[FileNameJoin[{sources, # <> ".md"}]] &];
fillPage /@ pages;


(* ---------------------------------------------------------------- docs/joins.png *)

(* Two joined pentagons, once direct and once with a twist. *)
Get[FileNameJoin[{sources, "Joins.wl"}]];
Export[FileNameJoin[{docs, "joins.png"}], joinsPicture[], "PNG"];
cleanPicture[FileNameJoin[{docs, "joins.png"}]];


(* ---------------------------------------------------------------- links of the Markdown pages *)

(* A link into the repository needs its target: the file or folder, and the heading after "#". *)
headings[file_] := Map[StringReplace[StringDelete[ToLowerCase[#], RegularExpression["[^\\w\\- ]"]], " " -> "-"] &,
  StringCases[readText[file], RegularExpression["(?m)^#+ (.+)$"] :> "$1"]];
checkLinks[file_] := Module[{links, target, heading, path},
  links = Union[StringCases[readText[file], RegularExpression["\\]\\(([^)\\s]+)\\)"] :> "$1"]];
  linkCount += Length[links];
  Do[target = StringDelete[link, RegularExpression["#.*"]];
    heading = StringDelete[link, RegularExpression["^[^#]*#?"]];
    path = If[target === "", file, FileNameJoin[{docs, target}]];
    If[! FileExistsQ[path] || heading =!= "" && ! MemberQ[headings[path], heading],
      problem[FileNameTake[file] <> ": the link " <> link <> " has no target."]],
   {link, Select[links, ! StringStartsQ[#, "https://"] &]}]];
linkCount = 0;
checkLinks /@ FileNames["*.md", docs];


(* ---------------------------------------------------------------- pages for the Documentation Center *)

(* The pages are first written in the form in which Wolfram's documentation tools edit them.
   PacletDocumentationBuild then turns them into finished pages. Cell numbers come from a
   counter and not from chance, so that an unchanged page stays the same. *)
cellNumber = 0;
id[] := CellID -> ++cellNumber;
quietBoxes[text_] := inPage["Boxes", Replace[
   MathLink`CallFrontEnd[FrontEnd`UndocumentedTestFEParserPacket[text, False]], {{BoxData[b_], _} :> b, _ :> text}]];

pageLink[f_] := ButtonBox[f, BaseStyle -> "Link", ButtonData -> "paclet:" <> name <> "/ref/" <> f];
systemPage[f_] := ButtonBox[f, BaseStyle -> "Link"];
linkNames[boxes_] := boxes /. s_String :> RuleCondition[Which[
    KeyExistsQ[entries, s], pageLink[s],
    StringMatchQ[s, RegularExpression["[a-z][A-Za-z]*[0-9]*"]], StyleBox[s, "TI"],
    StringMatchQ[s, RegularExpression["[A-Z][A-Za-z]+"]] && Names["System`" <> s] =!= {}, systemPage[s],
    True, s]];
inline[text_] := Cell[BoxData[linkNames[quietBoxes[text]]], "InlineFormula"];
textData[parts_List] := TextData[DeleteCases[Replace[parts, code[c_] :> inline[c], {1}], ""]];
note[text_] := Cell[textData[splitCode[text]], "Notes", id[]];
group[cells_List] := Cell[CellGroupData[Flatten[cells], Open]];

usageCell[f_] := Cell[TextData[Flatten[Riffle[
     Map[{Cell["   ", "ModInfo"], inline[First[#]], " \[LineSeparator]", Replace[splitCalls[Last[#]], code[c_] :> inline[c], {1}]} &, usageRows[f]], "\n"]]],
   "Usage", id[]];

optionCells[f_] := With[{options = Lookup[entries[f], "Options", <||>]}, If[options === <||>, {},
   {Cell["The function has the following options:", "Notes", id[]],
    Cell[BoxData[GridBox[KeyValueMap[{Cell["      ", "TableRowIcon"],
         If[symbolOptionQ[f, #1], systemPage[#1], "\"" <> #1 <> "\""],
         quietBoxes[optionDefault[f, #1]], Cell[StringDelete[#2, "`"], "TableText"]} &, options]]], "3ColumnTableMod", id[]]}]];

(* In[1], Out[1], ... are counted for every example. *)
exampleCells[{sentence_, items_}] := {Cell[textData[splitCode[sentence]], "ExampleText", id[]],
  MapIndexed[Function[{item, k}, With[{n = ToString[First[k]]}, group[{
      Cell[BoxData[quietBoxes[item["Input"]]], "Input", CellLabel -> "In[" <> n <> "]:=", id[]],
      Cell[InsertLinebreaks[#, 70], "Message", "MSG", id[]] & /@ item["Messages"],
      If[item["Boxes"] === None, {}, Cell[BoxData[item["Boxes"]], "Output", CellLabel -> "Out[" <> n <> "]=", id[]]]}]]], items]};
delimiter[] := Cell[BoxData[InterpretationBox[Cell["\t", "ExampleDelimiter"], $Line = 0;]], "ExampleDelimiter", id[]];

metadata[type_, uri_, keywords_] := group[{
  Cell["Metadata", "MetadataSection", id[]],
  Cell[TextData[{"New in: ", Cell["0.5.0", "HistoryData", CellTags -> "New"], " | Modified in: ", Cell[" ", "HistoryData", CellTags -> "Modified"],
    " | Obsolete in: ", Cell[" ", "HistoryData", CellTags -> "Obsolete"]}], "History", id[]],
  group[{Cell["Categorization", "CategorizationSection", id[]],
    Cell[type, "Categorization", CellLabel -> "Entity Type", id[]],
    Cell[name, "Categorization", CellLabel -> "Paclet Name", id[]],
    Cell[If[StringEndsQ[uri, "/RuleLab"], lab, main], "Categorization", CellLabel -> "Context", id[]],
    Cell[name <> "/" <> uri, "Categorization", CellLabel -> "URI", id[]]}],
  group[{Cell["Keywords", "KeywordsSection", id[]], Cell[#, "Keywords", id[]] & /@ keywords}]}];

symbolPage[f_] := Module[{entry = entries[f], load},
  cellNumber = 1000;
  load = "Needs[\"" <> If[f === "RuleLab", lab, main] <> "\"]";
  Notebook[{
    group[{Cell[f, "ObjectName", id[]], usageCell[f],
      note /@ Join[entry["Input"], entry["Output"], {entry["Inside"]}], optionCells[f], note /@ entry["Limits"]}],
    group[{Cell["See Also", "SeeAlsoSection", id[]],
      Cell[TextData[Riffle[Cell[BoxData[#], "InlineSeeAlsoFunction", TaggingRules -> {"PageType" -> "Function"}] & /@
           Join[pageLink /@ entry["SeeAlso"], systemPage /@ entry["BuiltIn"]],
          StyleBox[" \[FilledVerySmallSquare] ", "InlineSeparator"]]], "SeeAlso", id[]]}],
    group[{Cell["Related Guides", "MoreAboutSection", id[]],
      Cell[TextData[{ButtonBox[guide, BaseStyle -> "Link", ButtonData -> "paclet:" <> name <> "/guide/" <> guide]}], "MoreAbout", id[]]}],
    If[entry["Links"] === {}, Nothing, group[{Cell["Related Links", "RelatedLinksSection", id[]],
      Cell[TextData[{ButtonBox[#[[1]], BaseStyle -> "Hyperlink", ButtonData -> {URL[#[[2]]], None}]}], "RelatedLinks", id[]] & /@ entry["Links"]}]],
    group[{Cell["Examples Initialization", "ExamplesInitializationSection", id[]],
      Cell[BoxData[quietBoxes[load]], "ExampleInitialization", id[]]}],
    group[{Cell[BoxData[InterpretationBox[GridBox[{{StyleBox[RowBox[{"Basic", " ", "Examples"}], "PrimaryExamplesSection"],
           ButtonBox[RowBox[{RowBox[{"More", " ", "Examples"}], " ", "\[RightTriangle]"}], BaseStyle -> "ExtendedExamplesLink", ButtonData :> "ExtendedExamples"]}}],
          $Line = 0;]], "PrimaryExamplesSection", id[]],
      Rest[Flatten[Map[{delimiter[], exampleCells[#]} &, examples[f]["Examples"]]]]}],
    group[{Cell["More Examples", "ExtendedExamplesSection", CellTags -> "ExtendedExamples", id[]],
      group[{Cell[BoxData[InterpretationBox[Cell["Possible Issues", "ExampleSection"], $Line = 0;]], "ExampleSection", id[]],
        exampleCells /@ examples[f]["Refused"]}]}],
    metadata["Symbol", "ref/" <> f, Lookup[entry, "Keywords", {}]]},
   TaggingRules -> <|"Paclet" -> name|>,
   StyleDefinitions -> FrontEnd`FileName[{"Wolfram"}, "FunctionPageStylesExt.nb", CharacterEncoding -> "UTF-8"]]];

guidePage[] := (cellNumber = 1000;
  Notebook[{
    group[{Cell["BlackBoxPhysics", "GuideTitle", id[]],
      Cell["A black box is a device that we know only by its answers. This package joins pentagons of yes-or-no questions into rings, calculates how many answers \"yes\" fixed lists and light allow, and finds how many symbols a classical copy of light needs. Other figures and other joins work too.", "GuideAbstract", id[]],
      Map[Function[g, group[{Cell[g, "GuideFunctionsSubsection", id[]],
          KeyValueMap[Cell[TextData[{Cell[BoxData[pageLink[#1]], "InlineGuideFunction", TaggingRules -> {"PageType" -> "Function"}],
               " \[LongDash] ", #2["Short"]}], "GuideText", id[]] &, Select[entries, #["Group"] === g &]]}]], groups]}],
    group[{Cell["Related Links", "GuideRelatedLinksSection", id[]],
      Cell[TextData[{ButtonBox[#[[1]], BaseStyle -> "Hyperlink", ButtonData -> {URL[#[[2]]], None}]}], "GuideRelatedLinks", id[]] & /@ {
        {"BlackBoxPhysics on GitHub, with the slides and a guide", address},
        {"The essay: Evaluating Black-Box Physics Through Optical Emulation", "https://community.wolfram.com/groups/-/m/t/3763738"}}}],
    metadata["Guide", "guide/" <> guide, {"quantum contextuality", "KCBS inequality", "exclusivity graph", "Lovasz number", "prepare and measure"}]},
   TaggingRules -> <|"Paclet" -> name|>,
   StyleDefinitions -> FrontEnd`FileName[{"Wolfram"}, "GuidePageStylesExt.nb", CharacterEncoding -> "UTF-8"]]);

(* A notebook as text without its random identifiers, its cache, its window and the time of the build.
   The menu "URL" goes too: it links to reference.wolfram.com, which has no page of this package.
   The plain first sentence of a function goes above its forms. *)
notebookText[notebook_, first_] := Module[{held, count = 0},
  held = DeleteCases[notebook, HoldPattern[(ExpressionUUID | FrontEndVersion | WindowMargins | WindowSize | "built") -> _], Infinity];
  held = DeleteCases[held, HoldPattern[Cell[BoxData[TagBox[ActionMenuBox[__, MenuStyle -> "URLMenu"], ___]], ___]], Infinity];
  If[first =!= "", held = held /. HoldPattern[Cell[BoxData[GridBox[{rows__}, o___]], "Usage", r___]] :>
      Cell[BoxData[GridBox[{{"", Cell[TextData[first]]}, rows}, o]], "Usage", r];
    If[FreeQ[held, first], problem["A page has no first sentence: " <> first]]];
  held = held /. {HoldPattern[CellID -> _] :> With[{n = ++count}, (CellID -> n) /; True],
     text_String /; StringContainsQ[text, "BLACK BOX PHYSICS" | "Black Box Physics"] :>
       With[{new = StringReplace[text, {"HUBERT KOLCZ/ BLACK BOX PHYSICS" -> "BLACKBOXPHYSICS", "Hubert Kolcz/ Black Box Physics" -> "BlackBoxPhysics"}]}, new /; True]};
  "(* Content-type: application/vnd.wolfram.mathematica *)\n\n(*** Wolfram Notebook File ***)\n(* http://www.wolfram.com/nb *)\n\n" <>
    StringTake[ToString[held, InputForm, PageWidth -> 120, CharacterEncoding -> "ASCII"], {14, -2}] <> "\n"];

documentation = FileNameJoin[{paclet, "Documentation", "English"}];
draft = FileNameJoin[{build, "pages"}];
builtPages = UsingFrontEnd[Module[{authoring = FileNameJoin[{draft, "source"}], finished = FileNameJoin[{draft, "finished"}], result, files},
  makeEmpty[draft];
  CreateDirectory[FileNameJoin[{authoring, "Documentation", "English", "Guides"}], CreateIntermediateDirectories -> True];
  CreateDirectory[FileNameJoin[{authoring, "Documentation", "English", "ReferencePages", "Symbols"}], CreateIntermediateDirectories -> True];
  Put[PacletObject[<|"Name" -> name, "Version" -> "0.5.0", "WolframVersion" -> "15.0+", "PublisherID" -> "HubertKolcz",
     "Extensions" -> {{"Documentation", "Language" -> "English"}}|>], FileNameJoin[{authoring, "PacletInfo.wl"}]];
  Scan[Put[symbolPage[#], FileNameJoin[{authoring, "Documentation", "English", "ReferencePages", "Symbols", # <> ".nb"}]] &, Keys[entries]];
  Put[guidePage[], FileNameJoin[{authoring, "Documentation", "English", "Guides", guide <> ".nb"}]];
  result = PacletTools`PacletDocumentationBuild[authoring, finished];
  If[Head[result] =!= Success, problem["PacletDocumentationBuild: " <> ToString[Short[result, 8], InputForm]]];
  files = FileNames["*.nb", finished, Infinity];
  makeEmpty[FileNameJoin[{documentation, "Guides"}]];
  makeEmpty[FileNameJoin[{documentation, "ReferencePages", "Symbols"}]];
  Scan[Function[file, With[{notebook = Take[ToExpression[StringReplace[readText[file], StartOfString ~~ Shortest[___] ~~ "\nNotebook[{" -> "Notebook[{"], InputForm, HoldComplete], 1]},
      If[MatchQ[notebook, HoldComplete[_Notebook]],
       writeText[FileNameJoin[{documentation, If[FileBaseName[file] === guide, "Guides", FileNameJoin[{"ReferencePages", "Symbols"}]], FileNameTake[file]}], notebookText[notebook, Lookup[Lookup[entries, FileBaseName[file], <||>], "Summary", ""]]];
       Scan[If[! MemberQ[Append[Keys[entries], guide], Last[StringSplit[#, "/"]]], problem["The page " <> FileNameTake[file] <> " links to the missing page " <> #]] &,
         Union[Cases[notebook, s_String /; StringStartsQ[s, "paclet:" <> name <> "/"], Infinity]]],
       problem["The page " <> FileNameTake[file] <> " cannot be read."]]]], files];
  FileBaseName /@ files]];
If[Sort[builtPages] =!= Sort[Append[Keys[entries], guide]],
  problem["Pages are missing: " <> StringRiffle[Complement[Append[Keys[entries], guide], builtPages], ", "]]];


(* ---------------------------------------------------------------- report *)

allItems = Join[Flatten[{#["Examples"][[All, 2]], #["Refused"][[All, 2]]} & /@ Values[examples]], Flatten[Values[evaluated]]];
report = <|"ok" -> (problems === {}), "problems" -> problems, "kernel" -> $Version, "functions" -> Length[entries],
  "inputs" -> Length[allItems], "pages" -> Length[builtPages], "links" -> linkCount, "seconds" -> Round[AbsoluteTime[] - started],
  "slowest" -> Map[{#["Input"], Round[#["Seconds"], 0.1]} &, TakeLargestBy[allItems, #["Seconds"] &, 8]]|>;
If[! DirectoryQ[build], CreateDirectory[build]];
Export[FileNameJoin[{build, "documentation.json"}], report, "JSON"];
Print[If[problems === {}, "Documentation written.", "Documentation written with problems."]];
Exit[If[problems === {}, 0, 1]]
