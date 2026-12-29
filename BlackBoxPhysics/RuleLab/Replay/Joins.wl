(* ::Package:: *)

(* Replay for three steps of the slides: one join of two pentagons, the ring
   of nine pentagons and the turn of the receiver.

   Each group evaluates one call and then one changed input that has to give
   another result. The receiver tables come from the program
   Programs/ReceiverRotation.wl. No data file is read. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Joins`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] evaluates one call each for a join, a ring and a turned receiver. root is the folder RuleLab of the paclet. The result is an association with one group for each call. Its key OK is True only if every group is valid.";

Begin["`Private`"];

(* ---------------- helpers ---------------- *)

(* A check whose name starts with "negative" is a control with a wrong or changed input. *)
group[call_String, checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks], "Call" -> call|>, data];
stop[why_String] := Throw[<|"Valid" -> False, "Failed" -> {why}, "Reason" -> why|>, stopped];
SetAttributes[guard, HoldFirst];
guard[x_] := With[{r = Catch[x, stopped]},
   If[AssociationQ[r] && KeyExistsQ[r, "Valid"], r,
    <|"Valid" -> False, "Failed" -> {"Unexpected result"}, "Reason" -> "Unexpected result"|>]];

(* x rounds to n units of 10^-d. *)
roundsTo[x_, n_, d_] := TrueQ[Round[10^d x] == n];
sameTable[x_, y_] := Dimensions[x] === Dimensions[y] && AllTrue[Flatten[x - y], RootReduce[#] === 0 &];

(* ---------------- one join adds one pentagon ---------------- *)

(* An open chain of pentagons: one pentagon more than the word has letters. *)
chainCounts[word_] := With[{g = PentagonRingGraph[word, "Closed" -> False]},
   <|"Cells" -> StringLength[word] + 1, "Events" -> VertexCount[g], "ExclusivePairs" -> EdgeCount[g]|>];

join[] := Module[{counts, steps, other},
   {counts, other} = chainCounts /@ {"d", "dd"};
   (* The empty word stands for a single pentagon. *)
   steps = Lookup[chainCounts /@ {"", "d"}, "Events"];
   group["PentagonRingGraph[\"d\", \"Closed\" -> False]",
    <|"twoPentagons" -> counts["Cells"] === 2,
     "pageEvents" -> counts["Events"] === 8,
     "pageSettings" -> counts["ExclusivePairs"] === 9,
     "oneJoinAddsThreeEvents" -> steps === {5, 8},
     "negative: a second join changes the counts" -> other =!= counts|>,
    <|"Shown" -> counts, "EventsByStep" -> steps, "Altered" -> <|"Word" -> "dd", "Shown" -> other|>|>]];

(* ---------------- the ring of nine pentagons and other words ---------------- *)

(* The same ring from separate pentagons. The edge of the vertices 5 and 4 of each pentagon is glued to the edge
   of 1 and 2 of the next one, crosswise for a twist. *)
glued[word_] := With[{n = StringLength[word]}, SimpleGraph[VertexContract[
     GraphDisjointUnion @@ ConstantArray[CycleGraph[5], n],
     Flatten[Table[Transpose[{5 (i - 1) + {5, 4}, 5 Mod[i, n] + If[StringTake[word, {i}] === "d", {1, 2}, {2, 1}]}], {i, n}], 1]]]];

(* The shortest word that gives the same long ring when it is repeated, and of its rotations and reversals the
   first in dictionary order. *)
wordClass[word_] := With[{w = FindRepeat[StringRepeat[word, 3]]},
   First[Sort[Flatten[Table[StringRotateLeft[#, i] & /@ {w, StringReverse[w]}, {i, StringLength[w]}]]]]];

words[] := Module[{ring, shifted, direct, twisted, classes},
   {ring, shifted, direct, twisted} = PentagonRingGraph[#, 3] & /@ {"ddt", "dtd", "ddd", "ttt"};
   If[! AllTrue[{ring, shifted, direct, twisted}, GraphQ], stop["A ring is missing."]];
   classes = AssociationMap[wordClass, {"ddt", "tdd", "dtd", "ddd", "ttt"}];
   group["PentagonRingGraph[\"ddt\", 3]",
    <|"ninePentagons" -> VertexCount[ring] === 27,
     "pageSettings" -> EdgeCount[ring] === 36,
     (* The function builds the ring at once. The same ring comes out when separate pentagons are glued. *)
     "sameRingAsTheConstructor" -> IsomorphicGraphQ[ring, glued["ddtddtddt"]],
     "shiftedWordSameRing" -> IsomorphicGraphQ[ring, shifted],
     "shiftedWordsOneClass" -> Lookup[classes, {"ddt", "tdd", "dtd"}] === {"ddt", "ddt", "ddt"},
     "oneLetterClasses" -> Lookup[classes, {"ddd", "ttt"}] === {"d", "t"},
     "negative: nine twists give another ring" -> ! IsomorphicGraphQ[ring, twisted],
     "negative: nine direct joins give another ring" -> ! IsomorphicGraphQ[ring, direct]|>,
    <|"Shown" -> <|"Events" -> VertexCount[ring], "ExclusivePairs" -> EdgeCount[ring],
       "Edges" -> (List @@@ EdgeList[ring])|>,
     "WordClasses" -> classes,
     "Altered" -> <|"Word" -> "ttt", "Edges" -> (List @@@ EdgeList[twisted])|>|>]];

(* ---------------- only the receiver turns ---------------- *)

(* Integer directions: the state on the turn axis, three more states of the
   sender (events 19, 6 and 24) and two helpers. A detector basis is a state,
   the direction at right angles to the state and its helper, and the third
   direction at right angles to both. *)
directions = {
   {0, 0, 1},
   {-78759037551963, 13058146710893, -60220418533628},
   {36788192927385, 48688978847739, 79221286280279},
   {23771796102773, -56203999058308, 79221286280279},
   {48023278883637, -53736760814751, -69326223194421},
   {-70549039424481, -14720999078879, -69326223194421}};
frame[a_, helper_] := With[{b = Cross[a, helper]}, Normalize /@ {a, b, Cross[a, b]}];

receiverTables[root_] := Module[{path = FileNameJoin[{root, "Programs", "ReceiverRotation.wl"}], r},
   If[! FileExistsQ[path], stop["Missing program ReceiverRotation.wl"]];
   If[Length[DownValues[ReceiverRotation`ReceiverRotation]] === 0,
    Block[{$ContextPath = $ContextPath}, Get[path]]];
   r = ReceiverRotation`ReceiverRotation[];
   If[! AssociationQ[r], stop["The program ReceiverRotation.wl returned a failure."]];
   r["Tables"]];

turned[root_] := Module[{tables = receiverTables[root], states, bases, table, now, before},
   states = Normalize /@ Take[directions, 4];
   bases = {frame[directions[[3]], directions[[5]]], frame[directions[[4]], directions[[6]]]};
   table[angle_] := With[{R = RotationTransform[angle, {0, 0, 1}]}, PrepareMeasureBehavior[states, R /@ bases]];
   now = table[Pi/6];
   before = table[Pi/3];
   If[! ListQ[now] || ! ListQ[before], stop["PrepareMeasureBehavior returned a failure."]];
   group["PrepareMeasureBehavior[states, R /@ bases]",
    <|"agreesAt30" -> sameTable[now, tables["30"]],
     "agreesAt60" -> sameTable[before, tables["60"]],
     "psiRowStays" -> sameTable[now[[1]], before[[1]]],
     "pageV24At60" -> roundsTo[before[[4, 1, 2]], 781908, 6],
     "pageV24At30" -> roundsTo[now[[4, 1, 2]], 899545, 6],
     "negative: another angle changes the row of v24" -> ! sameTable[now[[4]], before[[4]]]|>,
    <|"Shown" -> <|"Degrees" -> 30, "Table" -> N[now]|>,
     "Altered" -> <|"Degrees" -> 60, "Table" -> N[before]|>|>]];

(* ---------------- the replay ---------------- *)

Replay[root_String] := With[
   {groups = <|"Join" -> guard[join[]], "Words" -> guard[words[]], "Turn" -> guard[turned[root]]|>},
   Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &], "Groups" -> Keys[groups]|>, groups]];

End[];
EndPackage[];
