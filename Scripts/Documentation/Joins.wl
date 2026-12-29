(* ::Package:: *)

(* The picture docs/joins.png: two joined pentagons, once direct and once with a twist.

   Scripts/BuildDocumentation.wls loads this file and calls joinsPicture[]. The Wolfram Language has
   no function that lays regular pentagons edge to edge along a word, so chainPoints calculates the corners
   with RotationMatrix. The edges come from PentagonRingGraph. *)

(* The corners of an open chain, in the order of the vertices of PentagonRingGraph with "Closed" -> False. The first
   and the last pentagon stand at the same height. Pentagon i has the corners {u, v, f, x, y}. A direct join hands the
   edge {x, y} on as {v, u}, a twist as {u, v}, and the next pentagon turns the other way. The sign s is the sense of
   rotation. *)
chainPoints[word_String] := Module[
  {u = {0., 0.}, v = {0., 1.}, s = -1, e, f, x, y, points = {}, centers = {}, m = StringLength[word] + 1},
  Do[e = v - u; f = v + RotationMatrix[s 72. Degree] . e; x = f + RotationMatrix[s 144. Degree] . e; y = x + RotationMatrix[s 216. Degree] . e;
   AppendTo[centers, Mean[{u, v, f, x, y}]]; points = Join[points, {u, v, f}];
   If[i < m && StringTake[word, {i}] === "t", {u, v} = {x, y}; s = -s, {v, u} = {x, y}], {i, m}];
  Join[points, {u, v}] . Transpose[RotationMatrix[-ArcTan @@ (Last[centers] - First[centers])]]];

(* Of the five corners of a pentagon, four belong to its two shared edges. The fifth is its free tip. *)
joinPicture[word_, title_, sentence_] := Module[
  {xy = chainPoints[word], edges, next = {{1, 2}, {7, 8}}, shared = {4, 5}, tips = {3, 6}, blue, gold},
  edges = List @@@ EdgeList[PentagonRingGraph[word, "Closed" -> False]];
  blue = RGBColor[0.13, 0.33, 0.62]; gold = RGBColor[0.93, 0.66, 0.05];
  (* Drawings start at different heights: put the first tip on top. *)
  xy = # - Mean[xy] & /@ xy; If[xy[[3, 2]] < 0, xy = {#[[1]], -#[[2]]} & /@ xy];
  Graphics[{
    {EdgeForm[None], RGBColor[0.89, 0.93, 0.98], Polygon[xy[[If[word === "d", {1, 2, 3, 5, 4}, {1, 2, 3, 4, 5}]]]], Polygon[xy[[{4, 5, 6, 8, 7}]]]},
    {blue, AbsoluteThickness[3], Line[xy[[#]]] & /@ Complement[edges, next]},
    {blue, AbsoluteThickness[3], AbsoluteDashing[{9, 7}], Line[xy[[#]]] & /@ next},
    {blue, AbsoluteThickness[8], CapForm["Round"], Line[xy[[shared]]]},
    {blue, AbsolutePointSize[13], Point[xy]},
    {EdgeForm[{Black, AbsoluteThickness[1.5]}], gold, Disk[xy[[#]], 0.13] & /@ tips},
    Text[Style[title, Bold, 40, Black], {0, 1.42}],
    Text[Style[sentence, 32, GrayLevel[0.2]], {0, -1.42}]},
   PlotRange -> {{-2.05, 2.05}, {-1.65, 1.65}}, ImageSize -> {700, 563}, BaseStyle -> {FontFamily -> "Arial"}]];

joinsPicture[] := Rasterize[GraphicsRow[{
    joinPicture["d", "direct join (d)", "free tips on the same side"],
    joinPicture["t", "twist (t)", "free tips on opposite sides"]}, Spacings -> 0, ImageSize -> 1400, Background -> White],
  "Image", ImageResolution -> 72, RasterSize -> 1400, Background -> White];
