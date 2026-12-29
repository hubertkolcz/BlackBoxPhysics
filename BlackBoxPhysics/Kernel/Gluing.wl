(* ::Package:: *)

(* Any cell and any set of joins. This file is loaded by BlackBoxPhysics.wl inside its private context.

   A gluing is an association: a cell (a simple graph), named joins and, if wanted, two ports and a number of
   levels. A join says which vertices of a cell are vertices of the next cell, and which further pairs exclude each
   other. Pentagons with the letters d and t are one gluing:
      <|"Cell" -> CycleGraph[5], "Ports" -> {{1, 2}, {5, 4}}, "Joins" -> <|"d" -> {1, 2}, "t" -> {2, 1}|>|>.
   The functions for words in d and t keep their own code. The package gives no upper bound over all words for
   another cell.

   Nothing in the underlying method is new: chains and rings of copies of a graph are the rotagraphs and polygraphs
   of the literature, where a transfer of states gives the independence number (S. Klavzar and A. Vesel). *)

Scan[Function[f,
   f::gluing = "`1` is not a gluing. It needs the keys \"Cell\" and \"Joins\" (an association with string names) and may have the keys \"Ports\" and \"Levels\".";
   f::cell = "The cell `1` should be a simple undirected graph with at least one vertex.";
   f::ports = "`1` should be two cliques {left, right} of the cell, given as lists of the same length.";
   f::join = "The join `1` does not fit: it should be a permutation of the port, rules from vertices of a cell to vertices of the next one that are one-to-one, or an association with the keys \"Identify\" and \"Edges\".";
   f::letters = "`1` should be a nonempty string or a list of join names.";
   f::name = "The gluing has no join with the name `1`.";
   f::collapse = "These joins make two vertices of one cell into one.";
   f::loop = "These joins make an event that excludes itself.";
   f::levels = "\"Levels\" should be an integer of at least 2 and at least the number of events that all exclude each other, but it is `1`.";
   f::net = "A net should be a list of edges DirectedEdge[a, b, name], or a graph with such edges. Extra edges of a net reach only the next cell. A net takes no repetition and no option, and it has no limit per cell.";
   f::states = "The limit for fixed lists would need `1` states; at most 64 are tried."],
  {GluedGraph, GluingAdvantage}];
GluedGraph::short = "A ring needs at least three cells.";
GluingAdvantage::cells = GluedGraph::short;
GluedGraph::closed = PentagonRingGraph::closed;

fail[f_, tag_, arguments___] := (
   With[{s = f, t = tag}, Message[MessageName[s, t], arguments]];
   Throw[$Failed, gluingFailure]);

(* ---- reading a gluing ---- *)

portsQ[cell_, {left_List, right_List}] := Length[left] == Length[right] && Length[left] > 0 &&
   AllTrue[{left, right}, DuplicateFreeQ[#] && SubsetQ[VertexList[cell], #] && CompleteGraphQ[cell, #] &];
portsQ[_, _] := False;

(* A join becomes {identified pairs, extra edges with their reach}, with the vertices given by their numbers. *)
readJoin[f_, name_, spec_, ports_, index_] := Module[{a, id, pairs, extra, number},
   a = If[AssociationQ[spec], spec, <|"Identify" -> spec|>];
   If[Complement[Keys[a], {"Identify", "Edges"}] =!= {}, fail[f, "join", name]];
   id = Lookup[a, "Identify", {}];
   pairs = Which[
     id === {}, {},
     ports =!= None && VectorQ[id, IntegerQ] && Sort[id] === Range[Length[ports[[1]]]],
      Transpose[{ports[[2]], ports[[1]][[id]]}],
     MatchQ[id, {__Rule}], List @@@ id,
     True, fail[f, "join", name]];
   extra = Lookup[a, "Edges", {}];
   If[! MatchQ[extra, {({_, _} | {_, _, _Integer?Positive}) ...}], fail[f, "join", name]];
   extra = If[Length[#] == 2, Append[#, 1], #] & /@ extra;
   number[v_] := Lookup[index, Key[v], fail[f, "join", name]];
   pairs = Map[number, pairs, {2}];
   If[! (DuplicateFreeQ[First /@ pairs] && DuplicateFreeQ[Last /@ pairs]), fail[f, "join", name]];
   {pairs, {number[#[[1]]], number[#[[2]]], #[[3]]} & /@ extra}];

(* The vertices of the cell are numbered: left port, other vertices, right port. With this order the gluing of
   pentagons above gives the graphs of PentagonRingGraph, vertex by vertex. *)
readGluing[f_, g_] := Module[{cell, joins, ports, levels, names, order, index},
   If[! (KeyExistsQ[g, "Cell"] && KeyExistsQ[g, "Joins"] &&
       Complement[Keys[g], {"Cell", "Joins", "Ports", "Levels"}] === {} && AssociationQ[g["Joins"]] &&
       Length[g["Joins"]] > 0 && AllTrue[Keys[g["Joins"]], StringQ]), fail[f, "gluing", g]];
   cell = g["Cell"];
   If[! simpleGraphQ[cell], fail[f, "cell", cell]];
   ports = Lookup[g, "Ports", None];
   If[ports =!= None && ! portsQ[cell, ports], fail[f, "ports", ports]];
   levels = Lookup[g, "Levels", None];
   If[levels =!= None && ! (IntegerQ[levels] && levels >= 2), fail[f, "levels", levels]];
   names = VertexList[cell];
   order = If[ports === None, names,
     DeleteDuplicates[Join[ports[[1]], Select[names, ! MemberQ[Join @@ ports, #] &], ports[[2]]]]];
   index = AssociationThread[order, Range[Length[order]]];
   joins = Association[KeyValueMap[#1 -> readJoin[f, #1, #2, ports, index] &, g["Joins"]]];
   <|"Size" -> Length[order], "Edges" -> ({Lookup[index, Key[#[[1]]]], Lookup[index, Key[#[[2]]]]} & /@ EdgeList[cell]),
    "Joins" -> joins, "Levels" -> levels|>];

readWord[f_, gl_, word_] := Module[{letters = If[StringQ[word], Characters[word], word], unknown},
   If[! MatchQ[letters, {__String}], fail[f, "letters", InputForm[word]]];
   unknown = Select[letters, ! KeyExistsQ[gl["Joins"], #] &];
   If[unknown =!= {}, fail[f, "name", First[unknown]]];
   letters];

(* ---- gluing copies of the cell ---- *)

(* Cell number i = 0, 1, ... has the copies i n + 1, ..., i n + n of the n vertices of the cell. links is a list of
   {cell, next cell, name of the join, True for a ring or chain}. The extra edges of a join with the reach r join
   cell i to the cell that target[i, j, r] gives, or to none. *)
copies[gl_, count_, links_, target_] := Module[{n = gl["Size"], identify, extra},
   identify = Join @@ Map[Function[link, ({link[[1]] n + #[[1]], link[[2]] n + #[[2]]} &) /@ gl["Joins"][link[[3]]][[1]]], links];
   extra = Join @@ Map[Function[link, Join @@ Map[Function[e,
         With[{j = target[link[[1]], link[[2]], e[[3]]]}, If[j === None, {}, {{link[[1]] n + e[[1]], j n + e[[2]]}}]]],
        gl["Joins"][link[[3]]][[2]]]], links];
   {identify,
    Join[Join @@ Table[(i n + #) & /@ gl["Edges"], {i, 0, count - 1}], extra]}];

(* The classes of identified copies are the events. The built-in ConnectedComponents finds them. *)
classesOf[size_, identify_] := Sort /@ ConnectedComponents[Graph[Range[size], UndirectedEdge @@@ identify]];
numberOf[classes_] := Association[Flatten[MapIndexed[Function[{class, i}, (# -> First[i]) & /@ class], classes]]];

(* The graph of finitely many cells in the form {number of vertices, sorted edges}. An event is numbered after the
   last cell that it belongs to; an event that runs through all cells of a ring comes at the end. VertexContract
   alone would drop loops and double edges without a word, so the two faults are tested here first. *)
quotient[f_, gl_, count_, links_, target_] := Module[{n = gl["Size"], identify, edges, classes, forward, key, number, pairs},
   {identify, edges} = copies[gl, count, links, target];
   classes = classesOf[count n, identify];
   If[AnyTrue[classes, ! DuplicateFreeQ[Quotient[# - 1, n]] &], fail[f, "collapse"]];
   forward = AssociationThread[First /@ identify, True];
   key[class_] := With[{ends = Select[class, ! KeyExistsQ[forward, #] &]},
     If[ends === {}, {1, First[class]}, {0, Min[ends]}]];
   number = numberOf[SortBy[classes, key]];
   pairs = Map[number, edges, {2}];
   If[AnyTrue[pairs, #[[1]] == #[[2]] &], fail[f, "loop"]];
   {Length[classes], Union[Sort /@ pairs]}];

ringOf[f_, gl_, letters_] := With[{m = Length[letters]},
   quotient[f, gl, m, Table[{i, Mod[i + 1, m], letters[[i + 1]]}, {i, 0, m - 1}], Mod[#1 + #3, m] &]];
chainOf[f_, gl_, letters_] := With[{m = Length[letters]},
   quotient[f, gl, m + 1, Table[{i, i + 1, letters[[i + 1]]}, {i, 0, m - 1}], If[#1 + #3 <= m, #1 + #3, None] &]];

netOf[f_, gl_, net_] := Module[{edges, cells, position, unknown},
   edges = If[GraphQ[net], EdgeList[net], net];
   If[! MatchQ[edges, {DirectedEdge[_, _, _String] ..}], fail[f, "net"]];
   cells = If[GraphQ[net], VertexList[net], DeleteDuplicates[Join @@ ({#[[1]], #[[2]]} & /@ edges)]];
   position = AssociationThread[cells, Range[Length[cells]] - 1];
   unknown = Select[#[[3]] & /@ edges, ! KeyExistsQ[gl["Joins"], #] &];
   If[unknown =!= {}, fail[f, "name", First[unknown]]];
   If[AnyTrue[edges, AnyTrue[gl["Joins"][#[[3]]][[2]], #[[3]] > 1 &] &], fail[f, "net"]];
   quotient[f, gl, Length[cells],
    {Lookup[position, Key[#[[1]]]], Lookup[position, Key[#[[2]]]], #[[3]]} & /@ edges, #2 &]];

GluedGraph[gluing_Association, net : ({__DirectedEdge} | {__UndirectedEdge} | _Graph)] := Catch[
   toGraph @@ netOf[GluedGraph, readGluing[GluedGraph, gluing], net], gluingFailure];
Options[GluedGraph] = {"Closed" -> True};
GluedGraph[gluing_Association, {__DirectedEdge} | {__UndirectedEdge} | _Graph, __] := (Message[GluedGraph::net]; $Failed);
GluedGraph[gluing_Association, word_, options : OptionsPattern[]] := GluedGraph[gluing, word, 1, options];
GluedGraph[gluing_Association, word_, k_Integer?Positive, options : OptionsPattern[]] /; knownOptionsQ[GluedGraph, options] :=
  With[{closed = OptionValue["Closed"]}, Catch[
    Module[{gl = readGluing[GluedGraph, gluing], letters},
     letters = Join @@ ConstantArray[readWord[GluedGraph, gl, word], k];
     Which[
      ! BooleanQ[closed], fail[GluedGraph, "closed", closed],
      ! closed, toGraph @@ chainOf[GluedGraph, gl, letters],
      Length[letters] < 3, fail[GluedGraph, "short"],
      True, toGraph @@ ringOf[GluedGraph, gl, letters]]], gluingFailure]];

(* ---- long rings of any gluing ---- *)

(* One period of a long ring in the form {number of events, edges inside the block, edges to the next block}, and
   the number of cells in the block. The events are read off a long open chain: every class that begins in the
   second period or later is a translate of one that begins in the second period. An event that runs through all
   cells begins in the first period and so is left out. Leaving such events out changes the bounds of a ring by
   at most their number, which is never more than the number of vertices of the cell. The block has as many periods
   as the longest edge reaches, so that every edge ends in the same or the next block. The third part of the
   result is the graph of the open chain that the events were read from. *)
periodic[f_, gl_, letters_] := Module[{n = gl["Size"], p = Length[letters], reach, periods, count, identify, edges,
    classes, number, first, births, born, m, list, q, block, inside, next},
   reach = Max[1, Cases[Values[gl["Joins"]], {_, extra_} :> Sequence @@ (Last /@ extra)]];
   periods = 2 n + 5 + Ceiling[reach/p];
   count = periods p;
   {identify, edges} = copies[gl, count, Table[{i, i + 1, letters[[Mod[i, p] + 1]]}, {i, 0, count - 2}],
     If[#1 + #3 <= count - 1, #1 + #3, None] &];
   classes = SortBy[classesOf[count n, identify], First];
   number = numberOf[classes];
   edges = Map[number, edges, {2}];
   If[AnyTrue[edges, #[[1]] == #[[2]] &], fail[f, "loop"]];
   (* first[[c]] is the first copy of class c: its period and its place in the period. *)
   first = QuotientRemainder[First[#] - 1, p n] & /@ classes;
   births = Select[first, #[[1]] == 1 &][[All, 2]];
   m = Length[births];
   born = AssociationThread[births, Range[m]];
   list = DeleteDuplicates[Flatten[Map[Function[e, With[{a = first[[e[[1]]]], b = first[[e[[2]]]]},
        {If[a[[1]] == 1 && b[[1]] >= 1, {born[a[[2]]], born[b[[2]]], b[[1]] - 1}, Nothing],
         If[b[[1]] == 1 && a[[1]] >= 1, {born[b[[2]]], born[a[[2]]], a[[1]] - 1}, Nothing]}]], edges], 1]];
   q = Max[1, list[[All, 3]]];
   block = Flatten[Table[With[{t = s + e[[3]]},
       If[t < q, {True, {s m + e[[1]], t m + e[[2]]}}, {False, {s m + e[[1]], (t - q) m + e[[2]]}}]],
      {e, list}, {s, 0, q - 1}], 1];
   inside = Union[Sort /@ Cases[block, {True, e_} :> e]];
   next = Union[Cases[block, {False, e_} :> e]];
   {{q m, inside, next}, q p, {Length[classes], Union[Sort /@ edges]}}];

(* The limit for fixed lists, exactly. The state between two blocks says which events of the first block that
   exclude events of the second are 1. The entry (i, j) is the largest number of ones in a block that is entered
   in state i and left in state j. The limit is the largest mean of a cycle, found by max-plus matrix powers. *)
periodicAlpha[f_, {0, _, _}] := 0;
periodicAlpha[f_, {n_, in_, out_}] := Module[{g = toGraph[n, in], tails = Union[First /@ out], states, entry, t},
   If[Length[tails] > 12, fail[f, "states", 2^Length[tails]]];
   states = Select[Subsets[tails], Function[set, NoneTrue[in, SubsetQ[set, #] &]]];
   If[Length[states] > 64, fail[f, "states", Length[states]]];
   entry[sigma_, tau_] := Module[{forbidden, free},
     forbidden = Cases[out, {u_, v_} /; MemberQ[sigma, u] :> v];
     If[IntersectingQ[forbidden, tau], -Infinity,
      free = Complement[Range[n], tails, forbidden, Flatten[AdjacencyList[g, #] & /@ tau]];
      Length[tau] + If[free === {}, 0, Length[First[FindIndependentVertexSet[Subgraph[g, free]]]]]]];
   t = Outer[entry, states, states, 1];
   Max[MapIndexed[Max[Diagonal[#1]]/First[#2] &, NestList[maxPlus[#, t] &, t, Length[states] - 1]]]];

(* "Levels" -> n gives every event the chance 1/n in white noise, so no more than n events of the graph s can all
   exclude each other. *)
checkLevels[f_, gl_, s_] := With[{n = gl["Levels"]},
   If[n =!= None && n < Length[First[FindClique[toGraph @@ s]]], fail[f, "levels", n]]];

(* The numbers per cell. noise is the sum of the events of a cell for white noise, or None without "Levels". *)
perCell[a_, t_, noise_] := With[{gap = Chop[t - a, 10^-6]},
   Association[{"Classical" -> a, "Quantum" -> t, "Advantage" -> gap,
     If[noise === None, Nothing, "VisibilityThreshold" -> Which[gap == 0, 1, noise >= a, Missing["NotDefined"], True, (a - noise)/(t - noise)]],
     "EfficiencyThreshold" -> If[gap == 0, 1, a/t]}]];
noiseSum[gl_, eventsPerCell_] := If[gl["Levels"] === None, None, eventsPerCell/gl["Levels"]];

GluingAdvantage[gluing_Association, {__DirectedEdge} | {__UndirectedEdge} | _Graph, ___] := (Message[GluingAdvantage::net]; $Failed);
GluingAdvantage[gluing_Association, word_] := Catch[
   Module[{gl = readGluing[GluingAdvantage, gluing], pattern, cells, open},
    {pattern, cells, open} = periodic[GluingAdvantage, gl, readWord[GluingAdvantage, gl, word]];
    checkLevels[GluingAdvantage, gl, open];
    perCell[periodicAlpha[GluingAdvantage, pattern]/cells,
     If[First[pattern] == 0, 0, blockTheta[pattern]/cells],
     noiseSum[gl, First[pattern]/cells]]], gluingFailure];
GluingAdvantage[gluing_Association, word_, k_Integer?Positive] := Catch[
   Module[{gl = readGluing[GluingAdvantage, gluing], letters, m, s},
    letters = Join @@ ConstantArray[readWord[GluingAdvantage, gl, word], k];
    m = Length[letters];
    If[m < 3, fail[GluingAdvantage, "cells"]];
    s = ringOf[GluingAdvantage, gl, letters];
    checkLevels[GluingAdvantage, gl, s];
    Prepend[perCell[alpha[s]/m, theta[s]/m, noiseSum[gl, First[s]/m]], "Cells" -> m]], gluingFailure];
