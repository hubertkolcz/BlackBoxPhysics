(* ::Package:: *)

(* Replay for the slides about the row of the state psi: 36 settings, 27 events
   and the share of that row that no mixture of fixed lists explains.

   Read from the folder Data:
     event-lists.json       26 lists of events with exact weights
   Loaded from the folder Programs:
     FullRingWitness.wl     27 integer directions and the ideal tables

   The contextual fraction follows Abramsky, Barbosa and Mansfield,
   arXiv:1705.07918, equations (1) and (3). All arithmetic is exact. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Fraction`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the event sum, the list limit and the contextual fraction of the row of the state psi, without loss and with 95% detection. root is the folder RuleLab of the paclet. Its key OK is True only if every step is checked; otherwise the key Reason names the first failure.";

Begin["`Private`"];

(* ---------------- helpers ---------------- *)

require[test_, why_] := If[! TrueQ[test], Throw[<|"OK" -> False, "Reason" -> why|>, rejected]];
file[root_, folder_, name_] := With[{path = FileNameJoin[{root, folder, name}]},
   require[FileExistsQ[path], "Missing file " <> name]; path];

(* Fractions are written as "numerator/denominator". *)
fraction[s_] := (require[StringQ[s] && StringMatchQ[s, RegularExpression["(0|[1-9][0-9]*)/[1-9][0-9]*"]], "Malformed fraction"];
   Divide @@ (FromDigits /@ StringSplit[s, "/"]));
text[x_] := IntegerString[Numerator[x]] <> "/" <> IntegerString[Denominator[x]];
(* The exact value, and the value cut and raised to six decimals *)
amount[x_] := Module[{low = Floor[10^6 x], high = Ceiling[10^6 x], decimal},
   require[MatchQ[x, _Integer | _Rational] && x >= 0, "Invalid rational result"];
   decimal[n_] := IntegerString[Quotient[n, 10^6]] <> "." <> IntegerString[Mod[n, 10^6], 10, 6];
   <|"exact" -> text[x], "floor6" -> decimal[low], "ceiling6" -> decimal[high]|>];

(* The edges of a cycle, as sorted pairs *)
rim[cycle_] := Sort /@ Transpose[{cycle, RotateLeft[cycle]}];

(* A binary table has one row for each setting {i, j}. Its cells are, in this
   order, 00 (no event), 10 (event i), 01 (event j) and 11 (both). The cell 11
   is zero, and an event has the same weight in each of its settings. *)
validTableQ[table_, mass_, weights_, edges_] := Dimensions[table] === {Length[edges], 4} &&
   Min[Flatten[table]] >= 0 && AllTrue[table, Total[#] === mass && Last[#] === 0 &] &&
   table[[All, {2, 3}]] === (weights[[#]] & /@ edges);

(* ---------------- the ring, the row of psi and the list limit ---------------- *)

geometry[w_] := Module[{faces, cycles, counts, outer, edges, index, rays, state, chance, p, row, parts, marks,
    ring, list, cap, score},
   (* Nine pentagons. An edge in two of them is a join, the other 27 edges lie in one. *)
   faces = Table[Join[3 i + {1, 2, 3}, 3 Mod[i + 1, 9] + If[Mod[i, 3] === 2, {1, 2}, {2, 1}]], {i, 0, 8}];
   cycles = rim /@ faces;
   counts = Tally[Flatten[cycles, 1]];
   edges = Sort[First /@ counts];
   outer = Sort[Cases[counts, {e_, 1} :> e]];
   require[edges === w["Edges"] && Length[edges] === 36 && Count[counts, {_, 2}] === 9 &&
     Length[outer] === 27 && Sort[Flatten[outer]] === Sort[Join[Range[27], Range[27]]], "Ring incidence"];
   index = Map[First[FirstPosition[edges, #]] &, cycles, {2}];
   rays = w["Rays"];
   state = First[w["Preparations"]];
   require[state === {0, 0, 1} && Dimensions[rays] === {27, 3} && MatrixQ[rays, IntegerQ] &&
     Sort[Select[Subsets[Range[27], {2}], Dot @@ rays[[#]] === 0 &]] === edges, "Optical geometry"];
   (* Chances of the two events and of the third detector, projected directly. *)
   chance[v_] := (state . v)^2/(v . v);
   p = chance /@ rays;
   row = Table[With[{a = rays[[First[e]]], b = rays[[Last[e]]]}, {chance[a], chance[b], chance[Cross[a, b]]}], {e, edges}];
   require[AllTrue[{"30", "60"}, First[w["Tables"][#]] === row &] &&
     validTableQ[{#[[3]], #[[1]], #[[2]], 0} & /@ row, 1, p, edges], "Axial projections or overlaps"];
   (* List limit: a cover by pentagons and edges from above, one list that reaches it from below. *)
   {parts, marks} = Lookup[w["FixedList"], {"Cover", "Marks"}];
   require[Sort[Flatten[parts]] === Range[27] &&
     AllTrue[parts, MemberQ[{2, 5}, Length[#]] && Complement[rim[#], edges] === {} &], "Invalid cover"];
   ring = Graph[Range[27], UndirectedEdge @@@ edges];
   list = Total[Length[First[FindIndependentVertexSet[Subgraph[ring, #]]]] & /@ parts];
   require[list === w["FixedList"]["Limit"] && Length[Union[marks]] === list && Complement[marks, Range[27]] === {} &&
     IndependentVertexSetQ[ring, marks], "List limit is not attained"];
   (* The largest sum when only exclusive pairs are limited to one: half of the
      27 outer edges, because every event lies on two of them. *)
   score = Total[p];
   cap = Length[outer]/2;
   require[score === w["UPScore"] && list < score < cap, "Global list separation"];
   <|"Edges" -> edges, "Faces" -> faces, "Indices" -> index, "P" -> p, "Ideal" -> row, "ListMaximum" -> list,
    "EventSum" -> score, "CompatibleCap" -> cap, "ScoreCFLower" -> (score - list)/(cap - list)|>];

(* ---------------- the largest part that fixed lists explain ---------------- *)

(* From below: weighted lists that fit under every cell of the row. From above:
   in a cycle of five settings a list agrees with its neighbour at least once.
   Both numbers are equal, so the fraction is exact. *)
packing[g_, items_] := Module[{p = g["P"], edges = g["Edges"], bits, weights, target, tables, mass, q, part,
    residual, agreement, costs, tight, f, rest},
   require[ListQ[items] && Length[items] > 0 && AllTrue[items, AssociationQ], "Malformed lists"];
   require[AllTrue[Lookup[items, "ones"],
     VectorQ[#, IntegerQ] && DuplicateFreeQ[#] && Complement[#, Range[27]] === {} &], "Invalid vertex names"];
   bits = Table[Boole[MemberQ[set, i]], {set, Lookup[items, "ones"]}, {i, 27}];
   require[AllTrue[bits, Function[b, AllTrue[edges, Total[b[[#]]] <= 1 &]]], "forbidden 11"];
   weights = fraction /@ Lookup[items, "weight"];
   mass = Total[weights];
   require[Min[weights] > 0 && 0 < mass < 1, "Invalid list weights"];
   target = {#[[3]], #[[1]], #[[2]], 0} & /@ g["Ideal"];
   tables = Table[UnitVector[4, 1 + {1, 2} . b[[e]]], {b, bits}, {e, edges}];
   part = Total[weights tables];
   q = weights . bits;
   residual = target - part;
   require[validTableQ[part, mass, q, edges] && Min[Flatten[residual]] >= 0, "cell capacity"];
   require[Min[Count[MapThread[SameQ, {#, RotateLeft[#]}], True] & /@ Tuples[{0, 1}, 5]] === 1, "Odd-cycle dual"];
   agreement[t_] := Total[Flatten[t[[#, {1, 4}]]]] & /@ g["Indices"];
   costs = agreement[target];
   tight = Flatten[Position[costs, Min[costs], {1}]];
   require[mass === Min[costs], "dual gap"];
   f = 1 - mass;
   rest = residual/f;
   require[validTableQ[part/mass, 1, q/mass, edges] && validTableQ[rest, 1, (p - q)/f, edges] &&
     part + f rest === target, "Normalized decomposition"];
   require[AllTrue[tables, Union[agreement[#][[tight]]] === {1} &] && Union[agreement[rest][[tight]]] === {0},
    "Tight face support"];
   <|"Fraction" -> f, "Part" -> part, "Marginals" -> q, "TightFaces" -> tight, "Costs" -> costs,
    "Cells" -> Length[Flatten[target]], "Lists" -> Length[items], "Saturated" -> Count[Flatten[residual], 0],
    "LastWeight" -> Last[weights], "Bits" -> bits|>];

(* ---------------- detection of 95 percent ---------------- *)

(* Silence is a fourth recorded output. For the two yes-no questions of a
   setting it counts as "no event", together with the third detector. *)
erasure[g_, pk_] := Module[{eta = 19/20, ideal = g["Ideal"], p = g["P"], edges = g["Edges"], uniform = {1/3, 1/3, 1/3},
    withLoss, verify, full, binary, controls, face, index, faceSum, total, lower, upper, thin, thinWeights},
   withLoss[v_, e_] := Append[e v, 1 - e];
   (* Gives the binary table, or the reason why the rows are not the ideal rows with uniform loss. *)
   verify[rows_] := Module[{t, q, entries},
     If[Dimensions[rows] =!= {36, 4} || ! MatrixQ[rows, MatchQ[#, _Integer | _Rational] && 0 <= # <= 1 &] ||
       ! AllTrue[rows, Total[#] === 1 &], Return["normalization", Module]];
     If[rows[[All, 4]] =!= ConstantArray[1 - eta, 36], Return["nonuniform or wrong efficiency", Module]];
     t = {#[[3]] + #[[4]], #[[1]], #[[2]], 0} & /@ rows;
     entries = Flatten[t[[All, {2, 3}]]];
     q = Table[First[Pick[entries, Flatten[edges], i]], {i, 27}];
     If[! validTableQ[t, 1, q, edges], Return["inconsistent marginal", Module]];
     If[rows[[All, ;; 3]] =!= eta ideal || q =!= eta p, Return["changed conditional clicks", Module]];
     t];
   full = withLoss[#, eta] & /@ ideal;
   binary = verify[full];
   require[ListQ[binary], "Uniform erasure failed"];
   (* Four changed tables. Each has to be refused for its own reason. *)
   controls = {verify[ReplacePart[full, {1, 4} -> 0]],
     verify[ReplacePart[full, 1 -> withLoss[First[ideal], 9/10]]],
     verify[ReplacePart[full, 1 -> withLoss[uniform, eta]]],
     verify[ConstantArray[withLoss[uniform, eta], 36]]};
   require[controls === {"normalization", "nonuniform or wrong efficiency", "inconsistent marginal",
      "changed conditional clicks"}, "Erasure mutation control"];
   face = g["Faces"][[5]];
   index = g["Indices"][[5]];
   total = eta Total[p];
   faceSum = eta Total[p[[face]]];
   lower = 1 - Total[binary[[index, 1]]];
   upper = eta pk["Fraction"];
   (* Put weight 1 - eta on the empty list and shrink the lists of the ideal case. *)
   thin = eta pk["Part"] + (1 - eta) ConstantArray[{1, 0, 0, 0}, Length[edges]];
   thinWeights = eta pk["Marginals"];
   require[validTableQ[thin, 1 - upper, thinWeights, edges] &&
     validTableQ[binary - thin, upper, eta p - thinWeights, edges] &&
     lower === 2 faceSum - 4 && 0 < lower <= upper < 1 && total < g["ListMaximum"] && faceSum > 2,
    "Erased list bounds or primal feasibility"];
   <|"Efficiency" -> text[eta], "FullOutcomes" -> {"D1", "D2", "D3", "silence"},
    "BinaryEncoding" -> {"10", "01", "00", "00"}, "NormalizedContexts" -> Length[binary],
    "EventSum" -> amount[total], "EventSumExcludesLists" -> (total > g["ListMaximum"]),
    "FifthFace" -> face, "FaceSum" -> amount[faceSum], "FaceExcludesLists" -> (faceSum > 2),
    "BinaryCFLower" -> amount[lower], "BinaryCFUpperFromIdealPacking" -> amount[upper],
    "ExactBinaryCFClaimed" -> False, "RejectedMutations" -> controls|>];

(* ---------------- the replay ---------------- *)

Replay[root_String] := Catch[Module[{program, w, g, data, items, pk, controls, face, emptyEdges, emptyLists, e, result},
    program = file[root, "Programs", "FullRingWitness.wl"];
    If[Length[DownValues[FullRingWitness`FullRingWitness]] === 0,
     Block[{$ContextPath = $ContextPath}, Get[program]]];
    w = FullRingWitness`FullRingWitness[];
    require[AssociationQ[w] && w["Dimensions"] === {10, 36, 3}, "Invalid optical witness"];
    g = geometry[w];
    data = Import[file[root, "Data", "event-lists.json"], "RawJSON"];
    require[AssociationQ[data] && data["cell_order"] === {"00", "10", "01", "11"} && data["edges"] === g["Edges"] &&
      (fraction /@ data["marginals"]) === g["P"], "Packing input axes"];
    items = data["packing"];
    pk = packing[g, items];
    require[pk["TightFaces"] === {5} && pk["Fraction"] >= g["ScoreCFLower"] &&
      pk["Fraction"] === 2 Total[g["P"][[g["Faces"][[5]]]]] - 4, "Missing axial tight face"];
    (* On the tight pentagon exactly one of the 26 lists leaves the edge {13, 16} empty. *)
    face = g["Faces"][[5]];
    emptyEdges = Select[rim[face], Total[Last[pk["Bits"]][[#]]] === 0 &];
    require[pk["Lists"] === 26 && emptyEdges === {{13, 16}}, "Displayed list and face disagree"];
    emptyLists = Flatten[Position[Total /@ pk["Bits"][[All, First[emptyEdges]]], 0, {1}]];
    require[emptyLists === {26}, "Another list gives 00 on that edge"];
    (* Two changed inputs that have to be refused: a list with two exclusive events and a halved weight. *)
    controls = Catch[packing[g, #], rejected] & /@ {
       ReplacePart[items, {1, Key["ones"]} -> First[g["Edges"]]],
       ReplacePart[items, {1, Key["weight"]} -> text[fraction[items[[1]]["weight"]]/2]]};
    require[AllTrue[controls, AssociationQ[#] && #["OK"] === False &] &&
      Lookup[controls, "Reason"] === {"forbidden 11", "dual gap"}, "Packing mutations failed"];
    e = erasure[g, pk];
    result = <|"OK" -> True, "AnglesDegrees" -> {30, 60}, "Reference" -> First[w["Preparations"]],
      "Contexts" -> Length[g["Edges"]], "BinaryQuestions" -> Length[g["P"]], "CellOrder" -> data["cell_order"],
      "ConsistentOverlaps" -> True, "Zero11" -> True, "EventSum" -> amount[g["EventSum"]],
      "ListMaximum" -> g["ListMaximum"], "CompatibleCap" -> text[g["CompatibleCap"]],
      "ScoreCFLower" -> amount[g["ScoreCFLower"]], "Cells" -> pk["Cells"], "Lists" -> pk["Lists"],
      "SaturatedCells" -> pk["Saturated"], "TightFaces" -> pk["TightFaces"], "TightCycle" -> face,
      "List26ZeroEdgesOnFace" -> emptyEdges, "ListsWithZeroOnThatEdge" -> emptyLists,
      "List26Weight" -> amount[pk["LastWeight"]], "List26Marks" -> Flatten[Position[Last[pk["Bits"]], 1]],
      "NoncontextualFraction" -> amount[1 - pk["Fraction"]], "ContextualFraction" -> amount[pk["Fraction"]],
      "DualGap" -> text[Min[pk["Costs"]] - (1 - pk["Fraction"])], "RejectedMutations" -> Lookup[controls, "Reason"],
      "Erasure" -> e,
      "Scope" -> "The row of the state psi only. Bounds for lists do not give a number of symbols for a copy."|>;
    require[FreeQ[result, _Missing | _Failure | _Rational | _Real], "Unexpected value in the result"];
    result],
   rejected];

End[];
EndPackage[];
