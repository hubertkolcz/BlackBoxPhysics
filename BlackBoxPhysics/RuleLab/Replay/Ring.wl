(* ::Package:: *)

(* Replay for the slides about one ring in detail: the order of the pentagons
   on its rim, the settings that one letter changes, the marks of a list, the
   bound for one ddt block and exact bounds for the limit of repeated ddt.

   Read from the folder Data:
     ddt-limit-interval.json    stored bounds, read for comparison only
   Loaded from the folder Programs:
     FullRingWitness.wl         27 integer directions of the ring of nine

   A check whose name starts with "page" compares with a number on a slide. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Ring`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the numbers of the slides about the ring of pentagons: Order, Letters, Lists, BlockBound, Gram and Certificate. root is the folder RuleLab of the paclet. The result is an association with one group for each topic. Its key OK is True only if every group is valid.";

Begin["`Private`"];

(* ---------------- helpers ---------------- *)

(* A check whose name starts with "negative" is a control with a wrong or changed input. *)
group[checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks]|>, data];
stop[why_String] := Throw[<|"Valid" -> False, "Failed" -> {why}, "Reason" -> why|>, stopped];
SetAttributes[guard, HoldFirst];
guard[x_] := With[{r = Catch[x, stopped]},
   If[AssociationQ[r] && KeyExistsQ[r, "Valid"], r,
    <|"Valid" -> False, "Failed" -> {"Unexpected result"}, "Reason" -> "Unexpected result"|>]];

file[root_, folder_, name_] := With[{path = FileNameJoin[{root, folder, name}]},
   If[! FileExistsQ[path], stop["Missing file " <> name]]; path];

exact[x_] := ToString[x, InputForm];
(* x rounded to d decimals, and x cut or raised to d decimals, as text. NumberForm works on decimal
   approximations, these also round exact numbers. *)
fixed[x_, d_] := With[{n = Round[x 10^d]},
   If[n < 0, "-", ""] <> IntegerString[Quotient[Abs[n], 10^d]] <> "." <> IntegerString[Mod[Abs[n], 10^d], 10, d]];
down[x_, d_] := fixed[Floor[x 10^d]/10^d, d];
up[x_, d_] := fixed[Ceiling[x 10^d]/10^d, d];

edgePairs[g_] := Sort[Sort /@ (List @@@ EdgeList[g])];
listBound[g_] := Length[First[FindIndependentVertexSet[g]]];

(* Pivots of a symmetric elimination, or None if the matrix is not positive
   definite. Positive pivots write the form as a sum of squares. With exact
   entries the decision is exact. PositiveDefiniteMatrixQ gives only True or
   False, and LUDecomposition exchanges rows of decimal matrices, so the pivots
   are found here. *)
pivots[m_] := Module[{a = m, n = Length[m], p = {}},
   Do[
    If[! TrueQ[a[[k, k]] > 0], Return[None, Module]];
    AppendTo[p, a[[k, k]]];
    If[k < n, a[[k + 1 ;;, k + 1 ;;]] -= Outer[Times, a[[k + 1 ;;, k]], a[[k, k + 1 ;;]]]/a[[k, k]]],
    {k, n}];
   p];
positiveQ[m_] := pivots[m] =!= None;

(* ---------------- order of the pentagons on the rim ---------------- *)

(* A ring with an odd number of twists has one rim. Every pentagon has one free
   event of degree two on it. Walk along the rim and note the pentagon of each
   free event. The first list in dictionary order fixes the start and the direction. *)
rimOrder[word_] := Module[{g = PentagonRingGraph[word], edges, cells, sets, cellEdges, shared, rim, near, walk,
    label, free, cycle, seq, n = StringLength[word]},
   edges = edgePairs[g];
   (* Only the pentagons have a free event. The ring can contain one more cycle of five. *)
   cells = Select[FindCycle[g, {5}, All], AnyTrue[Union[Flatten[List @@@ #]], VertexDegree[g, #] === 2 &] &];
   If[Length[cells] =!= n, Return[None]];
   cellEdges = Map[Sort[Sort /@ (List @@@ #)] &, cells];
   sets = Map[Union[Flatten[#]] &, cellEdges];
   shared = Select[edges, Function[e, Count[cellEdges, c_ /; MemberQ[c, e]] === 2]];
   rim = Graph[Range[VertexCount[g]], UndirectedEdge @@@ Complement[edges, shared]];
   If[! ConnectedGraphQ[rim] || Union[VertexDegree[rim]] =!= {2}, Return[None]];
   near = RelationGraph[Length[Intersection[sets[[#1]], sets[[#2]]]] === 2 &, Range[n], DirectedEdges -> False];
   walk = First /@ (List @@@ First[FindCycle[near, {n}, 1]]);
   label = AssociationThread[walk, Range[n]];
   free = Association[Table[First[Select[sets[[c]], VertexDegree[g, #] === 2 &]] -> label[c], {c, n}]];
   cycle = First /@ (List @@@ First[FindCycle[rim, {VertexCount[g]}, 1]]);
   seq = free /@ Select[cycle, KeyExistsQ[free, #] &];
   First[Sort[Join[Table[RotateLeft[seq, j], {j, n}], Table[RotateLeft[Reverse[seq], j], {j, n}]]]]];

order[] := Module[{twisted = rimOrder["ttttt"], direct = rimOrder["ddddd"]},
   group[
    <|"rimIsOneCircle" -> ListQ[twisted],
     "pageClockwiseOrder" -> twisted === {1, 3, 5, 2, 4},
     "negative: the direct ring has two rims" -> direct === None|>,
    <|"Order" -> If[ListQ[twisted], twisted, {}],
     "Rule" -> "Order of the five free vertices on the single rim of the closed ring, pentagons numbered along the ring."|>]];

(* ---------------- one letter changes two settings ---------------- *)

(* A setting is an edge of the ring: two exclusive events that are asked together. *)
flip[word_, k_] := StringReplacePart[word, If[StringTake[word, {k}] === "d", "t", "d"], {k, k}];
(* The angles of three beam splitters that measure two events a and b, in the order in which light meets them:
   paths 1 and 2, then 2 and 3, then 1 and 2 again. EulerAngles lists them the other way round. {x, y, z} and
   {x + Pi, -y, z + Pi} are the same turn. The slide shows the one with a middle angle between 0 and 180 degrees
   and the outer angles between -180 and 180 degrees. *)
splitterAngles[a_, b_] := With[{e = Reverse[EulerAngles[{a, b, Cross[a, b]}, {3, 1, 3}]]},
   Mod[If[e[[2]] < 0, {1, -1, 1} e + {Pi, 0, Pi}, e], 2 Pi, -Pi]];

directions[root_] := Module[{path = file[root, "Programs", "FullRingWitness.wl"], w},
   If[Length[DownValues[FullRingWitness`FullRingWitness]] === 0,
    Block[{$ContextPath = $ContextPath}, Get[path]]];
   w = FullRingWitness`FullRingWitness[];
   If[! AssociationQ[w] || Dimensions[w["Rays"]] =!= {27, 3}, stop["The program FullRingWitness.wl returned a failure."]];
   w];

letters[root_] := Module[{word = "ddtddtddt", witness = directions[root], ours, other, rings, changes, unit,
    pairs = {{4, 7}, {6, 8}}, splitters, angles, error, between},
   ours = edgePairs[PentagonRingGraph[word]];
   other = edgePairs[PentagonRingGraph[flip[word, 2]]];
   rings = AssociationMap[edgePairs[PentagonRingGraph[#]] &, StringJoin /@ Tuples[{"d", "t"}, 9]];
   changes = Union[Flatten[Table[Length[Complement[rings[x], rings[flip[x, k]]]], {x, Keys[rings]}, {k, 9}]]];
   unit = N[Normalize[#], 30] & /@ witness["Rays"];
   splitters = Map[splitterAngles @@ unit[[#]] &, pairs];
   angles = Round[10 splitters/Degree];
   (* The three beam splitters rebuild the two directions and the third detector. *)
   error = Max[Abs[Flatten[MapThread[
        EulerMatrix[Reverse[#2], {3, 1, 3}] - Append[unit[[#1]], Cross @@ unit[[#1]]] &, {pairs, splitters}]]]];
   between = Map[Round[10 ArcCos[Abs[Dot @@ unit[[#]]]]/Degree] &, Join[pairs, {{4, 8}, {6, 7}}]];
   group[
    <|"pageSettings" -> Length[ours] === 36,
     "sameSettingsAsTheDirections" -> ours === Sort[Sort /@ witness["Edges"]],
     "secondLetterD" -> Complement[ours, other] === {{4, 7}, {6, 8}},
     "secondLetterT" -> Complement[other, ours] === {{4, 8}, {6, 7}},
     "otherSettingsStay" -> Length[Intersection[ours, other]] === 34,
     "oneLetterTwoSettingsInEveryRingOfNine" -> Length[rings] === 512 && changes === {2},
     "settingsNoLetterChanges" -> Length[Intersection @@ Values[rings]] === 18,
     "splittersMakeTheSetting" -> TrueQ[error < 10^-20],
     "pageAngles47" -> angles[[1]] === {371, 1014, 450},
     "pageAngles68" -> angles[[2]] === {-722, 757, 548},
     "rightAnglesForD" -> Take[between, 2] === {900, 900},
     "negative: the pairs of t are not at right angles here" -> Drop[between, 2] === {551, 506}|>,
    <|"Word" -> word, "Letter" -> 2, "Total" -> Length[ours],
     "D" -> Complement[ours, other], "T" -> Complement[other, ours], "Stay" -> Length[Intersection[ours, other]],
     "ChangesPerLetter" -> First[changes], "RingsTested" -> Length[rings],
     "NeverChange" -> Length[Intersection @@ Values[rings]],
     "Degrees47" -> (fixed[#/10, 1] & /@ angles[[1]]), "Degrees68" -> (fixed[#/10, 1] & /@ angles[[2]]),
     "BetweenT" -> (fixed[#/10, 1] & /@ Drop[between, 2])|>]];

(* ---------------- marks of a list ---------------- *)

(* Three joins in any order, starting and ending at an edge without marks. The
   events of the chain of four pentagons are numbered along the chain: 1 and 2
   are the first edge, 10 and 11 the last. The list marks four events, so in a
   long ring every order allows at least 4/3 marks per pentagon. *)
marksOf[word_] := If[StringStartsQ[word, "d"], {3, 4, 6, 9}, {3, 5, 7, 9}];

lists[] := Module[{words = StringJoin /@ Tuples[{"d", "t"}, 3], triples},
   triples = Table[With[{marks = marksOf[w]},
      <|"Word" -> w, "Marks" -> marks,
       "Gains" -> (Length[Intersection[marks, #]] & /@ {{3, 4, 5}, {6, 7, 8}, {9, 10, 11}}),
       "Total" -> Length[marks], "Legal" -> IndependentVertexSetQ[PentagonRingGraph[w, "Closed" -> False], marks]|>], {w, words}];
   group[
    <|"allEightTriplesFourMarks" -> Length[triples] === 8 && AllTrue[triples, TrueQ[#["Legal"]] && #["Total"] === 4 &],
     "endEdgesEmpty" -> AllTrue[triples, Intersection[#["Marks"], {1, 2, 10, 11}] === {} &],
     "negative: the marks for a first d are not allowed after a first t" ->
      ! IndependentVertexSetQ[PentagonRingGraph["tdd", "Closed" -> False], marksOf["ddd"]]|>,
    <|"Triples" -> triples, "MarksPerPentagon" -> exact[First[Lookup[triples, "Total"]]/3],
     "Spare" -> "One or two empty pentagons at the end change the count by a bounded amount, so the rate stays at least 4/3."|>]];

(* ---------------- one ddt block gains at most Sqrt[5] - 2 ---------------- *)

(* The nine events of a block split into two exclusive pairs and one pentagon.
   Without the edges between the groups both limits can only grow, and the
   quantum limit is then the sum 1 + Sqrt[5] + 1. *)
blockBound[] := Module[{g = PentagonRingGraph["ddt", 3], parts = {{2, 3}, {4, 5, 6, 8, 7}, {9, 10}}, sub, list,
    theta, exactTheta = {1, Sqrt[5], 1}, gain, share, seven},
   sub = Subgraph[g, #] & /@ parts;
   list = listBound /@ sub;
   theta = ExclusivityBounds[#, "Quantum"] & /@ {CompleteGraph[2], CycleGraph[5], CompleteGraph[2]};
   gain = Total[exactTheta - list];
   share = gain/3;
   seven = ExclusivityBounds[CycleGraph[7], "Quantum"];
   group[
    <|"groupsAreTwoPairsAndOnePentagon" -> (EdgeCount /@ sub) === {1, 5, 1} && IsomorphicGraphQ[sub[[2]], CycleGraph[5]],
     "groupsDisjoint" -> Sort[Flatten[parts]] === Range[2, 10],
     "listLimits" -> list === {1, 2, 1},
     "quantumLimits" -> TrueQ[Max[Abs[theta - exactTheta]] < 10^-5],
     "blockGain" -> TrueQ[gain == Sqrt[5] - 2],
     "threePentagonsShare" -> TrueQ[share < (Sqrt[5] - 2)/2],
     "negative: the list limit one lower in the pentagon group breaks the share" -> ! TrueQ[(gain + 1)/3 < (Sqrt[5] - 2)/2],
     "negative: a seven cycle gives another constant" -> TrueQ[Abs[(seven - 3) - (Sqrt[5] - 2)] > 1/100]|>,
    <|"Groups" -> parts, "ListLimits" -> list, "QuantumLimits" -> (exact /@ exactTheta),
     "GroupGains" -> (exact /@ (exactTheta - list)), "BlockGain" -> exact[gain],
     "PerPentagon" -> "(-2 + Sqrt[5])/3", "PerPentagonDecimal" -> N[share],
     "HalfOfSingle" -> "(-2 + Sqrt[5])/2", "HalfDecimal" -> N[(Sqrt[5] - 2)/2],
     "Cited" -> "The Lovasz number of the pentagon is Sqrt[5] (Lovasz 1979). The package confirms it numerically here."|>]];

(* ---------------- exact bounds for the limit of repeated ddt ---------------- *)

(* The quantum limit of a long ring of ddt blocks is the smallest s for which
     {{1 + W0 - X, W1}, {Transpose[W1], X}}                  and
     {{1 + W0 + W1 + Transpose[W1], 1}, {1, s}}
   are positive semidefinite. W0 has weights on the edges inside one block, W1
   on the edges to the next block, X is any symmetric matrix. A barrier method
   finds a good point. Its rounded entries are then checked in exact arithmetic,
   so the two bounds do not depend on trust in the solver. The method is written
   out here because the last steps need 60 digits, and SemidefiniteOptimization
   has no option for more digits. *)

(* Edges inside a block, and pairs {a, b} with a in one block and b in the next *)
blockEdges[] := With[{e = edgePairs[PentagonRingGraph["ddt", 3]]},
   {Select[e, Last[#] <= 9 &], {First[#], Last[#] - 9} & /@ Select[e, First[#] <= 9 && 10 <= Last[#] <= 18 &]}];

upperPairs = Flatten[Table[{i, j}, {i, 9}, {j, i, 9}], 1];

(* The vector z holds the weights inside, the weights to the next block, the upper half of X, and s. *)
matrices[z_, in_, out_] := Module[{n = Length[in], m = Length[out], w0, w1, x},
   w0 = Normal[SparseArray[Join[Thread[in -> z[[;; n]]], Thread[(Reverse /@ in) -> z[[;; n]]]], {9, 9}]];
   w1 = Normal[SparseArray[Thread[out -> z[[n + 1 ;; n + m]]], {9, 9}]];
   x = ConstantArray[0, {9, 9}];
   MapThread[(x[[#1[[1]], #1[[2]]]] = #2; x[[#1[[2]], #1[[1]]]] = #2) &, {upperPairs, z[[n + m + 1 ;; n + m + 45]]}];
   {w0, w1, x}];

blockMatrix[{w0_, w1_, x_}] := ArrayFlatten[{{IdentityMatrix[9] + w0 - x, w1}, {Transpose[w1], x}}];
phaseZero[{w0_, w1_, _}] := IdentityMatrix[9] + w0 + w1 + Transpose[w1];
sumMatrix[w_, s_] := ArrayFlatten[{{phaseZero[w], ConstantArray[1, {9, 1}]}, {ConstantArray[1, {1, 9}], {{s}}}}];

(* Newton steps on s/mu - log det of both matrices, for mu = 1, 1/10, ..., 10^-12.
   Both matrices depend linearly on z, so each is stored as a constant part and
   one sparse row for every variable. The last steps use 60 digits. *)
solveBarrier[in_, out_] := Module[{nv = Length[in] + Length[out] + 46, linear, parts, matrix, logDet, high, objective,
    centre, z, mu},
   linear[f_] := Module[{f0 = f[ConstantArray[0, nv]], fi, pos},
     fi = Table[f[UnitVector[nv, i]] - f0, {i, nv}];
     pos = Union @@ (Position[#, Except[0], {2}, Heads -> False] & /@ fi);
     <|"F0" -> f0, "Pos" -> pos, "B" -> SparseArray[Table[Extract[fi[[i]], pos], {i, nv}]]|>];
   parts = {linear[blockMatrix[matrices[#, in, out]] &], linear[sumMatrix[matrices[#, in, out], #[[nv]]] &]};
   matrix[b_, v_] := b["F0"] + Normal[SparseArray[Thread[b["Pos"] -> Normal[v . b["B"]]], Dimensions[b["F0"]]]];
   logDet[m_] := With[{p = pivots[m]}, If[p === None, None, Total[Log[p]]]];
   high = SetPrecision[#, 60] &;
   objective[v_, t_, digits_] := With[{l = Table[logDet[digits[matrix[b, v]]], {b, parts}]},
     If[MemberQ[l, None], None, v[[nv]]/t - Total[l]]];
   centre[start_, t_, tol_, digits_] := Module[{v = digits[start], grad, hess, inv, rows, cols, dz, dec, f, step, trial, ft},
     Do[
      grad = digits[UnitVector[nv, nv]/t];
      hess = 0;
      Do[
       inv = Inverse[digits[matrix[b, v]]];
       inv = (inv + Transpose[inv])/2;
       {rows, cols} = Transpose[b["Pos"]];
       grad = grad - b["B"] . Extract[inv, b["Pos"]];
       hess = hess + b["B"] . (inv[[rows, rows]] inv[[cols, cols]]) . Transpose[b["B"]],
       {b, parts}];
      hess = Normal[hess];
      dz = LinearSolve[(hess + Transpose[hess])/2, Normal[grad]];
      If[! VectorQ[dz, NumericQ], Break[]];
      dec = Abs[Normal[grad] . dz];
      If[dec < tol, Break[]];
      (* Halve the step until the objective falls enough. The damped Newton step is always allowed. *)
      f = objective[v, t, digits];
      step = 1;
      While[True,
       trial = digits[v - step dz];
       ft = objective[trial, t, digits];
       If[ft =!= None && f =!= None && ft <= f - step dec/4, Break[]];
       If[! TrueQ[step > 1/(1 + Sqrt[dec])], trial = digits[v - dz/(1 + Sqrt[dec])]; Break[]];
       step = step/2];
      v = trial,
      {60}];
     v];
   (* Start with all weights zero, X = 1/2 and s = 10. Both matrices are positive there. *)
   z = Join[ConstantArray[0, Length[in] + Length[out]], Boole[First[#] === Last[#]]/2 & /@ upperPairs, {10}];
   Do[
    mu = 10^-k;
    z = centre[z, mu, If[k === 12, 10^-16, 1/10], If[k <= 6, N, high]],
    {k, 0, 12}];
   <|"z" -> z, "Dual" -> Table[With[{inv = Inverse[high[matrix[b, z]]]}, 10^-12 (inv + Transpose[inv])/2], {b, parts}]|>];

exactBounds[] := Module[{n = 9, in, out, solved, round, w, block, p0, squares, s, za, zq, a, cross, b, vec, try, found},
   {in, out} = blockEdges[];
   solved = Quiet[solveBarrier[in, out]];
   If[! VectorQ[solved["z"], NumericQ] || ! AllTrue[solved["Dual"], MatrixQ[#, NumericQ] &], Return[None]];
   round[v_] := Round[v 10^14]/10^14;
   (* From above: exact weights with positive matrices. The best s for them is 1 . Inverse[P] . 1. *)
   w = matrices[round /@ solved["z"], in, out];
   block = blockMatrix[w];
   p0 = phaseZero[w];
   squares = {pivots[block], pivots[p0]};
   If[MemberQ[squares, None], Return[None]];
   s = Total[LinearSolve[p0, ConstantArray[1, n]]];
   (* From below: a dual point. The equalities on the edges are set exactly, and
      a small multiple of the identity keeps the matrices positive. *)
   {za, zq} = solved["Dual"];
   b = Map[round, zq[[;; n, ;; n]]/zq[[n + 1, n + 1]], {2}];
   b = (b + Transpose[b])/2;
   vec = round /@ (zq[[;; n, n + 1]]/zq[[n + 1, n + 1]]);
   a = Map[round, (za[[;; n, ;; n]] + za[[n + 1 ;;, n + 1 ;;]])/2, {2}];
   a = (a + Transpose[a])/2;
   cross = Map[round, za[[;; n, n + 1 ;;]], {2}];
   try[d_] := Module[{aa = a + d IdentityMatrix[n], bb = b + d IdentityMatrix[n], cc = cross, two},
     Do[aa[[First[e], Last[e]]] = aa[[Last[e], First[e]]] = -bb[[First[e], Last[e]]], {e, in}];
     Do[cc[[First[e], Last[e]]] = -bb[[First[e], Last[e]]], {e, out}];
     two = ArrayFlatten[{{aa, cc}, {Transpose[cc], aa}}];
     If[positiveQ[two] && positiveQ[bb - Outer[Times, vec, vec]],
      <|"A11" -> aa, "A12" -> cc, "B11" -> bb, "b" -> vec, "T" -> two,
       "Value" -> -Tr[aa] - Tr[bb] - 2 Total[vec], "Delta" -> d|>, None]];
   found = None;
   Do[found = try[10^-k]; If[found =!= None, Break[]], {k, 13, 7, -1}];
   If[found === None, Return[None]];
   <|"In" -> in, "Out" -> out, "Block" -> block, "SmallestPivot" -> Min[squares],
    "Upper" -> s/3, "Lower" -> found["Value"]/3, "Dual" -> found|>];

certificate[root_, c_] := Module[{lo, hi, stored, gap, changed},
   If[c === None, stop["No exact bounds were found."]];
   {lo, hi} = {c["Lower"], c["Upper"]};
   gap = {lo, hi} - 4/3;
   stored = Divide @@ (FromDigits /@ StringSplit[#, "/"]) & /@ Import[file[root, "Data", "ddt-limit-interval.json"], "RawJSON"];
   changed = c["Block"];
   changed[[1, 1]] -= 2;
   group[
    <|"upperSumOfSquares" -> TrueQ[c["SmallestPivot"] > 0],
     "orderedBounds" -> TrueQ[4/3 < lo <= hi],
     "insideStoredInterval" -> TrueQ[First[stored] <= lo && hi <= Last[stored]],
     "agreesWithThePackage" -> TrueQ[Abs[GluingAdvantage["ddt"]["Quantum"] - lo] < 10^-6],
     "pageFiveDecimals" -> fixed[lo, 5] === fixed[hi, 5] === "1.40323",
     "pageGapSixDecimals" -> (fixed[#, 6] & /@ gap) === {"0.069898", "0.069898"},
     "pageGapFourDecimals" -> (fixed[#, 4] & /@ gap) === {"0.0699", "0.0699"},
     "negative: a lowered diagonal entry is not positive" -> ! positiveQ[changed]|>,
    <|"Lower" -> exact[lo], "Upper" -> exact[hi], "LowerText" -> down[lo, 11], "UpperText" -> up[hi, 11],
     "Width" -> N[hi - lo], "FiveDecimals" -> fixed[hi, 5], "ListRate" -> "4/3",
     "Gap" -> <|"Lower" -> N[First[gap]], "Upper" -> N[Last[gap]],
       "SixDecimals" -> fixed[First[gap], 6], "FourDecimals" -> fixed[First[gap], 4]|>,
     "SmallestPivot" -> N[c["SmallestPivot"]], "DualShift" -> exact[c["Dual"]["Delta"]]|>]];

(* ---------------- closed rings that come close to the limit ---------------- *)

(* The dual point is a table of dot products for the vectors of two neighbouring
   blocks. Factor it into vectors. One rotation carries each block to the next,
   so a chain of any length follows. In a closed ring the last block is set to zero. *)
gram[c_] := Module[{dual, in, out, a11, a12, b11, vec, two, value, factor, h1, h2, u, s, v, rot, const, last, state,
    ring, rows, crossing},
   If[c === None, stop["No exact bounds were found."]];
   dual = c["Dual"];
   {a11, a12, b11, vec, two, value} = Lookup[dual, {"A11", "A12", "B11", "b", "T", "Value"}];
   {in, out} = Lookup[c, {"In", "Out"}];
   crossing = {First[#], Last[#] + 9} & /@ out;
   factor = N[CholeskyDecomposition[N[two, 60]]];
   h1 = factor[[All, ;; 9]];
   h2 = factor[[All, 10 ;;]];
   {u, s, v} = SingularValueDecomposition[h2 . Transpose[h1]];
   rot = u . Transpose[v];
   const = N[CholeskyDecomposition[N[ArrayFlatten[{{b11, Transpose[{vec}]}, {{vec}, {{1}}}}], 60]]];
   last = const[[All, 10]];
   const = const[[All, ;; 9]];
   state = Join[-last, ConstantArray[0., 18]];
   ring[m_] := Module[{vectors, h = h1, blocks, largest, score},
     blocks = Table[With[{now = Join[const, h]}, h = rot . h; Transpose[now]], {m - 1}];
     vectors = Join[Flatten[blocks, 1], ConstantArray[0., {9, 28}]];
     largest = Max[Abs[vectors[[First[#]]] . vectors[[Last[#]]]] & /@ edgePairs[PentagonRingGraph["ddt", m]]];
     score = Total[(state . #)^2/(# . #) & /@ Take[vectors, 9 (m - 1)]];
     <|"Blocks" -> m, "Pentagons" -> 3 m, "LargestEdgeDot" -> largest, "Score" -> score,
      "ScorePerPentagon" -> score/(3 m), "ProvedLowerPerPentagon" -> exact[(value/3) (m - 1)/m],
      "LossPerPentagon" -> N[(value/3)/m]|>];
   rows = ring /@ {3, 6, 12};
   group[
    <|"dualMatricesPositive" -> positiveQ[two] && positiveQ[b11 - Outer[Times, vec, vec]],
     "edgesInsideBlockZero" -> AllTrue[in, a11[[First[#], Last[#]]] + b11[[First[#], Last[#]]] === 0 &],
     "edgesToNextBlockZero" -> AllTrue[out, a12[[First[#], Last[#]]] + b11[[First[#], Last[#]]] === 0 &],
     "crossingEdgesAreSevenElevenNineTen" -> Sort[crossing] === {{7, 11}, {9, 10}},
     "sameGramInNextBlock" -> Max[Abs[Transpose[h2] . h2 - Transpose[h1] . h1]] < 10^-7,
     "turnRepeats" -> Max[Abs[rot . h1 - h2]] < 10^-6 && Max[Abs[Transpose[rot] . rot - IdentityMatrix[18]]] < 10^-8,
     "closedRingsOrthogonal" -> AllTrue[rows, #["LargestEdgeDot"] < 10^-6 &],
     "closedRingsReachBound" -> AllTrue[rows, TrueQ[#["Score"] >= (#["Blocks"] - 1) N[value] - 10^-6] &],
     "lossFalls" -> Greater @@ Lookup[rows, "LossPerPentagon"],
     "negative: a turned vector breaks a crossing edge" -> With[{p = out[[1, 1]], q = out[[1, 2]]},
       TrueQ[Abs[const[[All, p]] . const[[All, q]] + h1[[All, p]] . (rot . h1[[All, q]] + h1[[All, p]]/100)] > 10^-6]]|>,
    <|"CrossingEdges" -> crossing, "EdgeDotsInside" -> Length[in], "EdgeDotsToNext" -> Length[out],
     "RotationError" -> Max[Abs[rot . h1 - h2]], "Closed" -> rows,
     "Rule" -> "The last block is set to zero. The loss per pentagon is the block value divided by the number of pentagons, so it tends to zero."|>]];

(* ---------------- the replay ---------------- *)

Replay[root_String] := Module[{bounds = exactBounds[], groups},
   groups = <|"Order" -> guard[order[]], "Letters" -> guard[letters[root]], "Lists" -> guard[lists[]],
     "BlockBound" -> guard[blockBound[]], "Gram" -> guard[gram[bounds]],
     "Certificate" -> guard[certificate[root, bounds]]|>;
   Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &], "Groups" -> Keys[groups]|>, groups]];

End[];
EndPackage[];
