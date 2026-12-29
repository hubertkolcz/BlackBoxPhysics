(* ::Package:: *)

(* Replay for the slides about every order of joins: the finite check behind
   the main result.

   The main result: in long rings no order of the joins d (direct) and t (twist)
   keeps more gap per pentagon than repeated ddt, about g = 0.0699. The proof
   adds one pentagon after the other and needs only finitely many numbers. They
   are in the folder Data:
     proof-records.json    the tables of the proof, whole numbers only. They are the
                           numbers of the Lean files GlobalNumericData.lean,
                           GlobalPolicyData.lean and GlobalPolicyTable00.lean to
                           GlobalPolicyTable07.lean
     proof-room.json       the room of all 8,192 windows, as the slide draws it

   Words
     memory   the last twelve joins, read as a binary number u with d = 0 and t = 1
     mark     the marked end of the edge that the next pentagon shares with the
              last one: 0 none, 1 the first end, 2 the second end
     record   a memory together with a mark
     window   a memory together with the next join, so thirteen joins
     step     one new pentagon. The next join b leads from the memory u to the
              memory v = Mod[2 u + b, 4096]
     light(v) the number for light of a memory, the sum of two corner cells
     F(u, s)  the balance of a record, one stored number
     room     what a step leaves unused: right side minus left side of the rule

   The rule:  light(v) - new marks <= g + F(u, s) - F(v, s')

   What is tested here, with whole numbers and fractions and without Lean
   1. Every memory has two symmetric tables, 5 by 5 and 4 by 4. That makes 8,192
      tables. For all but six of them the leading determinants are calculated and
      are positive, so these tables are sums of squares.
   2. All 24,576 cases of the rule: 4,096 memories, 3 marks, 2 next joins.
   3. The cost of the two ends of a chain, the cost of closing a ring, and one
      example of two steps.

   What is not tested here
   1. The six tables of repeated ddt, two for each of its three memories 585,
      1170 and 2340. They hold the exact numbers of the ddt limit, for which only
      bounds are stored here, and their full determinants are zero. They have
      their own argument in the Lean proof (TransferPSD.lean): it names the
      vectors that such a table sends to zero and tests the part that is left.
   2. Two facts are taken from the Lean proof (GlobalAnchorSemantics.lean,
      isolatedRoot_anchor_enclosure). The exact numbers T, D0, D1 and D2 lie
      between Lower and Upper. The twelve exact numbers that the ddt tables share
      with their neighbours lie within 2/10^12 of the values in ddtValues below.
      Six first tables beside the ddt pattern use the second fact.
   3. That the tables of a chain add up to a bound for light, that the rule holds
      along chains and rings of every length, and that ddt reaches g. These steps
      are in the Lean proof, in the folder Proof of the repository. The proof is
      the author's own. Lean 4.33.0 accepted it on two computers in November and
      December 2026. It has no outside review yet, only reviews by AI tools.
   4. How the numbers were found. A computer search found them once. It is not
      repeated here: the numbers are only checked. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Records`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] checks the finite tables behind the main result with exact numbers: Marks, Light, Rule, TwoSteps, Seam and Balance. root is the folder RuleLab of the paclet. The result is an association with one group for each topic. Its key OK is True only if every group is valid. The key Limit says what is not tested.";

Begin["`Private`"];

(* ---------------- helpers ---------------- *)

(* A check whose name starts with "negative" is a control with a wrong or changed input. *)
group[checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks]|>, data];
stop[why_String] := Throw[<|"OK" -> False, "Reason" -> why|>, stopped];

(* x rounded to d decimals, as text. NumberForm works on decimal approximations, this also rounds exact numbers. *)
fixed[x_, d_] := With[{n = Round[x 10^d]},
   If[n < 0, "-", ""] <> IntegerString[Quotient[Abs[n], 10^d]] <> "." <> IntegerString[Mod[Abs[n], 10^d], 10, d]];

size = 4096;     (* number of memories *)
unit = 10^12;    (* cells of the tables and bounds are stored in units of 1/unit *)
fine = 10^18;    (* Phi, Rates and Potential are stored in units of 1/fine *)

word[n_, length_] := StringJoin[IntegerDigits[n, 2, length] /. {0 -> "d", 1 -> "t"}];

(* The memories of repeated ddt, and its three windows {memory, next join}. *)
ddtMemories = {585, 1170, 2340};
ddtWindows = {{585, 0}, {1170, 0}, {2340, 1}};

(* ---------------- the stored numbers ---------------- *)

shapes = <|"First" -> {4096, 4}, "Second" -> {4096, 8}, "Faces" -> {2048, 4}, "Phi" -> {4096, 3}, "Moves" -> {4096, 6},
   "Rates" -> {4096, 2}, "Potential" -> {4096}, "Lower" -> {5}, "Upper" -> {5}|>;

readData[root_, name_] := Module[{path = FileNameJoin[{root, "Data", name}], x},
   If[! FileExistsQ[path], stop["Missing file " <> name]];
   x = Quiet[Import[path, "RawJSON"]];
   If[! AssociationQ[x], stop["The file " <> name <> " cannot be read."]];
   x];
readTables[root_] := Module[{t = readData[root, "proof-records.json"]},
   If[! AllTrue[Keys[shapes], Dimensions[Lookup[t, #, None]] === shapes[#] && AllTrue[Flatten[t[#]], IntegerQ] &],
    stop["The file proof-records.json needs whole numbers in tables of the right size."]];
   KeyTake[t, Keys[shapes]]];
readRoom[root_] := Module[{room = Lookup[readData[root, "proof-room.json"], "Room", None]},
   If[! VectorQ[room, IntegerQ] || Length[room] =!= 2 size, stop["The file proof-room.json needs 8,192 whole numbers."]];
   room];

(* ---------------- the ways to mark a new pentagon ---------------- *)

(* The events of a new pentagon in order around it: first end of the shared
   edge, x1, x2, x3, second end of the shared edge. Neighbours are exclusive, so
   a list marks no two of them. The next shared edge has the ends x1 and x2. Its
   first end is x1 if the join before the pentagon is d, and x2 if it is t. A
   move is stored as the code x1 + 2 x2 + 4 x3. *)
bits[code_] := Reverse[IntegerDigits[code, 2, 3]];
legalQ[mark_, {x1_, x2_, x3_}] := FreeQ[Partition[{Boole[mark == 1], x1, x2, x3, Boole[mark == 2]}, 2, 1], {1, 1}];
legalMoves[mark_] := Select[Range[0, 7], legalQ[mark, bits[#]] &];

marks[t_] := Module[{ways, stored},
   ways = Flatten[Table[<|"Mark" -> s, "Current" -> join, "LegalMoves" -> Length[legalMoves[s]]|>, {s, 0, 2}, {join, {"d", "t"}}]];
   stored = Table[Union[t["Moves"][[All, 3 b + s + 1]]], {s, 0, 2}, {b, 0, 1}];
   group[
    <|"moveCountsPerEdgeState" -> Lookup[ways, "LegalMoves"] === {5, 5, 3, 3, 3, 3},
     "every stored move is one of the legal ways" -> AllTrue[Range[0, 2], SubsetQ[legalMoves[#], Union @@ stored[[# + 1]]] &],
     "negative: both ends of an edge cannot be marked" -> ! legalQ[0, bits[3]] && ! legalQ[1, bits[1]] && ! legalQ[2, bits[4]]|>,
    <|"Continuation" -> ways,
     "Rule" -> "Mark 0 means that no end of the shared edge is marked, 1 the first end, 2 the second end. LegalMoves counts the ways to mark the three new events."|>]];

(* ---------------- the two tables of a memory ---------------- *)

(* Neighbouring tables share cells. The file stores them once in Faces, one row
   for eleven joins: the first eleven joins of the memory for the shared edge
   behind, the last eleven for the shared edge ahead. Three rows of Faces belong
   to repeated ddt and hold rounded values of exact numbers. ddtValues has these
   twelve numbers, in the order of the Lean file GlobalAnchorNumeric.lean. *)
ddtValues = {
   {95882664248, 95882664248, 189931867605, 189931867605},
   {904117335751, 904117335751, 810068132394, 810068132394},
   {93065114113, 93065114113, 906934885886, 906934885886}};
ddtRows = {293, 586, 1171};
faces[t_] := ReplacePart[t["Faces"], Thread[ddtRows -> ddtValues[[{2, 3, 1}]]]];

firstTable[t_, face_, u_] := Module[{q = t["First"][[u + 1]], r = t["Second"][[u + 1]], in, out},
   in = face[[Quotient[u, 2] + 1]];
   out = face[[Mod[u, 2048] + 1]];
   (* A twist exchanges the two ends of the edge behind. *)
   If[OddQ[Quotient[u, 2]], in = in[[{3, 4, 1, 2}]]];
   {{unit - in[[1]], q[[1]], q[[2]], 0, unit - in[[2]]},
    {q[[1]], unit - in[[3]] - r[[1]], 0, -r[[2]], unit - in[[4]] - r[[4]]},
    {q[[2]], 0, out[[1]], q[[3]], out[[2]]},
    {0, -r[[2]], q[[3]], out[[3]] - r[[5]], out[[4]] - r[[7]]},
    {unit - in[[2]], unit - in[[4]] - r[[4]], out[[2]], out[[4]] - r[[7]], q[[4]]}}];
secondTable[t_, u_] := With[{r = t["Second"][[u + 1]]},
   {{r[[1]], r[[2]], r[[3]], r[[4]]}, {r[[2]], r[[5]], r[[6]], r[[7]]},
    {r[[3]], r[[6]], unit, unit}, {r[[4]], r[[7]], unit, r[[8]]}}];

(* Sylvester's criterion: a symmetric matrix is positive definite, and so a sum
   of squares, if all its leading determinants are positive. The determinants are
   calculated here, not only PositiveDefiniteMatrixQ, because the slide shows them
   and the check has to be exact. *)
determinants[m_] := Table[Det[m[[1 ;; j, 1 ;; j]]], {j, Length[m]}];
positiveQ[m_] := m === Transpose[m] && AllTrue[determinants[m], # > 0 &];

(* How much a first table can change if each of the twelve ddt numbers moves by
   at most distance. The table is linear in them, so steps of one unit give the
   change of every cell. The largest absolute row sum of a symmetric change is a
   bound for the shift of the lowest eigenvalue. *)
tableError[t_, face_, u_, distance_] := Module[{base = firstTable[t, face, u], steps},
   steps = Table[Abs[firstTable[t, ReplacePart[face, {row, k} -> face[[row, k]] + 1], u] - base], {row, ddtRows}, {k, 4}];
   distance Max[Total /@ Total[steps, 2]]];

light[t_] := Module[{face = faces[t], margin = 100, all = Range[0, size - 1], beside, firsts, seconds, a, b, changed, distance, error},
   (* Six more memories share a ddt row with the three ddt memories. *)
   beside = Select[Complement[all, ddtMemories], IntersectingQ[ddtRows - 1, {Quotient[#, 2], Mod[#, 2048]}] &];
   firsts = Complement[all, ddtMemories, beside];
   seconds = Complement[all, ddtMemories];
   a = firstTable[t, face, 0];
   b = secondTable[t, 0];
   changed = ReplacePart[a, {5, 5} -> a[[5, 5]] - unit/100];
   distance = Max[(t["Upper"] - t["Lower"])[[3 ;; 5]]]/2;
   error = Max[tableError[t, face, #, distance] & /@ beside];
   group[
    <|"4087 first tables have positive leading determinants" ->
      (Length[firsts] === 4087 && AllTrue[firsts, positiveQ[firstTable[t, face, #]] &]),
     "4093 second tables have positive leading determinants" ->
      (Length[seconds] === 4093 && AllTrue[seconds, positiveQ[secondTable[t, #]] &]),
     "six first tables beside the ddt pattern keep a margin" ->
      (beside === {292, 584, 1171, 2341, 2633, 3218} &&
        AllTrue[beside, positiveQ[firstTable[t, face, #] - margin IdentityMatrix[5]] &]),
     "exact ddt numbers within 2 units change these six tables by less than the margin" -> (distance === 2 && 0 < error < margin),
     "the stored ddt cells lie within 2 units of the values used" -> (Max[Abs[t["Faces"][[ddtRows]] - face[[ddtRows]]]] <= distance),
     "corners add to the number for light" -> (a[[5, 5]] + b[[4, 4]] === 1528095465030),
     "negative: a corner lowered by one hundredth fails the test" -> ! positiveQ[changed]|>,
    <|"Memory" -> word[0, 12], "FirstTable" -> N[a/unit], "SecondTable" -> N[b/unit],
     "FirstCorner" -> N[a[[5, 5]]/unit], "SecondCorner" -> N[b[[4, 4]]/unit], "LightNumber" -> N[(a[[5, 5]] + b[[4, 4]])/unit],
     "FirstDeterminants" -> N[determinants[a]/unit^Range[5]], "SecondDeterminants" -> N[determinants[b]/unit^Range[4]],
     "Memories" -> size, "Tables" -> 2 size, "TablesTested" -> Length[firsts] + Length[seconds] + Length[beside],
     "NotTested" -> (word[#, 12] & /@ ddtMemories),
     "BesideDdt" -> <|"Memories" -> (word[#, 12] & /@ beside), "AssumedDistance" -> distance, "TableError" -> error,
       "Margin" -> margin, "Unit" -> "10^-12",
       "Premise" -> "Taken from the Lean proof: each exact ddt number lies within 2/10^12 of the value used."|>|>]];

(* ---------------- every case of the rule ---------------- *)

(* The stored moves for one next join b and one mark s, as vectors over all memories. *)
moves[t_, b_, s_] := Module[{u = Range[0, size - 1], code, x1, x2, x3, twist, first, second, to},
   code = t["Moves"][[All, 3 b + s + 1]];
   x1 = Mod[code, 2];
   x2 = Mod[Quotient[code, 2], 2];
   x3 = Quotient[code, 4];
   twist = Mod[u, 2];
   first = (1 - twist) x1 + twist x2;
   second = (1 - twist) x2 + twist x1;
   to = first + 2 second;
   <|"v" -> Mod[2 u + b, size], "To" -> to, "Gain" -> x1 + x2 + x3,
    (* No two neighbours are marked, and the new mark is 0, 1 or 2. *)
    "Legal" -> (Max[Boole[s == 1] x1 + x1 x2 + x2 x3 + Boole[s == 2] x3] === 0 && Max[to] <= 2 && Min[code] >= 0 && Max[code] <= 7)|>];
allLegalQ[t_] := AllTrue[Tuples[{{0, 1}, {0, 1, 2}}], TrueQ[moves[t, First[#], Last[#]]["Legal"]] &];
withMove[t_, place_, code_] := Append[t, "Moves" -> ReplacePart[t["Moves"], place -> code]];
at[table_, rows_, columns_] := Extract[table, Transpose[{rows + 1, columns + 1}]];

(* The rule is the sum of two parts with one stored rate for each window:
     light(v) + psi(v) - psi(u) - rate(u, b) <= g      the part of light
     rate(u, b) <= new marks + phi(v, s') - phi(u, s)  the part of the marks
   The balance is F = psi - phi. The part of light depends on the exact numbers
   T = D0 + D1 + D2 and g = T/3 - 4/3 of repeated ddt. So light and psi are
   written as five coefficients, of 1, T, D0, D1 and D2, all multiplied by
   3*10^18. Then the bounds Lower and Upper give the worst case. *)
lightPart[t_, u_] := Switch[u,
   585, {0, 0, 0, 0, 3 fine}, 1170, {0, 0, 3 fine, 0, 0}, 2340, {0, 0, 0, 3 fine, 0},
   _, {3 (fine/unit) (t["First"][[u + 1, 4]] + t["Second"][[u + 1, 8]]), 0, 0, 0, 0}];
psiPart[t_, u_] := With[{r = t["Rates"]}, Switch[u,
    585, {0, 0, 0, 0, 0},
    1170, {3 r[[586, 1]] - 4 fine, fine, -3 fine, 0, 0},
    2340, {3 (r[[586, 1]] + r[[1171, 1]]) - 8 fine, 2 fine, -3 fine, -3 fine, 0},
    _, {3 t["Potential"][[u + 1]], 0, 0, 0, 0}]];
(* Left side minus right side in the part of light, for one window *)
excess[t_, {u_, b_}] := With[{v = Mod[2 u + b, size]},
   lightPart[t, v] + psiPart[t, v] - psiPart[t, u] + {4 fine - 3 t["Rates"][[u + 1, b + 1]], -fine, 0, 0, 0}];
(* The largest value that five coefficients can take between the bounds *)
highest[part_, t_] := Total[MapThread[#1 If[#1 >= 0, #3, #2] &, {part, t["Lower"], t["Upper"]}]]/(3 fine unit);
lowest[part_, t_] := -highest[-part, t];
(* The middle of the bounds for 1, T, D0, D1, D2. It serves for the decimals that are shown. *)
middle[t_] := With[{d = (t["Lower"] + t["Upper"])[[3 ;; 5]]/(2 unit)}, Join[{1, Total[d]}, d]];

(* Room of one case, if the part of light has the given excess *)
caseRoom[t_, {u_, b_, s_}, value_] := With[{m = moves[t, b, s], v = Mod[2 u + b, size]},
   m["Gain"][[u + 1]] + (t["Phi"][[v + 1, m["To"][[u + 1]] + 1]] - t["Phi"][[u + 1, s + 1]] - t["Rates"][[u + 1, b + 1]])/fine - value];

rule[t_, drawn_] := Module[{all, marksKeep, others, least, point, g, lights, psi, room, window, touching, sorted, next,
    tight, from, join, state, raised, before, after, afterAtMost},
   all = Flatten[Table[{b, s, moves[t, b, s]}, {b, 0, 1}, {s, 0, 2}], 1];
   If[! AllTrue[all, TrueQ[#[[3]]["Legal"]] &], Return[group[<|"every chosen step is legal" -> False|>, <||>]]];
   marksKeep = AllTrue[all, Function[{c}, With[{b = c[[1]], s = c[[2]], m = c[[3]]},
       Min[fine m["Gain"] + at[t["Phi"], m["v"], m["To"]] - t["Phi"][[All, s + 1]] - t["Rates"][[All, b + 1]]] >= 0]]];
   others = Complement[Tuples[{Range[0, size - 1], {0, 1}}], ddtWindows];
   least = -Max[highest[excess[t, #], t] & /@ others];
   (* The room of all cases, with the middle of the bounds. The order is b, s, u. *)
   point = middle[t];
   g = point[[2]]/3 - 4/3;
   lights = Table[lightPart[t, n] . point/(3 fine), {n, 0, size - 1}];
   psi = Table[psiPart[t, n] . point/(3 fine), {n, 0, size - 1}];
   room = Function[{c}, With[{s = c[[2]], m = c[[3]]},
        g + psi - t["Phi"][[All, s + 1]]/fine - psi[[m["v"] + 1]] + at[t["Phi"], m["v"], m["To"]]/fine -
         lights[[m["v"] + 1]] + m["Gain"]]] /@ all;
   (* The room of a window is the least room of its three marks. The number of a
      window is its thirteen joins read as a binary number. *)
   window = Flatten[Transpose[{MapThread[Min, room[[1 ;; 3]]], MapThread[Min, room[[4 ;; 6]]]}]];
   touching = Flatten[Position[window, 0]] - 1;
   sorted = Sort[window];
   next = sorted[[4]];
   (* A control: raise the number for light by 1/10000 in one memory behind a
      window with little room. The rule has to break there. *)
   tight = SelectFirst[Range[0, 2 size - 1], 0 < window[[# + 1]] <= 2 next && ! MemberQ[ddtMemories, Mod[#, size]] &];
   {from, join} = {Quotient[tight, 2], Mod[tight, 2]};
   state = First[Ordering[room[[3 join + 1 ;; 3 join + 3, from + 1]], 1]] - 1;
   raised = Append[t, "First" -> MapAt[# + unit/10^4 &, t["First"], {Mod[tight, size] + 1, 4}]];
   before = caseRoom[t, {from, join, state}, excess[t, {from, join}] . point/(3 fine)];
   after = caseRoom[raised, {from, join, state}, excess[raised, {from, join}] . point/(3 fine)];
   afterAtMost = caseRoom[raised, {from, join, state}, lowest[excess[raised, {from, join}], t]];
   group[
    <|"every chosen step is legal" -> True,
     "every case keeps the rule for marks" -> marksKeep,
     (* In a ddt window the coefficients cancel: T = D0 + D1 + D2, and the three rates add to 4. *)
     "the three ddt windows keep the rule with equality" ->
      (AllTrue[ddtWindows, With[{e = excess[t, #]}, e[[1]] === 0 && e[[3 ;; 5]] === -e[[2]] {1, 1, 1}] &] &&
        t["Rates"][[586, 1]] + t["Rates"][[1171, 1]] + t["Rates"][[2341, 2]] === 4 fine),
     "every other window leaves at least 1/200000" -> (Length[others] === 8189 && least >= 1/200000),
     "no case has negative room" -> (Min[Flatten[room]] === 0),
     "only the ddt windows touch g" ->
      (Sort[word[#, 13] & /@ touching] === {"ddtddtddtddtd", "dtddtddtddtdd", "tddtddtddtddt"}),
     "the drawn list agrees" -> (Max[Abs[drawn/10^9 - window]] <= 1/10^9),
     "the bounds of the exact numbers are in order" ->
      (t["Lower"][[1]] === t["Upper"][[1]] === unit && AllTrue[t["Upper"] - t["Lower"], # >= 0 &] &&
        t["Lower"][[2]] <= unit point[[2]] <= t["Upper"][[2]]),
     "negative: a little more light in one memory breaks the rule" ->
      (highest[excess[raised, {from, join}], t] > 0 && before === room[[3 join + state + 1, from + 1]] && before > 0 &&
        after === before - 1/10^4 && after < 0 && afterAtMost < 0),
     "negative: a move that marks both ends of an edge is rejected" ->
      (! allLegalQ[withMove[t, {1, 1}, 3]] && ! allLegalQ[withMove[t, {1, 2}, 5]]),
     "negative: a move code below 0 is rejected" -> ! allLegalQ[withMove[t, {1, 1}, -4]]|>,
    <|"Memories" -> size, "EdgeStates" -> 3, "NextJoins" -> 2, "Cases" -> Length[Flatten[room]],
     "Windows" -> Length[window], "MinimumRoom" -> N[Min[Flatten[room]]],
     "TouchingWindows" -> (word[#, 13] & /@ touching), "Touching" -> Length[touching],
     "SmallestOtherRoom" -> N[next], "CertifiedOtherRoom" -> N[1/200000],
     "HalfOfTheWindowsAbove" -> N[sorted[[size]]], "LargestRoom" -> N[Last[sorted]],
     "WindowsByRoom" -> <|"None" -> Count[window, 0], "BelowOneThousandth" -> Count[window, x_ /; 0 < x < 1/1000],
       "BelowOneHundredth" -> Count[window, x_ /; 1/1000 <= x < 1/100], "More" -> Count[window, x_ /; x >= 1/100]|>,
     "LimitPerPentagon" -> N[g],
     "Control" -> <|"Window" -> word[tight, 13], "EdgeState" -> state, "RaisedMemory" -> word[Mod[tight, size], 12],
       "RoomBefore" -> N[before], "RoomAfter" -> N[after], "HighestRoomAfter" -> N[afterAtMost]|>|>]];

(* ---------------- two steps after a long run of direct joins ---------------- *)

(* The lower bound for g *)
lowerG[t_] := (Total[t["Lower"][[3 ;; 5]]]/unit - 4)/3;

(* A chain of fifteen pentagons with direct joins only. The stored moves mark one
   pentagon after the other, from an empty first edge. In the open chain the
   pentagon n shares the events 3 n - 2 and 3 n - 1 with the one before, and its
   new events x1, x2 and x3 are 3 n + 1, 3 n + 2 and 3 n. The last two pentagons
   are the two steps of the slide. *)
twoSteps[t_] := Module[{joins = 14, graph, codes, states = {0}, events, before, new, all, g, numberForLight, balance, steps, best},
   graph = PentagonRingGraph["d", joins, "Closed" -> False];
   codes = Table[With[{code = t["Moves"][[1, Last[states] + 1]]},
      AppendTo[states, {1, 2, 0} . bits[code]]; code], {joins + 1}];
   If[Max[states] > 2, Return[group[<|"the stored moves are legal" -> False|>, <||>], Module]];
   events = MapIndexed[Pick[3 First[#2] + {1, 2, 0}, bits[#1], 1] &, codes];
   before = Union @@ Take[events, 13];
   new = Sort /@ Take[events, -2];
   all = Join[before, Flatten[new]];
   best = Length[First[FindIndependentVertexSet[graph]]];
   g = lowerG[t];
   numberForLight = (t["First"][[1, 4]] + t["Second"][[1, 8]])/unit;
   balance[s_] := (t["Potential"][[1]] - t["Phi"][[1, s + 1]])/fine;
   steps = Table[With[{from = states[[n]], to = states[[n + 1]], count = Length[events[[n]]]},
      <|"From" -> from, "To" -> to, "NewMarks" -> count, "Step" -> numberForLight - count,
       "BalanceBefore" -> balance[from], "BalanceAfter" -> balance[to],
       "Allowed" -> g + balance[from] - balance[to]|>], {n, {14, 15}}];
   group[
    <|"prefixLegal" -> (EdgeCount[Subgraph[graph, before]] === 0 && MemberQ[before, 40] && states[[14]] === 1),
     "firstStepAddsOne" -> (Length[new[[1]]] === 1 && EdgeCount[Subgraph[graph, Join[before, new[[1]]]]] === 0),
     "secondStepAddsTwo" -> (Length[new[[2]]] === 2 && EdgeCount[Subgraph[graph, all]] === 0),
     "sharedEdgeEmpty" -> (states[[15]] === 0 && FreeQ[all, 43 | 44]),
     "secondStartsWhereFirstEnds" -> (steps[[1]]["To"] === steps[[2]]["From"] && steps[[1]]["BalanceAfter"] === steps[[2]]["BalanceBefore"]),
     "bestListAtLeast" -> (best >= Length[all]),
     "firstStepAboveG" -> (steps[[1]]["Step"] > g),
     "secondStepBelowG" -> (steps[[2]]["Step"] < g),
     "bothStepsKeepTheRule" -> AllTrue[steps, #["Step"] <= #["Allowed"] &],
     "balancesCancel" -> (Total[Lookup[steps, "Allowed"]] === 2 g),
     "togetherBelowTwoG" -> (Total[Lookup[steps, "Step"]] < 2 g),
     "negative: without the balance the first step breaks the limit" -> ! (steps[[1]]["Step"] <= g),
     "negative: swapped balances break the first step" ->
      ! (steps[[1]]["Step"] <= g + steps[[1]]["BalanceAfter"] - steps[[1]]["BalanceBefore"]),
     "negative: one more mark on the shared edge is not allowed" -> EdgeCount[Subgraph[graph, Append[all, 44]]] > 0|>,
    <|"Memory" -> word[0, 12], "NewMarks" -> Lookup[steps, "NewMarks"], "NewEvents" -> new, "MarksBefore" -> Length[before],
     "ListMarks" -> Length[all], "BestList" -> best,
     "LightNumber" -> N[numberForLight], "LightText" -> fixed[numberForLight, 3],
     "Differences" -> Map[<|"Value" -> N[#["Step"]], "Text" -> fixed[#["Step"], 4], "AllowedText" -> fixed[#["Allowed"], 4],
         "BalanceBefore" -> fixed[#["BalanceBefore"], 4], "BalanceAfter" -> fixed[#["BalanceAfter"], 4]|> &, steps],
     "Exact" -> Map[ToString[#, InputForm] &, Lookup[steps, {"Step", "Allowed"}], {2}],
     "Together" -> N[Total[Lookup[steps, "Step"]]], "TogetherAllowed" -> N[2 g], "LowerBoundForG" -> N[g]|>]];

(* ---------------- closing a chain to a ring ---------------- *)

(* A ring of n pentagons without the events 1 and 2, and the open chain of the
   same n pentagons without the two events of its first and of its last edge, are
   the same graph. Tested here for every order of three to nine joins. *)
edgePairs[g_] := Sort[Sort /@ (List @@@ EdgeList[g])];
without[g_, events_] := With[{rest = VertexDelete[g, events]}, {Sort[VertexList[rest]], edgePairs[rest]}];

seam[] := Module[{lengths = Range[3, 9], words, first = {1, 2}, cases, removed, same, fewer},
   words = Flatten[Table[StringJoin /@ Tuples[{"d", "t"}, n], {n, lengths}]];
   (* For each word the ring, the chain, and the two events of the last edge of the chain *)
   cases = {PentagonRingGraph[#], PentagonRingGraph[StringDrop[#, -1], "Closed" -> False], 3 StringLength[#] + {1, 2}} & /@ words;
   same = AllTrue[cases, without[#[[1]], first] === without[#[[2]], Join[first, #[[3]]]] &];
   fewer = AnyTrue[cases, without[#[[1]], first] === without[#[[2]], Join[first, Take[#[[3]], 1]]] &];
   (* How many events each graph has more than the common rest *)
   removed = Union[{VertexCount[#[[2]]], VertexCount[#[[1]]]} - Length[First[without[#[[1]], first]]] & /@ cases];
   group[
    <|"the same graph remains for every word" -> same,
     "four events from the chain and two from the ring" -> removed === {{4, 2}},
     "negative: with three events from the chain the graphs differ" -> ! fewer|>,
    <|"eventsRemovedFromChain" -> removed[[1, 1]], "eventsRemovedFromRing" -> removed[[1, 2]],
     "ClosingCost" -> Total[First[removed]], "wordsTested" -> Length[words], "lengths" -> lengths,
     "Rule" -> "One event less lowers the list limit and the quantum limit by 0 to 1 each, so the gap changes by at most 1. Six events change it by at most 6."|>]];

(* ---------------- the balance and the two ends of a chain ---------------- *)

(* Along an open chain of n pentagons the balances in the middle cancel. The
   proof gives  gap <= n g + light(0) + light(u) + F(u, 0) - F(last record),
   where u is the first memory, 0 or 1. The largest value of the four terms after
   n g is the constant C. closing is the cost of closing the chain to a ring. *)
balance[t_, closing_] := Module[{point = middle[t], phi = t["Phi"]/fine, f, low, high, lightAt, constant, psiLow, bound},
   f = Table[psiPart[t, n] . point/(3 fine), {n, 0, size - 1}] - phi;
   {low, high} = MinMax[f];
   lightAt[n_] := lightPart[t, n] . point/(3 fine);
   constant = lightAt[0] + Max[Table[lightAt[n] + f[[n + 1, 1]], {n, 0, 1}]] - low;
   (* The same sum with the worst end of every bound, so it holds for the exact numbers of ddt. *)
   psiLow = Table[lowest[psiPart[t, n], t], {n, 0, size - 1}];
   bound = highest[lightPart[t, 0], t] +
     Max[Table[highest[lightPart[t, n], t] + highest[psiPart[t, n], t] - phi[[n + 1, 1]], {n, 0, 1}]] - Min[psiLow - phi];
   group[
    <|"the balance is one finite list" -> (Dimensions[f] === {size, 3}),
     "the ends cost less than 4" -> (0 < constant < 4),
     "ends and closing cost less than 10" -> (closing === 6 && constant + closing < 10),
     "guaranteed: the ends cost less than 4 for the exact constants" -> (constant <= bound < 4),
     "guaranteed: ends and closing cost less than 10 for the exact constants" -> (closing === 6 && bound + closing < 10)|>,
    <|"Records" -> 3 size, "SmallestBalance" -> N[low], "LargestBalance" -> N[high],
     "EndConstant" -> N[constant], "EndConstantBound" -> N[bound], "ClosingCost" -> closing,
     "WithClosing" -> N[constant + closing], "WithClosingBound" -> N[bound + closing]|>]];

(* ---------------- the replay ---------------- *)

Replay[root_String] := Catch[
   Module[{t = readTables[root], drawn = readRoom[root], closing = seam[], groups},
    groups = <|"Marks" -> marks[t], "Light" -> light[t], "Rule" -> rule[t, drawn], "TwoSteps" -> twoSteps[t],
      "Seam" -> closing, "Balance" -> balance[t, closing["ClosingCost"]]|>;
    Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &], "Groups" -> Keys[groups],
      "Limit" -> "This is the finite part of the proof. 8,186 of the 8,192 tables are tested with exact numbers. The six tables of repeated ddt have their own argument in the Lean proof. Two facts are taken from it: the bounds of the exact numbers of ddt, and that twelve of these numbers lie within 2/10^12 of the values used. The step to chains and rings of every length is in the Lean proof too. The search that found the numbers is not repeated."|>,
     groups]], stopped];

End[];
EndPackage[];
