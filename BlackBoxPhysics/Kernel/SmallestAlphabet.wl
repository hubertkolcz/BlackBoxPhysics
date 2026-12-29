(* ::Package:: *)

(* The search for the smallest alphabet of a classical code: SmallestAlphabet[table].

   BlackBoxPhysics.wl loads this file and holds the usage message.

   The table p[[x, y, b]] holds the exact chance of the outcome b in the setting
   y for the state x. A classical code sends one symbol in each trial. Sender and
   receiver share a random draw that is made before the choices and that is not
   counted. The function looks for a code with few symbols and for a proof that
   fewer symbols are not enough.

   Numerical linear programs only propose a code or a list of costs. Every bound
   in the result rests on a check with exact numbers.

   Words used here. For one draw the sender sorts the states into groups, one
   symbol for each group. A sorting of all states is a partition. A group is
   written as a whole number: its binary digit number x is 1 if the state x
   belongs to the group. A penalty is a list of costs, one for each state, setting
   and outcome. If every code with k symbols pays more than the table pays, then k
   symbols are not enough.

   The result has these parts.
   Lower, Upper    both are proved
   Minimum         the smallest number of symbols, if the bounds agree
   Status          Proved, TimeLimit, StateLimit or NoCertificate; Message says it in a sentence
   Construction    a code with Upper symbols, in the form that PrepareMeasureBehavior accepts
   LowerEvidence   why Lower - 1 symbols are not enough: the Penalty, a floor that every code
                   with so few symbols pays at least (ClassicalFloor) and what the table pays (Target)
   Steps, Seconds  what was tried and how long it took *)

BeginPackage["HubertKolcz`BlackBoxPhysics`"];

(* The helpers have a context of their own, so that their names are apart from those in BlackBoxPhysics.wl. *)
Begin["`Private`SmallestAlphabet`"];

Options[SmallestAlphabet] = {
  "TimeLimit" -> 300,    (* seconds for the search, looked at before every call of the solver *)
  "StateLimit" -> 12,    (* the search needs a list of 3^n/2 entries for n different states *)
  "Tickets" -> 10^12,    (* the weights of the draws are first rounded to multiples of 1/Tickets *)
  "Progress" -> False};

(* Numerical results of this size count as zero. *)
tolerance = 1.*^-7;
(* One program holds the whole table if groups x settings x outcomes is at most this number. *)
wholeProgramLimit = 5000;
(* The split program leaves out groups that can never carry more than this chance. *)
smallestMass = 1.*^-6;
(* The split program tries the groups in use together after so many rounds, and at most so many groups. *)
supportRounds = 6;
supportGroups = 250;

refuse[text_] := Failure["SmallestAlphabet", <|"MessageTemplate" -> text|>];

(* ---------- exact numbers ---------- *)

(* An exact test for zero, the cheap steps first; PossibleZeroQ would be no proof without its method ExactAlgebraics. *)
zeroQ[z_] := z === 0 || Expand[z] === 0 || RootReduce[z] === 0;
sign[z_] := If[zeroQ[z], 0, Sign[RootReduce[z]]];
expanded[z_] := With[{e = Expand[z]}, If[zeroQ[e], 0, e]];
exactQ[z_] := IntegerQ[z] || Head[z] === Rational ||
  (NumericQ[z] && Precision[z] === Infinity && TrueQ[Element[z, Algebraics]] && TrueQ[Im[z] == 0]);

seconds[from_] := N[Round[AbsoluteTime[] - from, 1/100]];

(* The table in reduced form, or the reason why it is refused. *)
readTable[t_] := Module[{reduced},
  If[!ArrayQ[t, 3] || Min[Dimensions[t]] < 1,
    Return["The table should be a full array p[[state, setting, outcome]]. Add outcomes of chance 0 if the settings have different numbers of outcomes.", Module]];
  If[!AllTrue[DeleteDuplicates[Flatten[t]], exactQ],
    Return["Every entry should be an exact number such as 1/3 or (2 + Sqrt[2])/4. Measured or rounded numbers need a statistical method, which this function does not have.", Module]];
  reduced = Map[RootReduce, t, {3}];
  If[!AllTrue[DeleteDuplicates[Flatten[reduced]], Sign[#] >= 0 &] || !AllTrue[DeleteDuplicates[Flatten[Total[reduced, {3}]]], zeroQ[# - 1] &],
    Return["For every state and setting the entries should be chances with the sum 1.", Module]];
  reduced
];

optionProblem[rules_] := Module[{known = Keys[Options[SmallestAlphabet]], time, states, tickets, progress},
  If[!AllTrue[rules, MatchQ[_Rule | _RuleDelayed]] || !SubsetQ[known, ToString /@ Keys[rules]],
    Return["Give one table and, if wanted, the options " <> StringRiffle[known, ", "] <> ".", Module]];
  {time, states, tickets, progress} = OptionValue[SmallestAlphabet, rules, known];
  Which[
    !(time === Infinity || (NumericQ[time] && TrueQ[time > 0])), "TimeLimit should be a positive number of seconds or Infinity.",
    !(IntegerQ[states] && states > 0), "StateLimit should be a positive whole number.",
    !(IntegerQ[tickets] && tickets > 0), "Tickets should be a positive whole number.",
    !MemberQ[{True, False}, progress], "Progress should be True or False.",
    True, None]
];

(* ---------- groups of states and the network of partitions ---------- *)

members[groups_List, n_] := Reverse[IntegerDigits[groups, 2, n], 2];
statesOf[group_, n_] := Flatten[Position[First[members[{group}, n]], 1]];
severalQ[group_] := DigitCount[group, 2, 1] > 1;

(* For each nonempty set of states: all groups that hold its first state, and what each group leaves. *)
makeArcs[n_] := Table[
  Module[{low = BitAnd[s, -s], groups},
    groups = {low};
    Do[groups = Join[groups, groups + 2^(i - 1)], {i, DeleteCases[statesOf[s, n], Log2[low] + 1]}];
    {groups, s - groups}], {s, 2^n - 1}];

(* All partitions into at most k groups, written as a network. A node is a set of states that are still
   to be sorted together with the number of groups that may still be used. An arc takes one group away. A
   way from the first node to the empty set is one partition. Head 0 is the empty set. *)
network[n_, k_, arcs_] := Module[{level = {2^n - 1}, node, count = 0, found, id, next},
  node[2^n - 1, k] = ++count;
  found = Reap[Do[
    next = {};
    Do[id = node[s, j];
      Do[With[{group = arcs[[s, 1, i]], rest = arcs[[s, 2, i]]},
          If[rest === 0 || j > 1,
            If[rest > 0 && !IntegerQ[node[rest, j - 1]],
              node[rest, j - 1] = ++count; AppendTo[next, rest]];
            Sow[{id, group, If[rest === 0, 0, node[rest, j - 1]]}]]],
        {i, Length[arcs[[s, 1]]]}], {s, level}];
    level = next, {j, k, 1, -1}]][[2, 1]];
  <|"Groups" -> Union[found[[All, 2]]], "Tail" -> found[[All, 1]], "Group" -> found[[All, 2]],
    "Head" -> found[[All, 3]], "Nodes" -> count|>
];

(* Keep only the arcs whose groups are allowed. Groups of one state always are. *)
prune[net_, allowed_] := Module[{keep, set = AssociationThread[allowed, True]},
  keep = Select[Range[Length[net["Group"]]],
    !severalQ[net["Group"][[#]]] || KeyExistsQ[set, net["Group"][[#]]] &];
  <|"Groups" -> Union[net["Group"][[keep]]], "Tail" -> net["Tail"][[keep]],
    "Group" -> net["Group"][[keep]], "Head" -> net["Head"][[keep]], "Nodes" -> net["Nodes"]|>
];

(* Read weighted partitions off a flow through the network. *)
readPartitions[net_, flow_] := Module[{f = Map[If[# > 1.*^-9, #, 0.] &, flow], leaving, node, way, arc, amount, open},
  leaving = GroupBy[Range[Length[f]], net["Tail"][[#]] &];
  Flatten[Last[Reap[
    While[Max[f[[leaving[1]]]] > 0,
      node = 1; way = {};
      While[node > 0,
        open = Lookup[leaving, node, {}];
        arc = If[open === {}, 0, open[[First[Ordering[f[[open]], -1]]]]];
        If[arc === 0 || f[[arc]] <= 0, Break[]];
        AppendTo[way, arc]; node = net["Head"][[arc]]];
      If[node > 0,
        (* rounding left a way that does not end *)
        If[way === {}, Break[], f[[Last[way]]] = 0.],
        amount = Min[f[[way]]];
        Sow[{amount, Sort[net["Group"][[way]]]}];
        Do[f[[j]] = If[f[[j]] - amount > 1.*^-11, f[[j]] - amount, 0.], {j, way}]]]]], 1]
];

(* ---------- exact lower bounds ---------- *)

(* The cost of each group if the receiver always answers as cheaply as possible, added over the settings. Here
   a - Ramp[a - b] is the smaller one of a and b for whole arrays at once, which is faster than Min entry by entry. *)
groupCost[penalty_, groups_List, n_] := Module[{y, o, sums, byOutcome},
  {y, o} = Rest[Dimensions[penalty]];
  sums = Developer`ToPackedArray[members[groups, n] . (Flatten /@ penalty)];
  byOutcome = Transpose[ArrayReshape[sums, {Length[groups], y, o}], {2, 3, 1}];
  Total[Fold[#1 - Ramp[#1 - #2] &, First[byOutcome], Rest[byOutcome]], {2}]
];

(* The smallest cost of a code with at most k symbols, for whole-number costs. The function goes through all
   sets of states and takes one group after the other, so every partition is covered. *)
classicalFloor[penalty_, arcs_, n_, k_] := Module[{cost, best, all = Last[arcs]},
  cost = Prepend[groupCost[penalty, Range[2^n - 1], n], 0];
  best = Prepend[ConstantArray[10^15, 2^n - 1], 0];
  Do[best = Prepend[Table[Min[cost[[a[[1]] + 1]] + best[[a[[2]] + 1]]], {a, arcs}], 0], {k - 1}];
  Min[cost[[all[[1]] + 1]] + best[[all[[2]] + 1]]]
];

evidence[k_, penalty_, floor_, target_, reason_] := <|"Symbols" -> k, "Penalty" -> penalty,
  "ClassicalFloor" -> floor, "Target" -> target, "Reason" -> reason|>;

(* Round proposed costs to small whole numbers and check them exactly. *)
roundPenalty[env_, costs_, k_] := Module[{c = Map[# - Min[#] &, costs, {2}], penalty, floor, target},
  If[Max[c] > 0, c = c/Max[c]];
  Do[
    penalty = Round[scale c];
    floor = classicalFloor[penalty, env["Arcs"], env["N"], k];
    target = Expand[Flatten[penalty] . Flatten[env["Table"]]];
    If[sign[floor - target] > 0,
      Return[evidence[k, penalty, floor, target,
        "The table pays less than every code with this number of symbols."], Module]],
    {scale, {1, 2, 6, 12, 100, 1000, 10^4, 10^6, 10^8}}];
  $Failed
];

(* ---------- linear programs in machine numbers: proposals only ---------- *)

zeros[r_, c_] := SparseArray[{}, {r, c}];
identity[m_] := IdentityMatrix[m, SparseArray];
ones[r_, c_] := SparseArray[ConstantArray[1, {r, c}]];
places[pairs_, dimensions_] := SparseArray[If[pairs === {}, {}, Thread[pairs -> 1]], dimensions];

(* An interruption of the numerical solver can end the kernel. So the time limit does not interrupt anything:
   the search looks at the clock before every call of the solver and stops there. *)
deadline = Infinity;
checkClock[] := If[AbsoluteTime[] > deadline, Throw[Null, late]];

(* Minimize objective.x with a.x + b >= 0 and e.x + f == 0. *)
solve[objective_, {a_, b_}, {e_, f_}] := Module[{x, na = N[a], ne = N[e]},
  checkClock[];
  x = Quiet[LinearOptimization[N[objective], {na, N[b]}, {ne, N[f]}, Method -> "CLP"]];
  If[!VectorQ[x, NumberQ] || Length[x] =!= Length[objective] ||
      Min[na . x + b] < -1.*^-6 || Max[Abs[ne . x + f]] > 1.*^-6, $Failed, x]
];

(* The incidence of arcs and groups, and the balance of the flow at each node. *)
flowMatrices[net_, groups_] := Module[{position, arcs = Range[Length[net["Group"]]]},
  position = AssociationThread[groups, Range[Length[groups]]];
  <|"Arcs" -> Length[arcs],
    "Incidence" -> places[Cases[Transpose[{net["Group"], arcs}],
      {g_, i_} /; KeyExistsQ[position, g] :> {position[g], i}], {Length[groups], Length[arcs]}],
    "Balance" -> SparseArray[Join[
      Thread[Transpose[{net["Tail"], arcs}] -> 1],
      Cases[Transpose[{net["Head"], arcs}], {h_, i_} /; h > 0 :> ({h, i} -> -1)]], {net["Nodes"], Length[arcs]}],
    "Source" -> -UnitVector[net["Nodes"], 1]|>
];

(* Costs between 0 and 1 that separate the table from all codes of the network, for a small table. *)
proposePenalty[env_, net_] := Module[
  {n = env["N"], y = env["Y"], o = env["O"], groups = net["Groups"], ng, nc, m, member, a, b, equal, objective, x, total},
  ng = Length[groups]; nc = n y o;
  m = flowMatrices[net, groups];
  member = SparseArray[members[groups, n]];
  total = nc + ng y + ng + net["Nodes"];
  (* variables: costs, cheapest answer of each group and setting, cost of each group, cost still to pay at each node *)
  a = Join[
    Join[KroneckerProduct[member, identity[y o]], -KroneckerProduct[identity[ng y], ones[o, 1]],
      zeros[ng y o, ng + net["Nodes"]], 2],
    Join[zeros[ng, nc], KroneckerProduct[identity[ng], ones[1, y]], -identity[ng], zeros[ng, net["Nodes"]], 2],
    Join[zeros[m["Arcs"], nc + ng y], Transpose[m["Incidence"]], -Transpose[m["Balance"]], 2],
    Join[identity[nc], zeros[nc, total - nc], 2],
    Join[-identity[nc], zeros[nc, total - nc], 2]];
  b = Join[ConstantArray[0, Length[a] - nc], ConstantArray[1, nc]];
  equal = SparseArray[{Join[Flatten[env["Positive"]], ConstantArray[0, total - nc]]}];
  objective = Join[N[Flatten[env["Table"]]], ConstantArray[0., ng y + ng], -N[UnitVector[net["Nodes"], 1]]];
  x = solve[objective, {a, b}, {equal, {-1}}];
  If[x === $Failed || objective . x > -tolerance, $Failed, ArrayReshape[Take[x, nc], {n, y, o}]]
];

(* ---------- from a numerical proposal to an exact code ---------- *)

(* partitions: lists of groups. weights: exact. joint: for each group of several states the exact joint
   chances of group and outcome. A state that is alone in a group gets the exact rest of its row. *)
assemble[env_, partitions_, weights_, joint_, k_] := Module[{n = env["N"], mass, replies = <||>, rest, alone},
  mass = Merge[Flatten[MapThread[Function[{p, w}, # -> w & /@ p], {partitions, weights}], 1], Total];
  Do[If[severalQ[g], replies[g] = Expand[joint[g]/mass[g]]], {g, Keys[mass]}];
  Do[
    rest = env["Table"][[x]];
    Do[If[severalQ[g] && BitGet[g, x - 1] === 1, rest = rest - joint[g]], {g, Keys[mass]}];
    rest = Map[expanded, rest, {2}];
    alone = Lookup[mass, 2^(x - 1), 0];
    If[If[alone === 0, AnyTrue[Flatten[rest], # =!= 0 &], AnyTrue[Flatten[rest], sign[#] < 0 &]],
      Return[$Failed, Module]];
    If[alone =!= 0, replies[2^(x - 1)] = Expand[rest/alone]], {x, n}];
  <|"Symbols" -> k, "Partitions" -> partitions, "Weights" -> weights, "Replies" -> replies|>
];

(* Whole numbers close to v with the given total. If v vanishes, everything goes to the first allowed outcome. *)
roundRow[v_, total_, allowed_] := Module[{w = Ramp[v] allowed, q, low, missing, order},
  If[Total[w] <= 0, w = N[UnitVector[Length[v], First[FirstPosition[allowed, 1]]]]];
  q = total w/Total[w];
  low = Floor[q];
  missing = total - Total[low];
  order = Select[Reverse[Ordering[q - low]], w[[#]] > 0 &];
  If[missing > 0, Do[low[[order[[1 + Mod[i - 1, Length[order]]]]]] += 1, {i, missing}]];
  If[missing < 0, low[[First[Ordering[low, -1]]]] += missing];
  low
];

(* First whole-number weights for the partitions, then for each setting the answers for these very weights. *)
exactCode[env_, net_, flow_, k_] := Module[
  {y = env["Y"], o = env["O"], tickets = env["Tickets"], found, partitions, w, largest, keep, mass, groups, ng, member, rows},
  found = readPartitions[net, flow];
  If[found === {}, Return[$Failed, Module]];
  partitions = Last /@ found;
  w = Round[tickets Normalize[First /@ found, Total]];
  largest = First[Ordering[w, -1]]; w[[largest]] += tickets - Total[w];
  keep = Flatten[Position[w, _?Positive, {1}, Heads -> False]];
  partitions = partitions[[keep]]; w = w[[keep]];
  mass = Merge[Flatten[MapThread[Function[{p, v}, # -> v & /@ p], {partitions, w}], 1], Total];
  groups = Select[Keys[mass], severalQ]; ng = Length[groups];
  If[ng === 0, Return[assemble[env, partitions, w/tickets, <||>, k], Module]];
  member = SparseArray[members[groups, env["N"]]];
  rows = Table[
    Module[{positive = env["Positive"][[All, s]], allowed, columns, nz, index, x, z},
      allowed = 1 - Unitize[Normal[member . (1 - positive)]];
      columns = Flatten[Position[Flatten[allowed], 1]]; nz = Length[columns];
      index = Flatten[Position[Flatten[positive], 1]];
      (* the last variable is the smallest rest of a row; it should be as large as possible *)
      x = solve[Join[ConstantArray[0, nz], {-1}],
        {Join[
          Join[-KroneckerProduct[Transpose[member], identity[o]][[index, columns]], -ones[Length[index], 1], 2],
          Join[identity[nz], zeros[nz, 1], 2],
          SparseArray[{{1, nz + 1} -> -1}, {1, nz + 1}]],
         Join[N[Flatten[env["Table"][[All, s]]][[index]]], ConstantArray[0, nz], {1}]},
        {Join[KroneckerProduct[identity[ng], ones[1, o]][[All, columns]], zeros[ng, 1], 2], -Lookup[mass, groups]/tickets}];
      If[x === $Failed || Last[x] < -tolerance, Return[$Failed, Table]];
      z = ConstantArray[0., ng o]; z[[columns]] = Take[x, nz];
      z = ArrayReshape[z, {ng, o}];
      Table[roundRow[z[[i]], mass[groups[[i]]], allowed[[i]]], {i, ng}]], {s, y}];
  If[rows === $Failed || !FreeQ[rows, $Failed], Return[$Failed, Module]];
  assemble[env, partitions, w/tickets, AssociationThread[groups, Transpose[rows]/tickets], k]
];

(* ---------- small tables: one program for all settings ---------- *)

(* Variables: joint chances of group and outcome (only for outcomes that all states of the group allow), the
   flow through the network, the chance of each group, and the smallest rest of a row. *)
wholeProgram[env_, net_] := Module[
  {n = env["N"], y = env["Y"], o = env["O"], groups = Select[net["Groups"], severalQ], ng, member, columns, nz, na, m, index},
  ng = Length[groups];
  If[ng === 0, Return[$Failed, Module]];
  member = SparseArray[members[groups, n]];
  columns = Flatten[Position[Flatten[Normal[member . (Flatten /@ (1 - env["Positive"]))]], 0]];
  nz = Length[columns];
  If[nz === 0, Return[$Failed, Module]];
  m = flowMatrices[net, groups]; na = m["Arcs"];
  index = Flatten[Position[Flatten[env["Positive"]], 1]];
  <|"Groups" -> groups, "Columns" -> columns, "Joint" -> nz, "Arcs" -> na,
    "A" -> Join[
      Join[-KroneckerProduct[Transpose[member], identity[y o]][[index, columns]], zeros[Length[index], na + ng],
        -ones[Length[index], 1], 2],
      Join[identity[nz + na], zeros[nz + na, ng + 1], 2]],
    "B" -> Join[Flatten[env["Table"]][[index]], ConstantArray[0, nz + na]],
    "E" -> Join[
      Join[KroneckerProduct[identity[ng y], ones[1, o]][[All, columns]], zeros[ng y, na],
        -KroneckerProduct[identity[ng], ones[y, 1]], zeros[ng y, 1], 2],
      Join[zeros[ng, nz], -m["Incidence"], identity[ng], zeros[ng, 1], 2],
      Join[zeros[net["Nodes"], nz], m["Balance"], zeros[net["Nodes"], ng + 1], 2]],
    "F" -> Join[ConstantArray[0, ng y + ng], m["Source"]]|>
];

(* If no rest can stay positive, solve the program with exact numbers, only for the variables in use. *)
exactSupport[env_, net_, p_, x_, k_] := Module[{nz = p["Joint"], na = p["Arcs"], ng = Length[p["Groups"]], keep, s, joint, flow, leaving,
   node, way, arc, amount, found = {}},
  keep = Join[Select[Range[nz + na], x[[#]] > 1.*^-8 &], Range[nz + na + 1, nz + na + ng]];
  If[Length[keep] > 1500, Return[$Failed, Module]];
  checkClock[];
  s = Quiet[LinearOptimization[ConstantArray[0, Length[keep]], {p["A"][[All, keep]], p["B"]}, {p["E"][[All, keep]], p["F"]},
    Method -> "Simplex", WorkingPrecision -> Infinity]];
  If[!VectorQ[s, exactQ] || Length[s] =!= Length[keep], Return[$Failed, Module]];
  joint = ConstantArray[0, ng env["Y"] env["O"]]; flow = ConstantArray[0, na];
  MapThread[Function[{i, v}, Which[i <= nz, joint[[p["Columns"][[i]]]] = v, i <= nz + na, flow[[i - nz]] = v]], {keep, s}];
  joint = AssociationThread[p["Groups"], ArrayReshape[joint, {ng, env["Y"], env["O"]}]];
  leaving = GroupBy[Range[na], net["Tail"][[#]] &];
  While[AnyTrue[flow[[leaving[1]]], sign[#] > 0 &],
    node = 1; way = {};
    While[node > 0,
      arc = SelectFirst[leaving[node], sign[flow[[#]]] > 0 &, 0];
      If[arc === 0, Return[$Failed, Module]];
      AppendTo[way, arc]; node = net["Head"][[arc]]];
    amount = Min[flow[[way]]];
    AppendTo[found, {amount, Sort[net["Group"][[way]]]}];
    Do[flow[[j]] = expanded[flow[[j]] - amount], {j, way}]];
  assemble[env, Last /@ found, First /@ found, joint, k]
];

(* Look for a code with the partitions of the network. The margin is the smallest rest of a row that a state
   can keep for the draws on which it is alone. *)
wholeSearch[env_, net_, k_] := Module[{p = wholeProgram[env, net], x, nv, code},
  If[p === $Failed, Return[<|"Code" -> $Failed, "Margin" -> None|>, Module]];
  nv = p["Joint"] + p["Arcs"] + Length[p["Groups"]] + 1;
  x = solve[-UnitVector[nv, nv],
    {Join[p["A"], SparseArray[{{1, nv} -> -1, {2, nv} -> 1}, {2, nv}]], Join[p["B"], {1, 1}]}, {p["E"], p["F"]}];
  If[x === $Failed, Return[<|"Code" -> $Failed, "Margin" -> None|>, Module]];
  If[Last[x] < -tolerance, Return[<|"Code" -> $Failed, "Margin" -> Last[x]|>, Module]];
  code = exactCode[env, net, x[[p["Joint"] + Range[p["Arcs"]]]], k];
  If[code === $Failed, code = exactSupport[env, net, p, x, k]];
  <|"Code" -> code, "Margin" -> Last[x]|>
];

(* ---------- large tables: one small program for each setting ----------

   The settings share only the chances m[g] of the groups g of several states. A leading program chooses the
   partitions and these chances. One small program for each setting then answers with a cut, that is a list u
   of costs, state by outcome, with
       u . p[setting] >= Sum over g of m[g] h[g] + margin w.
   Here h[g] is the cheapest outcome for the group g and w the total cost on the outcomes that occur. Every
   list u of costs gives a valid cut, for every number of symbols. If the cuts leave no solution, their
   combination is a penalty, which is then checked exactly. *)

makeCut[env_, data_, s_, u_] := Module[{h = Map[Min, data["Member"] . u + 2 data["Forbidden"][[s]]]},
  <|"Setting" -> s, "Costs" -> u, "Target" -> Total[u data["Table"][[All, s]], 2],
    "Weight" -> Total[u env["Positive"][[All, s]], 2],
    "Floors" -> Developer`ToPackedArray[N[h - Ramp[h - 1.]]]|>
];

(* The program of one setting without its objective. Only the objective changes from round to round. *)
settingProgram[env_, data_, live_, s_] := Module[{o = env["O"], nl = Length[live], index, rows, np},
  index = Flatten[Position[Flatten[env["Positive"][[All, s]]], 1]]; np = Length[index];
  rows = Flatten[Position[Flatten[data["Forbidden"][[s, live]]], 0]];
  <|"Index" -> index, "Target" -> Flatten[data["Table"][[All, s]]][[index]],
    "A" -> Join[
      Join[KroneckerProduct[SparseArray[Round[data["Member"][[live]]]], identity[o]][[rows, index]],
        -KroneckerProduct[identity[nl], ones[o, 1]][[rows]], 2],
      Join[identity[np], zeros[np, nl], 2]],
    "B" -> ConstantArray[0, Length[rows] + np],
    "E" -> SparseArray[{Join[ConstantArray[1, np], ConstantArray[0, nl]]}]|>
];

(* A group is live if every setting leaves it more than a negligible chance: at most the sum over the
   outcomes of the smallest chance among its states. *)
splitData[env_] := Module[{n = env["N"], y = env["Y"], data, overlap, live},
  data = <|"Groups" -> Select[Range[2^n - 1], severalQ], "Table" -> Developer`ToPackedArray[N[env["Table"]]]|>;
  data["Member"] = Developer`ToPackedArray[N[members[data["Groups"], n]]];
  data["Forbidden"] = Table[Unitize[data["Member"] . N[1 - env["Positive"][[All, s]]]], {s, y}];
  overlap = Table[With[{q = data["Table"][[statesOf[g, n]]]},
    Total[Fold[#1 - Ramp[#1 - #2] &, First[q], Rest[q]], {2}]], {g, data["Groups"]}];
  live = Select[Range[Length[overlap]], Min[overlap[[#]]] > smallestMass &];
  data["Live"] = live;
  data["WorstSetting"] = First[Ordering[#, 1]] & /@ overlap;
  data["Programs"] = If[live === {}, {}, Table[settingProgram[env, data, live, s], {s, y}]];
  data
];

(* One first cut for each small live group, in the setting that restricts it most: charge for every outcome
   the state of the group that gives it least. *)
firstCuts[env_, data_] := Table[
  Module[{q = statesOf[data["Groups"][[i]], env["N"]], s = data["WorstSetting"][[i]], u},
    u = ConstantArray[0., {env["N"], env["O"]}];
    Do[u[[q[[First[Ordering[data["Table"][[q, s, j]], 1]]]], j]] = 1./env["O"], {j, env["O"]}];
    makeCut[env, data, s, u]],
  {i, Take[SortBy[data["Live"], DigitCount[data["Groups"][[#]], 2, 1] &], UpTo[1500]]}];

(* The strongest cut of one setting at the chances m of the live groups. delta is positive and prefers costs that
   also charge the groups that are not in use. *)
strongestCut[env_, data_, s_, m_, delta_] := Module[{p = data["Programs"][[s]], x, u},
  x = solve[Join[p["Target"], -(Ramp[m] + delta)], {p["A"], p["B"]}, {p["E"], {-1}}];
  If[x === $Failed, Return[$Failed, Module]];
  u = ConstantArray[0., env["N"] env["O"]];
  u[[p["Index"]]] = Ramp[Take[x, Length[p["Index"]]]];
  makeCut[env, data, s, ArrayReshape[u, {env["N"], env["O"]}]]
];

(* Combine the active cuts into one penalty. *)
combineCuts[env_, data_, net_, cuts_, k_] := Module[{ng = Length[data["Groups"]], nc = Length[cuts], nodes = net["Nodes"], m, x, weights, penalty, total},
  If[nc === 0, Return[$Failed, Module]];
  m = flowMatrices[net, data["Groups"]];
  (* variables: weights of the cuts, cost still to pay at each node, cost of each group *)
  x = solve[Join[Lookup[cuts, "Target"], -UnitVector[nodes, 1], ConstantArray[0, ng]],
    {Join[Join[zeros[m["Arcs"], nc], -Transpose[m["Balance"]], Transpose[m["Incidence"]], 2],
      Join[identity[nc], zeros[nc, nodes + ng], 2]], ConstantArray[0, m["Arcs"] + nc]},
    {Join[Join[SparseArray[Chop[-Transpose[Lookup[cuts, "Floors"]]]], zeros[ng, nodes], identity[ng], 2],
      Join[SparseArray[{Lookup[cuts, "Weight"]}], zeros[1, nodes + ng], 2]], Join[ConstantArray[0, ng], {-1}]}];
  If[x === $Failed, Return[$Failed, Module]];
  weights = Ramp[Take[x, nc]];
  If[x[[nc + 1]] - Lookup[cuts, "Target"] . weights <= tolerance, Return[$Failed, Module]];
  penalty = ConstantArray[0., {env["N"], env["Y"], env["O"]}];
  total = ConstantArray[0., env["Y"]];
  MapThread[Function[{cut, w}, penalty[[All, cut["Setting"]]] += w cut["Costs"]; total[[cut["Setting"]]] += w], {cuts, weights}];
  (* the table pays nothing for an outcome that never occurs, so it can carry the full cost *)
  Do[penalty[[All, s]] += total[[s]] (1 - env["Positive"][[All, s]]), {s, env["Y"]}];
  roundPenalty[env, penalty, k]
];

(* Rounds of the leading program and the settings, until there is a code, a penalty or no progress. *)
splitSearch[env_, data_, net_, k_, pool_] := Module[
  {y = env["Y"], live = data["Live"], cuts = pool, small, fm, na, nl, nv, fixedA, fixedB, e, f, x, flow, m, top, best = None, here,
   fresh, violated, margin, tried = 0., delta = 1.*^-6, round = 0, atLeader = False, direct, recent = {}, used, result},
  result = <|"Code" -> $Failed, "Penalty" -> $Failed, "Margin" -> None, "Cuts" -> pool|>;
  nl = Length[live];
  small = prune[net, data["Groups"][[live]]];
  If[nl === 0 || small["Group"] === {}, Return[result, Module]];
  fm = flowMatrices[small, data["Groups"][[live]]]; na = fm["Arcs"]; nv = na + nl + 1;
  (* variables: flow through the network, chances of the live groups, margin *)
  fixedA = Join[Join[identity[na], zeros[na, nl + 1], 2], SparseArray[{{1, nv} -> -1}, {1, nv}]];
  fixedB = Join[ConstantArray[0, na], {1}];
  e = Join[Join[fm["Balance"], zeros[small["Nodes"], nl + 1], 2], Join[-fm["Incidence"], identity[nl], zeros[nl, 1], 2]];
  f = Join[fm["Source"], ConstantArray[0, nl]];
  While[True,
    round++;
    x = solve[-UnitVector[nv, nv],
      {Join[fixedA, Join[zeros[Length[cuts], na], SparseArray[Chop[-Lookup[cuts, "Floors"][[All, live]]]],
         SparseArray[Transpose[{-Lookup[cuts, "Weight"]}]], 2]], Join[fixedB, Lookup[cuts, "Target"]]}, {e, f}];
    If[x === $Failed, Break[]];
    flow = Ramp[Take[x, na]]; m = x[[na + Range[nl]]]; top = Last[x];
    recent = Take[Append[recent, Ramp[m]], -Min[supportRounds, Length[recent] + 1]];
    If[top < -tolerance,
      result["Margin"] = top;
      result["Penalty"] = combineCuts[env, data, net,
        Select[cuts, #["Target"] - m . #["Floors"][[live]] - #["Weight"] top < 1.*^-6 &], k];
      Break[]];
    (* ask the settings halfway between this solution and the best point so far *)
    direct = best === None || atLeader;
    here = If[direct, <|"Chances" -> m, "Flow" -> flow|>,
      <|"Chances" -> (m + best["Chances"])/2, "Flow" -> (flow + best["Flow"])/2|>];
    fresh = Table[strongestCut[env, data, s, here["Chances"], delta], {s, y}];
    If[MemberQ[fresh, $Failed], Break[]];
    margin = Min[Map[#["Target"] - here["Chances"] . #["Floors"][[live]] &, fresh]];
    If[best === None || margin > best["Margin"], best = Append[here, "Margin" -> margin]];
    result["Margin"] = best["Margin"];
    violated = Select[fresh, #["Target"] - m . #["Floors"][[live]] - #["Weight"] top < -1.*^-8 &];
    cuts = Join[cuts, violated];
    If[env["Progress"], Print["    round ", round, ": limit ", ToString[top, InputForm], ", reached ", ToString[best["Margin"], InputForm], ", cuts ", Length[cuts]]];
    If[best["Margin"] > tolerance && best["Margin"] > 2 tried,
      result["Code"] = exactCode[env, small, best["Flow"], k];
      If[result["Code"] =!= $Failed, Break[]];
      tried = best["Margin"]; delta = 1.*^-9];
    (* The last few points use few groups. One program for these groups alone is small, and its solution is a
       code for the whole table. *)
    If[Mod[round, supportRounds] === 0,
      used = Total[recent];
      used = Select[Take[Reverse[Ordering[used]], UpTo[supportGroups]], used[[#]] > 1.*^-9 &];
      result["Code"] = wholeSearch[env, prune[small, data["Groups"][[live[[used]]]]], k]["Code"];
      If[result["Code"] =!= $Failed, Break[]]];
    If[violated === {}, If[direct, Break[], atLeader = True], atLeader = False]];
  result["Cuts"] = cuts;
  result
];

(* ---------- the search ---------- *)

(* Write a code for the different rows in the form of the package, for all states. class[[x]] is the number of
   the row of the state x. *)
packageCode[found_, class_] := Module[{k = found["Symbols"]},
  <|"Alphabet" -> Range[k], "Weights" -> found["Weights"],
    "Encoder" -> Table[Table[First[FirstPosition[p, g_ /; BitGet[g, c - 1] === 1, {0}, {1}, Heads -> False]], {c, class}], {p, found["Partitions"]}],
    "Decoder" -> Table[Lookup[found["Replies"], PadRight[p, k, First[p]]], {p, found["Partitions"]}]|>
];

search[table_, reduced_, start_, time_, stateLimit_, tickets_, progress_] := Module[
  {full, classes, class, t, n, y, o, env, lower, upper, steps = {}, note, accept, finished, wide, data = None, pool,
   k, net, out, since, never, status, onlyFirst},
  note[name_, symbols_, from_, outcome_] := (
    AppendTo[steps, <|"Step" -> name, "Symbols" -> symbols, "Seconds" -> seconds[from], "Outcome" -> outcome|>];
    If[progress, Print["  ", name, ", ", symbols, " symbols: ", outcome]]);

  (* States with equal rows count once. *)
  full = MapThread[If[#1 === 0, 0, Expand[#2]] &, {reduced, table}, 3];
  classes = Values[PositionIndex[reduced]];
  class = Lookup[Association[MapIndexed[Thread[#1 -> First[#2]] &, classes]], Range[Length[full]]];
  t = full[[First /@ classes]];
  {n, y, o} = Dimensions[t];
  (* costs for the different rows, written for all states; the other states of a class cost nothing *)
  onlyFirst[penalty_] := ReplacePart[ConstantArray[0, Dimensions[full]], MapIndexed[First[#1] -> penalty[[First[#2]]] &, classes]];

  (* The simple bounds: one symbol for each different row, and the costs 1 for all outcomes that never occur. *)
  since = AbsoluteTime[];
  upper = <|"Symbols" -> n, "Code" -> <|"Alphabet" -> Range[n], "Weights" -> {1}, "Encoder" -> {class}, "Decoder" -> {t}|>|>;
  lower = evidence[0, None, None, None, "At least one symbol is sent."];
  If[n > 1, Module[{x, s, b, two},
    {x, s, b} = SelectFirst[Tuples[{Range[2, n], Range[y], Range[o]}], sign[t[[1, #[[2]], #[[3]]]] - t[[#[[1]], #[[2]], #[[3]]]]] > 0 &];
    two = ConstantArray[0, {n, y, o}];
    two[[1, s]] = 1 - UnitVector[o, b]; two[[x, s, b]] = 1;
    lower = evidence[1, onlyFirst[two], 1, Expand[Flatten[two] . Flatten[t]], "Two states have different rows."]]];
  env = <|"Table" -> t, "N" -> n, "Y" -> y, "O" -> o, "Positive" -> Map[Boole[# =!= 0] &, t, {3}],
    "Tickets" -> tickets, "Progress" -> progress|>;
  never = 1 - env["Positive"];
  out = ClassicalSimulationBounds[t, "Penalty" -> never, "PartitionLimit" -> 0]["Conflicts"];
  If[AssociationQ[out] && out["Lower"] > lower["Symbols"] + 1,
    lower = evidence[out["Lower"] - 1, onlyFirst[never], 1, 0,
      "The states " <> StringRiffle[First /@ classes[[out["Rows"]]], ", "] <> " have no common possible outcome in some setting, pair by pair."]];
  note["simple bounds", lower["Symbols"] + 1, since, "at least " <> ToString[lower["Symbols"] + 1] <> ", at most " <> ToString[n]];

  (* A code counts only after the exact check of the package. *)
  accept[found_] := found =!= $Failed && With[{code = packageCode[found, class]},
    ClassicalSimulationCertificateQ[table, code] && (upper = <|"Symbols" -> found["Symbols"], "Code" -> code|>; True)];
  wide = (2^n - 1 - n) y o > wholeProgramLimit;

  finished = lower["Symbols"] + 1 === n || n > stateLimit || Block[{deadline = start + time}, Catch[
    env["Arcs"] = makeArcs[n];
    (* no code may ever give an outcome that never occurs *)
    since = AbsoluteTime[];
    While[lower["Symbols"] + 1 < n && (out = classicalFloor[never, env["Arcs"], n, lower["Symbols"] + 1]) > 0,
      lower = evidence[lower["Symbols"] + 1, onlyFirst[never], out, 0, "Some group would hold states without a common possible outcome."]];
    note["impossible outcomes", lower["Symbols"] + 1, since, "at least " <> ToString[lower["Symbols"] + 1]];
    While[lower["Symbols"] + 1 < upper["Symbols"],
      k = lower["Symbols"] + 1; since = AbsoluteTime[];
      net = network[n, k, env["Arcs"]];
      If[wide && data === None, data = splitData[env]; pool = firstCuts[env, data]];
      If[wide,
        out = splitSearch[env, data, net, k, pool]; pool = out["Cuts"],
        out = wholeSearch[env, net, k];
        out["Penalty"] = If[out["Code"] === $Failed, With[{c = proposePenalty[env, net]}, If[c === $Failed, c, roundPenalty[env, c, k]]], $Failed]];
      Which[
        accept[out["Code"]], note["search", k, since, "exact code"],
        out["Penalty"] =!= $Failed,
        lower = MapAt[onlyFirst, out["Penalty"], Key["Penalty"]]; note["search", k, since, "excluded by exact costs"],
        True,
        note["search", k, since, "neither a code nor costs"];
        (* the number k stays open; look for a code with more symbols *)
        Do[since = AbsoluteTime[];
          net = network[n, more, env["Arcs"]];
          out = If[wide, splitSearch[env, data, net, more, pool], wholeSearch[env, net, more]];
          If[accept[out["Code"]], note["search", more, since, "exact code"]; Break[]];
          note["search", more, since, "no code found"], {more, k + 1, n - 1}];
        Break[]]];
    True, late, False &]];

  status = Which[lower["Symbols"] + 1 === upper["Symbols"], "Proved", !finished, "TimeLimit", n > stateLimit, "StateLimit", True, "NoCertificate"];
  <|"Lower" -> lower["Symbols"] + 1, "Upper" -> upper["Symbols"],
    "Minimum" -> If[status === "Proved", upper["Symbols"], Missing["Inconclusive"]], "Status" -> status,
    "Message" -> Switch[status,
      "Proved", "The bounds agree. The code and the costs are checked with exact numbers.",
      "TimeLimit", "The time limit ended the search. Both bounds are proved, the numbers between them are open. A larger TimeLimit may help.",
      "StateLimit", ToString[n] <> " states are different and StateLimit is " <> ToString[stateLimit] <>
        ". Only the simple bounds were calculated. A lower bound for some of the states holds for the whole table.",
      _, "The numerical programs gave no proposal that passes the exact check. Both bounds are proved, the numbers between them are open. A larger value of Tickets may help."],
    "Construction" -> upper["Code"], "LowerEvidence" -> lower, "Steps" -> steps, "Seconds" -> seconds[start]|>
];

SmallestAlphabet[table_, options___] := Module[{start = AbsoluteTime[], rules = Flatten[{options}], problem, reduced},
  problem = optionProblem[rules];
  If[problem =!= None, Return[refuse[problem], Module]];
  reduced = readTable[table];
  If[StringQ[reduced], Return[refuse[reduced], Module]];
  search[table, reduced, start, ##] & @@ OptionValue[SmallestAlphabet, rules, {"TimeLimit", "StateLimit", "Tickets", "Progress"}]
];
SmallestAlphabet[] := refuse["Give one table p[[state, setting, outcome]] and, if wanted, options."];

End[];
EndPackage[];
