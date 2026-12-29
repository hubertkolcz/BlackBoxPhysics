(* ::Package:: *)

(* BlackBoxPhysics: rings of pentagons that separate fixed answers from quantum answers.

   A word over the letters d (direct) and t (twisted) says how pentagons are glued to a chain or to a ring.
   The graph of the result is an exclusivity graph: its vertices are events, its edges join events that exclude
   each other. The package gives the bounds on the probabilities of such events, directions of a three-level
   system that reach the quantum bound, and classical codes that copy a table of probabilities.

   The parts of this file:
     usage messages,
     wrong input,
     words and graphs, the three bounds, long rings,
     a three-level system,
     prepare-and-measure tables and classical codes.
   The search for the smallest alphabet of a code is in the file SmallestAlphabet.wl, which is loaded at the end.
   The gluing of any cell by any joins is in the file Gluing.wl. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`"];

(* Every usage message has one line, that is one sentence, for each form of the function. *)

PentagonRingGraph::usage = "PentagonRingGraph[word] gives the exclusivity graph of a closed ring of pentagons, in which letter i of word says how pentagon i is glued to the next one: d for a direct join, t for a twisted join.
PentagonRingGraph[word, k] gives the ring of word repeated k times.
PentagonRingGraph[word, \"Closed\" -> False] gives the open chain of StringLength[word] + 1 pentagons, where a direct join d keeps the free corner of the next pentagon on the same side of the chain and a twisted join t puts it on the other side, and PentagonRingGraph[word, k, \"Closed\" -> False] gives the chain of word repeated k times.";

GluedGraph::usage = "GluedGraph[gluing, word] gives the exclusivity graph of a closed ring of copies of a cell, where gluing is <|\"Cell\" -> graph, \"Joins\" -> <|name -> join, ...|>|> and word is a string or a list of join names.
GluedGraph[gluing, word, k] gives the ring of word repeated k times.
GluedGraph[gluing, word, \"Closed\" -> False] and GluedGraph[gluing, word, k, \"Closed\" -> False] give the open chain.
GluedGraph[gluing, {DirectedEdge[a, b, name], ...}] gives the graph of a finite net of cells, in which the join name leads from cell a to cell b; a graph with such edges is accepted too.
A join is a list of rules u -> w, which make vertex u of a cell and vertex w of the next cell one event, or a permutation of the port, such as {2, 1}, or <|\"Identify\" -> rules or permutation, \"Edges\" -> {{u, w}, {u, w, r}, ...}|>, which also lets vertex u exclude vertex w of the next cell, or of the cell r steps further.
The optional key \"Ports\" -> {left, right} gives two cliques of the cell as lists of the same length. A permutation perm needs them: it makes vertex right[[j]] of a cell and vertex left[[perm[[j]]]] of the next cell one event.
The optional key \"Levels\" -> n gives every event the chance 1/n in white noise. Only the visibility threshold of GluingAdvantage uses it.";

ExclusivityBounds::usage = "ExclusivityBounds[g] gives the largest sum of the probabilities of all events of the exclusivity graph g for classical behaviors (the independence number), for quantum behaviors (the Lov\[AAcute]sz number, a numerical value) and for behaviors that only respect exclusivity (the fractional packing number).
ExclusivityBounds[g, key] gives one of these bounds, where key is \"Classical\", \"Quantum\" or \"Exclusivity\".
ExclusivityBounds[g, \"Inequality\"] gives a function that turns the probabilities p into the inequality that every model with fixed answers fulfills: the sum of p[v] over all events v of g is at most the classical bound.
ExclusivityBounds[word] and ExclusivityBounds[word, key] do the same for the ring of a word of at least three letters d and t.";

GluingAdvantage::usage = "GluingAdvantage[word] gives, per pentagon and in the limit of long rings that repeat word, the classical bound, the quantum bound, their difference (the gap), and the visibility, for noise that gives every event the chance 1/3, and the detection efficiency that a device must exceed to show the gap.
GluingAdvantage[word, k] gives the same numbers for the finite ring of k repetitions of word.
GluingAdvantage[gluing, word] gives, per cell and in the limit of long rings, the two bounds, their difference and the efficiency threshold for a gluing of a cell by joins, as described in the usage message of GluedGraph, and the visibility threshold if gluing has the key \"Levels\"; the classical bound is exact and the quantum bound is numerical. A gluing with too many events shared between neighboring cells is refused, and large cells or long words take long.
GluingAdvantage[gluing, word, k] gives the same numbers for the finite ring of k repetitions of word.";

QutritRealization::usage = "QutritRealization[g] gives numerically a state of a three-level system and one direction for each event of the exclusivity graph g, or of the ring of a word g of at least three letters, such that exclusive events have orthogonal directions and the probabilities sum to the Lov\[AAcute]sz number of the graph, or a Failure when the optimum found gives no such directions.";

PrepareMeasureBehavior::usage = "PrepareMeasureBehavior[states, bases] gives the table of exact probabilities p[[x, y, b]] of the outcome b of the orthonormal basis y in the pure state x.
PrepareMeasureBehavior[<|\"Alphabet\" -> symbols, \"Weights\" -> w, \"Encoder\" -> e, \"Decoder\" -> d|>] gives the table of a classical code, in which e[[r, x]] is the symbol sent for the preparation x and d[[r, s, y]] the distribution of the answer to symbol number s in the setting y when the shared random draw is r.";

ClassicalSimulationCertificateQ::usage = "ClassicalSimulationCertificateQ[target, code] gives True if the classical code reproduces every probability of the table target exactly.
ClassicalSimulationCertificateQ[target, code, \"Report\"] gives a report that names the first difference or the fault of the input.";

ClassicalSimulationBounds::usage = "ClassicalSimulationBounds[target] gives a lower and an upper bound on the number of symbols that a classical code with shared random draws must have available in each trial to reproduce the exact table target, together with a code that reaches the upper bound.
ClassicalSimulationBounds[target, \"Candidates\" -> codes, \"Penalty\" -> costs, \"PartitionLimit\" -> n, \"VariableLimit\" -> m, \"Names\" -> labels] also tries the named codes, uses a table of costs as a test against small codes, limits the numbers of partitions and of variables in the search and labels the three axes.";

SmallestAlphabet::usage = "SmallestAlphabet[table] searches for the smallest number of symbols with which a classical code with shared random draws reproduces the exact table p[[x, y, b]] of the outcome b in the setting y for the state x, and gives a lower and an upper bound, a code that reaches the upper bound and the evidence for the lower bound.
SmallestAlphabet[table, \"TimeLimit\" -> s, \"StateLimit\" -> n, \"Tickets\" -> m, \"Progress\" -> True] stops after about s seconds, searches only if at most n states are different, first tries weights of the draws that are multiples of 1/m, and prints the steps.";

Begin["`Private`"];

(* ---------------- wrong input ---------------- *)

(* A function that meets wrong input issues a message under its own name and returns $Failed; a function whose
   name ends in Q returns False. PrepareMeasureBehavior, ClassicalSimulationBounds and SmallestAlphabet return a
   Failure instead, because their callers want to look at the reason. QutritRealization returns a Failure when the
   graph is fine but no directions on three levels were found. *)

Scan[Function[f, f::word = "`1` is not a word over the letters d and t, or it is too short."],
  {PentagonRingGraph, GluingAdvantage}];
Scan[Function[f, f::graph = "`1` should be a simple undirected graph with at least one vertex, or a word of at least three letters d and t."],
  {ExclusivityBounds, QutritRealization}];

wrongWord[f_, word_] := (Message[f::word, InputForm[word]]; $Failed);

(* Options that a function takes, and whether a call uses only these. *)
unknownOptions[f_, options_List] :=
  Complement[ToString /@ Keys[Flatten[options]], ToString /@ Keys[Options[f]]];
knownOptionsQ[f_, options___] := unknownOptions[f, {options}] === {};

(* The answer to a call that fits no definition of f: name the unknown option, or else the arguments. *)
refuseCall[f_, arguments_List] := With[
   {unknown = If[Options[f] === {}, {}, unknownOptions[f, Cases[arguments, _Rule | _RuleDelayed]]]},
   If[unknown === {},
    Message[f::args, f, arguments],
    Message[f::option, First[unknown], f, Row[Keys[Options[f]], ", "]]];
   $Failed];

(* ---------------- words and graphs ---------------- *)

wordQ[w_] := StringQ[w] && StringMatchQ[w, ("d" | "t") ...];

(* Pentagon i of a ring has the three new vertices u = 3 i + 1, v = 3 i + 2 and f = 3 i + 3; its other two are
   the vertices u and v of the next pentagon. The edge between those two is counted with the next pentagon. *)
ringEdges[word_String] := Module[{n = StringLength[word], u, v, f, edges = {}},
   u[i_] := 3 Mod[i, n] + 1; v[i_] := 3 Mod[i, n] + 2; f[i_] := 3 Mod[i, n] + 3;
   Do[edges = Join[edges, {{u[i], v[i]}, {f[i], v[i]}},
      If[StringTake[word, {i + 1}] === "d",
       {{u[i], u[i + 1]}, {v[i + 1], f[i]}},
       {{u[i], v[i + 1]}, {u[i + 1], f[i]}}]], {i, 0, n - 1}];
   Union[Sort /@ edges]];

(* The same blocks without the closing step; the last pentagon ends on two new vertices. *)
chainEdges[word_String] := Module[{m = StringLength[word] + 1, twistedQ, edges},
   twistedQ[i_] := i < m - 1 && StringTake[word, {i + 1}] === "t";
   edges = Flatten[Table[{{3 i + 1, 3 i + 2}, {3 i + 3, 3 i + 2},
       If[twistedQ[i], {3 i + 1, 3 i + 5}, {3 i + 1, 3 i + 4}],
       If[twistedQ[i], {3 i + 4, 3 i + 3}, {3 i + 5, 3 i + 3}]}, {i, 0, m - 1}], 1];
   Union[Sort /@ Append[edges, {3 m + 1, 3 m + 2}]]];

toGraph[n_, edges_] := Graph[Range[n], UndirectedEdge @@@ edges];

Options[PentagonRingGraph] = {"Closed" -> True};
PentagonRingGraph::short = "A ring needs at least three pentagons.";
PentagonRingGraph::closed = "The option Closed should be True or False, but it is `1`.";
PentagonRingGraph[word_, options : OptionsPattern[]] := PentagonRingGraph[word, 1, options];
PentagonRingGraph[word_, k_Integer?Positive, options : OptionsPattern[]] /; knownOptionsQ[PentagonRingGraph, options] :=
  With[{closed = OptionValue["Closed"]}, Which[
    ! wordQ[word], wrongWord[PentagonRingGraph, word],
    ! BooleanQ[closed], Message[PentagonRingGraph::closed, closed]; $Failed,
    ! closed, With[{edges = chainEdges[StringJoin[ConstantArray[word, k]]]}, toGraph[Max[edges], edges]],
    k StringLength[word] < 3, Message[PentagonRingGraph::short]; $Failed,
    True, With[{w = StringRepeat[word, k]}, toGraph[3 StringLength[w], ringEdges[w]]]]];

(* Most functions work with a graph in the form {number of vertices, sorted edges}, with the vertices numbered
   1, 2, ... in the order of VertexList. A word of at least three letters stands for its ring. *)
simpleGraphQ[g_] := TrueQ[GraphQ[g] && UndirectedGraphQ[g] && SimpleGraphQ[g] && VertexCount[g] > 0];
graphEdges[g_] := {#[[1]], #[[2]]} & /@ EdgeList[g];
standardForm[g_?simpleGraphQ] := {VertexCount[g], Union[Sort /@ graphEdges[IndexGraph[g]]]};
standardForm[w_?wordQ] /; StringLength[w] >= 3 := {3 StringLength[w], ringEdges[w]};
standardForm[_] := $Failed;

(* Apply action to the standard form of g, or refuse g under the name of the function f. *)
withGraph[f_, g_, action_] := With[{s = standardForm[g]},
   If[s === $Failed, Message[f::graph, g]; $Failed, action[s]]];

(* ---------------- the three bounds ---------------- *)

(* Largest number of events that can all be 1 when exclusive events are never both 1. *)
alpha[s : {n_, edges_}] := alpha[s] = Length[First[FindIndependentVertexSet[toGraph[n, edges]]]];

(* Lovasz number by semidefinite programming. The matrix Y has the rows 0, 1, ..., n with Y00 = 1, Y0i = Yii and
   Yij = 0 for exclusive events i and j; the sum of the Yii is maximized. Yii is the probability of event i, and
   a factorization of Y gives the state and the directions. *)
lovasz[s : {nv_, edges_}] := lovasz[s] = Module[{d, x, em, vars, ymat, sol, ynum, vals, vecs},
    em = AdjacencyMatrix[toGraph[nv, edges]];
    vars = Join[Array[d, nv], Flatten[Table[If[em[[i, j]] == 1, Nothing, x[i, j]], {i, nv}, {j, i + 1, nv}]]];
    ymat = Table[Which[i == 0 && j == 0, 1, i == 0, d[j], j == 0, d[i], i == j, d[i],
       em[[i, j]] == 1, 0, True, x @@ Sort[{i, j}]], {i, 0, nv}, {j, 0, nv}];
    sol = SemidefiniteOptimization[-Total[Array[d, nv]],
      {VectorGreaterEqual[{ymat, 0}, {"SemidefiniteCone", nv + 1}]}, vars];
    ynum = N[ymat /. sol];
    {vals, vecs} = Eigensystem[(ynum + Transpose[ynum])/2];
    <|"theta" -> Total[Array[d, nv] /. sol], "eigenvalues" -> vals, "eigenvectors" -> vecs|>];

(* In a complete graph all events exclude each other, so the bound is exactly 1 and needs no numerical program. *)
theta[s : {n_, edges_}] := If[Length[edges] == Binomial[n, 2], 1, lovasz[s]["theta"]];

(* Fractional packing: weights on the events that sum to at most 1 on every set of pairwise exclusive events. *)
packing[s : {n_, edges_}] := packing[s] = Module[{cliques = FindClique[toGraph[n, edges], Infinity, All], x, xs},
    xs = Array[x, n];
    Total[xs] /. LinearOptimization[-Total[xs], Join[(Total[x /@ #] <= 1) & /@ cliques, Thread[xs >= 0]], xs]];

bound = <|"Classical" -> alpha, "Quantum" -> theta, "Exclusivity" -> packing|>;
ExclusivityBounds::key = "`1` is not one of the keys Classical, Quantum, Exclusivity and Inequality.";
ExclusivityBounds[g_] := withGraph[ExclusivityBounds, g, Function[s, Map[#[s] &, bound]]];
ExclusivityBounds[g_, key_] := If[KeyExistsQ[bound, key],
   withGraph[ExclusivityBounds, g, bound[key]],
   Message[ExclusivityBounds::key, key]; $Failed];

(* The classical bound as an inequality for the probabilities. The events are the vertices of the graph under their
   own names; a word stands for the ring with the vertices 1, 2, .... *)
inequality[events_, limit_] := Total[# /@ events] <= limit &;
ExclusivityBounds[g_, "Inequality"] := withGraph[ExclusivityBounds, g,
   Function[s, inequality[If[StringQ[g], Range[First[s]], VertexList[g]], alpha[s]]]];

(* ---------------- long rings ---------------- *)

(* Classical side. The two vertices shared by neighboring pentagons are in one of the states {0, 0}, {1, 0} and
   {0, 1}. The entry (i, j) of the matrix of a letter is the largest number of ones on the three new vertices of
   a pentagon that is entered in state i and left in state j. Matrices are multiplied in the max-plus sense. *)
sharedStates = {{0, 0}, {1, 0}, {0, 1}};
transfer[letter_] := transfer[letter] = Module[{t = ConstantArray[-Infinity, {3, 3}], out, j},
    Do[If[! (sharedStates[[i, 1]] == 1 && s1 == 1) && ! (s1 == 1 && s2 == 1) && ! (s2 == 1 && s3 == 1) &&
       ! (s3 == 1 && sharedStates[[i, 2]] == 1),
      out = If[letter === "d", {s1, s2}, {s2, s1}]; j = Position[sharedStates, out][[1, 1]];
      t[[i, j]] = Max[t[[i, j]], s1 + s2 + s3]], {i, 3}, {s1, 0, 1}, {s2, 0, 1}, {s3, 0, 1}]; t];
maxPlus[p_, q_] := Inner[Plus, p, q, Max];
wordMatrix[word_] := Fold[maxPlus, transfer /@ Characters[word]];
ringAlpha[word_] := Max[Diagonal[wordMatrix[word]]];
(* The largest mean of a cycle through at most three states, per pentagon: the limit of many repetitions. *)
limitAlpha[word_] := With[{m = wordMatrix[word]},
   Max[MapIndexed[Max[Diagonal[#1]]/First[#2] &, NestList[maxPlus[#, m] &, m, 2]]]/StringLength[word]];

(* Quantum side. One period of the ring: its edges inside the period and its edges to the next period. *)
cellEdges[word_String] := Module[{p = StringLength[word], in = {}, out = {}, pairs},
   Do[With[{u = 3 i + 1, v = 3 i + 2, f = 3 i + 3, u2 = 3 Mod[i + 1, p] + 1, v2 = 3 Mod[i + 1, p] + 2},
     in = Join[in, {{u, v}, {f, v}}];
     pairs = If[StringTake[word, {i + 1}] === "d", {{u, u2}, {f, v2}}, {{u, v2}, {f, u2}}];
     If[i + 1 < p, in = Join[in, pairs], out = Join[out, pairs]]], {i, 0, p - 1}];
   {3 p, in, out}];

(* Limit of the Lovasz number per pentagon. A Fourier transformation over the periods turns the dual program of a
   long ring into one condition for every phase. The limit is the smallest s, divided by the length of the word,
   for which there are W0, W1 and a symmetric X with
      {{I + W0 - X, W1}, {W1^T, X}} >= 0            (one condition that covers all phases) and
      {{I + W0 + W1 + W1^T, e}, {e^T, s}} >= 0      (the phase zero, which carries the sum of all events).
   Here I is the identity matrix, e the column of ones, and W0 and W1 are free on the edges inside a period and to
   the next period and zero elsewhere.
   blockTheta takes one period in the form {number of events, edges inside, edges to the next period}. *)
blockTheta[{n_, in_, out_}] := Module[{a, b, x, s, w0, w1, xm, vars, sol, id, one},
    w0 = Total[Table[a[k] Normal[SparseArray[{in[[k]] -> 1, Reverse[in[[k]]] -> 1}, {n, n}]], {k, Length[in]}]];
    w1 = ConstantArray[0, {n, n}] + Total[Table[b[k] Normal[SparseArray[{out[[k]] -> 1}, {n, n}]], {k, Length[out]}]];
    xm = Table[x @@ Sort[{i, j}], {i, n}, {j, n}];
    id = IdentityMatrix[n]; one = ConstantArray[1, {n, 1}];
    vars = Join[Array[a, Length[in]], Array[b, Length[out]], DeleteDuplicates[Flatten[xm]], {s}];
    sol = SemidefiniteOptimization[s,
      {VectorGreaterEqual[{ArrayFlatten[{{id + w0 - xm, w1}, {Transpose[w1], xm}}], 0}, {"SemidefiniteCone", 2 n}],
       VectorGreaterEqual[{ArrayFlatten[{{id + w0 + w1 + Transpose[w1], one}, {Transpose[one], {{s}}}}], 0},
        {"SemidefiniteCone", n + 1}]}, vars];
    s /. sol];

(* Per pentagon. Every value is kept until the kernel is closed. *)
limitTheta[word_String] := limitTheta[word] = blockTheta[cellEdges[word]]/StringLength[word];

(* White noise on three levels gives every event the probability 1/3, that is the sum 1 per pentagon. A mixture
   with the weight v of the ideal state reaches v t + 1 - v, lost particles reduce the sum in proportion. Both
   are compared with the classical bound a. A gap below 10^-6 is numerical noise and counts as zero. *)
perPentagon[a_, t_] := With[{gap = Chop[t - a, 10^-6]},
   <|"Classical" -> a, "Quantum" -> t, "Advantage" -> gap,
    "VisibilityThreshold" -> If[gap == 0, 1, (a - 1)/(t - 1)], "EfficiencyThreshold" -> If[gap == 0, 1, a/t]|>];

GluingAdvantage::short = PentagonRingGraph::short;
GluingAdvantage[word_] := If[wordQ[word] && word =!= "",
   perPentagon[limitAlpha[word], limitTheta[word]],
   wrongWord[GluingAdvantage, word]];
GluingAdvantage[word_, k_Integer?Positive] := Which[
   ! wordQ[word], wrongWord[GluingAdvantage, word],
   k StringLength[word] < 3, Message[GluingAdvantage::short]; $Failed,
   True, With[{w = StringRepeat[word, k]}, With[{n = StringLength[w]},
     Prepend[perPentagon[ringAlpha[w]/n, lovasz[{3 n, ringEdges[w]}]["theta"]/n], "Pentagons" -> n]]]];

(* ---------------- a three-level system ---------------- *)

(* If the optimal matrix has rank three, its columns are the state and the directions in three dimensions. They
   are turned so that the state is the third path. An eigenvalue slightly below zero is numerical noise, and only
   its size is used. The column of an event with the probability 0 can also be nothing but noise. So the lengths
   and the right angles are tested at the end. Good directions are right to about six digits. *)
directionTolerance = 10^-4;
realization[s : {n_, edges_}] := realization[s] = Module[{sol, b, psi, u, dirs},
    If[n < 3, Return[Failure["TooFewEvents", <|"MessageTemplate" -> "This function needs a graph with at least three events."|>], Module]];
    sol = lovasz[s];
    If[sol["eigenvalues"][[4]] > 10^-5 sol["eigenvalues"][[1]],
     Failure["MoreThanThreeLevels", <|"MessageTemplate" -> "The optimum found for the quantum bound needs more than three levels."|>],
     b = Sqrt[Abs[sol["eigenvalues"][[1 ;; 3]]]] sol["eigenvectors"][[1 ;; 3]];
     psi = Normalize[b[[All, 1]]];
     u = Normalize /@ Transpose[b[[All, 2 ;;]]];
     u = (2 UnitStep[u . psi] - 1) u;
     dirs = u . Transpose[RotationMatrix[{psi, {0, 0, 1}}]];
     If[AllTrue[dirs, Abs[# . # - 1] <= directionTolerance &] && AllTrue[edges, Abs[dirs[[First[#]]] . dirs[[Last[#]]]] <= directionTolerance &],
      <|"State" -> {0, 0, 1}, "Directions" -> dirs, "Probabilities" -> dirs[[All, 3]]^2, "Value" -> Total[dirs[[All, 3]]^2]|>,
      Failure["NoDirections", <|"MessageTemplate" -> "The optimum found for the quantum bound gives no directions on three levels that are at right angles for all exclusive events."|>]]]];
QutritRealization[g_] := withGraph[QutritRealization, g, realization];

(* ---------------- prepare-and-measure tables and classical codes ---------------- *)

(* The names of the helpers of this part start with pm. All numbers are exact. A table t has the entries
   t[[x, y, b]]: the probability of the outcome b in the setting y after the preparation x. *)
pmFail[text_] := Failure["PrepareMeasure", <|"MessageTemplate" -> text|>];
rationalQ[x_] := IntegerQ[x] || Head[x] === Rational;
pmAlgebraic[z_] := NumericQ[z] && Precision[z] === Infinity && (IntegerQ[z] || Head[z] === Rational || TrueQ[Element[z, Algebraics]]);
pmReal[z_] := IntegerQ[z] || Head[z] === Rational || (pmAlgebraic[z] && TrueQ[Im[z] == 0]);
(* An exact test for zero; PossibleZeroQ would be no proof without its method ExactAlgebraics. The cheap tests come
   first; RootReduce decides the rest. *)
pmZero[z_] := z === 0 || Expand[z] === 0 || TrueQ[z == 0] || TrueQ[RootReduce[z] === 0];
pmLaw[q_] := VectorQ[q, (pmReal[#] && TrueQ[# >= 0]) &] && pmZero[Total[q] - 1];
pmValid[t_] := ArrayQ[t, 3] && Min[Dimensions[t]] > 0 && AllTrue[Flatten[t, 1], pmLaw];
pmExactArray[a_, n_] := ArrayQ[a, n, pmAlgebraic];

(* A probability does not depend on the lengths of the two vectors. Clear a common square root once per vector, so
   that no product carries two large radicals. The result is {s v, s^2} for some positive s. RootReduce alone would
   give the same probabilities; for vectors with large whole numbers it takes much longer. *)
pmRoots[v_] := DeleteDuplicates[Cases[v, Power[n_Integer?Positive, Rational[_, 2]] :> n, {0, Infinity}]];
pmStrip[v_] := pmStrip[v, 1];
pmStrip[v_, square_] := Module[{roots = pmRoots[v], n, w},
   If[roots === {}, Return[{v, square}, Module]];
   n = Max[roots]; w = Expand[Sqrt[n] v];
   If[Max[0, pmRoots[w]] < n, pmStrip[w, n square], {v, square}]];

(* Collect an expanded number as a + b Sqrt[n]. The kernel may store b with a negative half power. Any other
   radical gives $Failed. *)
pmPart[a_Integer | a_Rational] := {a, 1};
pmPart[Power[n_Integer?Positive, 1/2]] := {1, n};
pmPart[Power[n_Integer?Positive, -1/2]] := {1/n, n};
pmPart[(a_Integer | a_Rational) p_Power] := {a, 1} pmPart[p];
pmPart[_] := $Failed;
pmSurd[z_] := Module[{p = pmPart /@ If[Head[z] === Plus, List @@ z, {z}], n},
   If[! FreeQ[p, $Failed], Return[$Failed, Module]];
   n = DeleteCases[DeleteDuplicates[Last /@ p], 1];
   If[Length[n] > 1, Return[$Failed, Module]];
   Total[Cases[p, {a_, 1} :> a]] + If[n === {}, 0, Total[Cases[p, {b_, First[n]} :> b]] Sqrt[First[n]]]];

(* The Born rule for vectors of any length and any phase. *)
born[psi_, v_] := Abs[Conjugate[v] . psi]^2/((Conjugate[v] . v) (Conjugate[psi] . psi));

(* The same for two pairs {vector, squared length}. A real square of the form a + b Sqrt[n] needs no further
   reduction. *)
pmBorn[{state_, m_}, {port_, n_}, real_] := Module[{fast},
   If[real, fast = pmSurd[Expand[(port . state)^2/(m n)]]; If[fast =!= $Failed, Return[fast, Module]]];
   RootReduce[born[state, port]]];

PrepareMeasureBehavior[states_List, bases_List] := Module[{n, s, b, real},
   If[! pmExactArray[states, 2] || ! pmExactArray[bases, 3],
    Return[pmFail["Give a list of exact vectors and a list of exact bases."], Module]];
   n = Last[Dimensions[states]];
   If[Rest[Dimensions[bases]] =!= {n, n},
    Return[pmFail["Every state should be a unit vector and every basis a complete orthonormal basis."], Module]];
   s = pmStrip /@ states; b = Map[pmStrip, bases, {2}];
   If[! AllTrue[Join[s, Flatten[b, 1]], pmZero[Conjugate[First[#]] . First[#] - Last[#]] &] ||
     ! AllTrue[b, AllTrue[Subsets[First /@ #, {2}], pmZero[Conjugate[First[#]] . Last[#]] &] &],
    Return[pmFail["Every state should be a unit vector and every basis a complete orthonormal basis."], Module]];
   real = AllTrue[Flatten[{First /@ s, Map[First, b, {2}]}], pmReal];
   Table[pmBorn[state, port, real], {state, s}, {basis, b}, {port, basis}]];

(* Check a classical code and calculate its table. The same draw probabilities serve every preparation and every
   setting, and the encoder has no access to the setting. *)
pmCode[code_Association] := Module[{alphabet, weights, encoder, decoder, draws, inputs, place, table, active},
   If[Sort[Keys[code]] =!= Sort[{"Alphabet", "Weights", "Encoder", "Decoder"}],
    Return[pmFail["A code has exactly the parts Alphabet, Weights, Encoder and Decoder."], Module]];
   {alphabet, weights, encoder, decoder} = Lookup[code, {"Alphabet", "Weights", "Encoder", "Decoder"}];
   If[! ListQ[alphabet] || alphabet === {} || ! DuplicateFreeQ[alphabet] || ! VectorQ[alphabet, (StringQ[#] || IntegerQ[#]) &],
    Return[pmFail["The symbols of the alphabet should be different strings or integers."], Module]];
   If[! pmLaw[weights],
    Return[pmFail["The weights of the shared draws should be an exact probability distribution."], Module]];
   If[! ArrayQ[encoder, 2, (StringQ[#] || IntegerQ[#]) &] || Min[Dimensions[encoder]] < 1 || Length[encoder] =!= Length[weights] ||
     ! AllTrue[Flatten[encoder], MemberQ[alphabet, #] &],
    Return[pmFail["The encoder should have one symbol of the alphabet for every draw and preparation. It cannot use the setting."], Module]];
   If[! ArrayQ[decoder, 4] || Min[Dimensions[decoder]] < 1 || Take[Dimensions[decoder], 2] =!= {Length[weights], Length[alphabet]} ||
     ! AllTrue[DeleteDuplicates[Flatten[decoder, 2]], pmLaw],
    Return[pmFail["The decoder should have one exact probability distribution for every draw, symbol and setting."], Module]];
   {draws, inputs} = Dimensions[encoder];
   place = Map[First[FirstPosition[alphabet, #]] &, encoder, {2}];
   table = Table[Total[Table[weights[[i]] decoder[[i, place[[i, x]]]], {i, draws}]], {x, inputs}];
   active = Pick[encoder, Positive /@ weights, True];
   With[{used = DeleteDuplicates[Flatten[active]]},
    <|"Behavior" -> table, "Capacity" -> Length[alphabet], "Used" -> Length[used], "UsedSymbols" -> used,
     "MaximumGroups" -> Max[CountDistinct /@ active], "Draws" -> draws|>]];
pmCode[_] := pmFail["A code should be an association."];
PrepareMeasureBehavior[code_Association] := With[{c = pmCode[code]}, If[FailureQ[c], c, c["Behavior"]]];
PrepareMeasureBehavior[___] := pmFail["Give a list of states and a list of bases, or a classical code."];

pmCheck[t_, code_] := Module[{c, p, position, row},
   If[! pmValid[t], Return[<|"Valid" -> False, "Reason" -> "InvalidTarget"|>, Module]];
   c = pmCode[code];
   If[FailureQ[c], Return[<|"Valid" -> False, "Reason" -> "InvalidCode", "Detail" -> c|>, Module]];
   p = c["Behavior"]; row = KeyDrop[c, "Behavior"];
   If[Dimensions[p] =!= Dimensions[t], Return[Join[row, <|"Valid" -> False, "Reason" -> "Shape"|>], Module]];
   position = FirstPosition[Map[pmZero, p - t, {3}], False, Missing["None"], {3}];
   If[MissingQ[position],
    Join[row, <|"Valid" -> True, "Checked" -> Times @@ Dimensions[t]|>],
    Join[row, <|"Valid" -> False, "Reason" -> "Mismatch", "FirstMismatch" -> position,
      "Target" -> Extract[t, position], "Actual" -> Extract[p, position]|>]]];
ClassicalSimulationCertificateQ[t_, code_] := TrueQ[pmCheck[t, code]["Valid"]];
ClassicalSimulationCertificateQ[t_, code_, "Report"] := pmCheck[t, code];

(* The simplest code: one symbol for every different row of the table. *)
pmLiteral[t_] := Module[{rows = DeleteDuplicates[t, AllTrue[Flatten[#1 - #2], pmZero] &]},
   <|"Alphabet" -> Range[Length[rows]], "Weights" -> {1},
    "Encoder" -> {Table[First[FirstPosition[Map[AllTrue[Flatten[# - v], pmZero] &, rows], True]], {v, t}]}, "Decoder" -> {rows}|>];

(* For one shared draw a code with k symbols sorts the preparations into at most k groups. Exactly k groups are
   enough, because a group can be split and its decoder copied. pmBlocks lists all partitions of x into k groups.
   The Function Repository has the same list as KSetPartitions, and so has the old package Combinatorica. The short
   program here needs no download and no other package. The built-in StirlingS2 gives the length of the list, which
   is tested below. *)
pmBlocks[x_, 1] := {{x}};
pmBlocks[x_, k_] /; Length[x] == k := {List /@ x};
pmBlocks[x_, k_] := Join @@ Table[
    With[{block = Prepend[sub, First[x]]}, Prepend[#, block] & /@ pmBlocks[Complement[Rest[x], sub], k - 1]],
    {sub, Subsets[Rest[x], {0, Length[x] - k}]}];

(* All partitions of n preparations into k groups, with the matrices "group belongs to partition" and
   "preparation belongs to group". *)
pmCatalogue[n_, k_] := Module[{parts, groups, number, blocks, matrix},
   parts = pmBlocks[Range[n], k];
   If[Length[parts] =!= StirlingS2[n, k], Return[pmFail["The list of partitions is not complete."], Module]];
   groups = DeleteDuplicates[Flatten[parts, 1]];
   number = AssociationThread[groups, Range[Length[groups]]];
   blocks = Map[number, parts, {2}];
   matrix[lists_, width_] := SparseArray[Flatten[MapIndexed[Function[{v, i}, ({First[i], #} -> 1) & /@ v], lists], 1], {Length[lists], width}];
   <|"Groups" -> groups, "Partitions" -> parts, "Blocks" -> blocks,
    "Membership" -> matrix[groups, n], "Incidence" -> matrix[blocks, Length[groups]]|>];

(* The smallest total cost of a code with these partitions, for the costs c[[x, y, b]]. For every partition the
   decoder answers each group and setting at the smallest cost. Ties are kept. *)
pmPrice[catalogue_, c_] := Module[{sums, scores, low, where, first, blocks, ties, reply, check},
   sums = Total[c[[#]]] & /@ catalogue["Groups"];
   scores = Normal[catalogue["Incidence"] . (Total /@ Map[Min, sums, {2}])];
   low = Min[scores];
   where = Flatten[Position[Map[pmZero[# - low] &, scores], True, {1}]];
   first = First[where];
   blocks = catalogue["Blocks"][[first]];
   ties = Map[Function[row, Flatten[Position[Map[pmZero[# - Min[row]] &, row], True, {1}]]], sums[[blocks]], {2}];
   reply = Map[First, ties, {2}];
   check = Sum[sums[[blocks[[i]], j, reply[[i, j]]]], {i, Length[blocks]}, {j, Length[First[reply]]}];
   If[! pmZero[check - low], Return[pmFail["The chosen answers do not reach the calculated minimum."], Module]];
   <|"ClassicalFloor" -> low, "Partition" -> catalogue["Partitions"][[first]], "Reply" -> reply,
    "TiedPartitions" -> catalogue["Partitions"][[where]], "PartitionCosts" -> scores, "ReplyTies" -> ties|>];

(* An exact solution of a linear program. If the simplex method returns no exact solution, small programs are
   tried again with Minimize. *)
pmSolve[objective_, conditions_, vars_] := Module[{q},
   q = Quiet[LinearOptimization[objective, conditions, vars, "PrimalMinimizer", Method -> "Simplex", WorkingPrecision -> Infinity]];
   If[ListQ[q] && Length[q] == Length[vars] && VectorQ[q, pmReal], Return[q, Module]];
   If[Length[vars] > 96, Return[Missing["NoExactSolution"], Module]];
   q = Quiet[Minimize[{objective, And @@ conditions}, vars, Reals]];
   If[MatchQ[q, {_, {__Rule}}],
    q = vars /. Last[q];
    If[VectorQ[q, pmReal], Return[q, Module]]];
   Missing["NoExactSolution"]];

(* Look for a code with k symbols by a linear program. The unknowns are the weights of the partitions and, for
   every group, setting and outcome, the joint probability of group and outcome. The joint probabilities of
   partitions that share a group can be added, because only the rows of the table are prescribed. The weights of
   the partitions stay separate. *)
pmMassCode[catalogue_, t_, k_] := Module[{n, y, o, a, h, w, z, u, conditions, solution, keep, blocks, parts, decoder, encoder, code, weight, joint},
   {n, y, o} = Dimensions[t]; a = catalogue["Incidence"]; h = catalogue["Membership"];
   w = Array[weight, Length[a]];
   z = Array[joint, {Length[h], y o}];
   u = Normal[Transpose[a] . w];
   conditions = Join[{Total[w] == 1}, Thread[Join[w, Flatten[z]] >= 0],
     Thread[Flatten[Map[Total, Map[Partition[#, o] &, z], {2}] - Table[ConstantArray[s, y], {s, u}]] == 0],
     Thread[Flatten[Normal[Transpose[h] . z]] == Flatten[t]]];
   solution = pmSolve[Total[w], conditions, Join[w, Flatten[z]]];
   If[MissingQ[solution], Return[solution, Module]];
   w = Take[solution, Length[w]]; z = Partition[Drop[solution, Length[w]], y o];
   u = Normal[Transpose[a] . w];
   If[! pmLaw[w] || ! AllTrue[Flatten[z], TrueQ[# >= 0] &], Return[Missing["InvalidMass"], Module]];
   keep = Flatten[Position[w, _?Positive, {1}]];
   blocks = catalogue["Blocks"][[keep]]; parts = catalogue["Partitions"][[keep]];
   If[! AllTrue[u[[Flatten[blocks]]], TrueQ[# > 0] &], Return[Missing["EmptyActiveGroup"], Module]];
   decoder = Map[Partition[z[[#]]/u[[#]], o] &, blocks, {2}];
   encoder = Table[First[FirstPosition[part, x]], {part, parts}, {x, n}];
   code = <|"Alphabet" -> Range[k], "Weights" -> w[[keep]], "Encoder" -> encoder, "Decoder" -> decoder|>;
   If[ClassicalSimulationCertificateQ[t, code], code, Missing["ReconstructionFailed"]]];

(* Look for costs between -1 and 1 that show that no code with these partitions gives the table. A linear program
   proposes the costs; what counts is the exact minimum over all partitions, calculated by pmPrice. *)
pmSeparator[catalogue_, t_] := Module[{n, y, o, groups, c, r, cost, reply, floor, conditions, solution, penalty, s},
   {n, y, o} = Dimensions[t]; groups = catalogue["Groups"];
   c = Array[cost, {n, y, o}]; r = Array[reply, {Length[groups], y}];
   conditions = Join[Thread[Flatten[c] >= -1], Thread[Flatten[c] <= 1],
     Flatten[Table[r[[i, j]] <= Total[c[[groups[[i]], j, b]]], {i, Length[groups]}, {j, y}, {b, o}]],
     Table[floor <= Total[Flatten[r[[blocks]]]], {blocks, catalogue["Blocks"]}]];
   solution = pmSolve[Flatten[t] . Flatten[c] - floor, conditions, Join[Flatten[c], Flatten[r], {floor}]];
   If[MissingQ[solution], Return[solution, Module]];
   penalty = ArrayReshape[Take[solution, n y o], {n, y, o}];
   s = pmPrice[catalogue, penalty]; If[FailureQ[s], Return[Missing["InvalidWitness"], Module]];
   s = Join[s, <|"Penalty" -> penalty, "Target" -> Flatten[t] . Flatten[penalty]|>];
   If[TrueQ[s["Target"] < s["ClassicalFloor"]], s, Missing["NoStrictSeparation"]]];

(* Drop draws of weight zero and symbols that are never sent. *)
pmShrink[code_] := Module[{keep, symbols, places},
   keep = Flatten[Position[code["Weights"], _?Positive, {1}]];
   symbols = DeleteDuplicates[Flatten[code["Encoder"][[keep]]]];
   places = First[FirstPosition[code["Alphabet"], #]] & /@ symbols;
   <|"Alphabet" -> symbols, "Weights" -> code["Weights"][[keep]], "Encoder" -> code["Encoder"][[keep]],
    "Decoder" -> code["Decoder"][[keep, places]]|>];

(* The names of the symbols may change from draw to draw. Number them anew in every draw, so that the alphabet is
   as small as the largest number of symbols in one draw. Keep the names when nothing is gained. *)
pmRelabel[code_] := Module[{c = pmShrink[code], groups, k, decoder, encoder},
   groups = DeleteDuplicates /@ c["Encoder"]; k = Max[Length /@ groups];
   If[k == Length[c["Alphabet"]], Return[c, Module]];
   decoder = MapThread[Function[{replies, g}, replies[[(First[FirstPosition[c["Alphabet"], #]] & /@ PadRight[g, k, {First[g]}])]]],
     {c["Decoder"], groups}];
   encoder = MapThread[Function[{g, row}, First[FirstPosition[g, #]] & /@ row], {groups, c["Encoder"]}];
   <|"Alphabet" -> Range[k], "Weights" -> c["Weights"], "Encoder" -> encoder, "Decoder" -> decoder|>];

(* A lower bound without a list of partitions, for costs that are not negative. Let delta be the smallest positive
   cost. Two preparations are in conflict if in some setting every common answer costs at least delta. In a set
   of preparations that are pairwise in conflict, k symbols leave at least Length[set] - k of them with a cost of
   delta or more. *)
pmConflicts[t_, costs_, labels_] := Module[{n, y, delta, pairs, setting, links, set, proof, positive, target},
   {n, y} = Take[Dimensions[t], 2];
   If[! AllTrue[Flatten[costs], TrueQ[# >= 0] &], Return[Missing["SignedPenalty"], Module]];
   positive = Select[Flatten[costs], TrueQ[# > 0] &];
   If[positive === {}, Return[Missing["ZeroPenalty"], Module]];
   delta = Min[positive];
   pairs = Subsets[Range[n], {2}];
   setting = Table[SelectFirst[Range[y], Function[j, AllTrue[Total[costs[[pair, j]]], TrueQ[# >= delta] &]], 0], {pair, pairs}];
   links = Pick[pairs, Unitize[setting], 1];
   If[links === {}, Return[Missing["NoConflict"], Module]];
   set = Sort[First[FindClique[Graph[Range[n], UndirectedEdge @@@ links]]]];
   proof = Table[With[{j = setting[[First[FirstPosition[pairs, pair]]]]},
      <|"Rows" -> pair, "Setting" -> j, "Costs" -> costs[[pair, j]]|>], {pair, Subsets[set, {2}]}];
   If[! AllTrue[proof, Function[row, row["Setting"] > 0 && AllTrue[Total[row["Costs"]], TrueQ[# >= delta] &]]],
    Return[Missing["InvalidClique"], Module]];
   target = RootReduce[Flatten[t[[set]]] . Flatten[costs[[set]]]];
   <|"Rows" -> set, "Names" -> labels[[1, set]], "Pairs" -> proof, "MinimumCharge" -> delta,
    "Target" -> target, "Lower" -> Max[1, Ceiling[Length[set] - target/delta]]|>];

Options[ClassicalSimulationBounds] = {"Candidates" -> <||>, "Penalty" -> None, "PartitionLimit" -> 512, "VariableLimit" -> 512, "Names" -> Automatic};
ClassicalSimulationBounds[t_, options : OptionsPattern[]] /; knownOptionsQ[ClassicalSimulationBounds, options] := Module[
   {dimensions, n, y, o, labels, penalty, codes, partitionLimit, variableLimit, reports, lower, upper, code, evidence = <||>, catalogue, price,
    charge, witness, target, rationalTargetQ, conflicts, size, counts, required, ready, found, equalRows},
   If[! pmValid[t], Return[pmFail["The table should be a nonempty exact array of probability distributions."], Module]];
   dimensions = Dimensions[t]; {n, y, o} = dimensions;
   {codes, penalty, partitionLimit, variableLimit, labels} = OptionValue[{"Candidates", "Penalty", "PartitionLimit", "VariableLimit", "Names"}];
   If[labels === Automatic, labels = Range /@ dimensions];
   If[! ListQ[labels] || Length[labels] =!= 3 || ! AllTrue[labels, ListQ] || (Length /@ labels) =!= dimensions || ! AllTrue[labels, DuplicateFreeQ],
    Return[pmFail["Names should be three lists of different labels, one for each axis of the table."], Module]];
   If[! AssociationQ[codes], Return[pmFail["Candidates should be an association of named codes."], Module]];
   If[! AllTrue[{partitionLimit, variableLimit}, ((IntegerQ[#] && # >= 0) || # === Infinity) &],
    Return[pmFail["PartitionLimit and VariableLimit should be integers that are not negative, or Infinity."], Module]];
   If[penalty =!= None && (Dimensions[penalty] =!= dimensions || ! VectorQ[Flatten[penalty], pmReal]),
    Return[pmFail["Penalty should be an exact real array of the same shape as the table."], Module]];

   (* Upper bound: the literal code, or a candidate that needs fewer symbols in every draw. *)
   reports = Map[pmCheck[t, #] &, codes];
   code = pmLiteral[t];
   If[! ClassicalSimulationCertificateQ[t, code], Return[pmFail["The code with one symbol per row does not give the table."], Module]];
   upper = Length[code["Alphabet"]];
   Do[If[TrueQ[reports[id]["Valid"]] && reports[id]["MaximumGroups"] < upper,
     upper = reports[id]["MaximumGroups"]; code = pmRelabel[codes[id]]], {id, Keys[codes]}];

   (* Lower bound: two different rows need two symbols; conflicts under the penalty can need more. *)
   equalRows = AllTrue[t, AllTrue[Flatten[# - First[t]], pmZero] &];
   lower = If[AnyTrue[Flatten[(# - First[t]) & /@ t], TrueQ[# != 0] &], 2, 1];
   conflicts = If[penalty === None, None, pmConflicts[t, penalty, labels]];
   If[AssociationQ[conflicts], lower = Max[lower, conflicts["Lower"]]];

   (* Search: for every number k of symbols that is still open, list the partitions, test the penalty, and look
      for a code or for costs that exclude one. With a penalty all k are listed, so that its price is known. *)
   target = Flatten[t]; rationalTargetQ = AllTrue[target, rationalQ];
   counts = Table[StirlingS2[n, k], {k, n}];
   required = If[penalty === None, Range[lower, upper - 1], Range[n]];
   ready = Total[counts[[required]]] <= partitionLimit;
   If[ready,
    Do[
     catalogue = pmCatalogue[n, k]; If[FailureQ[catalogue], Return[catalogue, Module]];
     witness = Missing["NoWitness"]; charge = None; found = Missing["NotNeeded"];
     If[penalty =!= None,
      price = pmPrice[catalogue, penalty]; If[FailureQ[price], Return[price, Module]];
      charge = With[{total = RootReduce[target . Flatten[penalty]]},
        Join[price, <|"Target" -> total, "Excluded" -> TrueQ[total < price["ClassicalFloor"]]|>]];
      If[charge["Excluded"], witness = Append[charge, "Penalty" -> penalty]; lower = Max[lower, k + 1]]];
     size = Max[Length[catalogue["Partitions"]] + y o Length[catalogue["Groups"]], n y o + y Length[catalogue["Groups"]] + 1];
     If[lower <= k < upper,
      Which[
       ! rationalTargetQ, found = Missing["ExactAlgebraicChecksOnly"],
       size > variableLimit, found = Missing["LPBudget"],
       True,
       found = pmMassCode[catalogue, t, k];
       If[AssociationQ[found],
        code = found; upper = k,
        witness = pmSeparator[catalogue, t]; If[AssociationQ[witness], lower = Max[lower, k + 1]]]]];
     AssociateTo[evidence, k -> <|"Partitions" -> counts[[k]], "DistinctGroups" -> Length[catalogue["Groups"]],
        "LPSize" -> size, "SuppliedTest" -> charge, "LowerEvidence" -> witness, "UpperEvidence" -> found|>],
     {k, required}]];
   If[lower > upper || Length[code["Alphabet"]] > upper || ! ClassicalSimulationCertificateQ[t, code],
    Return[pmFail["The lower and the upper bound contradict each other."], Module]];
   <|"Lower" -> lower, "Upper" -> upper, "Minimum" -> If[lower == upper, lower, Missing["Inconclusive"]],
    "Names" -> labels, "EqualRows" -> equalRows, "Construction" -> code, "Candidates" -> reports,
    "Conflicts" -> conflicts, "Evidence" -> evidence, "DeterministicTables" -> o^(n y),
    "PartitionLimit" -> partitionLimit, "VariableLimit" -> variableLimit, "PartitionCounts" -> counts,
    "SearchStatus" -> Which[
      ! ready, "OutsideBudget",
      required === {}, "AlreadyBounded",
      ! rationalTargetQ && lower < upper, "ExactAlgebraicChecksOnly",
      ! FreeQ[evidence, Missing["LPBudget"]], "VariableLimit",
      True, "PartitionSearch"],
    "Model" -> "One symbol per trial, independent shared randomness, no additional signals, every outcome retained."|>];
ClassicalSimulationBounds[___] := pmFail["Give one exact table and, if wanted, the options Candidates, Penalty, PartitionLimit, VariableLimit and Names."];

(* ---------------- calls that fit no definition ---------------- *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Gluing.wl"}]];

(* These definitions are made last, so that they apply only when no other definition does. *)
Scan[Function[f,
   f::args = "The arguments `2` do not fit. The usage message of `1` shows the accepted forms.";
   f::option = "`1` is not an option of `2`. The options are `3`.";
   f[arguments___] := refuseCall[f, {arguments}]],
  {PentagonRingGraph, GluedGraph, ExclusivityBounds, GluingAdvantage, QutritRealization}];
ClassicalSimulationCertificateQ::args = "The arguments `2` do not fit. The usage message of `1` shows the accepted forms.";
ClassicalSimulationCertificateQ[arguments___] := (refuseCall[ClassicalSimulationCertificateQ, {arguments}]; False);

End[];

EndPackage[];

Get[FileNameJoin[{DirectoryName[$InputFileName], "SmallestAlphabet.wl"}]];
