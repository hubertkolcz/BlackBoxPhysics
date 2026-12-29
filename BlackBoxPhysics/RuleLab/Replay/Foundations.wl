(* Slides 9 to 21: the pentagon of events and its limit, why smaller graphs show no gap, and the Born rule.

   Replay[root] calculates everything from built-in functions, from the package and from the numbers written here.
   It reads no data file.
   A check whose name starts with "negative" changes an input and confirms that the result changes too. *)

BeginPackage["HubertKolcz`BlackBoxPhysics`RuleLab`Foundations`", {"HubertKolcz`BlackBoxPhysics`"}];

Replay::usage = "Replay[root] calculates the values of the slides about the pentagon, small graphs and the Born rule. root is the folder RuleLab of the paclet. \"OK\" is True if every check of every group holds.";

Begin["`Private`"];

(* ---------- helpers ---------- *)

group[checks_Association, data_Association] := Join[
   <|"Valid" -> (Length[checks] > 0 && AllTrue[Values[checks], TrueQ]),
    "Failed" -> Keys[Select[checks, ! TrueQ[#] &]], "Checks" -> Map[TrueQ, checks]|>, data];
(* Symbols of this file are printed without their context. *)
text[x_] := Block[{$Context = "HubertKolcz`BlackBoxPhysics`RuleLab`Foundations`Private`", $ContextPath = {"System`"}},
   ToString[x, InputForm]];

(* The largest number of events without an exclusive pair. *)
listLimit[g_] := Length[First[FindIndependentVertexSet[g]]];
(* The fewest groups of pairwise exclusive events that hold every event. In the graph of the pairs that are not
   exclusive these groups are the colors of a coloring. *)
cliqueCover[g_] := VertexChromaticNumber[GraphComplement[g]];
(* The chance of the event v in the state psi, both of length one. *)
chanceOf[psi_, v_] := Abs[Conjugate[v] . psi]^2;

(* ---------- slides 9, 12 and 15: the pentagon of events ---------- *)

events[] := Module[{contexts, g, open, inequality, seven, sets, largest, uniform},
   (* Five questions around a ring. Each context holds two neighbours, and an edge joins two events of one context. *)
   contexts = Partition[Range[5], 2, 1, 1];
   {g, open} = SimpleGraph[UndirectedEdge @@@ Catenate[Subsets[#, {2}] & /@ #]] & /@ {contexts, Most[contexts]};
   inequality = ExclusivityBounds[CycleGraph[5], "Inequality"][p];
   seven = ExclusivityBounds[CycleGraph[7], "Inequality"][p];
   (* All lists, also the shorter ones and the empty one. *)
   sets = Select[Subsets[Range[5]], IndependentVertexSetQ[CycleGraph[5], #] &];
   largest = Select[sets, Length[#] === 2 &];
   (* The five largest lists with equal weights. *)
   uniform = Table[Count[largest, s_ /; MemberQ[s, k]]/Length[largest], {k, 5}];
   group[
    <|"eventsFormThePentagon" -> IsomorphicGraphQ[g, CycleGraph[5]],
     "negative: without one context it is not the pentagon" -> ! IsomorphicGraphQ[open, CycleGraph[5]],
     "inequalityBoundTwo" -> Last[inequality] === 2,
     "listMaximumMatchesBound" -> Max[Length /@ sets] === Last[inequality],
     "oneMixtureReachesTwo" -> Total[uniform] === 2,
     "negative: the seven-cycle has bound three" -> Last[seven] === 3|>,
    <|"Contexts" -> contexts, "Events" -> VertexCount[g], "Edges" -> Sort[Sort /@ (List @@@ EdgeList[g])],
     "Inequality" -> text[inequality], "Bound" -> Last[inequality], "Lists" -> Length[sets],
     "LargestLists" -> largest, "UniformMixture" -> N[uniform], "UniformSum" -> N[Total[uniform]],
     "SevenCycleBound" -> Last[seven]|>]];

(* ---------- slide 18: no gap below five events ---------- *)

(* The quantum limit of a graph lies between its list limit and its clique cover number.
   Where these two agree there is no room for a gap. *)
smallGraphs[] := Module[{graphs, values, open, limits, triangle, square, five},
   limits[g_] := {listLimit[g], cliqueCover[g]};
   graphs = Flatten[Table[Graph[Range[n], UndirectedEdge @@@ e], {n, 4}, {e, Subsets[Subsets[Range[n], {2}]]}]];
   values = limits /@ graphs;
   open = Count[values, {x_, y_} /; x =!= y];
   {triangle, square, five} = limits[CycleGraph[#]] & /@ {3, 4, 5};
   group[
    <|"allLabelledGraphs" -> Length[graphs] === 75,
     "noGapBelowFiveVertices" -> open === 0,
     "triangleIsOne" -> triangle === {1, 1},
     "squareIsTwo" -> square === {2, 2},
     "negative: the pentagon leaves room for a gap" -> First[five] < Last[five]|>,
    Join[<|"GraphsChecked" -> Length[graphs], "GraphsWithRoomForAGap" -> open|>,
     AssociationThread[{"Classical", "CliqueCover"}, #] & /@ <|"Triangle" -> triangle, "Square" -> square, "Pentagon" -> five|>]]];

(* ---------- slides 20 and 21: the Born rule and the right angle ---------- *)

projection[] := Module[{psi = {0, 0, 1}, v, chance, reversed, height, first = {1, 0, 0}, overlap, roots, orthogonal, tilted},
   v = {Sin[t], 0, Cos[t]};
   chance = FullSimplify[chanceOf[psi, v], Element[t, Reals]];
   reversed = FullSimplify[chanceOf[psi, -v], Element[t, Reals]];
   height = psi . v;
   overlap = FullSimplify[chanceOf[first, {Cos[a], Sin[a], 0}], Element[a, Reals]];
   roots = Union[a /. Solve[overlap == 0 && 0 <= a <= Pi, a, Reals]];
   orthogonal = chanceOf[first, {0, 1, 0}];
   (* Almost a right angle: 1/20 radian is missing. *)
   tilted = chanceOf[first, {Sin[1/20], Cos[1/20], 0}];
   group[
    <|"chanceIsSquaredHeight" -> Simplify[chance - height^2] === 0,
     "reversedArrowSameChance" -> Simplify[reversed - chance] === 0,
     "negative: the chance is not the height" -> TrueQ[N[(chance - height) /. t -> Pi/3] != 0],
     "negative: a right angle gives no yes" -> (chance /. t -> Pi/2) === 0,
     "orthogonalGivesZero" -> orthogonal === 0,
     "onlyRightAngleGivesZero" -> roots === {Pi/2},
     "negative: a small tilt gives a yes" -> TrueQ[N[tilted] > 0]|>,
    <|"ChanceFormula" -> text[chance], "HeightFormula" -> text[height],
     "ChanceAtSixtyDegrees" -> N[chance /. t -> Pi/3], "OverlapFormula" -> text[overlap],
     "ZeroOverlapDegrees" -> N[roots 180/Pi], "OrthogonalChance" -> orthogonal, "TiltedChance" -> N[tilted]|>]];

(* ---------- entry point ---------- *)

Replay::root = "Replay needs one argument, the folder RuleLab of the paclet.";
Replay[root_String?DirectoryQ] := Module[{groups},
   groups = <|"Events" -> events[], "SmallGraphs" -> smallGraphs[], "Projection" -> projection[]|>;
   Join[<|"OK" -> AllTrue[Values[groups], TrueQ[#["Valid"]] &]|>, groups, <|"Groups" -> Keys[groups]|>]];
Replay[___] := (Message[Replay::root]; $Failed);

End[];
EndPackage[];
