(* ::Package:: *)

(* The source of the function pages: one entry for every public function.

   Scripts/BuildDocumentation.wls reads this file, evaluates every example in a
   fresh kernel and writes docs/Functions.md and the pages of the Documentation
   Center. The usage text of a function is not written here. It is read from the
   package. Outputs and default values of options are read from the kernel too.

   Keys of an entry
     Group     the heading under which the function is listed
     Short     half a sentence for the lists of functions
     Summary   the first sentence of the page, in plain words
     Input     notes on the arguments
     Output    notes on the result
     Inside    which functions of the Wolfram Language do the work, and what this function adds
     Options   option name -> meaning (every option of the function must be named)
     Examples  {{sentence, {input, input, ...}}, ...}, two to five, all evaluated in one session
     Refused   {{sentence, input}, ...}, wrong input and the answer to it
     Limits    exact or numerical, what the result means and what the function does not do
     SeeAlso   related functions of this package
     BuiltIn   related functions of the Wolfram Language
     Links     {{title, address}, ...}
     Keywords  words for the search in the Documentation Center

   Text between two backquotes is code. *)

<|

(* ------------------------------------------------ rings and limits *)

"PentagonRingGraph" -> <|
  "Group" -> "Rings and limits",
  "Short" -> "a ring of pentagons, or an open chain",
  "Summary" -> "Joins pentagons along their edges, one letter for each join, and closes them to a ring.",
  "Input" -> {
    "`word` is a string of the letters `d` (direct join) and `t` (twist).",
    "`k` is a positive integer. The word is then used k times."},
  "Output" -> {
    "A `Graph` with the vertices 1, 2, 3 and so on. A vertex is an event, an edge is a setting of two events that exclude each other.",
    "A ring of n pentagons has n letters, 3 n events and 4 n settings.",
    "An open chain of m letters has m + 1 pentagons, 3 m + 5 events and 4 m + 5 settings. The empty string gives one pentagon."},
  "Inside" -> "The result is an ordinary `Graph`, so every graph function of the Wolfram Language works with it. This function adds the rule that turns a word of joins into edges.",
  "Options" -> <|
    "Closed" -> "`True` joins the last pentagon to the first. `False` leaves the chain open"|>,
  "Examples" -> {
    {"A ring of nine pentagons, joined by ddt three times:",
     {"g = PentagonRingGraph[\"ddt\", 3]", "{VertexCount[g], EdgeCount[g]}"}},
    {"An open chain. One letter joins two pentagons along an edge:",
     {"{VertexCount[#], EdgeCount[#]} &[PentagonRingGraph[\"d\", \"Closed\" -> False]]"}},
    {"In an open chain a join between two inner pentagons matters. The first and the last join do not, because the pentagon at an end is symmetric:",
     {"open = PentagonRingGraph[#, \"Closed\" -> False] & /@ <|\"ddd\" -> \"ddd\", \"dtd\" -> \"dtd\", \"tdt\" -> \"tdt\"|>;",
      "{IsomorphicGraphQ[open[\"ddd\"], open[\"dtd\"]], IsomorphicGraphQ[open[\"ddd\"], open[\"tdt\"]]}"}}},
  "Refused" -> {{"Two pentagons do not make a ring:", "PentagonRingGraph[\"dt\"]"}},
  "Limits" -> {
    "The graph is exact. It does not say how to build a device for it.",
    "A ring needs at least three pentagons.",
    "An open chain of two or three pentagons is the same graph for every word."},
  "SeeAlso" -> {"GluedGraph", "ExclusivityBounds", "GluingAdvantage", "QutritRealization"},
  "BuiltIn" -> {"Graph", "CycleGraph", "IsomorphicGraphQ"},
  "Links" -> {{"MathWorld: Cycle Graph", "https://mathworld.wolfram.com/CycleGraph.html"}},
  "Keywords" -> {"ring of pentagons", "chain of pentagons", "direct join", "twist", "ddt"}|>,

"GluedGraph" -> <|
  "Group" -> "Rings and limits",
  "Short" -> "rings, chains and nets of any cell and any joins",
  "Summary" -> "Joins copies of a graph of your choice by rules that you name, into a ring, an open chain or a finite net.",
  "Input" -> {
    "`gluing` is `<|\"Cell\" -> graph, \"Joins\" -> <|name -> join, ...|>|>`. The cell is a simple undirected graph.",
    "The optional key `\"Ports\"` is `{left, right}`: two lists of events of the same length. The events of one list all exclude each other. The two lists may share events.",
    "The optional key `\"Levels\"` is an integer of at least 2, and at least the number of events that all exclude each other. It is used only by `GluingAdvantage`, for noise.",
    "A join is a permutation such as `{2, 1}`: event `right[[j]]` of a cell is event `left[[perm[[j]]]]` of the next cell.",
    "A join can also be rules such as `{3 -> 1}`: that event of a cell is this event of the next one.",
    "A join `<|\"Identify\" -> rules, \"Edges\" -> {{u, w}, {u, w, r}}|>` also adds exclusions: event u of a cell excludes event w of the cell r steps further. Without r it is the next cell.",
    "`word` is a string with one character for each join, or a list of join names. `k` is a positive integer and repeats the word.",
    "A net is a list of `DirectedEdge[a, b, name]`: the join `name` leads from cell `a` to cell `b`."},
  "Output" -> {"A `Graph` with the vertices 1, 2, 3 and so on. It is the closed ring, unless you ask for the chain or give a net."},
  "Inside" -> "`GraphDisjointUnion`, `VertexContract` and `EdgeAdd` glue graphs, and `ConnectedComponents` finds the events that are one. This function adds named joins along a word. `VertexContract` alone can drop an exclusion without a message. This function refuses such gluings and says why.",
  "Options" -> <|
    "Closed" -> "`True` joins the last cell to the first. `False` leaves the chain open"|>,
  "Examples" -> {
    {"Pentagons with the joins d and t are one choice. The result is the graph of `PentagonRingGraph`:",
     {"p = <|\"Cell\" -> CycleGraph[5], \"Ports\" -> {{1, 2}, {5, 4}}, \"Joins\" -> <|\"d\" -> {1, 2}, \"t\" -> {2, 1}|>|>;",
      "GluedGraph[p, \"ddt\", 3] === PentagonRingGraph[\"ddt\", 3]"}},
    {"Two pentagons that share an edge. Here the built-in functions do the same in one line:",
     {"two = SimpleGraph[VertexContract[GraphDisjointUnion[CycleGraph[5], CycleGraph[5]], {{1, 6}, {2, 7}}]];",
      "IsomorphicGraphQ[two, GluedGraph[p, \"d\", \"Closed\" -> False]]"}},
    {"Seven-sided cycles, joined in the same way. `ExclusivityBounds` takes the graph:",
     {"h = <|\"Cell\" -> CycleGraph[7], \"Ports\" -> {{1, 2}, {7, 6}}, \"Joins\" -> <|\"d\" -> {1, 2}, \"t\" -> {2, 1}|>|>;",
      "ring = GluedGraph[h, \"ddt\", 2];", "{VertexCount[ring], EdgeCount[ring]}", "ExclusivityBounds[ring]"}},
    {"Pentagons that share one event only. These are the list limits of rings of 3, 4 and 5 cells:",
     {"v = <|\"Cell\" -> CycleGraph[5], \"Joins\" -> <|\"v\" -> {3 -> 1}|>|>;",
      "Table[ExclusivityBounds[GluedGraph[v, \"v\", k], \"Classical\"], {k, 3, 5}]"}},
    {"A net: one pentagon with three neighbors, each on another edge:",
     {"s = <|\"Cell\" -> CycleGraph[5], \"Joins\" -> <|\"a\" -> {1 -> 1, 2 -> 2}, \"b\" -> {3 -> 1, 4 -> 2}, \"c\" -> {5 -> 1, 1 -> 2}|>|>;",
      "star = GluedGraph[s, {DirectedEdge[1, 2, \"a\"], DirectedEdge[1, 3, \"b\"], DirectedEdge[1, 4, \"c\"]}];",
      "{VertexCount[star], EdgeCount[star]}", "ExclusivityBounds[star]"}}},
  "Refused" -> {{"A closed ring needs at least three cells:", "GluedGraph[<|\"Cell\" -> CycleGraph[5], \"Joins\" -> <|\"v\" -> {3 -> 1}|>|>, \"vv\"]"}},
  "Limits" -> {
    "The graph is exact. It does not say how to build a device for it.",
    "Joins that make two events of one cell into one, or an event that excludes itself, are refused.",
    "The graph of a net is finite. There is no value per cell for a net that branches without end.",
    "Gluing copies of a graph is well known. Chains and rings of this kind are the rotagraphs and polygraphs of graph theory."},
  "SeeAlso" -> {"PentagonRingGraph", "ExclusivityBounds", "GluingAdvantage"},
  "BuiltIn" -> {"GraphDisjointUnion", "VertexContract", "EdgeAdd", "ConnectedComponents", "CycleGraph"},
  "Links" -> {{"Klavzar and Vesel, computing graph invariants on rotagraphs", "https://users.fmf.uni-lj.si/klavzar/preprints/vesel-dam-2003-scan.pdf"}},
  "Keywords" -> {"any cell", "joins", "gluing", "heptagon", "net", "tiles", "rotagraph", "polygraph"}|>,

"ExclusivityBounds" -> <|
  "Group" -> "Rings and limits",
  "Short" -> "the list limit, the quantum limit and the inequality of a test",
  "Summary" -> "Says how large the sum of the chances of all events can be: for fixed lists, for quantum theory, and for the rule of exclusion alone.",
  "Input" -> {
    "`g` is an undirected graph of events. A word of at least three letters stands for its ring.",
    "`key` is `\"Classical\"`, `\"Quantum\"`, `\"Exclusivity\"` or `\"Inequality\"`.",
    "`p` is a symbol or a function. `p[v]` stands for the chance of the event `v`."},
  "Output" -> {
    "Without `key` an association with three limits. `\"Classical\"` is the list limit, `\"Quantum\"` the quantum limit. The gap is the difference of the two. `\"Exclusivity\"` is the limit if only one rule holds: the chances of events that exclude each other add up to at most 1.",
    "With one of these three keys, one number.",
    "With `\"Inequality\"` a function. Apply it to `p` to get the inequality that every fixed list obeys. With numbers for all `p[v]` it becomes `True` or `False`."},
  "Inside" -> "`FindIndependentVertexSet` gives the list limit, `SemidefiniteOptimization` the quantum limit, `FindClique` and `LinearOptimization` the limit of exclusion. This function adds the conditions for these programs and gives the three limits and the inequality of any such graph in one call. `GraphData` also has Lov\[AAcute]sz numbers, but only for graphs with a name.",
  "Examples" -> {
    {"One pentagon:", {"ExclusivityBounds[CycleGraph[5]]"}},
    {"A ring of nine pentagons, as a graph and as a word:",
     {"ExclusivityBounds[PentagonRingGraph[\"ddt\", 3]]", "ExclusivityBounds[\"ddtddtddt\", \"Classical\"]"}},
    {"The inequality of Klyachko, Can, Binicio\:011flu and Shumovsky (KCBS). Light on three paths gives every event the chance 1/Sqrt[5] and breaks it:",
     {"ExclusivityBounds[CycleGraph[5], \"Inequality\"][p]", "ExclusivityBounds[CycleGraph[5], \"Inequality\"][p] /. p[_] -> 1/Sqrt[5]"}},
    {"Your own test: list its settings, and join the events of each setting. Here one setting has three events and one has two. The three limits agree, so this test has no gap:",
     {"settings = {{\"a\", \"b\", \"c\"}, {\"c\", \"e\"}};", "g = SimpleGraph[UndirectedEdge @@@ Catenate[Subsets[#, {2}] & /@ settings]];", "ExclusivityBounds[g]"}},
    {"For an odd cycle there is a formula for the quantum limit:",
     {"{ExclusivityBounds[CycleGraph[7], \"Quantum\"], N[7 Cos[Pi/7]/(1 + Cos[Pi/7])]}"}}},
  "Refused" -> {{"A number is not a graph:", "ExclusivityBounds[5]"}},
  "Limits" -> {
    "`\"Classical\"` and `\"Exclusivity\"` are exact. `\"Quantum\"` is a decimal number from a semidefinite program with about six correct digits. It is not a proved bound.",
    "A sum above the list limit excludes fixed lists and all mixtures of them. A sum below it excludes nothing. No sum proves that light was used.",
    "The quantum limit allows any number of light paths. A device with three paths can stay below it.",
    "The function does not check whether a real device can measure the settings of a graph.",
    "All events have the weight 1. The time grows quickly with the size of the graph."},
  "SeeAlso" -> {"PentagonRingGraph", "GluedGraph", "GluingAdvantage", "QutritRealization"},
  "BuiltIn" -> {"FindIndependentVertexSet", "SemidefiniteOptimization", "FindClique", "LinearOptimization", "SimpleGraph", "RelationGraph", "GraphData"},
  "Links" -> {{"MathWorld: Independence Number", "https://mathworld.wolfram.com/IndependenceNumber.html"},
    {"MathWorld: Lov\[AAcute]sz Number", "https://mathworld.wolfram.com/LovaszNumber.html"}},
  "Keywords" -> {"exclusivity graph", "context", "event", "independence number", "Lovasz number", "theta function", "fractional packing number", "KCBS inequality", "gap"}|>,

"GluingAdvantage" -> <|
  "Group" -> "Rings and limits",
  "Short" -> "the gap per cell of a ring, or of long rings",
  "Summary" -> "Says how much of the gap an order of joins keeps for each cell, a pentagon or a cell of your choice.",
  "Input" -> {
    "`word` is a string of the letters `d` and `t`. The rings repeat it. The cells are then pentagons.",
    "`gluing` gives another cell and other joins, as for `GluedGraph`. The word then holds the names of these joins.",
    "`k` is a positive integer. With it you get the finite ring of `k` repetitions, without it the limit of long rings."},
  "Output" -> {
    "An association. `\"Classical\"`, `\"Quantum\"` and `\"Advantage\"` are the list limit, the quantum limit and the gap, each divided by the number of cells.",
    "`\"VisibilityThreshold\"` is the visibility that a device must exceed to show a gap. The visibility is the share of ideal light in a mixture with random noise.",
    "For words in `d` and `t` the noise gives every event the chance 1/3. For a gluing with `\"Levels\" -> n` it is 1/n. Without this key a gluing has no visibility entry.",
    "`\"EfficiencyThreshold\"` is the share of trials with a click that a device must exceed. For both, the value 1 means that there is no gap."},
  "Inside" -> "`SemidefiniteOptimization` calculates the quantum limit. This function adds what an endless ring needs: matrix conditions for one period of the word that cover all lengths, and a short recursion that gives the exact list limit.",
  "Examples" -> {
    {"Long rings of repeated ddt:", {"GluingAdvantage[\"ddt\"]"}},
    {"A ring of nine pentagons:", {"GluingAdvantage[\"ddt\", 3][\"Advantage\"]"}},
    {"`AssociationMap` compares several orders. Of these five repeated ddt keeps the most, and repeated d or dt keeps nothing:",
     {"ReverseSort[AssociationMap[GluingAdvantage[#][\"Advantage\"] &, {\"d\", \"t\", \"dt\", \"ddt\", \"dtt\"}]]"}},
    {"To turn a word or to read it backwards gives the same long rings. The built-in `GroupOrbits` finds one word for each class, here for three letters:",
     {"StringJoin /@ GroupOrbits[DihedralGroup[3], Tuples[{\"d\", \"t\"}, 3], Permute][[All, 1]]"}},
    {"Another cell, here a seven-sided cycle, and then every word of three letters for it:",
     {"h = <|\"Cell\" -> CycleGraph[7], \"Ports\" -> {{1, 2}, {7, 6}}, \"Joins\" -> <|\"d\" -> {1, 2}, \"t\" -> {2, 1}|>|>;",
      "GluingAdvantage[h, \"ddt\"]",
      "AssociationMap[GluingAdvantage[h, #][\"Advantage\"] &, StringJoin /@ Tuples[Keys[h[\"Joins\"]], 3]]"}}},
  "Refused" -> {{"Without a gluing, the only letters are d and t:", "GluingAdvantage[\"abc\"]"}},
  "Limits" -> {
    "`\"Classical\"` is exact. The other numbers are numerical, with about six correct digits. A gap below 10^-6 is shown as 0.",
    "For words in `d` and `t` the noise is a model for light on three paths. With more paths random noise gives an event a smaller chance than 1/3, and the visibility must be higher than the number shown.",
    "Every word needs one semidefinite program. A large cell or a long word can take long, or be refused because the list limit needs too many states.",
    "The function treats one word at a time, and a comparison of finitely many words is not a proof. That no other order of joins beats repeated ddt in long rings is a theorem about pentagons and not an output of this function.",
    "For another cell the package gives no proof. A survey of words is evidence and suggests a candidate. A proof would also need an upper bound for all orders of the joins."},
  "SeeAlso" -> {"ExclusivityBounds", "PentagonRingGraph", "GluedGraph"},
  "BuiltIn" -> {"SemidefiniteOptimization", "AssociationMap", "GroupOrbits", "TakeLargest"},
  "Links" -> {{"MathWorld: Lov\[AAcute]sz Number", "https://mathworld.wolfram.com/LovaszNumber.html"},
    {"MathWorld: Necklace", "https://mathworld.wolfram.com/Necklace.html"}},
  "Keywords" -> {"gap per pentagon", "visibility", "detection efficiency", "ddt", "ranking", "necklace"}|>,

(* ------------------------------------------------ light on three paths *)

"QutritRealization" -> <|
  "Group" -> "Light on three paths",
  "Short" -> "a state and arrows on three paths that reach the quantum limit",
  "Summary" -> "Finds light on three paths that reaches the quantum limit of a graph, if three paths are enough.",
  "Input" -> {"`g` is an undirected graph, or a word of at least three letters for its ring."},
  "Output" -> {
    "An association. `\"State\"` is the arrow of the light. `\"Directions\"` has one arrow for each event. `\"Probabilities\"` has their chances, and `\"Value\"` is the sum of the chances.",
    "A `Failure` if the optimum that was found gives no such arrows on three paths."},
  "Inside" -> "`SemidefiniteOptimization` finds the optimum, `Eigensystem` and `RotationMatrix` turn it into arrows. This function adds the tests that three paths are enough and that exclusive events have arrows at right angles.",
  "Examples" -> {
    {"The chance of an event is the squared projection of its arrow on the state. For the pentagon every chance is 1/Sqrt[5], about 0.447:",
     {"r = QutritRealization[CycleGraph[5]];", "Abs[Conjugate[#] . r[\"State\"]]^2 & /@ r[\"Directions\"]"}},
    {"Nine pentagons joined by ddt need only three paths:",
     {"ring = PentagonRingGraph[\"ddt\", 3];", "s = QutritRealization[ring];", "{s[\"Value\"], Length[s[\"Directions\"]]}"}},
    {"Exclusive events have arrows at right angles. The largest error over all 36 pairs is below 10^-4:",
     {"Max[Abs[s[\"Directions\"][[First[#]]] . s[\"Directions\"][[Last[#]]]] & /@ EdgeList[ring]] < 10^-4"}},
    {"Three beam splitters measure one setting. The built-in `EulerAngles` gives their angles, and `EulerMatrix` gives the two arrows back. `Orthogonalize` first removes the small numerical errors of the arrows, because `EulerAngles` refuses them:",
     {"{a, b} = r[\"Directions\"][[{1, 2}]];", "{z, y, x} = EulerAngles[Orthogonalize[{a, b, Cross[a, b]}], {3, 1, 3}];",
      "Max[Abs[EulerMatrix[{z, y, x}, {3, 1, 3}] - {a, b, Cross[a, b]}]] < 10^-4"}},
    {"Exact arrows for the pentagon, with the state {0, 0, 1}, and the angles for the first setting in degrees. The first beam splitter mixes paths 1 and 2 and has the last angle, the second mixes paths 2 and 3, the third paths 1 and 2:",
     {"arrows = Table[{Sqrt[1 - 1/Sqrt[5]] Cos[4 Pi k/5], Sqrt[1 - 1/Sqrt[5]] Sin[4 Pi k/5], 5^(-1/4)}, {k, 0, 4}];",
      "EulerAngles[N[{arrows[[1]], arrows[[2]], Cross[arrows[[1]], arrows[[2]]]}], {3, 1, 3}]/Degree"}}},
  "Refused" -> {
    {"A number is not a graph:", "QutritRealization[5]"},
    {"Some graphs need more paths:", "QutritRealization[PentagonRingGraph[\"t\", 9]]"}},
  "Limits" -> {
    "The arrows are numerical. The last example shows exact arrows for the pentagon.",
    "A failure does not mean that three paths show no gap. The function does not search for the best value on three paths.",
    "An event with the chance 0 at the optimum has no arrow of its own, only rounding noise. If this noise is not at right angles to the arrows of its neighbors, the answer is a failure, even where a fitting arrow exists.",
    "The light is ideal. No device was measured."},
  "SeeAlso" -> {"ExclusivityBounds", "PentagonRingGraph", "PrepareMeasureBehavior"},
  "BuiltIn" -> {"EulerAngles", "EulerMatrix", "Orthogonalize", "SemidefiniteOptimization", "Eigensystem", "RotationMatrix"},
  "Links" -> {{"MathWorld: Lov\[AAcute]sz Number", "https://mathworld.wolfram.com/LovaszNumber.html"},
    {"MathWorld: Euler Angles", "https://mathworld.wolfram.com/EulerAngles.html"}},
  "Keywords" -> {"qutrit", "three-level system", "directions", "Born rule", "beam splitter", "interferometer", "umbrella"}|>,

(* ------------------------------------------------ copies of light *)

"PrepareMeasureBehavior" -> <|
  "Group" -> "Copies of light",
  "Short" -> "the table of chances of light, or of a classical code",
  "Summary" -> "Writes down the exact chance of every answer, for light or for an ordinary program that sends symbols.",
  "Input" -> {
    "`states` lists unit vectors, one for each preparation. `bases` lists the settings. Each setting lists its orthonormal arrows, one for each detector. All entries must be exact.",
    "A code is an association with `\"Alphabet\"` (the symbols), `\"Weights\"` (the chances of the shared plans), `\"Encoder\"` (for each plan the symbol of every preparation) and `\"Decoder\"` (for each plan, symbol and setting the chances of the outcomes)."},
  "Output" -> {"A table t. `t[[x, y, b]]` is the exact chance of outcome b for preparation x and setting y."},
  "Inside" -> "`Conjugate`, `Abs` and `RootReduce` give the exact squared projections. This function adds the test of the input, and one form of table for light and for codes, which the other functions for copies read.",
  "Examples" -> {
    {"One state and two settings on two paths:",
     {"PrepareMeasureBehavior[{{1, 0}}, {{{1, 0}, {0, 1}}, {{1, 1}, {1, -1}}/Sqrt[2]}]"}},
    {"A code with two symbols and two shared plans. The third preparation uses symbol a in the first plan and b in the second:",
     {"replies = {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}};",
      "code = <|\"Alphabet\" -> {\"a\", \"b\"}, \"Weights\" -> {2/3, 1/3}, \"Encoder\" -> {{\"a\", \"b\", \"a\"}, {\"a\", \"b\", \"b\"}}, \"Decoder\" -> {replies, replies}|>;",
      "PrepareMeasureBehavior[code]"}}},
  "Refused" -> {{"The arrows of a setting must be at right angles:", "PrepareMeasureBehavior[{{0, 1}}, {{{1, 0}, {1, 0}}}]"}},
  "Limits" -> {"The result is exact. Decimal numbers are refused: write 1/2, not 0.5.", "Light and detectors are ideal. Every trial gives one outcome."},
  "SeeAlso" -> {"ClassicalSimulationCertificateQ", "ClassicalSimulationBounds", "SmallestAlphabet"},
  "BuiltIn" -> {"RootReduce"},
  "Links" -> {{"MathWorld: Projection", "https://mathworld.wolfram.com/Projection.html"}},
  "Keywords" -> {"prepare and measure", "code", "shared randomness", "Born rule"}|>,

"ClassicalSimulationCertificateQ" -> <|
  "Group" -> "Copies of light",
  "Short" -> "whether a code copies a table exactly",
  "Summary" -> "Checks with exact numbers whether a classical code gives every chance of a table.",
  "Input" -> {"`target` is a table of exact chances, `code` a code as in `PrepareMeasureBehavior`."},
  "Output" -> {"`True` or `False`. With the third argument `\"Report\"` an association with the reason, the number of symbols and the first wrong cell."},
  "Inside" -> "`RootReduce` decides whether two exact chances are equal, also with roots. This function adds the test that the code is allowed, the table that it gives, and the place of the first difference.",
  "Examples" -> {
    {"A code copies its own table:",
     {"replies = {{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}};",
      "code = <|\"Alphabet\" -> {\"a\", \"b\"}, \"Weights\" -> {2/3, 1/3}, \"Encoder\" -> {{\"a\", \"b\", \"a\"}, {\"a\", \"b\", \"b\"}}, \"Decoder\" -> {replies, replies}|>;",
      "target = PrepareMeasureBehavior[code];", "ClassicalSimulationCertificateQ[target, code]"}},
    {"Change one row and it fails. The report names the first wrong cell: preparation 3, setting 2, outcome 1:",
     {"changed = ReplacePart[target, {3, 2} -> {2/3, 1/3}];",
      "ClassicalSimulationCertificateQ[changed, code]",
      "ClassicalSimulationCertificateQ[changed, code, \"Report\"][[{\"Valid\", \"Reason\", \"FirstMismatch\"}]]"}}},
  "Refused" -> {{"Something that is not a code is not a certificate:", "ClassicalSimulationCertificateQ[{{{1, 0}}}, <||>]"}},
  "Limits" -> {"The check is exact. `True` proves that so many symbols are enough for this table.",
    "It checks one code. A code that fails says nothing about other codes."},
  "SeeAlso" -> {"PrepareMeasureBehavior", "ClassicalSimulationBounds", "SmallestAlphabet"},
  "BuiltIn" -> {"RootReduce"},
  "Links" -> {},
  "Keywords" -> {"certificate", "exact check"}|>,

"ClassicalSimulationBounds" -> <|
  "Group" -> "Copies of light",
  "Short" -> "how many symbols a copy of a small table needs, with all the evidence",
  "Summary" -> "Says how many symbols an exact classical copy of a small table needs, and shows why.",
  "Input" -> {"`target` is a table of exact chances: preparation, setting, outcome. In every row the chances add up to 1."},
  "Output" -> {
    "An association. If `\"Lower\"` and `\"Upper\"` agree, `\"Minimum\"` is their value, else it is `Missing[\"Inconclusive\"]`.",
    "`\"Construction\"` is a code with `\"Upper\"` symbols. `\"Evidence\"` holds the calculations for each number of symbols."},
  "Inside" -> "`LinearOptimization` with exact numbers proposes codes and charges, and `StirlingS2` counts the ways to group the preparations. This function adds the list of all groupings, the conditions for a code, and the exact check of both bounds.",
  "Options" -> <|
    "Candidates" -> "an association of codes to try",
    "Penalty" -> "a table of charges, of the same shape as the target. If the target pays less than every code with k symbols, k symbols are too few",
    "PartitionLimit" -> "the largest number of ways to group the preparations",
    "VariableLimit" -> "the largest number of variables in one linear program",
    "Names" -> "names for the preparations, the settings and the outcomes"|>,
  "Examples" -> {
    {"Two preparations answer in opposite ways. A third one gives the second outcome with the chances p and q:",
     {"law[p_, q_] := Map[{1 - #, #} &, {{0, 1}, {1, 0}, {p, q}}, {2}];",
      "ClassicalSimulationBounds[law[1/3, 2/3]][[{\"Lower\", \"Upper\", \"Minimum\"}]]",
      "ClassicalSimulationBounds[law[1/3, 1/3]][[{\"Lower\", \"Upper\", \"Minimum\"}]]"}},
    {"Why two symbols are too few for the second table: every code with two symbols pays at least the floor, and the table pays less. Charges can be negative:",
     {"ClassicalSimulationBounds[law[1/3, 1/3]][\"Evidence\"][2][\"LowerEvidence\"][[{\"ClassicalFloor\", \"Target\"}]]"}}},
  "Refused" -> {{"The chances in a row must add up to 1:", "ClassicalSimulationBounds[{{{1/2, 1/3}}}]"}},
  "Limits" -> {
    "Both bounds are checked with exact numbers. `\"Lower\"` means that fewer symbols cannot give this table. `\"Upper\"` means that a code with so many symbols is in the answer.",
    "The bounds are for an exact copy. One symbol is sent in each trial. The shared plan is not counted.",
    "The search for codes works with fractions. Tables with roots are checked against the codes and charges that you give. For a search use `SmallestAlphabet`.",
    "If a limit of the search is reached, the two bounds can stay apart. That proves nothing about the numbers between them."},
  "SeeAlso" -> {"SmallestAlphabet", "ClassicalSimulationCertificateQ", "PrepareMeasureBehavior"},
  "BuiltIn" -> {"LinearOptimization", "StirlingS2"},
  "Links" -> {{"MathWorld: Set Partition", "https://mathworld.wolfram.com/SetPartition.html"},
    {"Schl\[ODoubleDot]sser and Kleinmann, arXiv:2603.01255", "https://arxiv.org/abs/2603.01255"}},
  "Keywords" -> {"classical simulation cost", "communication", "symbols"}|>,

"SmallestAlphabet" -> <|
  "Group" -> "Copies of light",
  "Short" -> "a search for the copy with the fewest symbols, also for tables with roots",
  "Summary" -> "Searches for an exact classical copy with as few symbols as possible, and for a proof that fewer are not enough.",
  "Input" -> {"`table` holds exact chances: `table[[x, y, b]]` is the chance of outcome b for preparation x and setting y. Roots such as Sqrt[2] are allowed."},
  "Output" -> {
    "An association. `\"Lower\"` and `\"Upper\"` are the bounds. `\"Minimum\"` is their value if they agree, else `Missing[\"Inconclusive\"]`.",
    "`\"Construction\"` is a code with `\"Upper\"` symbols, in the form of `PrepareMeasureBehavior`.",
    "`\"LowerEvidence\"` holds the charges that exclude one symbol less: `\"ClassicalFloor\"` is a number that every such code pays at least, `\"Target\"` is what the table pays.",
    "`\"Status\"` is `\"Proved\"`, `\"TimeLimit\"`, `\"StateLimit\"` or `\"NoCertificate\"`, and `\"Message\"` says it in a sentence. `\"Steps\"` and `\"Seconds\"` tell what was tried and how long it took."},
  "Inside" -> "`LinearOptimization` proposes codes and charges with decimal numbers, and `RootReduce` compares exact numbers. This function adds the search over all groupings of the preparations, the step from decimal to exact numbers, and the exact check of both bounds.",
  "Options" -> <|
    "TimeLimit" -> "the seconds after which the search stops. It looks at the clock between its steps, so it can end later",
    "StateLimit" -> "the largest number of different preparations that is searched",
    "Tickets" -> "the chances of the shared plans are first rounded to multiples of 1 divided by this number. If no such code passes the check, a small table is also tried with exact numbers that are no such multiples. A smaller number gives shorter fractions but can miss a code",
    "Progress" -> "whether each step is printed"|>,
  "Examples" -> {
    {"A photon on two paths, four preparations and two settings. A copy needs three symbols:",
     {"table = PrepareMeasureBehavior[Table[{Cos[a], Sin[a]}, {a, 0, 3 Pi/4, Pi/4}], Table[{{Cos[a], Sin[a]}, {-Sin[a], Cos[a]}}, {a, {Pi/8, 3 Pi/8}}]];",
      "best = SmallestAlphabet[table];", "best[[{\"Lower\", \"Upper\", \"Minimum\", \"Status\"}]]"}},
    {"The code is checked without the search:", {"ClassicalSimulationCertificateQ[table, best[\"Construction\"]]"}},
    {"Why two symbols are too few: every code with two symbols pays at least 2, and the light pays less:",
     {"{best[\"LowerEvidence\"][\"ClassicalFloor\"], RootReduce[best[\"LowerEvidence\"][\"Target\"]], N[best[\"LowerEvidence\"][\"Target\"]]}"}},
    {"With a limit of three preparations nothing is searched. The simple bounds stay apart, and the answer says so:",
     {"SmallestAlphabet[table, \"StateLimit\" -> 3][[{\"Lower\", \"Upper\", \"Minimum\", \"Status\"}]]"}}},
  "Refused" -> {{"Decimal numbers are refused:", "SmallestAlphabet[{{{0.5, 0.5}}}]"}},
  "Limits" -> {
    "Numerical programs only propose a code or a list of charges. Both bounds are then checked with exact numbers. The search was not checked with Lean.",
    "`\"Lower\"` means that fewer symbols cannot give this table exactly. A table that is only close to it can need fewer.",
    "One symbol is sent in each trial. The shared plan is not counted.",
    "The lists of the search grow threefold with each new preparation. A bound `\"Lower\"` for some of the preparations also holds for the whole table."},
  "SeeAlso" -> {"ClassicalSimulationBounds", "ClassicalSimulationCertificateQ", "PrepareMeasureBehavior", "RuleLab"},
  "BuiltIn" -> {"LinearOptimization", "RootReduce"},
  "Links" -> {{"MathWorld: Set Partition", "https://mathworld.wolfram.com/SetPartition.html"},
    {"Schl\[ODoubleDot]sser and Kleinmann, arXiv:2603.01255", "https://arxiv.org/abs/2603.01255"}},
  "Keywords" -> {"smallest alphabet", "classical simulation cost", "communication", "symbols", "search"}|>,

(* ------------------------------------------------ slides *)

"RuleLab" -> <|
  "Group" -> "Slides",
  "Short" -> "the numbers on a slide of the talk, calculated again",
  "Summary" -> "Calculates the numbers on a slide of the talk again.",
  "Input" -> {
    "`n` is the number of a slide, from 1 to 83.",
    "The other forms ask one question about your own numbers. `RuleLab[]` lists them."},
  "Output" -> {
    "An association with the rows of the slide. Every row says what its numbers show and where they come from.",
    "A slide without a calculated number gives a `Failure` that says so."},
  "Inside" -> "The programs in the folder RuleLab of the package use functions of the Wolfram Language and the functions of this package. RuleLab adds the list that says which calculation belongs to which slide.",
  "Examples" -> {
    {"The three limits of the pentagon on slide 17. The first row of the answer:", {"First[RuleLab[17][\"Results\"]]"}},
    {"How many symbols copy three preparations?", {"RuleLab[\"ABC\", 1/3, 1/3][[{\"Minimum\", \"LowerBecause\"}]]"}},
    {"Four states of light and two settings, with the receiver turned by 60 or by 30 degrees:",
     {"Table[angle -> RuleLab[\"Receiver\", angle][\"Minimum\"], {angle, {60, 30}}]"}}},
  "Refused" -> {{"The talk has 83 slides:", "RuleLab[84]"}},
  "Limits" -> {
    "The first call of a topic runs its program, which can take some time. The result is then kept until you close the kernel.",
    "Each row says whether its numbers were calculated again, checked against a stored solution, simulated or measured by others.",
    "Slides 57 to 62 use the finite tables of the proof (`RuleLab[\"Records\"]`). The step from the tables to every length is in the Lean proof in the folder Proof of the repository."},
  "SeeAlso" -> {"ExclusivityBounds", "GluingAdvantage", "ClassicalSimulationBounds", "SmallestAlphabet"},
  "BuiltIn" -> {},
  "Links" -> {},
  "Keywords" -> {"talk", "slides", "recompute"}|>

|>
