# The main result

**In long rings of pentagons, no order of direct and twist joins keeps more quantum advantage per pentagon than repeated `ddt`. Other orders may tie.**

This page gives the exact statement, its status, and what you can test yourself.

## The objects

* A **pentagon** has five events. Neighbours exclude each other. Two of its edges, which do not touch, are used for joins.
* A word *w* = *w*₁*w*₂…*w*ₙ over the letters `d` (direct) and `t` (twist) says how pentagons are joined, one letter for each join. A direct join keeps the order of the two ends of the shared edge. A twist swaps them.
* The **ring** *R*(*w*) has *n* pentagons. The last letter joins the last pentagon to the first. The **open chain** *C*(*w*) with *n* pentagons uses the first *n* − 1 letters and is not closed.
* For a graph *G* of events, α(*G*) is the **list limit**: the largest number of events that a fixed list can mark, never two neighbours. It is the independence number. ϑ(*G*) is the **quantum limit**: the largest sum of the chances of all events, for light on any number of paths. It is the Lovász number.
* The **gap**, or quantum advantage, is gap(*G*) = ϑ(*G*) − α(*G*).

## The statement

Repeated `ddt` has a limit per pentagon:

> *g* = lim gap(*R*((ddt)ᵏ)) / 3*k* for *k* → ∞, with 0.069897535903 ≤ *g* ≤ 0.069897535907.

Its two parts are the list limit 4/3 and the quantum limit 4/3 + *g*, both per pentagon.

**Theorem.** There are constants *C* and *C*′ such that for every *n* ≥ 3 and every word *w* of *n* letters

> gap(*C*(*w*)) ≤ *n* · *g* + *C* for the open chain, and
>
> gap(*R*(*w*)) ≤ *n* · *g* + *C*′ for the ring.

The constants depend neither on *n* nor on the word. So for every endless order of joins, also one that never repeats, the gap per pentagon has no limit point above *g*:

> lim sup gap(*R*(*w*₁…*w*ₙ)) / *n* ≤ *g* for *n* → ∞.

Repeated `ddt` reaches *g*. An endless order that leaves this pattern only finitely many times reaches it too: its beginning, up to the last such place, changes the gap by at most a fixed amount. This last remark is not one of the theorems checked with Lean.

## Status

* It is the author's own proof. The whole argument, for every length, for chains and for rings, was checked with Lean 4.33.0 on two computers, in November and December 2026. The Lean files in this repository differ from the checked files only in comment lines. They were not built again after that change.
* **There is no outside review yet.** So far only AI tools have reviewed it. Until there is an outside review, please treat the theorem as a claim of the author.
* The proof is in the folder [Proof](../Proof/README.md) of this repository. [How to check this proof](../Proof/CHECKING.md) leads you through it and lists the checks on record.
* Joined pentagons, the Lovász number and the graph method were known before. The proof for every order is the author's.

## What is not claimed

* **Nothing about one fixed length.** Among rings of nine pentagons, `ddddttttt` has a larger gap than three times `ddt`. You can see it below.
* **Nothing about uniqueness.** Other orders may tie.
* **Nothing about other joins or other cells.** The two shared edges of a pentagon do not touch, and all events count the same.
* **Nothing about one device.** The quantum limit allows any number of light paths. For a fixed number of paths the best order can be another one.
* **Nothing about convergence.** For an order that never repeats, the gap per pentagon need not settle at one value.
* **Nothing measured.** All numbers are calculated. The number of symbols that a classical copy needs is a separate calculation and does not follow from this theorem.

## What you can test

```wl
Needs["HubertKolcz`BlackBoxPhysics`"]
```

The value of *g* for repeated `ddt`, with about six correct digits:

```wl
GluingAdvantage["ddt"]["Advantage"]
(* 0.0698975 *)
```

The same number per pentagon for finite rings of 3, 6, 9, 12 and 15 pentagons:

```wl
Table[GluingAdvantage["ddt", k]["Advantage"], {k, 1, 5}]
(* {0.0322571, 0.0578404, 0.0697247, 0.0669494, 0.0686849} *)
```

All repeating words with up to eight letters. Turning a word, reading it backwards or repeating it gives the same long rings, so one word stands for each class. There are 62 classes, and none is above `ddt`:

```wl
classes[k_] := StringJoin /@ GroupOrbits[DihedralGroup[k], Tuples[{"d", "t"}, k], Permute][[All, 1]]
noRepeatQ[w_] := DuplicateFreeQ[Table[StringRotateLeft[w, i], {i, StringLength[w]}]]
words = Join[{"d", "t", "dt"}, Select[Catenate[Table[classes[k], {k, 3, 8}]], noRepeatQ]];
Length[words]
(* 62 *)
TakeLargest[AssociationMap[GluingAdvantage[#]["Advantage"] &, words], 5]
(* <|"ddt" -> 0.0698975, "ddtdtt" -> 0.0679611, "dtdttt" -> 0.0656829, "ddtttt" -> 0.0639518,
   "dtt" -> 0.0603589|> *)
```

Nine pentagons, where another order wins. The numbers are total gaps:

```wl
gap[word_] := ExclusivityBounds[word, "Quantum"] - ExclusivityBounds[word, "Classical"];
{gap["ddtddtddt"], gap["ddddttttt"]}
(* {0.627522, 0.669728} *)
```

### The finite tables of the proof

The proof remembers only the last twelve joins, so it needs finitely many numbers. They are part of the package. `RuleLab["Records"]` tests them with whole numbers and fractions, without Lean:

```wl
Needs["HubertKolcz`BlackBoxPhysics`RuleLab`"]
```

```wl
records = RuleLab["Records"];
records["OK"]
(* True *)
records[[records["Groups"], "Valid"]]
(* <|"Marks" -> True, "Light" -> True, "Rule" -> True, "TwoSteps" -> True, "Seam" -> True,
   "Balance" -> True|> *)
```

It tests

* 8,186 of the 8,192 tables that bound the quantum limit. Their leading determinants are positive, so the tables are sums of squares.
* all 24,576 cases of the rule for one more pentagon.
* the cost of the two ends of a chain. It is below 4.
* the closing of a ring, for every order of three to nine joins. Take two events from the ring and four from the open chain: the same graph remains.

It does not test

* the six tables of repeated `ddt`. They have their own argument in the Lean proof.
* two facts about the exact numbers of repeated `ddt`: their bounds, and that twelve of them lie within 2/10¹² of the values used in six of the 8,186 tables. Both are taken from the Lean proof.
* that one event changes the gap by at most 1, so that closing a ring changes it by at most 6. The Lean proof has this bound for every length.
* the step from the tables to chains and rings of every length, and that repeated `ddt` reaches *g*. This is in the [Lean proof](../Proof/README.md).
* how the numbers were found.

`RuleLab[57]` to `RuleLab[62]` show these numbers slide by slide.

### A search for a counterexample

A calculation of finitely many words cannot prove the theorem. It could refute it: a repeating word with a value clearly above 0.069898 in the limit of long rings would be a counterexample. If you find one, please [report it](https://github.com/hubertkolcz/BlackBoxPhysics/issues).
