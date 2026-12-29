If[! MemberQ[$Packages, "HubertKolcz`BlackBoxPhysics`"], PacletDirectoryLoad[FileNameJoin[{DirectoryName[If[$TestFileName === "", $InputFileName, $TestFileName], 2], "BlackBoxPhysics"}]]]; Needs["HubertKolcz`BlackBoxPhysics`"];

(* The bounds per pentagon of rings that repeat a word for ever, for one word of every class. GluingAdvantage is
   compared with the numbers of the essay "Evaluating Black-Box Physics Through Optical Emulation" and with finite
   rings, whose bounds come from another calculation: ExclusivityBounds solves the whole graph of the ring. *)

(* ---------------- classes of words ---------------- *)

(* A rotated or reversed word gives the same ring, and so does a word that repeats a shorter one. The list keeps
   the first word of every class in alphabetical order. The dihedral group turns and reverses words of three letters or more. *)
classes[1] = {"d", "t"};
classes[2] = {"dt"};
classes[n_] := Sort[StringJoin /@ Select[First[Sort[#]] & /@ GroupOrbits[DihedralGroup[n], Tuples[{"d", "t"}, n], Permute],
     DuplicateFreeQ[NestList[RotateLeft, #, n - 1]] &]];

VerificationTest[{Catenate[classes /@ Range[3]], Total[Length /@ classes /@ Range[11]]},
 {{"d", "t", "dt", "ddt", "dtt"}, 297}, TestID -> "classes of words"]

(* A class is a necklace with beads of two colors that may be turned over and has no shorter period. The cycle index
   of the dihedral group counts such necklaces together with the periodic ones, for three beads or more. With one bead there
   are two, with two beads three. The sum over the divisors takes the periodic ones away. *)
bracelets[n_] := If[n < 3, n + 1, CycleIndexPolynomial[DihedralGroup[n], ConstantArray[2, n]]];
VerificationTest[
 {Table[Length[classes[n]], {n, 11}], Table[DivisorSum[n, MoebiusMu[#] bracelets[n/#] &], {n, 11}]},
 ConstantArray[{2, 1, 2, 3, 6, 8, 16, 24, 42, 69, 124}, 2], TestID -> "the number of classes of every length agrees with a formula"]

(* ---------------- long rings ---------------- *)

words = Catenate[classes /@ Range[8]];
limits = AssociationMap[GluingAdvantage, words];
gaps = limits[[All, "Advantage"]];
near[tol_] := Max[Abs[N[#1] - N[#2]]] < tol &;

VerificationTest[{Length[words], First[Keys[TakeLargest[gaps, 1]]], Count[gaps, x_ /; x > 0]}, {62, "ddt", 50},
 TestID -> "ddt has the largest gap of all classes with up to eight letters"]

VerificationTest[Lookup[gaps, {"ddt", "t", "dtt", "d"}], {0.0698975, 0.0433844, 0.0603589, 0},
 SameTest -> near[2 10^-7], TestID -> "gaps of four classes"]

(* a gap below 10^-6 is numerical noise and counts as zero *)
VerificationTest[
 {MinMax[limits[[All, "Classical"]]], limits["ddt"]["Classical"],
  AllTrue[limits, Abs[#["Quantum"] - #["Classical"] - #["Advantage"]] < 10^-6 && #["Quantum"] - #["Classical"] > -10^-6 &]},
 {{4/3, 3/2}, 4/3, True}, TestID -> "the gap is the difference of the two bounds"]

(* ---------------- finite rings ---------------- *)

(* A ring of k n pentagons is a covering of the ring of n pentagons with the same word.
   So every solution for the short ring gives one for the long ring, and the bounds per
   pentagon of a finite ring are never above those of the long rings. *)
finite = Association[Table[
    With[{k = Ceiling[6/StringLength[w]]}, w -> ExclusivityBounds[StringRepeat[w, k]]/(k StringLength[w])], {w, Select[words, StringLength[#] <= 5 &]}]];

VerificationTest[
 Select[Keys[finite], ! TrueQ[finite[#]["Classical"] <= limits[#]["Classical"] && finite[#]["Quantum"] <= limits[#]["Quantum"] + 10^-6] &],
 {}, TestID -> "no finite ring lies above the limit of long rings"]
