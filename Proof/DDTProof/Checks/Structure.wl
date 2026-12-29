(* Exact native checks connecting certificate formulas to mathematical objects.
   Each check has its literal finite or symbolic scope. Generic completeness,
   PSD gluing and graph induction are not silently assumed checked here.
   The transition matrices, the literal graph and the global tile are the package's
   own definitions (Kernel/DDTProof.wl, Kernel/GlobalTile.wl), not re-typed copies. *)
checks = {};
SetAttributes[recordCheck, HoldRest];
recordCheck[name_, expression_] := Module[{seconds, result},
  {seconds, result} = AbsoluteTiming[TimeConstrained[Check[expression, $Failed], 90, Missing["TimeLimit"]]];
  AppendTo[checks, <|"Name" -> name, "Passed" -> TrueQ[result],
    "Result" -> ToString[result, InputForm], "Seconds" -> seconds|>];
  Print[name, ": ", result]];
base = DirectoryName[DirectoryName[$InputFileName]];
rootData = Import[FileNameJoin[{base, "Data", "transfer-root.json"}], "RawJSON"];
matrixData = Import[FileNameJoin[{base, "Data", "global-matrices.json"}], "RawJSON"];
policyData = Import[FileNameJoin[{base, "Data", "global-policy.json"}], "RawJSON"];
tileBuilder = Get[FileNameJoin[{base, "Kernel", "GlobalTile.wl"}]];
wordKey[u_, len_] := StringJoin[IntegerDigits[u, 2, len] /. {0 -> "d", 1 -> "t"}];
nodeKeys = Table[wordKey[u, 12], {u, 0, 4095}]; interfaceKeys = Table[wordKey[u, 11], {u, 0, 2047}];

allowed[state_, move_] := DDTProof`Private`allowedMoveQ[state, move];
nextState[letter_, move_] := DDTProof`Private`outState[letter, move];
md = {{1, 2, 1}, {1, -Infinity, 1}, {0, 1, 1}};
mt = {{1, 1, 2}, {1, 1, -Infinity}, {0, 1, 1}};
recordCheck["Package transition matrices (from the four new-edge constraints (A22)) equal the D5 matrices",
  DDTProof`Private`transitionMatrix["d"] === md && DDTProof`Private`transitionMatrix["t"] === mt];
potentials = {{3, 3, 0}, {4, 1, 1}, {2, 2, 2}};
letters = {"d", "d", "t"};
recordCheck["Every allowed ddt move satisfies the periodic upper potential bound",
  And @@ Flatten@Table[If[allowed[state, bits],
    3 Total[bits] + potentials[[Mod[k, 3] + 1, nextState[letters[[k]], bits] + 1]] - potentials[[k, state + 1]] <= 4,
    True], {k, 3}, {state, 0, 2}, {bits, Tuples[{0, 1}, 3]}]];
lowerStates = {0, 1, 0, 0}; lowerMoves = {{1, 0, 1}, {0, 0, 1}, {0, 0, 1}};
recordCheck["The periodic lower path closes with gains 2,1,1 and equality at every step",
  And @@ Table[allowed[lowerStates[[k]], lowerMoves[[k]]] &&
    nextState[letters[[k]], lowerMoves[[k]]] === lowerStates[[k + 1]] &&
    3 Total[lowerMoves[[k]]] + potentials[[Mod[k, 3] + 1, lowerStates[[k + 1]] + 1]] -
      potentials[[k, lowerStates[[k]] + 1]] === 4, {k, 3}] &&
    (Total /@ lowerMoves) === {2, 1, 1}];
recordCheck["Uniform state-potential bounds and seed cardinality budget",
  Min[potentials] === 0 && Max[potentials] === 4 && 3 + 4 === 7];

qin = Array[ii, 4]; qout = Array[oo, 4]; q = Array[qq, 4]; r = Array[rr, 8];
tile = tileBuilder["Tile"][1, q, r, qin, qout];
recordCheck["Generic global tile has exactly the required diagonal and handle masses",
  Take[Diagonal[tile],5] === {1-qin[[1]],1-qin[[3]],qout[[1]],qout[[3]],1} &&
    tile[[1;;5,6]] === {1-qin[[2]],1-qin[[4]],qout[[2]],qout[[4]],1}];
recordCheck["All five local nonedge entries vanish and apex has the claimed value",
  Extract[tile,{{1,4},{1,5},{2,3},{2,4},{3,5}}] === ConstantArray[0,5] && tile[[6,6]] === q[[4]]+r[[8]]];
recordCheck["All memory edges identify the shared interface and the next letter",
  And @@ Flatten@Table[Quotient[Mod[2 u+b,4096],2]===Mod[u,2048] &&
    Mod[Mod[2 u+b,4096],2]===b, {u,0,4095},{b,0,1}]];
recordCheck["Seed memories have interface zero and the correct current letter",
  And @@ Table[Quotient[b,2]===0 && Mod[b,2]===b,{b,0,1}]];
model = DDTProof`DDTTransferSystem[];
{vars, Q, R, diag, handles, constraints} = Lookup[model,{"Variables","Q","R","Diagonals","Handles","Constraints"}];
anchors = Table[{Q[[k,3,3]],Q[[k,3,5]],Q[[k,4,4]]+R[[k,2,2]],Q[[k,4,5]]+R[[k,2,4]]},{k,3}];
recordCheck["Cycle transfer masses equal global-interface masses modulo the literal root equations",
  And @@ Table[With[{previous=Mod[k-2,3]+1, order=If[k==1,{3,4,1,2},{1,2,3,4}]},
    incoming=anchors[[previous,order]];
    expected={1-incoming[[1]],1-incoming[[3]],anchors[[k,1]],anchors[[k,3]],1};
    expectedHandle={1-incoming[[2]],1-incoming[[4]],anchors[[k,2]],anchors[[k,4]],1};
    residual=constraints[[previous,If[k==1,{7,6},{6,7}]]];
    residualHandle=constraints[[previous,If[k==1,{9,8},{8,9}]]];
    Expand[diag[[k]]-expected-Join[residual,{0,0,constraints[[k,1]]}]]===ConstantArray[0,5] &&
    Expand[handles[[k]]-expectedHandle-Join[residualHandle,{0,0,constraints[[k,2]]}]]===ConstantArray[0,5]],{k,3}]];
recordCheck["Cycle support identities are exactly defining constraints",
  And @@ Table[{Q[[k,2,3]],Q[[k,1,4]],Q[[k,2,4]]+R[[k,1,2]]} === constraints[[k,3;;5]],{k,3}]];

(* Orientation of the next interface, read from the literal graph of D1: in DDTChain[{l,"d"}]
   the second pentagon (5,6,7) attaches its first vertex to the next U and its third to V;
   2 and 3 are the vertices a and b of the first pentagon (tile positions 3 = A and 4 = B). *)
graphOrientation[letter_] := Module[{edges = Sort /@ (List @@@ EdgeList[DDTProof`DDTChain[{letter, "d"}]])},
  {Select[{2, 3}, MemberQ[edges, Sort[{#, 5}]] &], Select[{2, 3}, MemberQ[edges, Sort[{#, 7}]] &]}];
orientations = AssociationMap[graphOrientation, {"d", "t"}];
orientationsWellFormed = AllTrue[Values[orientations],
  Length[#[[1]]] === 1 && Length[#[[2]]] === 1 && Sort[Flatten[#]] === {2, 3} &];
tilePosition = <|2 -> 3, 3 -> 4|>;
qFree = Lookup[matrixData["q_free"], nodeKeys]; rFree = Lookup[matrixData["r_free"], nodeKeys];
interfaces = Lookup[matrixData["interfaces"], interfaceKeys];
(* Anchor interfaces carry the symbolic phase anchors of the transfer system (scale 10^12):
   node 1170 is phase 0 (D0), node 2340 (interface 292) phase 1 (D1), node 585 phase 2 (D2);
   model index k = phase + 1. The node indexing is the shared NodeTile of Kernel/GlobalTile.wl,
   the same one the positivity certificate uses. *)
anchorRecords = <|1170 -> 10^12 anchors[[1]], 292 -> 10^12 anchors[[2]], 585 -> 10^12 anchors[[3]]|>;
interfaceRecord[i_] := Lookup[anchorRecords, i, interfaces[[i + 1]]];
nodeTile[u_] := tileBuilder["NodeTile"][10^12, qFree[[u + 1]], rFree[[u + 1]], interfaceRecord, u];
tiles = nodeTile /@ Range[0, 4095];
edgeMassesSumToOne[u_, b_] := Module[{v = Mod[2 u + b, 4096], o, pU, pV, tu, tv},
  o = orientations[If[OddQ[u], "t", "d"]];
  pU = tilePosition[o[[1, 1]]]; pV = tilePosition[o[[2, 1]]];
  tu = tiles[[u + 1]]; tv = tiles[[v + 1]];
  Expand[{tu[[pU, pU]] + tv[[1, 1]], tu[[pU, 6]] + tv[[1, 6]],
    tu[[pV, pV]] + tv[[2, 2]], tu[[pV, 6]] + tv[[2, 6]]}] === ConstantArray[10^12, 4]];
recordCheck["All 8192 memory edges: shared-vertex diagonal and handle masses of consecutive tiles sum to one in the orientation of the literal graph",
  orientationsWellFormed && Length[tiles] === 4096 &&
  And @@ Flatten@Table[edgeMassesSumToOne[u, b], {u, 0, 4095}, {b, 0, 1}]];

apexCentres = Get[FileNameJoin[{base, "Kernel", "Anchors.wl"}]][[All, 5]]/10^12;
recordCheck["All phase apex enclosures imply the policy parameter box",
  Resolve[ForAll[{d0,d1,d2},Implies[
    Abs[d0-apexCentres[[1]]]<=2/10^12 &&
    Abs[d1-apexCentres[[2]]]<=2/10^12 &&
    Abs[d2-apexCentres[[3]]]<=2/10^12,
    4209692600000/10^12 <= d0+d1+d2 <= 4209692700000/10^12]],Reals]];

recordCheck["Universal scalar perturbation estimate used in the row-sum proof",
  Resolve[ForAll[{a,b},2 Abs[a b] <= a^2+b^2],Reals]];
recordCheck["Universal augmented-primal scalar inequality",
  Resolve[ForAll[{t,total,handle},Implies[t>0 && total+2 t handle+t^2>=0,
    -t-2 handle<=total/t]],Reals]];
recordCheck["Scalar identity used in the positive-apex Schur-complement step",
  Expand[(apex^2*kform -2 apex*ones^2 + apex*ones^2) - apex*(apex*kform-ones^2)]===0];
recordCheck["Interval affine upper-bound rule for either coefficient sign",
  Resolve[ForAll[{co,lo,hi,value},Implies[lo<=value<=hi,
    (co>=0 && co value<=co hi)||(co<0 && co value<=co lo)]],Reals]];
recordCheck["Combining the two local inequalities eliminates the intermediate rate",
  Resolve[ForAll[{d,p0,p1,rate,g,gain,f0,f1},Implies[
    d+p1-p0-rate<=g && rate<=gain+f1-f0,
    d-gain<=g+p0-p1+f1-f0]],Reals]];
recordCheck["Telescoping increment induction step and base",
  Expand[(n*g+p[0]-p[n]+f[n]-f[0])+(g+p[n]-p[n+1]+f[n+1]-f[n])-
    ((n+1)*g+p[0]-p[n+1]+f[n+1]-f[0])]===0 &&
  (0*g+p[0]-p[0]+f[0]-f[0])===0];
recordCheck["Universal word-independent epsilon algebra",
  Resolve[ForAll[{delta,n,g,c,eps},Implies[c>=0 && eps>0 && n>0 && n>=c/eps && delta<=n*g+c,
    delta/n<=g+eps]],Reals]];
recordCheck["Periodic sums have mean one third of their total in every residue class",
  And @@ Table[FullSimplify[Limit[(m*(a+b+c)+Total[Take[{a,b,c},res]])/(3 m+res),m->Infinity]-(a+b+c)/3] === 0,{res,0,2}]];
recordCheck["Independence upper and lower bounds have the same limit",
  Limit[(4 n-4)/(3 n),n->Infinity]===4/3 && Limit[(4 n+7)/(3 n),n->Infinity]===4/3];
recordCheck["Difference of the periodic means is the stated gap",
  Expand[t/3-4/3-(t-4)/3]===0];

safeRational[value_String] := If[StringMatchQ[value,RegularExpression["-?[0-9]+(/[0-9]+)?"]],ToExpression[value,InputForm],$Failed];
expectedTables=<|
  "rootCenter"->List/@((safeRational/@rootData["center"])*(8*10^201)),
  "rootInverse"->Map[safeRational,rootData["preconditioner"],{2}]*10^25,
  "qFree"->Lookup[matrixData["q_free"],nodeKeys],
  "rFree"->Lookup[matrixData["r_free"],nodeKeys],
  "interfaces"->Lookup[matrixData["interfaces"],interfaceKeys],
  "phi"->policyData["phi"],"moves"->policyData["codes"],
  "rates"->policyData["rates"],"potential"->List/@policyData["potential"]|>;
readPrintedTable[text_,name_] := Module[{block,lines,tokens,rows},
  block=StringCases[text,RegularExpression["(?s)<summary>"<>name<>"[^<]*</summary>\\s*```text\\s*(.*?)\\s*```"]->"$1"];
  If[Length[block]=!=1,Return[$Failed]];
  lines=Select[StringSplit[First[block],{"\r\n","\n"}],StringTrim[#]=!=""&];
  tokens=StringSplit/@lines;
  If[!AllTrue[Flatten[tokens],StringMatchQ[#,RegularExpression["-?[0-9]+"]]&],Return[$Failed]];
  rows=Map[ToExpression[#,InputForm]&,tokens,{2}];
  If[rows[[All,1]]=!=Range[0,Length[rows]-1],Return[$Failed]];
  Rest/@rows];
recordCheck["Portable data consist of exactly 110918 integers in the nine printed-table conventions",
  AllTrue[Flatten[Values[expectedTables]],IntegerQ] && Length[Flatten[Values[expectedTables]]]===110918];
Do[With[{language=lang},
  proofText=Import[FileNameJoin[{base,"Proof","Proof-"<>language<>".md"}],"Text",CharacterEncoding->"UTF-8"];
  recordCheck["All nine "<>language<>" exposition tables equal the actual portable native input data",
    AllTrue[Keys[expectedTables],readPrintedTable[proofText,#]===expectedTables[#]&]]],{lang,{"EN","PL"}}];
<|"Checks"->checks,"AllChecksPassed"->AllTrue[checks,TrueQ[#["Passed"]]&],
  "Scope"->"Finite exhaustive object identifications and explicit real-algebra/limit/induction-step identities; not an interpreted proof of all universal graph and analysis assertions."|>
