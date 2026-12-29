(* Single definition of the D7 global tile encoding (A25), shared by the certificate
   checks (integer numerators, s = 10^12) and the identification checks (symbolic, s = 1).
   Tile coordinates: 1 = U, 2 = V (incoming interface), 3 = A, 4 = B (outgoing interface),
   5 = X, 6 = handle/apex P. Returns an Association of pure functions; built-ins only. *)
Module[{embeddingQ, embeddingR, qBlock, rBlock, incomingRecord, nodeQ},
  embeddingQ = IdentityMatrix[6][[All, {1, 2, 3, 4, 6}]];
  embeddingR = IdentityMatrix[6][[All, {2, 4, 5, 6}]];
  qBlock = Function[{s, q, r, incoming, outgoing},
    {{s - incoming[[1]], q[[1]], q[[2]], 0, s - incoming[[2]]},
     {q[[1]], s - incoming[[3]] - r[[1]], 0, -r[[2]], s - incoming[[4]] - r[[4]]},
     {q[[2]], 0, outgoing[[1]], q[[3]], outgoing[[2]]},
     {0, -r[[2]], q[[3]], outgoing[[3]] - r[[5]], outgoing[[4]] - r[[7]]},
     {s - incoming[[2]], s - incoming[[4]] - r[[4]], outgoing[[2]], outgoing[[4]] - r[[7]], q[[4]]}}];
  rBlock = Function[{s, r},
    {{r[[1]], r[[2]], r[[3]], r[[4]]},
     {r[[2]], r[[5]], r[[6]], r[[7]]},
     {r[[3]], r[[6]], s, s},
     {r[[4]], r[[7]], s, r[[8]]}}];
  (* Incoming record of node u: the interface record of floor(u/2), with its two
     vertices exchanged when that interface index is odd (current letter t). *)
  incomingRecord = Function[{record, swapped}, If[TrueQ[swapped], record[[{3, 4, 1, 2}]], record]];
  (* Node-to-interface indexing of D6/D7, used by every stage: node u (12 letters) has
     incoming interface floor(u/2) and outgoing interface u mod 2048 (11 letters each);
     interfaceRecord maps an interface index to its four masses. *)
  nodeQ = Function[{s, q, r, interfaceRecord, u},
    qBlock[s, q, r, incomingRecord[interfaceRecord[Quotient[u, 2]], OddQ[Quotient[u, 2]]],
      interfaceRecord[Mod[u, 2048]]]];
  <|"EmbeddingQ" -> embeddingQ, "EmbeddingR" -> embeddingR,
    "Q" -> qBlock, "R" -> rBlock,
    "Tile" -> Function[{s, q, r, incoming, outgoing},
      Expand[embeddingQ . qBlock[s, q, r, incoming, outgoing] . Transpose[embeddingQ] +
        embeddingR . rBlock[s, r] . Transpose[embeddingR]]],
    "Incoming" -> incomingRecord,
    "NodeQ" -> nodeQ,
    "NodeTile" -> Function[{s, q, r, interfaceRecord, u},
      Expand[embeddingQ . nodeQ[s, q, r, interfaceRecord, u] . Transpose[embeddingQ] +
        embeddingR . rBlock[s, r] . Transpose[embeddingR]]]|>
]
