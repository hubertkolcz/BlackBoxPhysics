# Essay

**Evaluating Black-Box Physics Through Optical Emulation**, Hubert Kołcz, Wolfram Summer Research Institute 2026.

- Published at Wolfram Community: https://community.wolfram.com/groups/-/m/t/3763738
- Here: [EvaluatingBlackBoxPhysics.nb](EvaluatingBlackBoxPhysics.nb), the published notebook without the banner of the site, cell times and window position.
- To read without Wolfram software: [EvaluatingBlackBoxPhysics.pdf](EvaluatingBlackBoxPhysics.pdf), a PDF made from this notebook. The two interactive figures are still pictures there, and closed sections with code stay closed.

**Terms.** Copyright of the author. Wolfram Community may redistribute it under CC BY-SA 4.0. The licences of this repository do not apply to the essay.

## Since the essay

- The essay leaves open whether repeated `ddt` joins are the best for long rings. The talk states that in long rings no order of direct and twist joins keeps more quantum advantage per pentagon than repeated `ddt`. This is the author's own proof, checked with Lean 4.33.0. There is no outside review yet; so far only AI tools have reviewed it. The proof is in the folder [Proof](../Proof/README.md).
- The talk adds the question of a classical copy of one ring of nine when the receiver is turned.
- The essay names the older repository [BlackBox](https://github.com/hubertkolcz/BlackBox) for its computations. This repository is made for the talk.

## Known corrections

The notebook is kept as published. Read it with these corrections.

1. "Graph states": the structures built in the essay are exclusivity graphs, not graph states.
2. Experiment of Lapkiewicz et al.: the distance of about 150 standard deviations is counted from the ideal bound -3. The experiment compares its value with the bound of an extended inequality, -3.081(2), a violation by more than 120 standard deviations.
3. Gates for the two joins: `Rdirect` rotates about the x axis, but the five pentagon directions lie on a cone around the z axis, so the gate does not map the pentagon onto itself. The rotation must be about the z axis, and `Rtwisted` must be `DiagonalMatrix[{1, -1, 1}] . Rdirect`.
4. Ring of direct joins: the cell `directORCheck` checks only the inner cycle of the ring, not all 4N pairs of exclusive events.
5. Bar chart for the cycles C3, C5 and C7: the exclusivity bound of C3 is 1, not 3/2, because its three events form one clique.
