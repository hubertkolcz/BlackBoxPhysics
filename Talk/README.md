# Slides

[Slides.pdf](Slides.pdf) holds the slides of the talk **Evaluating Black-Box Physics Through Optical Emulation** by Hubert Kołcz. The text of the slides can be searched. A slide with a call in the third column has numbers that you can calculate again: load the package with ``Needs["HubertKolcz`BlackBoxPhysics`RuleLab`"]`` and type the call. Some slides use programs that belong to the talk only. They are in the folder [RuleLab/Programs](../BlackBoxPhysics/RuleLab/Programs), and the call loads them for you. A dash means that there is nothing to calculate. Slides 57 to 62 show the finite tables of the [proof](../Proof/README.md); the step from the tables to every length is in Lean, not in these calls. Slides 63, 64, 68 and 83 speak of every order of joins. Their calls give numbers, for example the value g or the 297 patterns searched. They do not prove the statement; the proof is in Lean. Some slides name pages above 83. These are extra pictures for questions, and they are not in this file. Everything is calculated or simulated. The measured rates on slides 29 and 30 come from a published experiment of others.

| Slide | Title | Calculate again | Published sources |
|---|---|---|---|
| | **I. One pentagon** | | |
| 1 | Evaluating Black-Box Physics Through Optical Emulation | - | MathWorld: [Graph Vertex](https://mathworld.wolfram.com/GraphVertex.html), [Graph Edge](https://mathworld.wolfram.com/GraphEdge.html) |
| 2 | One reply fits both boxes | - | |
| 3 | A coin shows an answer that was already there | - | Grangier1986 |
| 4 | A fixed list keeps its answer with either partner | - | |
| 5 | One box instead of two distant stations | - | Bell1964, KochenSpecker1967 |
| 6 | One detector click answers both questions | - | Lapkiewicz2011 |
| 7 | Two rules on 31 directions | `RuleLab[7]` | KochenSpecker1967, Peres2002 |
| 8 | No fixed list obeys both rules | `RuleLab[8]` | Peres2002 |
| 9 | Five of the directions form a pentagon | `RuleLab[9]` | Peres2002 |
| 10 | Each edge joins two compatible questions | - | Klyachko2008 |
| 11 | Neighbours cannot both give “yes” in this model | - | Cabello2014 |
| 12 | An edge now joins events that exclude each other | `RuleLab[12]` | Cabello2014 |
| 13 | A fixed list writes its yes marks in advance | - | Klyachko2008, Cabello2014 |
| 14 | A fixed list can mark at most two events | `RuleLab[14]` | Klyachko2008, Cabello2014 |
| 15 | Mixing the lists cannot raise that limit | `RuleLab[15]` | Klyachko2008, Cabello2014 |
| 16 | The five edges alone allow 5/2 | `RuleLab[16]` | Cabello2014, Cabello2013Simple |
| 17 | Quantum theory has room above the list limit | `RuleLab[17]` | Lovasz1979, Cabello2014 |
| 18 | A gap needs at least five vertices | `RuleLab[18]` | Cabello2013Exclusivity, Cabello2014 |
| | **II. One photon** | | |
| 19 | Three path amplitudes make one arrow | - | Lapkiewicz2011, Um2013, Jerger2016, Genzini2026 |
| 20 | The squared projection is the chance of “yes” | `RuleLab[20]` | Klyachko2008 |
| 21 | A right angle rules out a double “yes” | `RuleLab[21]` | Klyachko2008 |
| 22 | Pentagon neighbours sit 144° apart around the axis | `RuleLab[22]` | Lovasz1979, Klyachko2008 |
| 23 | One height puts neighbours at a right angle | `RuleLab[23]` | Lovasz1979, Klyachko2008 |
| 24 | The height stays while the view turns | `RuleLab[24]` | Lovasz1979, Klyachko2008 |
| 25 | Light on three paths reaches √5 | `RuleLab[25]` | Lovasz1979, Klyachko2008 |
| 26 | Noise pulls each “yes” chance towards 1/3 | `RuleLab[26]` | |
| 27 | A beam splitter combines two paths | `RuleLab[27]` | Reck1994 |
| 28 | Three beam splitters make one setting | `RuleLab[28]` | Reck1994, Lapkiewicz2011 |
| 29 | The same event can move to another detector | `RuleLab[29]` | Lapkiewicz2011 |
| 30 | The measured rates add up to more than a list allows | `RuleLab[30]` | Lapkiewicz2011, Kujala2015 |
| 31 | Two simulations give two different scores | `RuleLab[31]` | Maring2024, Kujala2015 |
| 32 | The program with the table scores higher | `RuleLab[32]` | Maring2024, Kujala2015 |
| 33 | Program B draws a reply for the chosen pair | `RuleLab[33]` | Thompson2015, Klyachko2008 |
| | **III. Joining pentagons** | | |
| 34 | Along an edge, two pentagons become one test | `RuleLab[34]` | |
| 35 | A shared event gets a third partner | `RuleLab[35]` | |
| 36 | Joining the two ends makes the chain a ring | `RuleLab[36]` | |
| 37 | Closing this chain creates a gap | `RuleLab[37]` | |
| 38 | The free tip tells two joins apart | - | Tosic1992 |
| 39 | Two ways to join: direct or twist | - | Tosic1992 |
| 40 | The gap, not the quantum limit, ranks the rings | `RuleLab[40]` | Cabello2014 |
| 41 | Nine pentagons use 36 settings | `RuleLab[41]` | |
| 42 | One letter chooses two settings | `RuleLab[42]` | |
| 43 | Three rings of nine, each with 36 settings | `RuleLab[43]` | |
| 44 | Of these three rings, ddt gives the largest gap | `RuleLab[44]` | |
| 45 | Gap per pentagon: one scale for all rings | `RuleLab[45]` | |
| 46 | Five twists keep more per pentagon than ddt | `RuleLab[46]` | |
| 47 | A pentagon in a long ddt ring keeps about 30% of its gap | `RuleLab[47]` | |
| 48 | ddt leads the 297 patterns searched | `RuleLab[48]` | |
| | **IV. What repeated ddt keeps** | | |
| 49 | Long ddt rings keep a gap of g per pentagon | `RuleLab[49]` | |
| 50 | Each ddt block adds nine events | `RuleLab[50]` | |
| 51 | Four marks fit on every ddt block | `RuleLab[51]` | |
| 52 | A list averages at most four marks per block | `RuleLab[52]` | |
| 53 | In long rings any order allows 4/3 marks per pentagon | `RuleLab[53]` | |
| 54 | Three ddt pentagons keep at most one pentagon’s gap | `RuleLab[54]` | Cabello2014 |
| 55 | Two bounds give the value of g | `RuleLab[55]` | |
| | **V. Every order of joins** | | |
| 56 | One building rule covers every order of joins | `RuleLab[56]` | |
| 57 | A short record of the last joins is enough | `RuleLab[57]` | |
| 58 | Two corner cells add up to the number for light | `RuleLab[58]` | |
| 59 | A low second step balances a high first step | `RuleLab[59]` | |
| 60 | The middle terms cancel along the chain | `RuleLab[60]` | |
| 61 | Every case obeys the rule, and repeated ddt meets it exactly | `RuleLab[61]` | |
| 62 | Closing the ring adds at most 6 to the gap | `RuleLab[62]` | |
| 63 | The main result: ddt is optimal in long rings | `RuleLab[63]` | |
| 64 | The ceiling holds for every order of joins | `RuleLab[64]` | |
| 65 | With nine pentagons another order wins | `RuleLab[65]` | |
| 66 | Closing once lets a list mark one more event | `RuleLab[66]` | |
| 67 | Of two rings of eighteen, repeated ddt keeps more | `RuleLab[67]` | |
| 68 | In the limit, no order tolerates more noise than ddt | `RuleLab[68]` | |
| | **VI. Copying one ddt ring** | | |
| 69 | A second, smaller question: copying one ring of nine | `RuleLab[69]` | |
| 70 | On one edge, light gives three chances | `RuleLab[70]` | |
| 71 | After a 120° turn the directions match again | `RuleLab[71]` | |
| 72 | One symbol takes the place of the photon | `RuleLab[72]` | |
| 73 | Only the receiver knows the measurement setting | - | Gallego2010, Schlosser2026 |
| 74 | A receiver turn about ψ changes the table, not the gap | `RuleLab[74]` | |
| 75 | A copy must match 1,080 chances | `RuleLab[75]` | |
| 76 | At 60°, four symbols copy all ten rows | `RuleLab[76]` | |
| 77 | As the receiver turns, the v6 and v24 chances move apart | `RuleLab[77]` | |
| 78 | A penalty test: each listed click costs one point | `RuleLab[78]` | |
| 79 | Every pair of the six states clashes somewhere | `RuleLab[79]` | |
| 80 | No four-symbol code fits all six rows at 30° | `RuleLab[80]` | |
| 81 | A fifth symbol restores the v24 row at 30° | `RuleLab[81]` | |
| 82 | For ten states: 4 symbols at 60° and 5 at 30° | `RuleLab[82]` | Schlosser2026 |
| 83 | In long rings no order keeps more than repeated ddt | `RuleLab[83]` | |

## Published sources

The names in the last column are the keys of [references.bib](../references.bib).

| Key | Work |
|---|---|
| Bell1964 | [doi:10.1103/PhysicsPhysiqueFizika.1.195](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195) |
| Cabello2013Exclusivity | [doi:10.1103/PhysRevA.88.032104](https://doi.org/10.1103/PhysRevA.88.032104) |
| Cabello2013Simple | [doi:10.1103/PhysRevLett.110.060402](https://doi.org/10.1103/PhysRevLett.110.060402) |
| Cabello2014 | [doi:10.1103/PhysRevLett.112.040401](https://doi.org/10.1103/PhysRevLett.112.040401) |
| Gallego2010 | [doi:10.1103/PhysRevLett.105.230501](https://doi.org/10.1103/PhysRevLett.105.230501) |
| Genzini2026 | [doi:10.1103/62lv-gmsz](https://doi.org/10.1103/62lv-gmsz). Slide 19 still calls it a preprint. |
| Grangier1986 | [doi:10.1209/0295-5075/1/4/004](https://doi.org/10.1209/0295-5075/1/4/004) |
| Jerger2016 | [doi:10.1038/ncomms12930](https://doi.org/10.1038/ncomms12930) |
| Klyachko2008 | [doi:10.1103/PhysRevLett.101.020403](https://doi.org/10.1103/PhysRevLett.101.020403). The slides call this test KCBS. |
| KochenSpecker1967 | [doi:10.1512/iumj.1968.17.17004](https://doi.org/10.1512/iumj.1968.17.17004) |
| Kujala2015 | [doi:10.1103/PhysRevLett.115.150401](https://doi.org/10.1103/PhysRevLett.115.150401) |
| Lapkiewicz2011 | [doi:10.1038/nature10119](https://doi.org/10.1038/nature10119) |
| Lovasz1979 | [doi:10.1109/TIT.1979.1055985](https://doi.org/10.1109/TIT.1979.1055985) |
| Maring2024 | [doi:10.1038/s41566-024-01403-4](https://doi.org/10.1038/s41566-024-01403-4) |
| Peres2002 | [doi:10.1007/0-306-47120-5](https://doi.org/10.1007/0-306-47120-5). The book gives the 31 directions of Conway and Kochen. |
| Reck1994 | [doi:10.1103/PhysRevLett.73.58](https://doi.org/10.1103/PhysRevLett.73.58) |
| Schlosser2026 | [arXiv:2603.01255](https://arxiv.org/abs/2603.01255) |
| Thompson2015 | [arXiv:1506.05493](https://arxiv.org/abs/1506.05493) |
| Tosic1992 | R. Tošić and I. Stojmenović, *Fibonacci Quarterly* 30 (4), 1992, pages 315 to 321 |
| Um2013 | [doi:10.1038/srep01627](https://doi.org/10.1038/srep01627) |

The slides and this table are under [CC BY 4.0](LICENSE).
