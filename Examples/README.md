# Examples

Four short notebooks. Start with the first one. All outputs are stored, so you can read them without running anything.

**GitHub does not show notebooks.** Download the file and open it in Wolfram, or in the free [Wolfram Player](https://www.wolfram.com/player/). The Player shows the text, the code and the stored outputs.

| Notebook | What you learn | Functions of the package |
|---|---|---|
| [OnePentagon.nb](OnePentagon.nb) | One test with five events: the limits 2 and √5, five directions of light, three beam splitters for one setting, and noise. | `ExclusivityBounds`, `QutritRealization` |
| [JoinARing.nb](JoinARing.nb) | Pentagons joined by the letters `d` and `t`: a ring of nine, its limits, and the gap per pentagon in long rings. | `PentagonRingGraph`, `ExclusivityBounds`, `QutritRealization`, `GluingAdvantage` |
| [CopyLightWithSymbols.nb](CopyLightWithSymbols.nb) | A sender with a few symbols in place of light: a copy with two symbols, and a table that needs three. | `PrepareMeasureBehavior`, `ClassicalSimulationCertificateQ`, `SmallestAlphabet` |
| [FindTheSmallestAlphabet.nb](FindTheSmallestAlphabet.nb) | The search for the least number of symbols, for a part of the ring of nine, and the proof that fewer are not enough. | `PrepareMeasureBehavior`, `SmallestAlphabet`, `ClassicalSimulationCertificateQ`, `ClassicalSimulationBounds` |

Everything else in the notebooks is plain Wolfram Language, for example `CycleGraph` for the pentagon, `EulerAngles` for the beam splitters, `RandomVariate` for a simulated run and `CanonicalGraph` to find words that glue the same ring. Each notebook says where a step needs the package. The page [What Wolfram already has, and what this package adds](../docs/Wolfram.md) compares both.

To run a notebook you need Wolfram Language 15.0 or later. [Install the package](../README.md#install), or open the notebook in a clone of this repository: its first input finds the package there. Each notebook ends with one thing to try.
