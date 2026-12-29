# Contributing

Questions, reports and fixes are welcome.

## Report a mistake

Open an issue with the "Wrong number or mistake" form. Say where it is (slide, function, document, or file and line of the proof), what you found and what you expected. If you ran something, add the code and the output of `$Version`.

## Ask a question

Open an issue with the "Question" form.

## Run the tests

You need Wolfram Language 15.0 or later. From the root of a clone:

```
wolframscript -f Scripts/BuildPaclet.wls
wolframscript -f Scripts/TestPaclet.wls
```

## Propose a change

1. Open an issue first if the change is large.
2. Keep one topic in one pull request.
3. Use built-in functions first. Add a function only for a task that no built-in function does ([comparison](docs/Wolfram.md)). Do not add a dependency on another paclet.
4. Public functions need a usage message, a clear message for wrong input and a test.
5. State no number that the code does not compute or a cited source does not give.
6. Run both programs above and say the result in the pull request.
7. Do not edit docs/Functions.md, docs/Guide.md, docs/MainResult.md, the pictures in docs or the pages in BlackBoxPhysics/Documentation. A program writes them. Change the sources in Scripts/Documentation or the usage messages of the package, and run `wolframscript -f Scripts/BuildDocumentation.wls`.
8. After a change in the folder Proof, renew the size and the SHA-256 of the file in Proof/FILES.tsv.

Contributions to code are under the MIT licence. Contributions to documents and slides are under CC BY 4.0.

## Conduct

Please follow the [code of conduct](CODE_OF_CONDUCT.md).
