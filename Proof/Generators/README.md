# Programs that write the number tables

The Lean proof does not rely on these programs. Lean checks every number in the tables itself.

## Tables of the Lean proof

Each program reads files in `certificates/` and writes literal tables. Run them in this folder:

```text
python -m pip install -r requirements.txt
python code/generate_root_numerics.py   --artifact-dir out
python code/generate_global_numerics.py --artifact-dir out
python code/generate_global_anchor.py   --artifact-dir out
python code/generate_global_policy.py   --artifact-dir out
```

| Program | Lean files | Input |
|---|---|---|
| `generate_root_numerics.py` | `RootNumerics` | `ddt_transfer_root_box.json` |
| `generate_global_numerics.py` | `GlobalNumericData`, `GlobalNumericChecks`, `GlobalNumericPart00` to `15` | `ddt_parametric_global_k12.json` |
| `generate_global_anchor.py` | `GlobalAnchorNumeric` | both JSON files |
| `generate_global_policy.py` | `GlobalPolicyData`, `GlobalPolicyChecks`, `GlobalPolicyPart00` to `15`, `GlobalPolicyTable00` to `07` | all three files |

A program compares its text with the file in `../Lean` and stops if they differ. With `--write-lean` it writes
that file instead. The output folder must be inside this repository.

`EpsilonCertificate12_rational_v3.pkl` is a Python pickle. A pickle can run code when it is loaded, so use only
the copy with the SHA-256 in `FILES.tsv`. The Lean files name the SHA-256 of their input files, so these three
files must not change. The JSON files describe their contents as conditional on further steps. The Lean proof
supplies these steps.

## Search for the bound

`gencert_sparse.py` and `gencert_margin.py` search for upper bounds of the gap per pentagon from windows of k
letters. They use floating point and the solver Clarabel:

```text
python code/gencert_sparse.py 10 3 out
```

The arguments are k, the number of rounds and an existing output folder. A run with k = 12 took about ten
minutes and 300 MB of memory for each solve. The certificate of the proof has k = 12. It was solved with a
margin of 1e-08 on the three windows of ddt (`psd_margin` in `gencert_margin.py`; the command line does not set
it) and then rounded to exact fractions. The programs for the rounding and for the centre of the transfer root
are not in this folder.

## State

After their last run the programs were changed in small points, such as folder names and messages. The changed
programs were not run; only their syntax was checked. `requirements.txt` gives the versions used for the
`gencert` programs. The version of sympy used for the root table was not recorded.

The tables in `../Lean` were checked with Lean 4.33.0. No person outside the project has reviewed the proof, and
reviews so far were made only by AI tools.

Author: Hubert Kołcz. Licence: MIT.
