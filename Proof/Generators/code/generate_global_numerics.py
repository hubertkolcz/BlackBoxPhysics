"""Produce the literal rational part of the k=12 certificate for Lean replay.

The producer is not a proof. Generated checks use kernel reduction of integer
determinants, and the source certificate hash is retained in every artifact.
The six anchor-dependent Q blocks and three cycle pairs are excluded explicitly.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
REPO = HERE.parent
INPUT = HERE / "certificates/ddt_parametric_global_k12.json"
CYCLE = {585, 1170, 2340}
VARIABLE_Q = {292, 584, 1171, 2341, 2633, 3218}


def determinant(matrix):
    """Fraction-free elimination; a consistency check inside this program."""
    a = [list(row) for row in matrix]
    previous = 1
    for k in range(len(a) - 1):
        pivot = a[k][k]
        assert pivot != 0
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                value = a[i][j] * pivot - a[i][k] * a[k][j]
                assert value % previous == 0
                a[i][j] = value // previous
        previous = pivot
    return a[-1][-1]


def matrices(d, node):
    D = d["denominator"]
    qf, rf = d["q_free"][node], d["r_free"][node]
    prefix, suffix = d["interfaces"][node // 2], d["interfaces"][node % 2048]
    a, p, s, z = prefix
    direct = node // 2 % 2 == 0
    r = [[rf[0], rf[1], rf[2], rf[3]],
         [rf[1], rf[4], rf[5], rf[6]],
         [rf[2], rf[5], D, D],
         [rf[3], rf[6], D, rf[7]]]
    q = [[D - (a if direct else s), qf[0], qf[1], 0, D - (p if direct else z)],
         [qf[0], D - (s if direct else a) - rf[0], 0, -rf[1], D - (z if direct else p) - rf[3]],
         [qf[1], 0, suffix[0], qf[2], suffix[1]],
         [0, -rf[1], qf[2], suffix[2] - rf[4], suffix[3] - rf[6]],
         [D - (p if direct else z), D - (z if direct else p) - rf[3], suffix[1], suffix[3] - rf[6], qf[3]]]
    return q, r


def data():
    source = json.loads(INPUT.read_text(encoding="utf-8"))
    assert source["k"] == 12 and source["denominator"] == 10**12
    words = ["".join(w) for w in itertools.product("dt", repeat=12)]
    interfaces = ["".join(w) for w in itertools.product("dt", repeat=11)]
    assert set(source["q_free"]) == set(source["r_free"]) == set(words)
    assert set(source["interfaces"]) == set(interfaces)
    d = {"source_sha256": hashlib.sha256(INPUT.read_bytes()).hexdigest(),
         "scope": "8180 constant off-cycle matrices only; no global-optimality claim",
         "denominator": source["denominator"],
         "q_free": [source["q_free"][w] for w in words],
         "r_free": [source["r_free"][w] for w in words],
         "interfaces": [source["interfaces"][w] for w in interfaces]}
    assert all(len(row) == size for key, size in (("q_free", 4), ("r_free", 8), ("interfaces", 4)) for row in d[key])
    checks = 0
    for node in range(4096):
        if node in CYCLE:
            continue
        q, r = matrices(d, node)
        for M in ([r] if node in VARIABLE_Q else [q, r]):
            for k in range(1, len(M) + 1):
                assert determinant([row[:k] for row in M[:k]]) > 0, (node, len(M), k)
            checks += 1
    assert checks == 8180
    return d


def array(values):
    return "#[" + ", ".join(array(v) if isinstance(v, list) else str(v) for v in values) + "]"


def render_data(d):
    def chunks(rows):
        return [rows[i:i+64] for i in range(0, len(rows), 64)]

    return f'''import STEMProofs.DDTResearch.ExactDeterminant
import Mathlib.Data.List.Range

/- Generated literal integer data, not a positivity or global theorem.
Input SHA256: {d["source_sha256"]}
Node encoding is lexicographic d=0,t=1. All entries have denominator 10^12.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

def denominator : Int := {d["denominator"]}
def qFree : Array (Array (Array Int)) :=
  {array(chunks(d["q_free"]))}
def rFree : Array (Array (Array Int)) :=
  {array(chunks(d["r_free"]))}
def interfaces : Array (Array (Array Int)) :=
  {array(chunks(d["interfaces"]))}

def qFreeEntry (node j : Nat) : Int := ((qFree.getD (node / 64) #[]).getD (node % 64) #[]).getD j 0
def rFreeEntry (node j : Nat) : Int := ((rFree.getD (node / 64) #[]).getD (node % 64) #[]).getD j 0
def interfaceEntry (node j : Nat) : Int := ((interfaces.getD (node / 64) #[]).getD (node % 64) #[]).getD j 0

def cycleNode (node : Nat) : Bool := decide (node = 585 ∨ node = 1170 ∨ node = 2340)
def variableQNode (node : Nat) : Bool :=
  decide (node = 292 ∨ node = 584 ∨ node = 1171 ∨ node = 2341 ∨ node = 2633 ∨ node = 3218)

def rUpper (node i j : Nat) : Int :=
  match i, j with
  | 0, 0 => rFreeEntry node 0
  | 0, 1 => rFreeEntry node 1
  | 0, 2 => rFreeEntry node 2
  | 0, 3 => rFreeEntry node 3
  | 1, 1 => rFreeEntry node 4
  | 1, 2 => rFreeEntry node 5
  | 1, 3 => rFreeEntry node 6
  | 2, 2 => denominator
  | 2, 3 => denominator
  | 3, 3 => rFreeEntry node 7
  | _, _ => 0

def qUpper (node i j : Nat) : Int :=
  let direct := node / 2 % 2 = 0
  let incoming := node / 2
  let outgoing := node % 2048
  match i, j with
  | 0, 0 => denominator - interfaceEntry incoming (if direct then 0 else 2)
  | 0, 1 => qFreeEntry node 0
  | 0, 2 => qFreeEntry node 1
  | 0, 4 => denominator - interfaceEntry incoming (if direct then 1 else 3)
  | 1, 1 => denominator - interfaceEntry incoming (if direct then 2 else 0) - rFreeEntry node 0
  | 1, 3 => -rFreeEntry node 1
  | 1, 4 => denominator - interfaceEntry incoming (if direct then 3 else 1) - rFreeEntry node 3
  | 2, 2 => interfaceEntry outgoing 0
  | 2, 3 => qFreeEntry node 2
  | 2, 4 => interfaceEntry outgoing 1
  | 3, 3 => interfaceEntry outgoing 2 - rFreeEntry node 4
  | 3, 4 => interfaceEntry outgoing 3 - rFreeEntry node 6
  | 4, 4 => qFreeEntry node 3
  | _, _ => 0

def qEntry (node i j : Nat) : Int := qUpper node (min i j) (max i j)
def rEntry (node i j : Nat) : Int := rUpper node (min i j) (max i j)
def qMatrix (node : Nat) : Matrix (Fin 5) (Fin 5) Int := fun i j => qEntry node i j
def rMatrix (node : Nat) : Matrix (Fin 4) (Fin 4) Int := fun i j => rEntry node i j

def minor (entry : Nat → Nat → Int) (k : Nat) : Int :=
  recursiveDet k (fun i j => entry i.val j.val)
def minorsOK (entry : Nat → Nat → Int) (size : Nat) : Bool :=
  (List.range size).all (fun k => decide (0 < minor entry (k+1)))
def rowOK (node : Nat) : Bool :=
  if cycleNode node then true else
    minorsOK (rEntry node) 4 && (if variableQNode node then true else minorsOK (qEntry node) 5)
def chunkOK (chunk : Nat) : Bool :=
  (List.range 32).all (fun j => rowOK (32 * chunk + j))

end DDT.GlobalNumeric
'''


def render_shard(d, shard):
    proofs = "\n".join(f"theorem chunk_certificate_{i} : chunkOK {i} = true := by decide +kernel" for i in range(8*shard, 8*shard+8))
    return f'''import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes {256*shard} through {256*shard+255}.
Input SHA256: {d["source_sha256"]}
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

{proofs}

#print axioms chunk_certificate_{8*shard+7}

end DDT.GlobalNumeric
'''


def render_checks(d):
    imports = "\n".join(f"import STEMProofs.DDTResearch.GlobalNumericPart{i:02d}" for i in range(16))
    cases = "\n".join(f"  · exact chunk_certificate_{i}" for i in range(128))
    return f'''{imports}
import Mathlib.Tactic.IntervalCases

/- Exact leading-minor checks for the 8180 constant off-cycle blocks only.
Input SHA256: {d["source_sha256"]}
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate (chunk : Nat) (hc : chunk < 128) : chunkOK chunk = true := by
  interval_cases chunk
{cases}

theorem row_certificate (node : Nat) (hn : node < 4096) : rowOK node = true := by
  have hc := chunk_certificate (node / 32) (by omega)
  have hj := (List.all_eq_true.mp hc) (node % 32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 32 * (node / 32) + node % 32 = node := by omega
  simpa only [he] using hj

#print axioms row_certificate

end DDT.GlobalNumeric
'''


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--artifact-dir", required=True, type=Path)
    parser.add_argument("--write-lean", action="store_true")
    args = parser.parse_args()
    output = args.artifact_dir.resolve()
    if not output.is_relative_to(REPO.resolve()):
        raise ValueError("The output folder must be inside this repository")
    d = data()
    output.mkdir(parents=True, exist_ok=True)
    (output / "global_numeric_data.json").write_text(json.dumps(d, indent=2) + "\n", encoding="utf-8")
    from lean_header import header
    sources = [("GlobalNumericData.lean", render_data(d)), ("GlobalNumericChecks.lean", render_checks(d))]
    sources += [(f"GlobalNumericPart{i:02d}.lean", render_shard(d, i)) for i in range(16)]
    for name, body in sources:
        (output / name).write_text(body, encoding="utf-8", newline="\n")
        lean_file = REPO / "Lean/STEMProofs/DDTResearch" / name
        if args.write_lean:
            lean_file.write_text(header(name) + body, encoding="utf-8", newline="\n")
        elif lean_file.read_text(encoding="utf-8") != header(name) + body:
            raise ValueError(f"The Lean file differs from the generated text: {name}")
    print("DDT GLOBAL INTEGER DATA GENERATED; 8180 constant-block scope only")


if __name__ == "__main__":
    main()
