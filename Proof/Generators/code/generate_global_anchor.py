"""Generate small exact anchor checks directly from the certified transfer center.

Only twelve interface coordinates and three apices enter the global replay.
The producer is an oracle; the generated Lean source repeats its integer checks.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
REPO = HERE.parent
sys.path.insert(0, str(HERE / "code"))
from generate_global_numerics import determinant, array, VARIABLE_Q

ROOT = HERE / "certificates/ddt_transfer_root_box.json"
GLOBAL = HERE / "certificates/ddt_parametric_global_k12.json"
SCALE = 10**12


def data():
    root = json.loads(ROOT.read_text(encoding="utf-8"))
    global_data = json.loads(GLOBAL.read_text(encoding="utf-8"))
    center = [F(v) for v in root["center"]]
    assert all(abs(v) <= 10 for v in center[:39])
    anchors = []
    for k in range(3):
        x = center[13*k:13*k+13]
        L = [[x[0], F(0)]] + [[x[2*i-1], x[2*i]] for i in range(1, 5)]
        Q = [[sum(L[i][t] * L[j][t] for t in range(2)) for j in range(5)] for i in range(5)]
        R = [[x[9+i] * x[9+j] for j in range(4)] for i in range(4)]
        values = [Q[2][2], Q[2][4], Q[3][3]+R[1][1], Q[3][4]+R[1][3], Q[4][4]+R[3][3]]
        row = [int(v * SCALE // 1) for v in values]
        assert all(abs(v - F(a, SCALE)) <= F(1, SCALE) for a, v in zip(row, values))
        anchors.append(row)
    assert 4209692600000 <= sum(row[4]-2 for row in anchors)
    assert sum(row[4]+2 for row in anchors) <= 4209692700000

    def word(n, size):
        return format(n, f"0{size}b").replace("0", "d").replace("1", "t")

    interfaces = [[*global_data["interfaces"][word(n, 11)]] for n in range(2048)]
    for n, phase in ((292, 1), (585, 2), (1170, 0)):
        interfaces[n] = anchors[phase][:4]
    for n in sorted(VARIABLE_Q):
        qf = global_data["q_free"][word(n, 12)]
        rf = global_data["r_free"][word(n, 12)]
        a, p, s, z = interfaces[n//2]
        out = interfaces[n%2048]
        direct = n//2%2 == 0
        Q = [[SCALE-(a if direct else s), qf[0], qf[1], 0, SCALE-(p if direct else z)],
             [qf[0], SCALE-(s if direct else a)-rf[0], 0, -rf[1], SCALE-(z if direct else p)-rf[3]],
             [qf[1], 0, out[0], qf[2], out[1]],
             [0, -rf[1], qf[2], out[2]-rf[4], out[3]-rf[6]],
             [SCALE-(p if direct else z), SCALE-(z if direct else p)-rf[3], out[1], out[3]-rf[6], qf[3]]]
        for i in range(5):
            Q[i][i] -= 100
        for k in range(1, 6):
            assert determinant([row[:k] for row in Q[:k]]) > 0, (n, k)
    return {"root_sha256": hashlib.sha256(ROOT.read_bytes()).hexdigest(),
            "global_sha256": hashlib.sha256(GLOBAL.read_bytes()).hexdigest(),
            "scope": "finite integer data only; real anchor containment proved separately",
            "denominator": SCALE, "anchors": anchors,
            "radius_numerator": 2, "safe_diagonal_subtraction": 100,
            "objective_lower_numerator": 4209692600000,
            "objective_upper_numerator": 4209692700000,
            "variable_q_nodes": sorted(VARIABLE_Q)}


def render(d):
    return f'''import STEMProofs.DDTResearch.RootNumerics
import STEMProofs.DDTResearch.GlobalNumericData
import Mathlib.Tactic.IntervalCases

/- Literal center arithmetic for 12 interface entries and 3 apices.
Root input SHA256: {d["root_sha256"]}
Global certificate SHA256: {d["global_sha256"]}
No real-root containment or full global theorem is asserted here.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalAnchorNumeric

def scale : Int := {SCALE}
def anchorIntegers : Array (Array Int) := {array(d["anchors"])}
def anchorInteger (k j : Nat) : Int := (anchorIntegers.getD k #[]).getD j 0
def tLower : Int := {d["objective_lower_numerator"]}
def tUpper : Int := {d["objective_upper_numerator"]}

def centerInteger (i : Nat) : Int := RootNumeric.centerNumerators.getD i 0
def qFactorInteger (k i j : Nat) : Int :=
  if i = 0 then (if j = 0 then centerInteger (13*k) else 0)
  else centerInteger (13*k+2*i+j-1)
def qGramInteger (k i j : Nat) : Int :=
  qFactorInteger k i 0 * qFactorInteger k j 0 + qFactorInteger k i 1 * qFactorInteger k j 1
def rGramInteger (k i j : Nat) : Int := centerInteger (13*k+9+i) * centerInteger (13*k+9+j)
def anchorNumerator (k j : Nat) : Int :=
  match j with
  | 0 => qGramInteger k 2 2
  | 1 => qGramInteger k 2 4
  | 2 => qGramInteger k 3 3 + rGramInteger k 1 1
  | 3 => qGramInteger k 3 4 + rGramInteger k 1 3
  | _ => qGramInteger k 4 4 + rGramInteger k 3 3

def centerBoundsOK : Bool := (List.range 39).all (fun i =>
  decide (RootNumeric.magnitude (centerInteger i) ≤ 10 * RootNumeric.denominator))
def anchorRowOK (k : Nat) : Bool := (List.range 5).all (fun j =>
  decide (RootNumeric.magnitude (anchorNumerator k j * scale -
    anchorInteger k j * RootNumeric.denominator^2) ≤ RootNumeric.denominator^2))
def objectiveBoundsOK : Bool :=
  decide (tLower ≤ anchorInteger 0 4 + anchorInteger 1 4 + anchorInteger 2 4 - 6 ∧
    anchorInteger 0 4 + anchorInteger 1 4 + anchorInteger 2 4 + 6 ≤ tUpper)

def interfaceInteger (node j : Nat) : Int :=
  if node = 292 then anchorInteger 1 j else
  if node = 585 then anchorInteger 2 j else
  if node = 1170 then anchorInteger 0 j else GlobalNumeric.interfaceEntry node j

def variableQUpper (node i j : Nat) : Int :=
  let direct := node / 2 % 2 = 0
  let incoming := node / 2
  let outgoing := node % 2048
  match i, j with
  | 0, 0 => scale - interfaceInteger incoming (if direct then 0 else 2)
  | 0, 1 => GlobalNumeric.qFreeEntry node 0
  | 0, 2 => GlobalNumeric.qFreeEntry node 1
  | 0, 4 => scale - interfaceInteger incoming (if direct then 1 else 3)
  | 1, 1 => scale - interfaceInteger incoming (if direct then 2 else 0) - GlobalNumeric.rFreeEntry node 0
  | 1, 3 => -GlobalNumeric.rFreeEntry node 1
  | 1, 4 => scale - interfaceInteger incoming (if direct then 3 else 1) - GlobalNumeric.rFreeEntry node 3
  | 2, 2 => interfaceInteger outgoing 0
  | 2, 3 => GlobalNumeric.qFreeEntry node 2
  | 2, 4 => interfaceInteger outgoing 1
  | 3, 3 => interfaceInteger outgoing 2 - GlobalNumeric.rFreeEntry node 4
  | 3, 4 => interfaceInteger outgoing 3 - GlobalNumeric.rFreeEntry node 6
  | 4, 4 => GlobalNumeric.qFreeEntry node 3
  | _, _ => 0

def variableQEntry (node i j : Nat) : Int := variableQUpper node (min i j) (max i j)
def safeQEntry (node i j : Nat) : Int := variableQEntry node i j - if i = j then 100 else 0
def safeQOK (node : Nat) : Bool := GlobalNumeric.minorsOK (safeQEntry node) 5

theorem center_bounds_certificate : centerBoundsOK = true := by decide +kernel
theorem anchor_row_certificate_0 : anchorRowOK 0 = true := by decide +kernel
theorem anchor_row_certificate_1 : anchorRowOK 1 = true := by decide +kernel
theorem anchor_row_certificate_2 : anchorRowOK 2 = true := by decide +kernel
theorem objective_bounds_certificate : objectiveBoundsOK = true := by decide +kernel

theorem anchor_row_certificate (k : Nat) (hk : k < 3) : anchorRowOK k = true := by
  interval_cases k
  · exact anchor_row_certificate_0
  · exact anchor_row_certificate_1
  · exact anchor_row_certificate_2

''' + "\n".join(f"theorem safe_q_certificate_{n} : safeQOK {n} = true := by decide +kernel" for n in d["variable_q_nodes"]) + '''

#print axioms center_bounds_certificate
#print axioms anchor_row_certificate
#print axioms objective_bounds_certificate
#print axioms safe_q_certificate_3218

end DDT.GlobalAnchorNumeric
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
    body = render(d)
    output.mkdir(parents=True, exist_ok=True)
    (output / "global_anchor_data.json").write_text(json.dumps(d, indent=2) + "\n", encoding="utf-8")
    (output / "GlobalAnchorNumeric.lean").write_text(body, encoding="utf-8", newline="\n")
    lean_file = REPO / "Lean/STEMProofs/DDTResearch/GlobalAnchorNumeric.lean"
    from lean_header import header
    if args.write_lean:
        lean_file.write_text(header(lean_file.name) + body, encoding="utf-8", newline="\n")
    elif lean_file.read_text(encoding="utf-8") != header(lean_file.name) + body:
        raise ValueError("The Lean file differs from the generated text")
    print("DDT GLOBAL ANCHOR INTEGER DATA GENERATED; finite scope only")


if __name__ == "__main__":
    main()
