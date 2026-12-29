"""Exact policy and scalar replay data for every edge of the k=12 memory graph.

Reads the files in certificates/. Lean checks every generated assertion itself.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pickle
from fractions import Fraction as F
from pathlib import Path

from generate_global_anchor import data as anchor_data
from generate_global_numerics import array

HERE = Path(__file__).resolve().parents[1]
REPO = HERE.parent
GLOBAL = HERE / "certificates/ddt_parametric_global_k12.json"
SOURCE = HERE / "certificates/EpsilonCertificate12_rational_v3.pkl"
D = 10**18
S = 10**12
CYCLE = {(585, 0), (1170, 0), (2340, 1)}
PHASE = {585: 2, 1170: 0, 2340: 1}


def choices(letter, state, target):
    su, sv = [(0, 0), (1, 0), (0, 1)][state]
    options = []
    for a, b, x in itertools.product(range(2), repeat=3):
        if su*a or a*b or b*x or x*sv:
            continue
        out = (a, b) if letter == "d" else (b, a)
        if out == [(0, 0), (1, 0), (0, 1)][target]:
            options.append((a+b+x, a+2*b+4*x))
    assert options
    return max(options)


def data():
    g = json.loads(GLOBAL.read_text(encoding="utf-8"))
    source_hash = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    assert source_hash == g["source_sha256"]
    with SOURCE.open("rb") as stream:
        c = pickle.load(stream)
    words = ["".join(w) for w in itertools.product("dt", repeat=12)]
    indices = {w: n for n, w in enumerate(words)}
    phi = [[int(c["Phi"][s, w] * D) for s in range(3)] for w in words]
    assert all(F(phi[n][s], D) == c["Phi"][s, w] for n, w in enumerate(words) for s in range(3))
    codes, rates = [], []
    for n, u in enumerate(words):
        row, rr = [], []
        for b, letter in enumerate("dt"):
            v = u[1:] + letter
            assert indices[v] == (2*n+b)%4096
            values = []
            for s in range(3):
                target = c["strategy"][s, (u, v)]
                gain, code = choices(u[-1], s, target)
                row.append(code)
                values.append(gain*D + phi[indices[v]][target] - phi[n][s])
            rr.append(min(values))
        codes.append(row)
        rates.append(rr)
    assert rates[585][0] + rates[1170][0] + rates[2340][1] == 4*D
    potential = [g["potential"][w] * (D//S) for w in words]
    apex = [(g["q_free"][w][3] + g["r_free"][w][7]) * (D//S) for w in words]
    anchor = anchor_data()
    lower = [S, anchor["objective_lower_numerator"]] + [r[4]-2 for r in anchor["anchors"]]
    upper = [S, anchor["objective_upper_numerator"]] + [r[4]+2 for r in anchor["anchors"]]

    def scalar(v):
        return [v, 0, 0, 0, 0]

    def affineVariable(i):
        return [D*int(j == i) for j in range(5)]

    def add(*terms):
        return [sum(scale * a[j] for scale, a in terms) for j in range(5)]

    def apex3(n):
        return add((3, affineVariable(PHASE[n]+2))) if n in PHASE else scalar(3*apex[n])

    def psi3(n):
        if n == 585:
            return scalar(0)
        if n == 1170:
            return add((1, scalar(3*rates[585][0]-4*D)), (1, affineVariable(1)), (-3, affineVariable(2)))
        if n == 2340:
            return add((1, scalar(3*(rates[585][0]+rates[1170][0])-8*D)),
                       (2, affineVariable(1)), (-3, affineVariable(2)), (-3, affineVariable(3)))
        return scalar(3*potential[n])

    worst = None
    for n in range(4096):
        for b in range(2):
            v = (2*n+b)%4096
            e = add((1, apex3(v)), (1, psi3(v)), (-1, psi3(n)),
                    (-1, scalar(3*rates[n][b])), (-1, affineVariable(1)), (1, scalar(4*D)))
            if (n, b) in CYCLE:
                expected = [0]*5 if n != 2340 else [0, -3*D, 3*D, 3*D, 3*D]
                assert e == expected, (n, b, e)
            else:
                value = sum(coefficient * (upper[j] if coefficient >= 0 else lower[j])
                            for j, coefficient in enumerate(e))
                assert 200000*value + 3*D*S <= 0, (n, b, float(F(value, 3*D*S)))
                slack = F(value, 3*D*S) + F(1, 200000)
                worst = slack if worst is None else max(worst, slack)
    return {"source_sha256": source_hash, "global_sha256": hashlib.sha256(GLOBAL.read_bytes()).hexdigest(),
            "root_sha256": anchor["root_sha256"], "scope": "finite policy/interval data; no real-anchor or global proof claim",
            "phi": phi, "codes": codes, "rates": rates, "potential": potential,
            "parameter_lower": lower, "parameter_upper": upper,
            "exact_policy_choices": 24576, "offcycle_inequalities": 8189,
            "worst_offcycle_upper_after_loss": str(worst)}


def render_data(d):
    imports = "\n".join(f"import STEMProofs.DDTResearch.GlobalPolicyTable{i:02d}" for i in range(8))
    return f'''{imports}
import STEMProofs.DDTResearch.GlobalNumericData
import STEMProofs.DDTResearch.AlphaDDT

/- Literal policy and potential data.
Underlying certificate SHA256: {d["source_sha256"]}
Global certificate SHA256: {d["global_sha256"]}
Transfer root data SHA256: {d["root_sha256"]}
Finite arithmetic only; the real interpretation is separate.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalPolicyNumeric

def denominator : Int := {D}
def parameterScale : Int := {S}
def phiData : Array (Array (Array Int)) := phiDataLeft ++ phiDataRight
def moveData : Array (Array (Array Nat)) := moveDataLeft ++ moveDataRight
def rateData : Array (Array (Array Int)) := rateDataLeft ++ rateDataRight
def potentialData : Array (Array Int) := potentialDataLeft ++ potentialDataRight
def parameterLower : Array Int := {array(d["parameter_lower"])}
def parameterUpper : Array Int := {array(d["parameter_upper"])}

def phiInteger (node state : Nat) : Int := ((phiData.getD (node/64) #[]).getD (node%64) #[]).getD state 0
def moveCode (node letter state : Nat) : Nat := ((moveData.getD (node/64) #[]).getD (node%64) #[]).getD (3*letter+state) 0
def rateInteger (node letter : Nat) : Int := ((rateData.getD (node/64) #[]).getD (node%64) #[]).getD letter 0
def potentialInteger (node : Nat) : Int := (potentialData.getD (node/64) #[]).getD (node%64) 0
def apexInteger (node : Nat) : Int :=
  (GlobalNumeric.qFreeEntry node 3 + GlobalNumeric.rFreeEntry node 7) * 1000000

def nextNode (node letter : Nat) : Nat := (2*node+letter)%4096
def nodeLetter (node : Nat) : Alpha.Letter := if node%2 = 0 then .d else .t
def moveA (node letter state : Nat) : Bool := decide (moveCode node letter state % 2 = 1)
def moveB (node letter state : Nat) : Bool := decide (moveCode node letter state / 2 % 2 = 1)
def moveX (node letter state : Nat) : Bool := decide (moveCode node letter state / 4 % 2 = 1)
def moveTarget (node letter state : Nat) : Fin 3 :=
  Alpha.output (nodeLetter node) (moveA node letter state) (moveB node letter state)
def moveGain (node letter state : Nat) : Int :=
  Alpha.gain (moveA node letter state) (moveB node letter state) (moveX node letter state)

def choiceOK (node letter : Nat) (state : Fin 3) : Bool :=
  Alpha.allowed state (moveA node letter state.val) (moveB node letter state.val) (moveX node letter state.val) &&
  decide (rateInteger node letter ≤ moveGain node letter state.val * denominator +
    phiInteger (nextNode node letter) (moveTarget node letter state.val).val - phiInteger node state.val)

abbrev Affine := Fin 5 → Int
def scalar (c : Int) : Affine := fun i => if i = 0 then c else 0
def affineVariable (j : Fin 5) : Affine := fun i => if i = j then denominator else 0
def apexThree (node : Nat) : Affine :=
  if node = 585 then 3 • affineVariable 4 else
  if node = 1170 then 3 • affineVariable 2 else
  if node = 2340 then 3 • affineVariable 3 else scalar (3*apexInteger node)
def potentialThree (node : Nat) : Affine :=
  if node = 585 then 0 else
  if node = 1170 then scalar (3*rateInteger 585 0-4*denominator) + affineVariable 1 - 3 • affineVariable 2 else
  if node = 2340 then scalar (3*(rateInteger 585 0+rateInteger 1170 0)-8*denominator) +
    2 • affineVariable 1 - 3 • affineVariable 2 - 3 • affineVariable 3 else scalar (3*potentialInteger node)
def edgeAffine (node letter : Nat) : Affine :=
  apexThree (nextNode node letter) + potentialThree (nextNode node letter) - potentialThree node -
    scalar (3*rateInteger node letter) - affineVariable 1 + scalar (4*denominator)
def cycleEdge (node letter : Nat) : Bool :=
  decide ((node = 585 ∧ letter = 0) ∨ (node = 1170 ∧ letter = 0) ∨ (node = 2340 ∧ letter = 1))
def upperNumerator (c : Affine) : Int :=
  (List.finRange 5).map (fun i => c i *
    (if 0 ≤ c i then parameterUpper.getD i.val 0 else parameterLower.getD i.val 0)) |>.sum
def scalarOK (node letter : Nat) : Bool := if cycleEdge node letter then true else
  decide (200000 * upperNumerator (edgeAffine node letter) + 3*denominator*parameterScale ≤ 0)
def rowOK (node : Nat) : Bool := (List.range 2).all (fun letter => scalarOK node letter &&
  (List.finRange 3).all (fun state => choiceOK node letter state))
def chunkOK (chunk : Nat) : Bool := (List.range 32).all (fun j => rowOK (32*chunk+j))

end DDT.GlobalPolicyNumeric
'''


def render_tables(d):
    sources = []
    for key, name, typ in [
        ("phi", "phiData", "Array (Array (Array Int))"),
        ("codes", "moveData", "Array (Array (Array Nat))"),
        ("rates", "rateData", "Array (Array (Array Int))"),
        ("potential", "potentialData", "Array (Array Int)"),
    ]:
        for side, start in [("Left", 0), ("Right", 2048)]:
            rows = d[key][start:start+2048]
            chunks = [rows[i:i+64] for i in range(0, len(rows), 64)]
            number = len(sources)
            body = f'''import Mathlib.Data.Int.Basic
/- Exact half-table {name}{side}; underlying source SHA256: {d["source_sha256"]}.
Data only. No mathematical verification status is asserted. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace DDT.GlobalPolicyNumeric
def {name}{side} : {typ} := {array(chunks)}
end DDT.GlobalPolicyNumeric
'''
            sources.append((f"GlobalPolicyTable{number:02d}.lean", body))
    return sources


def render_part(part):
    proofs = "\n".join(f"theorem chunk_certificate_{i} : chunkOK {i} = true := by decide +kernel" for i in range(8*part, 8*part+8))
    return f'''import STEMProofs.DDTResearch.GlobalPolicyData
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace DDT.GlobalPolicyNumeric
{proofs}
#print axioms chunk_certificate_{8*part+7}
end DDT.GlobalPolicyNumeric
'''


def render_checks():
    imports = "\n".join(f"import STEMProofs.DDTResearch.GlobalPolicyPart{i:02d}" for i in range(16))
    cases = "\n".join(f"  · exact chunk_certificate_{i}" for i in range(128))
    return f'''{imports}
import Mathlib.Tactic.IntervalCases
namespace DDT.GlobalPolicyNumeric
theorem chunk_certificate (chunk : Nat) (hc : chunk < 128) : chunkOK chunk = true := by
  interval_cases chunk
{cases}
theorem row_certificate (node : Nat) (hn : node < 4096) : rowOK node = true := by
  have hc := chunk_certificate (node / 32) (by omega)
  have hj := (List.all_eq_true.mp hc) (node % 32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 32*(node / 32)+node%32 = node := by omega
  simpa only [he] using hj
theorem cycle_rate_sum : rateInteger 585 0 + rateInteger 1170 0 + rateInteger 2340 1 = 4*denominator := by
  decide +kernel
#print axioms row_certificate
#print axioms cycle_rate_sum
end DDT.GlobalPolicyNumeric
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
    (output / "global_policy_data.json").write_text(json.dumps(d, indent=2) + "\n", encoding="utf-8")
    sources = render_tables(d)
    sources += [("GlobalPolicyData.lean", render_data(d)), ("GlobalPolicyChecks.lean", render_checks())]
    sources += [(f"GlobalPolicyPart{i:02d}.lean", render_part(i)) for i in range(16)]
    from lean_header import header
    for name, body in sources:
        (output / name).write_text(body, encoding="utf-8", newline="\n")
        lean_file = REPO / "Lean/STEMProofs/DDTResearch" / name
        if args.write_lean:
            lean_file.write_text(header(name) + body, encoding="utf-8", newline="\n")
        elif lean_file.read_text(encoding="utf-8") != header(name) + body:
            raise ValueError(f"The Lean file differs from the generated text: {name}")
    print("DDT GLOBAL POLICY INTEGER DATA GENERATED; 24576 choices and 8189 off-cycle bounds")
    print("Worst upper after loss:", d["worst_offcycle_upper_after_loss"])


if __name__ == "__main__":
    main()
