"""Generate integer-only Lean replay of the coarse quadratic root data.

Every displayed decimal center and inverse entry is an exact rational input.
Common denominators turn evaluation, Jacobian identities and inverse residuals
into integer arithmetic. The generated Lean file recomputes the checks.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parents[1]
REPO = HERE.parent
sys.path.insert(0, str(HERE / "code/experiments"))
from exp21_transfer_kkt import polynomial_system, system_hash

INPUT = HERE / "certificates/ddt_transfer_root_box.json"
LEAN_FILE = REPO / "Lean/STEMProofs/DDTResearch/RootNumerics.lean"


def data():
    certificate = json.loads(INPUT.read_text(encoding="utf-8"))
    variables, equations, *_ = polynomial_system()
    assert certificate["system_sha256"] == system_hash(variables, equations)
    center = list(map(F, certificate["center"]))
    denominator = math.lcm(*(v.denominator for v in center))
    inverse_denominator = 10**25
    X = [int(v * denominator) for v in center]
    assert all(F(v, denominator) == x for v, x in zip(X, center))
    inverse = [[F(v) for v in row] for row in certificate["preconditioner"]]
    M = [[int(v * inverse_denominator) for v in row] for row in inverse]
    assert all(F(M[i][j], inverse_denominator) == inverse[i][j] for i in range(66) for j in range(66))
    terms = []
    for eq in equations:
        row = []
        for powers, coefficient in sp.Poly(eq, *variables).terms():
            indices = [i for i, power in enumerate(powers) for _ in range(power)]
            assert len(indices) <= 2 and (2 * coefficient).is_Integer
            indices += [66] * (2 - len(indices))
            row.append([int(2 * coefficient), *indices])
        terms.append(row)
    extended = X + [denominator]
    residual = [sum(c * extended[a] * extended[b] for c, a, b in row) for row in terms]
    J = [[sum(c * ((extended[b] if a == j else 0) + (extended[a] if b == j else 0))
              for c, a, b in row) for j in range(66)] for row in terms]
    columns = [[[k, J[k][j]] for k in range(66) if J[k][j]] for j in range(66)]
    for i in range(66):
        assert abs(residual[i]) * 10**80 <= 2 * denominator**2
        assert sum(map(abs, M[i])) <= 62 * inverse_denominator
        error = [2 * denominator * inverse_denominator * int(i == j)
                 - sum(M[i][k] * J[k][j] for k in range(66)) for j in range(66)]
        sparse_error = [2 * denominator * inverse_denominator * int(i == j)
                        - sum(M[i][k] * value for k, value in columns[j]) for j in range(66)]
        assert sparse_error == error
        assert sum(map(abs, error)) * 10**20 <= 2 * denominator * inverse_denominator
        assert sum(abs(c) for c, a, b in terms[i] if a < 66 and b < 66) <= 12
    return {"source_sha256": hashlib.sha256(INPUT.read_bytes()).hexdigest(),
            "system_sha256": certificate["system_sha256"],
            "denominator": denominator, "inverse_denominator": inverse_denominator,
            "center_numerators": X, "inverse_numerators": M,
            "polynomial_terms_times_two": terms, "jacobian_numerators": J,
            "jacobian_columns": columns}


def array(values, render=str):
    return "#[" + ", ".join(render(v) for v in values) + "]"


def render(d):
    row_proofs = "\n".join(
        f"theorem row_certificate_{i} : rowOK {i} = true := by decide +kernel"
        for i in range(66))
    row_cases = "\n".join(f"  · exact row_certificate_{i}" for i in range(66))
    return f'''import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

/- Generated finite arithmetic only. No root or global theorem is asserted.
Input SHA256: {d["source_sha256"]}
Polynomial system SHA256: {d["system_sha256"]}
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.RootNumeric

def denominator : Int := {d["denominator"]}
def inverseDenominator : Int := {d["inverse_denominator"]}
def centerNumerators : Array Int := {array(d["center_numerators"])}
def inverseNumerators : Array (Array Int) :=
  {array(d["inverse_numerators"], array)}
def polynomialTerms : Array (Array (Int × Nat × Nat)) :=
  {array(d["polynomial_terms_times_two"], lambda row: array(row, lambda t: "(" + ", ".join(map(str, t)) + ")"))}
def jacobianColumns : Array (Array (Fin 66 × Int)) :=
  {array(d["jacobian_columns"], lambda row: array(row, lambda t: "(" + ", ".join(map(str, t)) + ")"))}

def sum66 (f : Nat → Int) : Int := ((List.range 66).map f).sum
def magnitude (x : Int) : Int := Int.ofNat x.natAbs
def variableNumerator (i : Nat) : Int :=
  if i = 66 then denominator else centerNumerators.getD i 0
def inverseEntry (i j : Nat) : Int := (inverseNumerators.getD i #[]).getD j 0
def jacobianEntry (i j : Nat) : Int :=
  (((jacobianColumns.getD j #[]).toList).map fun t => if t.1.val = i then t.2 else 0).sum
def polynomialNumerator (i : Nat) : Int :=
  (((polynomialTerms.getD i #[]).toList).map fun t =>
    t.1 * variableNumerator t.2.1 * variableNumerator t.2.2).sum
def derivativeNumerator (i j : Nat) : Int :=
  (((polynomialTerms.getD i #[]).toList).map fun t => t.1 *
    ((if t.2.1 = j then variableNumerator t.2.2 else 0) +
     (if t.2.2 = j then variableNumerator t.2.1 else 0))).sum
def inverseResidualNumerator (i j : Nat) : Int :=
  (if i = j then 2 * denominator * inverseDenominator else 0) -
    (((jacobianColumns.getD j #[]).toList).map fun t => inverseEntry i t.1.val * t.2).sum
def quadraticCoefficientSum (i : Nat) : Int :=
  (((polynomialTerms.getD i #[]).toList).map fun t =>
    if t.2.1 < 66 ∧ t.2.2 < 66 then magnitude t.1 else 0).sum

def dimensionsOK : Bool :=
  decide (0 < denominator ∧ inverseDenominator = 10^25 ∧
    centerNumerators.size = 66 ∧ inverseNumerators.size = 66 ∧
    polynomialTerms.size = 66 ∧ jacobianColumns.size = 66) &&
  inverseNumerators.all (fun row => decide (row.size = 66)) &&
  polynomialTerms.all (fun row => row.all (fun t => decide (t.2.1 ≤ 66 ∧ t.2.2 ≤ 66)))

def rowOK (i : Nat) : Bool :=
  decide (magnitude (polynomialNumerator i) * 10^80 ≤ 2 * denominator^2) &&
  decide (sum66 (fun j => magnitude (inverseEntry i j)) ≤ 62 * inverseDenominator) &&
  decide (sum66 (fun j => magnitude (inverseResidualNumerator i j)) * 10^20 ≤
    2 * denominator * inverseDenominator) &&
  decide (quadraticCoefficientSum i ≤ 12) &&
  (List.range 66).all (fun j => decide (derivativeNumerator i j = jacobianEntry i j))

def arithmeticCheck : Bool := dimensionsOK && (List.range 66).all rowOK

theorem dimensions_certificate : dimensionsOK = true := by decide +kernel

{row_proofs}

theorem row_certificate (i : Nat) (hi : i < 66) : rowOK i = true := by
  interval_cases i
{row_cases}

theorem arithmetic_certificate : arithmeticCheck = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact dimensions_certificate
  · apply List.all_eq_true.mpr
    intro i hi
    exact row_certificate i (List.mem_range.mp hi)

#print axioms arithmetic_certificate

end DDT.RootNumeric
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
    text = render(d)
    output.mkdir(parents=True, exist_ok=True)
    (output / "root_numeric_data.json").write_text(json.dumps(d, indent=2) + "\n", encoding="utf-8")
    (output / "RootNumerics.lean").write_text(text, encoding="utf-8", newline="\n")
    from lean_header import header
    if args.write_lean:
        LEAN_FILE.write_text(header(LEAN_FILE.name) + text, encoding="utf-8", newline="\n")
    elif LEAN_FILE.read_text(encoding="utf-8") != header(LEAN_FILE.name) + text:
        raise ValueError("The Lean file differs from the generated text")
    print("DDT ROOT INTEGER DATA GENERATED; finite numeric scope only")


if __name__ == "__main__":
    main()
