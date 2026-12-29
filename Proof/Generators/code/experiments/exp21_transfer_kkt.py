"""The square polynomial system of the transfer problem for the period ddt.

The Q blocks have rank two and the R blocks rank one. A triangular factor
gauge gives 39 factor coordinates. The 27 transfer constraints and 39
Lagrange stationarity equations form a square system in 66 variables.
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(HERE / "code"))
from common import node_residual, edge_residual


def polynomial_system():
    factors, variables = [], []
    for k in range(3):
        pair = []
        for tag, size, rank in (("Q", 5, 2), ("R", 4, 1)):
            L = sp.zeros(size, rank)
            for i in range(size):
                for j in range(min(i + 1, rank)):
                    v = sp.Symbol(f"{tag}{k}f{i}{j}")
                    variables.append(v)
                    L[i, j] = v
            pair.append(L)
        factors.append(pair)
    matrices = [(L * L.T, r * r.T) for L, r in factors]
    constraints = []
    for k, (Q, R) in enumerate(matrices):
        Qn, Rn = matrices[(k + 1) % 3]
        constraints += node_residual(Q.tolist(), R.tolist())
        constraints += edge_residual(Q.tolist(), R.tolist(), Qn.tolist(), Rn.tolist(), "ddt"[k])
    multipliers = sp.symbols("lambda0:27")
    objective = sum(Q[4, 4] + R[3, 3] for Q, R in matrices)
    lagrangian = objective - sum(lam * eq for lam, eq in zip(multipliers, constraints))
    equations = [sp.expand(eq) for eq in constraints]
    equations += [sp.expand(sp.diff(lagrangian, v) / 2) for v in variables]
    all_variables = (*variables, *multipliers)
    assert len(all_variables) == len(equations) == 66
    return all_variables, equations, factors, matrices, constraints, objective


def system_hash(variables, equations):
    text = "\n".join(map(str, variables)) + "\n" + "\n".join(map(str, equations))
    return hashlib.sha256(text.encode()).hexdigest()
