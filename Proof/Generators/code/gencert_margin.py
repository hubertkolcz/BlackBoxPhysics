"""Upper bound Gamma_k for the gap per pentagon from windows of k letters.

The sparse semidefinite problem is written directly for the solver Clarabel.
solve() can keep chosen blocks inside the cone (psd_margin, margin_nodes).
Use: python gencert_margin.py K [ROUNDS] [OUTPUT_FOLDER]

x layout: [Q_svec (15n)] [R_svec (10n)] [Psi (n)] [Phi (3n)] [Gamma (1)]
"""
import itertools, time, sys, math
import numpy as np
import scipy.sparse as sp
import clarabel

SQRT2 = math.sqrt(2.0)
IU, IV, IA, IB, IP = range(5)
JV, JB, JX, JP = range(4)


def dp_transfer(letter):
    states = [(0, 0), (1, 0), (0, 1)]
    T = [[-10**6] * 3 for _ in range(3)]
    for i, (su, sv) in enumerate(states):
        for s1 in (0, 1):
            if su and s1: continue
            for s2 in (0, 1):
                if s1 and s2: continue
                for s3 in (0, 1):
                    if (s2 and s3) or (s3 and sv): continue
                    j = states.index((s1, s2) if letter == 'd' else (s2, s1))
                    T[i][j] = max(T[i][j], s1 + s2 + s3)
    return np.array(T, dtype=float)


Td, Tt = dp_transfer('d'), dp_transfer('t')


def sidx(i, j):
    if i > j: i, j = j, i
    return j * (j + 1) // 2 + i


def solve(k, strategy, tol=1e-9, verbose=False, psd_margin=None, margin_nodes=None):
    nodes = ["".join(c) for c in itertools.product("dt", repeat=k)]
    n = len(nodes)
    NI = {w: i for i, w in enumerate(nodes)}
    edges = [(w, w[1:] + c) for w in nodes for c in "dt"]
    qo = lambda i, a, b: i * 15 + sidx(a, b)
    ro = lambda i, a, b: 15 * n + i * 10 + sidx(a, b)
    po = lambda i: 25 * n + i
    fo = lambda s, i: 26 * n + s * n + i
    GO = 29 * n
    nvar = 29 * n + 1

    rows, cols, vals, bv = [], [], [], []
    def add(terms, rhs):
        r = len(bv)
        for v, c in terms:
            rows.append(r); cols.append(v); vals.append(c)
        bv.append(rhs)

    # --- equalities: 5 per node
    for i in range(n):
        add([(ro(i, JX, JX), 1.0)], 1.0)
        add([(ro(i, JX, JP), 1.0)], 1.0)
        add([(qo(i, IV, IA), 1.0)], 0.0)
        add([(qo(i, IU, IB), 1.0)], 0.0)
        add([(qo(i, IV, IB), 1.0), (ro(i, JV, JB), 1.0)], 0.0)
    # --- equalities: 4 per edge
    for (w, x) in edges:
        iw, ix = NI[w], NI[x]
        b = w[-1]
        rA, rB = (IU, IV) if b == 'd' else (IV, IU)
        t = [(qo(iw, IA, IA), 1.0), (qo(ix, rA, rA), 1.0)]
        if b == 't': t.append((ro(ix, JV, JV), 1.0))
        add(t, 1.0)
        t = [(qo(iw, IB, IB), 1.0), (ro(iw, JB, JB), 1.0), (qo(ix, rB, rB), 1.0)]
        if b == 'd': t.append((ro(ix, JV, JV), 1.0))
        add(t, 1.0)
        t = [(qo(iw, IA, IP), 1.0), (qo(ix, rA, IP), 1.0)]
        if b == 't': t.append((ro(ix, JV, JP), 1.0))
        add(t, 1.0)
        t = [(qo(iw, IB, IP), 1.0), (ro(iw, JB, JP), 1.0), (qo(ix, rB, IP), 1.0)]
        if b == 'd': t.append((ro(ix, JV, JP), 1.0))
        add(t, 1.0)
    neq = len(bv)

    # --- inequalities: 3 per edge   sigma_s(e) - Gamma <= 0
    for (w, x) in edges:
        iw, ix = NI[w], NI[x]
        T = Td if w[-1] == 'd' else Tt
        for s in range(3):
            sg = strategy[(s, (w, x))]
            terms = [(qo(ix, IP, IP), 1.0), (ro(ix, JP, JP), 1.0),
                     (fo(sg, ix), -1.0), (fo(s, iw), 1.0),
                     (po(ix), 1.0), (po(iw), -1.0), (GO, -1.0)]
            agg = {}
            for v, c in terms: agg[v] = agg.get(v, 0.0) + c
            add([(v, c) for v, c in agg.items() if c != 0.0], float(T[s, sg]))
    nineq = len(bv) - neq

    # --- PSD cones (optional per-node margin: block - m*I >= 0)
    MS = set(margin_nodes) if margin_nodes else set()
    dims = []
    for i in range(n):
        mg = psd_margin if (psd_margin and nodes[i] in MS) else 0.0
        for j in range(5):
            for a in range(j + 1):
                r = len(bv)
                rows.append(r); cols.append(qo(i, a, j))
                vals.append(-1.0 if a == j else -SQRT2)
                bv.append(-mg if a == j else 0.0)
        dims.append(5)
    for i in range(n):
        mg = psd_margin if (psd_margin and nodes[i] in MS) else 0.0
        for j in range(4):
            for a in range(j + 1):
                r = len(bv)
                rows.append(r); cols.append(ro(i, a, j))
                vals.append(-1.0 if a == j else -SQRT2)
                bv.append(-mg if a == j else 0.0)
        dims.append(4)

    A = sp.csc_matrix((vals, (rows, cols)), shape=(len(bv), nvar))
    c = np.zeros(nvar); c[GO] = 1.0
    cones = ([clarabel.ZeroConeT(neq), clarabel.NonnegativeConeT(nineq)]
             + [clarabel.PSDTriangleConeT(d) for d in dims])
    st = clarabel.DefaultSettings()
    st.verbose = verbose
    st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol
    P = sp.csc_matrix((nvar, nvar))
    sol = clarabel.DefaultSolver(P, c, A, np.array(bv), cones, st).solve()
    xv = np.array(sol.x)
    Phi = np.array([[xv[fo(s, i)] for i in range(n)] for s in range(3)])
    return xv[GO], Phi, nodes, edges, str(sol.status), xv, (qo,ro,po,fo,GO)


def strategy_update(Phi, nodes, edges, NI):
    strat = {}
    for e in edges:
        w, x = e
        T = Td if w[-1] == 'd' else Tt
        ix = NI[x]
        col = Phi[:, ix]
        for s in range(3):
            strat[(s, e)] = int(np.argmax(T[s, :] + col))
    return strat


def seed(k, cvec=(0.0, -1/3, -2/3)):
    nodes = ["".join(c) for c in itertools.product("dt", repeat=k)]
    NI = {w: i for i, w in enumerate(nodes)}
    edges = [(w, w[1:] + c) for w in nodes for c in "dt"]
    Phi = np.tile(np.array(cvec).reshape(3, 1), (1, len(nodes)))
    return strategy_update(Phi, nodes, edges, NI), NI


if __name__ == "__main__":
    k = int(sys.argv[1]); rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    folder = sys.argv[3] if len(sys.argv) > 3 else "."
    strat, NI = seed(k)
    prev = None
    for it in range(rounds):
        t0 = time.time()
        G, Phi, nodes, edges, status, _xv, _acc = solve(k, strat)
        print(f"k={k} round {it}: Gamma={G:.9f}  ({time.time()-t0:.0f}s, {status})", flush=True)
        strat = strategy_update(Phi, nodes, edges, NI)
        if prev is not None and abs(G - prev) < 1e-9:
            print("  converged"); break
        prev = G
    ref = {7: 0.0770206, 8: 0.0752664, 9: 0.0720260, 10: 0.0714575}
    if k in ref: print(f"  reference Gamma_{k}={ref[k]:.7f}  diff={G-ref[k]:+.2e}")
    np.save(f"{folder}/Phi_k{k}.npy", Phi)
    np.save(f"{folder}/xv_k{k}.npy", _xv)
    import pickle; pickle.dump({(s_,e_):v for (s_,e_),v in strat.items()}, open(f"{folder}/strat_k{k}.pkl","wb"))
    print("saved xv+strat", flush=True)
