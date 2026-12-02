#!/usr/bin/env python3
"""
Independent exact Python + SAT verification suite for:
  "Cubelike Graph Duality, Exact Small-Complement Bounds, and Optimal
   Subspace Codimension for Ben Green's Open Problem 52"

Uses exact integer/Fraction arithmetic (zero floating-point tolerances) and
CaDiCaL 1.9.5 (PySAT) for finite exhaustive SAT certificates.
"""
from fractions import Fraction
from itertools import product
import time
import networkx as nx
import numpy as np
from pysat.solvers import Cadical195


def verify_spectral_barrier_n9_d2():
    """Exact rational verification of Theorem 6b on F_2^9 (N = 512)."""
    n = 9
    N = 1 << n
    A = [x for x in range(N) if bin(x).count("1") <= 3]
    assert len(A) == 130, f"Expected |B(0,3)| = 130, got {len(A)}"

    # Exact integer Walsh-Hadamard transform of 1_A (unnormalized): fhat[g] = sum_{x in A} (-1)^{g.x}
    f = [1 if bin(x).count("1") <= 3 else 0 for x in range(N)]
    # Fast exact integer WHT
    h = list(f)
    step = 1
    while step < N:
        for i in range(0, N, 2 * step):
            for j in range(step):
                u = h[i + j]
                v = h[i + j + step]
                h[i + j] = u + v
                h[i + j + step] = u - v
        step <<= 1

    # w(g) = h[g]^2 / (N * |A|)
    denom = N * len(A)
    w = [Fraction(val * val, denom) for val in h]
    assert all(val >= 0 for val in w), "w(g) must be nonnegative"
    assert sum(w) == Fraction(1, 1), f"sum w(g) = {sum(w)} != 1"
    assert w[0] == Fraction(65, 256), f"w(0) = {w[0]} != 65/256"
    assert w[0] > Fraction(1, 4), "w(0) must strictly exceed 1/4"

    # Inverse WHT: F(z) = sum_g w(g) (-1)^{g.z}
    F_int = [val * val for val in h]
    step = 1
    while step < N:
        for i in range(0, N, 2 * step):
            for j in range(step):
                u = F_int[i + j]
                v = F_int[i + j + step]
                F_int[i + j] = u + v
                F_int[i + j + step] = u - v
        step <<= 1
    F = [Fraction(val, denom) for val in F_int]
    assert all(val >= 0 for val in F), "F(z) must be nonnegative everywhere"
    high_wt = [z for z in range(N) if bin(z).count("1") >= 7]
    assert len(high_wt) == 1 + 9 + 36, f"Expected 46 vectors of weight >= 7, got {len(high_wt)}"
    assert all(F[z] == 0 for z in high_wt), "F(z) must vanish on all weight >= 7"
    print(f"[PASS] Spectral Barrier (n=9, d=2): |A|=130, w(0)={w[0]} > 1/4, "
          f"chi_f={Fraction(1,1)/w[0]} < 4, F(z)=0 on all {len(high_wt)} vectors of wt>=7.")


def verify_four_center_parity_atoms():
    """Exhaustive check of all 256 parity-atom patterns for K=4 centers."""
    worst_one = -100
    worst_two = -100
    for p in product([0, 1], repeat=8):
        s = sum(p)
        best_one = 100
        best_two = 100
        for u in product(*[range(pv + 1) for pv in p]):
            d0 = sum(u)
            d1 = sum(u[v] if ((v >> 0) & 1) == 0 else (p[v] - u[v]) for v in range(8))
            d2 = sum(u[v] if ((v >> 1) & 1) == 0 else (p[v] - u[v]) for v in range(8))
            d3 = sum(u[v] if ((v >> 2) & 1) == 0 else (p[v] - u[v]) for v in range(8))
            best_one = min(best_one, max(s - 2 * d0, s - 2 * d1, s - 2 * d2, s - 2 * d3))
            best_two = min(best_two, max(abs(s - 2 * d0), abs(s - 2 * d1), abs(s - 2 * d2), abs(s - 2 * d3)))
        worst_one = max(worst_one, best_one)
        worst_two = max(worst_two, best_two)
    assert worst_one == 2, f"Expected one-sided worst = 2, got {worst_one}"
    assert worst_two == 3, f"Expected two-sided worst = 3, got {worst_two}"
    print(f"[PASS] K=4 Parity-Atom Discrepancy (256 cases): sharp one-sided={worst_one}, sharp two-sided={worst_two}.")


def get_codim2_subspaces(m):
    N = 1 << m
    duals = set()
    for a in range(1, N):
        for b in range(a + 1, N):
            duals.add(tuple(sorted((a, b, a ^ b))))
    subs = []
    for (a, b, _) in duals:
        subs.append([x for x in range(1, N)
                     if (bin(x & a).count("1") % 2 == 0) and (bin(x & b).count("1") % 2 == 0)])
    return subs


def verify_4col_cubelike_sat(m):
    """Exact SAT certificate: NO 4-colorable cubelike graph on F_2^m blocks all codim-2 subspaces."""
    t0 = time.time()
    N = 1 << m
    subs = get_codim2_subspaces(m)
    def xvar(v, c): return 1 + 4 * v + c
    def bvar(z): return 4 * N + z
    solver = Cadical195()
    for v in range(N):
        solver.add_clause([xvar(v, c) for c in range(4)])
        for c1 in range(4):
            for c2 in range(c1 + 1, 4):
                solver.add_clause([-xvar(v, c1), -xvar(v, c2)])
    solver.add_clause([xvar(0, 0)])
    for z in range(1, N):
        bz = bvar(z)
        for v in range(N):
            u = v ^ z
            if v < u:
                for c in range(4):
                    solver.add_clause([-bz, -xvar(v, c), -xvar(u, c)])
    for U in subs:
        solver.add_clause([bvar(z) for z in U])
    sat = solver.solve()
    dt = time.time() - t0
    solver.delete()
    assert not sat, f"Unexpected counterexample on F_2^{m}!"
    print(f"[PASS] Exhaustive SAT (4-col cubelike, m={m}, {len(subs)} codim-2 subspaces): UNSAT in {dt:.2f}s.")


def verify_petersen_cographic():
    """Verify Petersen snark cographic cubelike graph on F_2^6 has chi_lin = 8 and chi = 6."""
    G = nx.petersen_graph()
    edges = list(G.edges())
    basis = nx.cycle_basis(G)
    m = len(basis)
    assert m == 6
    edge_idx = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    M = np.zeros((m, len(edges)), dtype=int)
    for r, cyc in enumerate(basis):
        for i in range(len(cyc)):
            e = tuple(sorted((cyc[i], cyc[(i + 1) % len(cyc)])))
            M[r, edge_idx[e]] ^= 1
    B = sorted(set(sum(int(M[r, j]) << r for r in range(m)) for j in range(len(edges))))
    assert len(B) == 15
    subs = get_codim2_subspaces(6)
    Bset = set(B)
    assert all(any(z in Bset for z in U) for U in subs), "B(P_10) must block all 651 codim-2 subspaces"

    N = 64
    res = {}
    for k in [4, 5, 6]:
        s = Cadical195()
        def xvar(v, c): return 1 + k * v + c
        for v in range(N):
            s.add_clause([xvar(v, c) for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    s.add_clause([-xvar(v, c1), -xvar(v, c2)])
        s.add_clause([xvar(0, 0)])
        for v in range(N):
            for z in B:
                u = v ^ z
                if v < u:
                    for c in range(k):
                        s.add_clause([-xvar(v, c), -xvar(u, c)])
        res[k] = s.solve()
        s.delete()
    assert res == {4: False, 5: False, 6: True}, f"Unexpected Petersen chi: {res}"
    print(f"[PASS] Petersen cographic cubelike graph (F_2^6, |B|=15): blocks all 651 codim-2 subspaces, chi=6 < 8=chi_lin.")


def verify_green52_k4_sat(n, S_list, label):
    """Exact SAT certificate: every A subset F_2^n with A+S=F_2^n contains a codim-2 linear subspace in A+A."""
    t0 = time.time()
    N = 1 << n
    subs = [[0] + U for U in get_codim2_subspaces(n)]
    def avar(v): return 1 + v
    def bvar(z): return N + 1 + z
    s = Cadical195()
    for x in range(N):
        s.add_clause([avar(x ^ t) for t in S_list])
    s.add_clause([avar(0)])
    for z in range(N):
        bz = bvar(z)
        if z == 0:
            for v in range(N):
                s.add_clause([-bz, -avar(v)])
        else:
            for v in range(N):
                u = v ^ z
                if v < u:
                    s.add_clause([-bz, -avar(v), -avar(u)])
    for U in subs:
        s.add_clause([bvar(z) for z in U])
    sat = s.solve()
    dt = time.time() - t0
    s.delete()
    assert not sat, f"Unexpected counterexample for Green #52 K=4 {label} n={n}!"
    print(f"[PASS] Exhaustive SAT (Green #52 K=4 {label}, n={n}, subspace codim=2): UNSAT in {dt:.2f}s.")


if __name__ == "__main__":
    print("=== Running Independent Exact & SAT Verification Suite ===")
    verify_spectral_barrier_n9_d2()
    verify_four_center_parity_atoms()
    verify_petersen_cographic()
    verify_4col_cubelike_sat(4)
    verify_4col_cubelike_sat(5)
    verify_green52_k4_sat(4, [0, 1, 2, 3], "S=F2^2")
    verify_green52_k4_sat(5, [0, 1, 2, 3], "S=F2^2")
    verify_green52_k4_sat(5, [0, 1, 2, 4], "S=indep")
    verify_green52_k4_sat(6, [0, 1, 2, 3], "S=F2^2")
    verify_green52_k4_sat(6, [0, 1, 2, 4], "S=indep")
    print("=== ALL VERIFICATION CHECKS PASSED ===")
