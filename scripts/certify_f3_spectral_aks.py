#!/usr/bin/env python3
"""
Independent Deterministic Computational Certification Script for F3:H1
One-Sided Spectral AKS Breakthrough on Finite 0/1 Graphs.

Owned by: certifier-f3 (Sprint 1 Wave 1)
Outputs:  data/f3_cert_results.json
Exit code: 0 iff ALL assertions across Suites 1-4 pass with 0 violations.

Suites:
  Suite 1 -- Hereditary 1^perp-Interlacing & lambda_2 Comparison (>= 1,100 induced subgraphs)
  Suite 2 -- Shifted Theorem B-W2 & Perturbed Corollary B1c-SI Peeling Verification
  Suite 3 -- End-to-End Finite 0/1 Extraction, Bernoulli Rounding & Baseline Comparisons
  Suite 4 -- Theorem 2 Spectral Separation Ratios, C_4 Excess & Theorem 1 Algebraic Constants
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh, minres


# =============================================================================
# 0. Exact Graph Constructors & Spectral / Optimization Primitives
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def build_W_abs_cell(n: int, t: float = 0.04, lam: float = 0.35) -> np.ndarray:
    """Exact cell-averaged CND interval barrier matrix W_{abs,t} on even n cells."""
    assert n % 2 == 0, "n must be even for exact constant tilt on cells"
    assert (2.0 / 3.0) * lam + 2.0 * t <= 0.5 + 1e-12
    h = 1.0 / n
    x = (np.arange(n, dtype=np.float64) + 0.5) * h
    q = x * x - x + (h * h) / 12.0
    K = np.abs(x[:, None] - x[None, :]) - q[:, None] - q[None, :] - 2.0 / 3.0
    # Exact diagonal cell average: (1/h^2) int_{I_i x I_i} |x - y| dx dy = h / 3
    np.fill_diagonal(K, h / 3.0 - 2.0 * q - 2.0 / 3.0)
    sig = np.where(np.arange(n) < n // 2, -1.0, 1.0)
    W = 0.5 + lam * K + t * (sig[:, None] + sig[None, :])
    return W


def build_W_riesz_cell(n: int, gamma: float = 0.5, t: float = 0.04, lam: float = 1.0) -> np.ndarray:
    """Exact cell-averaged periodic Riesz barrier matrix W_{s,t}^T on even n cells via aliased FFT."""
    assert n % 2 == 0, "n must be even for exact constant tilt on cells"
    r = np.arange(1, n // 2 + 1, dtype=np.float64)
    u = r / n
    # Aliased sum over m in [-60, 60] converges as |m|^{-(3+gamma)} (~1e-12 accuracy)
    m_vals = np.arange(-60, 61, dtype=np.float64)
    S = np.sum(np.abs(u[:, None] + m_vals[None, :]) ** (-(3.0 + gamma)), axis=1)
    lam_r = np.zeros(n // 2 + 1, dtype=np.float64)
    lam_r[1:] = -(np.sin(np.pi * u) ** 2) / (np.pi ** 2 * (2.0 * np.pi * n) ** (1.0 + gamma)) * S
    c = np.fft.irfft(n * lam_r, n=n)
    idx = (np.arange(n)[:, None] - np.arange(n)[None, :]) % n
    G = c[idx]
    sig = np.where(np.arange(n) < n // 2, 1.0, -1.0)
    W = 0.5 + lam * G + t * (sig[:, None] + sig[None, :])
    assert W.min() >= -1e-12 and W.max() <= 1.0 + 1e-12, f"W_riesz out of [0,1]: [{W.min()}, {W.max()}]"
    return np.clip(W, 0.0, 1.0)


def build_W_dyson_mckay_cell(n: int) -> np.ndarray:
    """Exact cell-averaged Dyson-McKay inhomogeneous graphon W_DM(x,y) = (x+y)/2 (P W P = 0)."""
    x = (np.arange(n, dtype=np.float64) + 0.5) / n
    return 0.5 * (x[:, None] + x[None, :])


def sample_simple_graph(P_mat: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Sample undirected simple 0/1 graph from symmetric probability matrix (zero diagonal)."""
    n = P_mat.shape[0]
    U = rng.random((n, n))
    A = np.triu((U < P_mat).astype(np.float64), 1)
    return A + A.T


def build_noisy_unbalanced_bipartite(
    n: int, c1: float = 0.35, eta: float = 0.05, rng: Optional[np.random.Generator] = None
) -> np.ndarray:
    """K_{c1*n, (1-c1)*n} symmetric-difference G(n, eta)."""
    n1 = int(round(c1 * n))
    P = np.full((n, n), eta, dtype=np.float64)
    P[:n1, n1:] = 1.0 - eta
    P[n1:, :n1] = 1.0 - eta
    np.fill_diagonal(P, 0.0)
    return sample_simple_graph(P, rng)


def build_paley_bipartite_hybrid(q1: int, q2: int) -> np.ndarray:
    """
    Deterministic unbalanced bipartite + Paley hybrid:
      - Paley(q1) inside V1, Paley(q2) inside V2 (primes q1, q2 = 1 mod 4),
      - Complete bipartite K_{q1, q2} between V1 and V2.
    Exact 1^perp eigenvalues:
      lambda_max^perp = (sqrt(max(q1, q2)) - 1) / 2,
      lambda_min^perp = -q1*q2/(q1+q2) - 1/2.
    """
    assert is_prime(q1) and q1 % 4 == 1, f"q1={q1} must be prime == 1 mod 4"
    assert is_prime(q2) and q2 % 4 == 1, f"q2={q2} must be prime == 1 mod 4"
    n = q1 + q2
    A = np.zeros((n, n), dtype=np.float64)
    for off, q in [(0, q1), (q1, q2)]:
        qr = np.zeros(q, dtype=bool)
        for x in range(1, q):
            qr[(x * x) % q] = True
        idx = (np.arange(q)[:, None] - np.arange(q)[None, :]) % q
        A[off : off + q, off : off + q] = qr[idx].astype(np.float64)
    A[:q1, q1:] = 1.0
    A[q1:, :q1] = 1.0
    np.fill_diagonal(A, 0.0)
    return A


def build_complete_multipartite(parts: List[int]) -> np.ndarray:
    """Exact complete multipartite 0/1 graph (lambda_max(PAP) = 0 identically)."""
    n = sum(parts)
    A = np.ones((n, n), dtype=np.float64)
    off = 0
    for sz in parts:
        A[off : off + sz, off : off + sz] = 0.0
        off += sz
    return A


def build_disjoint_clique_iso(n: int) -> np.ndarray:
    """Non-regular disconnected counterexample K_{n/2} disjoint union empty_{n/2}."""
    assert n % 2 == 0
    k = n // 2
    A = np.zeros((n, n), dtype=np.float64)
    A[:k, :k] = 1.0
    np.fill_diagonal(A, 0.0)
    return A


def build_connected_apex_clique_iso(r: int) -> np.ndarray:
    """Non-regular connected counterexample {v_0} join (K_r disjoint union empty_r), n = 2r + 1."""
    n = 2 * r + 1
    A = np.zeros((n, n), dtype=np.float64)
    # Vertex 0 is universal apex v_0; vertices 1..r form K_r; vertices r+1..2r form empty_r
    A[0, 1:] = 1.0
    A[1:, 0] = 1.0
    A[1 : r + 1, 1 : r + 1] = 1.0
    np.fill_diagonal(A, 0.0)
    return A


def graph_density_stats(A: np.ndarray) -> Tuple[float, float, float, int, int]:
    """Return (combinatorial d(G), quadratic rho(G), avg_deg, d_min, d_max)."""
    n = A.shape[0]
    deg = A.sum(axis=1)
    total_deg = float(deg.sum())
    d_comb = total_deg / (n * (n - 1)) if n >= 2 else 0.0
    rho = total_deg / (n * n) if n >= 1 else 0.0
    return d_comb, rho, total_deg / n, int(round(deg.min())), int(round(deg.max()))


def _dense_perp_extrema(A: np.ndarray, need_min: bool = False) -> Tuple[Optional[float], float]:
    n = A.shape[0]
    row_mean = A.mean(axis=1, keepdims=True)
    col_mean = A.mean(axis=0, keepdims=True)
    tot_mean = float(A.mean())
    PAP = A - row_mean - col_mean + tot_mean
    # Since avg eigenvalue on 1^perp lies in [-M_max, M_max], shift = 5*max(1, M_max)
    # strictly separates the 1-direction from both lambda_max^perp and lambda_min^perp.
    shift = 5.0 * max(1.0, float(np.max(np.abs(A))))
    B_max = PAP - (shift / n) * np.ones((n, n), dtype=np.float64)
    ev_max = np.linalg.eigvalsh(B_max)
    lmax_perp = float(ev_max[-1])
    if not need_min:
        return None, lmax_perp
    B_min = PAP + (shift / n) * np.ones((n, n), dtype=np.float64)
    ev_min = np.linalg.eigvalsh(B_min)
    lmin_perp = float(ev_min[0])
    return lmin_perp, lmax_perp


def lambda_perp_extrema(A: np.ndarray, need_min: bool = False) -> Tuple[Optional[float], float]:
    """
    Compute exact lambda_max^perp(A) = max_{x perp 1, ||x||=1} x^T A x
    (and optionally lambda_min^perp(A)) via exact dense eigvalsh for n <= 220
    and tightly-shifted Lanczos LinearOperator (with exact dense fallback on
    2-eigenvalue SRG Krylov breakdown) for larger n.
    """
    n = A.shape[0]
    if n <= 220:
        return _dense_perp_extrema(A, need_min=need_min)

    shift = 5.0 * max(1.0, float(np.max(np.abs(A))))
    v0 = np.sin(np.arange(1, n + 1, dtype=np.float64) * 1.61803398875)
    v0 -= np.mean(v0)

    def mv_max(x: np.ndarray) -> np.ndarray:
        mx = float(np.mean(x))
        z = A @ (x - mx)
        return (z - float(np.mean(z))) - shift * mx

    op_max = LinearOperator((n, n), matvec=mv_max, dtype=np.float64)
    try:
        lmax_perp = float(
            eigsh(op_max, k=1, which="LA", v0=v0, tol=1e-10, maxiter=250, return_eigenvectors=False)[0]
        )
    except ArpackNoConvergence:
        return _dense_perp_extrema(A, need_min=need_min)

    if not need_min:
        return None, lmax_perp

    def mv_min(x: np.ndarray) -> np.ndarray:
        mx = float(np.mean(x))
        z = A @ (x - mx)
        return (z - float(np.mean(z))) + shift * mx

    op_min = LinearOperator((n, n), matvec=mv_min, dtype=np.float64)
    try:
        lmin_perp = float(
            eigsh(op_min, k=1, which="SA", v0=v0, tol=1e-10, maxiter=250, return_eigenvectors=False)[0]
        )
    except ArpackNoConvergence:
        lmin_perp, _ = _dense_perp_extrema(A, need_min=True)
    return lmin_perp, lmax_perp


def lambda2_adjacency(A: np.ndarray) -> float:
    """Compute exact second-largest eigenvalue lambda_2(A) of symmetric A.
    Uses A + 2*I shift in Lanczos so zero-blocks (e.g. isolated vertices) stay in the Krylov space.
    """
    n = A.shape[0]
    if n <= 220:
        ev = np.linalg.eigvalsh(A)
        return float(ev[-2])
    c_shift = 2.0
    v0 = np.cos(np.arange(1, n + 1, dtype=np.float64) * 2.718281828459) + 0.37
    op = LinearOperator((n, n), matvec=lambda x: A @ x + c_shift * x, dtype=np.float64)
    try:
        ev = eigsh(op, k=2, which="LA", v0=v0, tol=1e-10, maxiter=250, return_eigenvectors=False)
        ev = np.sort(ev)
        return float(ev[-2] - c_shift)
    except ArpackNoConvergence:
        ev = np.linalg.eigvalsh(A)
        return float(ev[-2])


def proj_capped_simplex(y: np.ndarray, s: float) -> np.ndarray:
    """Exact Euclidean projection onto {w in [0,1]^k : sum(w) = s} via bracketed Newton."""
    k = len(y)
    if s <= 0.0:
        return np.zeros(k, dtype=np.float64)
    if s >= k:
        return np.ones(k, dtype=np.float64)
    lo = float(np.min(y) - 1.0)
    hi = float(np.max(y))
    nu = float(np.mean(y)) - s / k
    if not (lo < nu < hi):
        nu = 0.5 * (lo + hi)
    for _ in range(50):
        z = y - nu
        w = np.clip(z, 0.0, 1.0)
        diff = float(np.sum(w)) - s
        if abs(diff) <= 1e-13 * max(1.0, s):
            return w
        if diff > 0.0:
            lo = nu
        else:
            hi = nu
        n_free = int(np.count_nonzero((z > 0.0) & (z < 1.0)))
        if n_free > 0:
            nu_new = nu + diff / n_free
            if lo < nu_new < hi:
                nu = nu_new
                continue
        nu = 0.5 * (lo + hi)
    return np.clip(y - 0.5 * (lo + hi), 0.0, 1.0)


def fw_gap_capped(g: np.ndarray, w: np.ndarray, mass: float) -> float:
    """Exact Frank-Wolfe duality gap max_{z in P(mass)} g^T (z - w) >= 0."""
    k = len(g)
    m_int = int(math.floor(mass))
    frac = mass - m_int
    if m_int < k:
        part = np.partition(g, k - m_int - 1)
        top_sum = float(np.sum(part[k - m_int :])) + frac * float(part[k - m_int - 1])
    else:
        top_sum = float(np.sum(g))
    return max(0.0, top_sum - float(np.dot(g, w)))


def _polish_active_set_newton(
    W_base: np.ndarray,
    lam_plus: float,
    w: np.ndarray,
    mass: float,
    tol: float = 1e-12,
    max_outer: int = 12,
) -> Tuple[np.ndarray, np.ndarray, float, float]:
    """Exact active-set KKT Newton polish on interior coordinates for ill-conditioned concave Box-QP."""
    k_all = len(w)
    w = w.copy()
    g = W_base @ w - lam_plus * w
    for _ in range(max_outer):
        obj = 0.5 * float(np.dot(w, g))
        gap = fw_gap_capped(g, w, mass)
        if gap <= tol * max(1.0, abs(obj)):
            return w, g, obj, gap
        I1 = np.where(w >= 1.0 - 1e-11)[0]
        Iint = np.where((w > 1e-11) & (w < 1.0 - 1e-11))[0]
        if len(Iint) == 0 or len(Iint) > 750:
            break
        m_int = len(Iint)
        Kmat = np.zeros((m_int + 1, m_int + 1), dtype=np.float64)
        W_ii = W_base[np.ix_(Iint, Iint)].copy()
        if lam_plus != 0.0:
            W_ii[np.diag_indices(m_int)] -= lam_plus
        Kmat[:m_int, :m_int] = W_ii
        # Symmetric KKT saddle matrix: W_ii u + nu * 1 = -W_{I,I1} 1 (with nu = -mu), 1^T u = mass - |I1|
        Kmat[:m_int, m_int] = 1.0
        Kmat[m_int, :m_int] = 1.0
        rhs = np.zeros(m_int + 1, dtype=np.float64)
        if len(I1) > 0:
            rhs[:m_int] = -W_base[np.ix_(Iint, I1)].sum(axis=1)
        rhs[m_int] = mass - len(I1)
        sol, info = minres(Kmat, rhs, rtol=1e-13, maxiter=2000)
        if info != 0:
            try:
                sol = np.linalg.solve(Kmat, rhs)
            except np.linalg.LinAlgError:
                sol, *_ = np.linalg.lstsq(Kmat, rhs, rcond=None)
        u = sol[:m_int]
        d_int = u - w[Iint]
        t = 1.0
        neg = d_int < -1e-15
        if np.any(neg):
            t = min(t, float(np.min(-w[Iint][neg] / d_int[neg])))
        pos = d_int > 1e-15
        if np.any(pos):
            t = min(t, float(np.min((1.0 - w[Iint][pos]) / d_int[pos])))
        t = max(0.0, min(1.0, t))
        if t > 0.0 and float(np.dot(g[Iint], d_int)) > 0.0:
            w[Iint] = np.clip(w[Iint] + t * d_int, 0.0, 1.0)
            w = proj_capped_simplex(w, mass)
            g = W_base @ w - lam_plus * w
        if t >= 1.0 - 1e-12:
            # Take a few projected-gradient steps to admit any newly violated boundary coordinates
            eta = 1.0 / max(1.0, lam_plus + 0.05 * k_all)
            for _ in range(15):
                w_tr = proj_capped_simplex(w + eta * g, mass)
                d = w_tr - w
                dn2 = float(np.dot(d, d))
                if dn2 <= 1e-30:
                    break
                Wd = W_base @ d - lam_plus * d
                dWd = float(np.dot(d, Wd))
                gd = float(np.dot(g, d))
                if gd <= 0.0:
                    break
                th = 1.0 if dWd >= -1e-15 else min(1.0, gd / (-dWd))
                w = w + th * d
                g = g + th * Wd
                if dWd < -1e-15:
                    eta = float(np.clip(-dn2 / dWd, 1e-8, 1e6))
    obj = 0.5 * float(np.dot(w, g))
    return w, g, obj, fw_gap_capped(g, w, mass)


def solve_concave_boxqp(
    W_base: np.ndarray,
    lam_plus: float,
    mass: float,
    tol: float = 1e-12,
    max_iter: int = 800,
    w_init: Optional[np.ndarray] = None,
) -> Tuple[np.ndarray, np.ndarray, float, float, int]:
    """
    Exact solver for concave Box-QP:
      max_{w in [0,1]^k, sum(w) = mass} 0.5 * w^T (W_base - lam_plus * I) w
    Uses Non-monotone Spectral Projected Gradient (SPG-GLL) with alternating
    tangent-space BB1/BB2 step sizes, exact Frank-Wolfe duality gap certificate,
    and active-set KKT Newton polish for ill-conditioned smooth kernels.
    Returns (w, g = W_sh w, obj = 0.5 w^T g, fw_gap, iters).
    """
    k = W_base.shape[0]
    if w_init is None or len(w_init) != k:
        w = np.full(k, mass / k, dtype=np.float64)
    else:
        w = proj_capped_simplex(w_init, mass)

    g = W_base @ w - lam_plus * w
    obj = 0.5 * float(np.dot(w, g))
    eta = 1.0 / max(1.0, lam_plus + 0.05 * k)
    hist = [obj]

    for it in range(1, max_iter + 1):
        if it == 1 or it % 5 == 0:
            gap = fw_gap_capped(g, w, mass)
            if gap <= tol * max(1.0, abs(obj)):
                return w, g, obj, gap, it

        w_trial = proj_capped_simplex(w + eta * g, mass)
        d = w_trial - w
        dn2 = float(np.dot(d, d))
        if dn2 <= 1e-30:
            break
        Wd = W_base @ d - lam_plus * d
        dWd = float(np.dot(d, Wd))
        gd = float(np.dot(g, d))
        obj_trial = obj + gd + 0.5 * dWd

        if obj_trial >= min(hist[-10:]) + 1e-4 * gd:
            theta = 1.0
        else:
            theta = 1.0 if dWd >= -1e-15 else min(1.0, max(0.0, gd / (-dWd)))
            obj_trial = obj + theta * gd + 0.5 * (theta ** 2) * dWd

        w = w + theta * d
        g = g + theta * Wd
        obj = obj_trial
        hist.append(obj)

        if dWd < -1e-15:
            if it % 2 == 1:
                eta = -dn2 / dWd
            else:
                Wd_p = Wd - float(np.mean(Wd))
                wn2 = float(np.dot(Wd_p, Wd_p))
                eta = (-dWd / wn2) if wn2 > 1e-30 else (-dn2 / dWd)
            eta = float(np.clip(eta, 1e-8, 1e6))
        else:
            eta = min(eta * 2.0, 1e6)

    gap = fw_gap_capped(g, w, mass)
    if gap > tol * max(1.0, abs(obj)):
        w, g, obj, gap = _polish_active_set_newton(W_base, lam_plus, w, mass, tol=tol)
    return w, g, obj, gap, max_iter


def certified_eps0_ub(
    W_base: np.ndarray, lam_plus: float, gamma: float, g1: float, tol: float = 1e-11
) -> float:
    """
    Mathematically certified upper bound on eps_0(W_base, gamma) = g_{W_base}(gamma)/g(1) - 1:
      w^T W_base w = w^T W_sh w + lam_plus * ||w||_2^2 <= 2 * obj_sh^* + lam_plus * (gamma * m)
    (exact when lam_plus == 0).
    """
    m = W_base.shape[0]
    mass = gamma * m
    _, _, obj_sh, gap, _ = solve_concave_boxqp(W_base, lam_plus, mass, tol=tol)
    # Add gap to certify strict upper bound on global maximum of concave QP
    max_w_Wsh_w = 2.0 * (obj_sh + gap)
    g_ub = (max_w_Wsh_w + lam_plus * mass) / (mass * mass)
    return max(0.0, g_ub / g1 - 1.0)


def shifted_b1c_si_peel(
    W_base: np.ndarray,
    lam_plus: float,
    alpha: float,
    eps_p: float,
    max_rounds: int = 35,
    tol: float = 1e-12,
    verify_bw2: bool = False,
) -> Dict[str, Any]:
    """
    Run Shifted Corollary B1c-SI saturated-peeling Box-QP on W_sh = W_base - lam_plus * I_m.
    Optionally verifies Shifted Theorem B-W2 and exact exponential energy decay at every round.
    """
    m = W_base.shape[0]
    mass = alpha * m
    g1 = float(W_base.sum()) / (m * m)
    zeta = lam_plus / (g1 * m) if (g1 * m > 0) else 0.0

    eps0_half_cert = certified_eps0_ub(W_base, lam_plus, 0.5, g1) if verify_bw2 else None
    eps0_alpha_cert = certified_eps0_ub(W_base, lam_plus, alpha, g1) if verify_bw2 else None

    active = np.arange(m, dtype=np.int64)
    w_prev: Optional[np.ndarray] = None
    rounds: List[Dict[str, Any]] = []
    halted = False
    w_final = np.zeros(m, dtype=np.float64)

    bw2_violations = 0
    decay_violations = 0
    kkt_violations = 0
    peel_size_violations = 0

    prev_H: Optional[float] = None
    prev_tr: Optional[float] = None
    prev_case: Optional[str] = None
    prev_mu: Optional[float] = None

    for r in range(max_rounds):
        if len(active) <= mass + 1e-9:
            break
        W_sub = W_base[np.ix_(active, active)]
        w_sub, g_sub, obj, gap, iters = solve_concave_boxqp(
            W_sub, lam_plus, mass, tol=tol, w_init=w_prev
        )
        rel_gap = gap / max(1.0, abs(obj))
        if rel_gap > 1e-8:
            kkt_violations += 1

        H = obj / (m * m)
        d_sub = g_sub / m
        dbar = 2.0 * H / alpha
        D_r = 1.0 - len(active) / m

        # Check exact decay from round r-1 -> r
        decay_ok = True
        decay_ratio = None
        exp_bound = None
        if prev_H is not None and prev_tr is not None and prev_H > 0.0:
            exp_bound = math.exp(-eps_p * prev_tr / alpha)
            decay_ratio = H / prev_H
            if prev_case == "A":
                lin_bound = 1.0 - eps_p * prev_tr / alpha
                if H > prev_H * min(lin_bound, exp_bound) + 1e-8 * max(1.0, abs(prev_H)):
                    decay_ok = False
                    decay_violations += 1
            else:
                # Case B: H_{r} <= alpha * mu^{(r-1)} - H_{r-1} < 0 < exp_bound * H_{r-1}
                if H > prev_H * exp_bound + 1e-8 * max(1.0, abs(prev_H)):
                    decay_ok = False
                    decay_violations += 1

        # Shifted Theorem B-W2 verification on U_r
        d_A_Ur = float(W_sub.sum()) / (len(active) ** 2)
        d_sh_Ur = d_A_Ur - lam_plus / len(active)
        bw2_uncond_ok = True
        bw2_sharp_ok = True
        bw2_uncond_lb = None
        bw2_sharp_lb = None
        if verify_bw2:
            if D_r == 0.0:
                bw2_uncond_lb = 1.0 - zeta
                if d_sh_Ur / g1 < bw2_uncond_lb - 1e-10:
                    bw2_uncond_ok = False
                    bw2_violations += 1
            else:
                if D_r <= 1.0 / 3.0:
                    e0h = eps0_half_cert
                    bw2_uncond_lb = (
                        (1.0 - 2.0 * D_r - D_r * D_r - e0h * ((1.0 + D_r) ** 2))
                        / ((1.0 - D_r) ** 2)
                        - zeta / (1.0 - D_r)
                    )
                    if d_sh_Ur / g1 < bw2_uncond_lb - 1e-9:
                        bw2_uncond_ok = False
                        bw2_violations += 1
                # Sharp B-W2(2): certified with eps0(D_r) (valid since u^* > D_r)
                e0_eta = eps0_alpha_cert if D_r >= alpha else certified_eps0_ub(W_base, lam_plus, D_r, g1)
                tau = e0_eta + math.sqrt(e0_eta * (1.0 + e0_eta))
                bw2_sharp_lb = 1.0 - (D_r * D_r + 2.0 * D_r * tau) / ((1.0 - D_r) ** 2) - zeta / (1.0 - D_r)
                if d_sh_Ur / g1 < bw2_sharp_lb - 1e-9:
                    bw2_sharp_ok = False
                    bw2_violations += 1

        # Extract exact KKT multiplier mu
        supp_mask = w_sub > 1e-7
        int_mask = (w_sub > 1e-6) & (w_sub < 1.0 - 1e-6)
        if np.any(int_mask):
            mu = float(np.median(d_sub[int_mask]))
        else:
            mu = float(np.min(d_sub[supp_mask]))

        d_supp = d_sub[supp_mask]
        min_d = float(d_supp.min())
        max_d = float(d_supp.max())
        sh_ratio = float(max_d / min_d) if min_d > 0.0 else float("inf")

        w_full = np.zeros(m, dtype=np.float64)
        w_full[active] = w_sub
        Ww = W_base @ w_full
        Ww_supp = Ww[w_full > 1e-7]
        frac_ratio = float(Ww_supp.max() / Ww_supp.min()) if Ww_supp.min() > 0.0 else float("inf")

        # Stopping check
        stop_tol = max(1e-7, 10.0 * math.sqrt(max(rel_gap, 0.0)))
        if mu > 0.0 and max_d <= (1.0 + eps_p) * mu + stop_tol * max(1.0, abs(mu)):
            halted = True
            w_final = w_full
            rounds.append(
                {
                    "r": r,
                    "active_n": int(len(active)),
                    "D_r": D_r,
                    "H": H,
                    "mu_norm": mu,
                    "mu_raw_sh": float(m * min_d),
                    "dbar": dbar,
                    "t_r": 0.0,
                    "sh_ratio": sh_ratio,
                    "frac_ratio": frac_ratio,
                    "rel_gap": rel_gap,
                    "iters": iters,
                    "d_sh_over_g1": d_sh_Ur / g1,
                    "bw2_uncond_lb": bw2_uncond_lb,
                    "bw2_sharp_lb": bw2_sharp_lb,
                    "decay_ratio": decay_ratio,
                    "exp_bound": exp_bound,
                    "halted": True,
                }
            )
            break

        # Choose peel set (Case A vs Case B)
        if mu >= 0.5 * dbar and mu > 0.0:
            case_label = "A"
            peel_mask = d_sub > (1.0 + eps_p) * mu + stop_tol * max(1.0, abs(mu))
        else:
            case_label = "B"
            peel_mask = d_sub > mu + stop_tol * max(1.0, abs(mu))

        if not np.any(peel_mask):
            halted = True
            w_final = w_full
            rounds.append(
                {
                    "r": r,
                    "active_n": int(len(active)),
                    "D_r": D_r,
                    "H": H,
                    "mu_norm": mu,
                    "mu_raw_sh": float(m * min_d),
                    "dbar": dbar,
                    "t_r": 0.0,
                    "sh_ratio": sh_ratio,
                    "frac_ratio": frac_ratio,
                    "rel_gap": rel_gap,
                    "iters": iters,
                    "d_sh_over_g1": d_sh_Ur / g1,
                    "bw2_uncond_lb": bw2_uncond_lb,
                    "bw2_sharp_lb": bw2_sharp_lb,
                    "decay_ratio": decay_ratio,
                    "exp_bound": exp_bound,
                    "halted": True,
                }
            )
            break

        # Verify KKT saturation of every peeled vertex and t_r <= alpha
        if np.any(w_sub[peel_mask] < 1.0 - 1e-4):
            kkt_violations += 1
        t_r = float(np.sum(peel_mask)) / m
        if t_r > alpha + 1e-9:
            peel_size_violations += 1

        rounds.append(
            {
                "r": r,
                "active_n": int(len(active)),
                "D_r": D_r,
                "H": H,
                "mu_norm": mu,
                "mu_raw_sh": float(m * min_d),
                "dbar": dbar,
                "t_r": t_r,
                "case": case_label,
                "sh_ratio": sh_ratio,
                "frac_ratio": frac_ratio,
                "rel_gap": rel_gap,
                "iters": iters,
                "d_sh_over_g1": d_sh_Ur / g1,
                "bw2_uncond_lb": bw2_uncond_lb,
                "bw2_sharp_lb": bw2_sharp_lb,
                "decay_ratio": decay_ratio,
                "exp_bound": exp_bound,
                "halted": False,
            }
        )

        prev_H = H
        prev_tr = t_r
        prev_case = case_label
        prev_mu = mu
        keep_mask = ~peel_mask
        w_prev = w_sub[keep_mask]
        active = active[keep_mask]
        w_final = w_full

    return {
        "halted": halted,
        "w": w_final,
        "rounds": rounds,
        "num_rounds": len(rounds),
        "final_D": rounds[-1]["D_r"] if rounds else 0.0,
        "final_sh_ratio": rounds[-1]["sh_ratio"] if rounds else float("inf"),
        "final_frac_ratio": rounds[-1]["frac_ratio"] if rounds else float("inf"),
        "final_mu_raw_sh": rounds[-1]["mu_raw_sh"] if rounds else 0.0,
        "zeta": zeta,
        "g1": g1,
        "eps0_half_cert": eps0_half_cert,
        "eps0_alpha_cert": eps0_alpha_cert,
        "bw2_violations": bw2_violations,
        "decay_violations": decay_violations,
        "kkt_violations": kkt_violations,
        "peel_size_violations": peel_size_violations,
    }


def bernoulli_round_best_of_k(
    A: np.ndarray, w: np.ndarray, K: int = 200, rng: Optional[np.random.Generator] = None
) -> Dict[str, Any]:
    """
    Independent Bernoulli rounding Z_v ~ Bern(w_v), best-of-K draws.
    Strictly verifies induced 0/1 subgraph G[R] degree bounds on the original matrix A.
    """
    supp = np.where(w > 1e-9)[0]
    ws = np.clip(w[supp], 0.0, 1.0)
    As = A[np.ix_(supp, supp)]
    best: Optional[Dict[str, Any]] = None

    for _ in range(K):
        z = rng.random(len(supp)) < ws
        sz = int(np.sum(z))
        if sz < 4:
            continue
        idx = np.where(z)[0]
        deg = As[np.ix_(idx, idx)].sum(axis=1)
        dmin = int(round(deg.min()))
        if dmin < 1:
            continue
        dmax = int(round(deg.max()))
        ratio = dmax / dmin
        if best is None or ratio < best["R_int"] - 1e-12 or (
            abs(ratio - best["R_int"]) <= 1e-12 and sz > best["order"]
        ):
            best = {
                "order": sz,
                "d_min": dmin,
                "d_max": dmax,
                "R_int": float(ratio),
                "edges": int(round(0.5 * deg.sum())),
                "R_indices": supp[idx],
            }

    assert best is not None, "Bernoulli rounding failed to find any positive-degree induced subgraph"
    # Independent sanity verification directly on original full matrix A
    R_idx = best["R_indices"]
    A_R = A[np.ix_(R_idx, R_idx)]
    assert np.all(np.diag(A_R) == 0.0), "Self-loop detected"
    assert np.all((A_R == 0.0) | (A_R == 1.0)), "Non-0/1 entry detected"
    assert np.array_equal(A_R, A_R.T), "Non-symmetric adjacency detected"
    deg_check = A_R.sum(axis=1)
    assert int(round(deg_check.min())) == best["d_min"] >= 1
    assert int(round(deg_check.max())) == best["d_max"]
    assert abs(best["d_max"] / best["d_min"] - best["R_int"]) < 1e-12
    del best["R_indices"]
    return best


def density_increment_concave_qp(
    A: np.ndarray,
    gamma0: float,
    eps0: float,
    max_steps: int = 8,
) -> Tuple[np.ndarray, List[Dict[str, Any]]]:
    """
    Deterministic polynomial-time density increment guided by exact concave Box-QP
    on W_sh = A_U - lam_+ I_m plus top-degree prefix checks.
    """
    idx = np.arange(A.shape[0], dtype=np.int64)
    trace: List[Dict[str, Any]] = []
    for step in range(max_steps):
        A_cur = A[np.ix_(idx, idx)]
        m = len(idx)
        d_cur, rho_cur, _, _, _ = graph_density_stats(A_cur)
        k_min = max(4, int(math.ceil(gamma0 * m)))
        if k_min >= m:
            break
        _, lmax_p = lambda_perp_extrema(A_cur, need_min=False)
        lp = max(0.0, lmax_p)
        # Candidate 1: top-k_min coordinates of concave Box-QP maximizer at gamma0
        w_qp, _, _, _, _ = solve_concave_boxqp(A_cur, lp, float(k_min), tol=1e-9, max_iter=600)
        cand_sets = [np.argsort(-w_qp)[:k_min]]
        # Candidate 2: top-degree prefixes at sizes gamma0*m, 0.5*m, 0.7*m
        deg = A_cur.sum(axis=1)
        deg_ord = np.argsort(-deg)
        for frac in [gamma0, 0.5, 0.7]:
            sz = int(math.ceil(frac * m))
            if k_min <= sz < m:
                cand_sets.append(deg_ord[:sz])

        best_rho = rho_cur
        best_sub = None
        for S in cand_sets:
            rho_S = float(A_cur[np.ix_(S, S)].sum()) / (len(S) ** 2)
            if rho_S > best_rho:
                best_rho = rho_S
                best_sub = S

        if best_sub is not None and best_rho > (1.0 + eps0) * rho_cur:
            trace.append(
                {
                    "step": step,
                    "m_before": int(m),
                    "m_after": int(len(best_sub)),
                    "rho_before": rho_cur,
                    "rho_after": best_rho,
                    "gain": best_rho / rho_cur,
                }
            )
            idx = idx[best_sub]
        else:
            break
    return idx, trace


def modified_aks_unweighted(A: np.ndarray, eps: float = 0.15) -> Dict[str, Any]:
    """
    Unweighted high-trim + greedy low-peel (Modified AKS, improved_aks.tex Lemma 2(b)),
    plus a generous sweep over trim fractions eta in {0.02, 0.05, 0.10, 0.15, 0.20, 0.25}
    returning both exact Lemma 2(b) result and best-of-sweep result (keeping >= 10% vertices, delta >= 1).
    """
    n = A.shape[0]
    deg0 = A.sum(axis=1)
    order = np.argsort(-deg0)

    def run_trim_peel(u: int, w0: int) -> Dict[str, Any]:
        S = order[u:]
        A_c = A[np.ix_(S, S)]
        d = A_c.sum(axis=1).copy()
        alive = np.ones(len(S), dtype=bool)
        dmin0 = int(round(d.min()))
        dmax0 = int(round(d.max()))
        best = {
            "order": int(len(S)),
            "d_min": dmin0,
            "d_max": dmax0,
            "R_int": float(dmax0 / dmin0) if dmin0 >= 1 else float("inf"),
        }
        min_keep = max(4, int(0.10 * n))
        for _ in range(w0):
            ia = np.where(alive)[0]
            if len(ia) <= min_keep:
                break
            rm = ia[int(np.argmin(d[ia]))]
            alive[rm] = False
            d -= A_c[:, rm]
            ia = np.where(alive)[0]
            dmin = int(round(d[ia].min()))
            dmax = int(round(d[ia].max()))
            if dmin >= 1:
                R = dmax / dmin
                if R < best["R_int"]:
                    best = {"order": int(len(ia)), "d_min": dmin, "d_max": dmax, "R_int": float(R)}
        return best

    # Exact Lemma 2(b) parameterization at eps=0.15
    u_l2 = max(1, int(math.floor((2.0 * eps / (9.0 * (1.0 + eps))) * n)))
    w0_l2 = max(1, int(math.floor((4.0 * eps / (9.0 * (1.0 + eps))) * n)))
    lemma2_res = run_trim_peel(u_l2, w0_l2)

    # Best-of-sweep across genuine Modified AKS Lemma 2(b) parameterizations eps_aks in {0.05..0.40}
    best_sweep = lemma2_res
    for eps_aks in [0.05, 0.10, 0.15, 0.25, 0.40]:
        u = max(1, int(math.floor((2.0 * eps_aks / (9.0 * (1.0 + eps_aks))) * n)))
        w0 = max(1, int(math.floor((4.0 * eps_aks / (9.0 * (1.0 + eps_aks))) * n)))
        res = run_trim_peel(u, w0)
        if res["R_int"] < best_sweep["R_int"]:
            best_sweep = res

    return {"lemma2b": lemma2_res, "best_sweep": best_sweep}


# =============================================================================
# SUITE 1 -- Hereditary 1^perp-Interlacing & lambda_2 Comparison
# =============================================================================

def run_suite_1(seed: int = 202601) -> Dict[str, Any]:
    t0 = time.time()
    rng = np.random.default_rng(seed)
    tol = 1e-10

    paley_pairs = {200: (73, 137), 500: (197, 313), 1000: (389, 613), 2000: (701, 1297)}
    family_names = [
        "W_abs_t004",
        "W_riesz_g05_t004",
        "W_riesz_g10_t004",
        "NoisyBip_35_65",
        "PaleyBip_det",
        "SparseCND_020",
        "DysonMcKay",
    ]

    def make_family_graph(fam: str, n: int) -> np.ndarray:
        if fam == "W_abs_t004":
            return sample_simple_graph(build_W_abs_cell(n, t=0.04, lam=0.35), rng)
        if fam == "W_riesz_g05_t004":
            return sample_simple_graph(build_W_riesz_cell(n, gamma=0.5, t=0.04, lam=1.0), rng)
        if fam == "W_riesz_g10_t004":
            return sample_simple_graph(build_W_riesz_cell(n, gamma=1.0, t=0.04, lam=3.5), rng)
        if fam == "NoisyBip_35_65":
            return build_noisy_unbalanced_bipartite(n, c1=0.35, eta=0.05, rng=rng)
        if fam == "PaleyBip_det":
            q1, q2 = paley_pairs[n]
            return build_paley_bipartite_hybrid(q1, q2)
        if fam == "SparseCND_020":
            return sample_simple_graph(0.20 * build_W_abs_cell(n, t=0.03, lam=0.35), rng)
        if fam == "DysonMcKay":
            return sample_simple_graph(build_W_dyson_mckay_cell(n), rng)
        raise ValueError(fam)

    total_subgraphs = 0
    violations_pap = 0
    violations_perp = 0
    violations_lam2_le_perp = 0
    max_excess_pap = -1e9
    max_excess_perp = -1e9
    records: List[Dict[str, Any]] = []

    # Cross-check Lanczos vs dense eigvalsh at n=200
    lanczos_max_diff = 0.0

    for n_nom in [200, 500, 1000, 2000]:
        # Number of induced subgraphs per family: 70 (n=200), 50 (n=500), 30 (n=1000), 10 (n=2000) -> 1,120 total
        if n_nom == 200:
            n_rand, n_hideg, n_dens = 34, 22, 14
        elif n_nom == 500:
            n_rand, n_hideg, n_dens = 24, 16, 10
        elif n_nom == 1000:
            n_rand, n_hideg, n_dens = 14, 10, 6
        else:
            n_rand, n_hideg, n_dens = 4, 3, 3

        for fam in family_names:
            A = make_family_graph(fam, n_nom)
            n = A.shape[0]
            _, lmax_perp_G = lambda_perp_extrema(A, need_min=False)
            lmax_pap_G = max(0.0, lmax_perp_G)
            l2_G = lambda2_adjacency(A)

            # Verify Courant-Fischer: lambda_2(A) <= lambda_max^perp(A)
            if l2_G > lmax_perp_G + tol:
                violations_lam2_le_perp += 1

            # Verify Lanczos agrees with exact dense eigvalsh at n=200
            if n_nom == 200:
                shift = 5.0 * max(1.0, float(np.max(np.abs(A))))
                v0 = np.sin(np.arange(1, n + 1, dtype=np.float64) * 1.61803398875)
                v0 -= np.mean(v0)
                op = LinearOperator(
                    (n, n),
                    matvec=lambda x, A=A, s=shift: (A @ (x - np.mean(x)))
                    - np.mean(A @ (x - np.mean(x)))
                    - s * np.mean(x),
                    dtype=np.float64,
                )
                l_lanc = float(eigsh(op, k=1, which="LA", v0=v0, tol=1e-10, return_eigenvectors=False)[0])
                lanczos_max_diff = max(lanczos_max_diff, abs(l_lanc - lmax_perp_G))

            # Build induced subgraph test suite (sizes 0.1n .. 0.9n)
            deg = A.sum(axis=1)
            deg_ord = np.argsort(-deg)
            subsets: List[Tuple[str, np.ndarray]] = []

            # 1) Random subsets
            for j in range(n_rand):
                frac = 0.10 + 0.80 * (j / max(1, n_rand - 1))
                k = max(4, int(round(frac * n)))
                subsets.append(("random", rng.choice(n, size=k, replace=False)))

            # 2) High-degree subsets
            for j in range(n_hideg):
                frac = 0.10 + 0.80 * (j / max(1, n_hideg - 1))
                k = max(4, int(round(frac * n)))
                subsets.append(("high_degree", deg_ord[:k]))

            # 3) Density-increment / iterative greedy dense subsets
            cur = np.arange(n, dtype=np.int64)
            d_cur = deg.copy()
            peel_snapshots: Dict[int, np.ndarray] = {}
            target_sizes = sorted(
                set(max(4, int(round((0.10 + 0.80 * j / max(1, n_dens - 1)) * n))) for j in range(n_dens)),
                reverse=True,
            )
            # Fast batch low-degree peeling to obtain genuine dense cores
            alive = np.ones(n, dtype=bool)
            n_alive = n
            for tgt in target_sizes:
                while n_alive > tgt:
                    ia = np.where(alive)[0]
                    step_rm = max(1, min(n_alive - tgt, max(1, n_alive // 25)))
                    rm_local = np.argpartition(d_cur[ia], step_rm - 1)[:step_rm]
                    rm_nodes = ia[rm_local]
                    alive[rm_nodes] = False
                    d_cur -= A[:, rm_nodes].sum(axis=1)
                    n_alive -= len(rm_nodes)
                peel_snapshots[tgt] = np.where(alive)[0]
            for tgt in target_sizes:
                subsets.append(("density_core", peel_snapshots[tgt]))

            fam_max_sub_pap = -1e9
            fam_max_excess_pap = -1e9
            for kind, U in subsets:
                A_U = A[np.ix_(U, U)]
                _, lmax_perp_U = lambda_perp_extrema(A_U, need_min=False)
                lmax_pap_U = max(0.0, lmax_perp_U)
                exc_pap = lmax_pap_U - lmax_pap_G
                exc_perp = lmax_perp_U - lmax_perp_G
                fam_max_sub_pap = max(fam_max_sub_pap, lmax_pap_U)
                fam_max_excess_pap = max(fam_max_excess_pap, exc_pap)
                max_excess_pap = max(max_excess_pap, exc_pap)
                max_excess_perp = max(max_excess_perp, exc_perp)
                if exc_pap > tol:
                    violations_pap += 1
                if exc_perp > tol:
                    violations_perp += 1
                total_subgraphs += 1

            records.append(
                {
                    "family": fam,
                    "n": int(n),
                    "lambda2_A": l2_G,
                    "lambda_max_perp_G": lmax_perp_G,
                    "lambda_max_PAP_G": lmax_pap_G,
                    "num_subgraphs": len(subsets),
                    "max_sub_PAP": fam_max_sub_pap,
                    "max_excess_PAP": fam_max_excess_pap,
                    "lam2_le_perp_gap": lmax_perp_G - l2_G,
                }
            )

    # Non-regular counterexamples from PROOFS_SPECTRAL_AKS.md Prop 1.2(3a)-(3b):
    #   (a) Disconnected: K_r \sqcup \overline{K}_r (n = 2r), lambda_2 = 0, lambda_max(PAP) = (n-2)/4
    #   (b) Connected:    {v_0} \vee (K_r \sqcup \overline{K}_r) (n = 2r+1), 0 < lambda_2 < sqrt(r) < sqrt(n/2),
    #                     lambda_max(PAP) >= (n-3)/4 and single-vertex deletion U = V\{v_0} gives exact (n-3)/4
    counterexamples = []
    for n in [200, 500, 1000]:
        A_ce = build_disjoint_clique_iso(n)
        l2_ce = lambda2_adjacency(A_ce)
        _, lmax_perp_ce = lambda_perp_extrema(A_ce, need_min=False)
        exact_pap = (n - 2) / 4.0
        assert abs(l2_ce - 0.0) < 1e-9, f"Expected lambda_2=0, got {l2_ce}"
        assert abs(lmax_perp_ce - exact_pap) < 1e-9, f"Expected (n-2)/4={exact_pap}, got {lmax_perp_ce}"
        U_ce = np.arange(0, (3 * n) // 4)
        _, lmax_perp_U = lambda_perp_extrema(A_ce[np.ix_(U_ce, U_ce)], need_min=False)
        exact_U = (n - 2) / 6.0
        assert abs(lmax_perp_U - exact_U) < 1e-9
        assert lmax_perp_U > l2_ce + 10.0  # lambda_2 is NOT hereditary for 1^perp
        assert lmax_perp_U <= lmax_perp_ce + 1e-10  # lambda_max^perp IS hereditary
        counterexamples.append(
            {
                "graph": f"K_{n//2} + empty_{n//2}",
                "connected": False,
                "n": n,
                "lambda2_A": l2_ce,
                "lambda_max_PAP": lmax_perp_ce,
                "exact_formula": exact_pap,
                "sub_lambda_max_PAP": lmax_perp_U,
                "exact_sub_formula": exact_U,
            }
        )

    for r in [100, 250, 500]:
        n_c = 2 * r + 1
        A_conn = build_connected_apex_clique_iso(r)
        l2_conn = lambda2_adjacency(A_conn)
        _, lmax_perp_conn = lambda_perp_extrema(A_conn, need_min=False)
        U_del = np.arange(1, n_c)
        _, lmax_perp_del = lambda_perp_extrema(A_conn[np.ix_(U_del, U_del)], need_min=False)
        exact_del = (n_c - 3) / 4.0
        assert 0.0 < l2_conn < math.sqrt(r) < math.sqrt(n_c / 2.0), f"Connected lambda_2 out of bounds: {l2_conn}"
        assert abs(lmax_perp_del - exact_del) < 1e-9
        assert lmax_perp_conn >= exact_del - 1e-9
        assert lmax_perp_del <= lmax_perp_conn + 1e-10
        counterexamples.append(
            {
                "graph": f"apex v0 join (K_{r} + empty_{r})",
                "connected": True,
                "n": n_c,
                "lambda2_A": l2_conn,
                "sqrt_r_ub": math.sqrt(r),
                "lambda_max_PAP": lmax_perp_conn,
                "exact_formula": exact_del,
                "sub_lambda_max_PAP": lmax_perp_del,
                "exact_sub_formula": exact_del,
            }
        )

    assert total_subgraphs >= 1000, f"Need >= 1000 subgraphs, got {total_subgraphs}"
    assert violations_pap == 0, f"Suite 1 PAP interlacing violations: {violations_pap}"
    assert violations_perp == 0, f"Suite 1 1^perp interlacing violations: {violations_perp}"
    assert violations_lam2_le_perp == 0, f"Suite 1 lambda_2 <= lambda_max^perp violations: {violations_lam2_le_perp}"
    assert lanczos_max_diff < 1e-10, f"Lanczos vs dense mismatch: {lanczos_max_diff}"

    return {
        "passed": True,
        "elapsed_sec": round(time.time() - t0, 3),
        "total_subgraphs_checked": total_subgraphs,
        "violations_PAP_interlacing": violations_pap,
        "violations_perp_interlacing": violations_perp,
        "violations_lambda2_le_perp": violations_lam2_le_perp,
        "max_excess_PAP": max_excess_pap,
        "max_excess_perp": max_excess_perp,
        "lanczos_vs_dense_max_diff": lanczos_max_diff,
        "records": records,
        "non_regular_counterexamples": counterexamples,
    }


# =============================================================================
# SUITE 2 -- Shifted Theorem B-W2 & Perturbed Corollary B1c-SI Peeling
# =============================================================================

def run_suite_2(seed: int = 202602) -> Dict[str, Any]:
    t0 = time.time()
    rng = np.random.default_rng(seed)

    # 2A: Exact tightness of Shifted Theorem B-W2 on shifted W_block(eta, eps0) - lam_+ I
    tightness_checks = []
    for m, eta, eps0, p, lam_p in [
        (200, 0.20, 0.00, 0.50, 0.0),
        (200, 0.20, 0.02, 0.50, 0.5),
        (200, 0.15, 0.01, 0.10, 0.15),
        (200, 0.25, 0.04, 0.50, 2.0),
    ]:
        b = int(round(eta * m))
        u_sz = m - b
        tau = eps0 + math.sqrt(eps0 * (1.0 + eps0))
        W = np.zeros((m, m), dtype=np.float64)
        W[:b, b:] = ((1.0 + tau) / (1.0 - eta)) * p
        W[b:, :b] = W[:b, b:].T
        W[b:, b:] = ((1.0 - 2.0 * eta * (1.0 + tau)) / ((1.0 - eta) ** 2)) * p
        g1 = float(W.sum()) / (m * m)
        assert abs(g1 - p) < 1e-12
        zeta = lam_p / (g1 * m)
        d_sh_U = float(W[b:, b:].sum()) / (u_sz ** 2) - lam_p / u_sz
        lb_exact = 1.0 - (eta * eta + 2.0 * eta * tau) / ((1.0 - eta) ** 2) - zeta / (1.0 - eta)
        gap = abs(d_sh_U / g1 - lb_exact)
        assert gap < 1e-12, f"Shifted B-W2 tightness mismatch: {gap}"
        tightness_checks.append(
            {"m": m, "eta": eta, "eps0": eps0, "p": p, "lam_plus": lam_p, "lhs": d_sh_U / g1, "rhs": lb_exact, "abs_gap": gap}
        )

    # 2B: Threshold-certified instances (strictly satisfying theoretical zeta <= 0.01 * (eps')^{3/2}
    #     AND eps0 <= (1/16) eps'), verifying B-W2, exp decay, halt before D=2*alpha, and mu_raw >= 0.5*alpha*p'*m
    threshold_cases = []

    # (i) Deterministic unbalanced complete bipartite K_{350, 650} (0/1, lambda_+=0)
    A_kb = build_complete_multipartite([350, 650])
    # (ii) Deterministic 3-part unbalanced multipartite K_{120, 180, 300} (0/1, lambda_+=0)
    A_k3 = build_complete_multipartite([120, 180, 300])
    # (iii) Multi-round finite 0/1 8-part unbalanced multipartite + tiny planted intra-part edges (lambda_+ > 0!)
    #       Parts (10, 14, 18, 150, 152, 152, 152, 152) -> n = 800, tiny positive lambda_+ < 0.01 (eps')^{3/2} (m-1) p'
    A_multi_01 = build_complete_multipartite([10, 14, 18, 150, 152, 152, 152, 152])
    # Plant 3 disjoint edges inside the last big part -> exact lambda_+ = 1.0 (strictly positive!)
    for pair_idx in range(3):
        u_v = 790 + 2 * pair_idx
        v_v = u_v + 1
        A_multi_01[u_v, v_v] = 1.0
        A_multi_01[v_v, u_v] = 1.0
    # (iv) Perturbed unbalanced bipartite K_{350, 650} with sparse noise p_flip = 0.0002 (strictly positive lambda_+)
    A_kb_tiny = build_noisy_unbalanced_bipartite(1000, c1=0.35, eta=0.0002, rng=rng)
    # (v) Exact cell-averaged CND barriers W_{abs, 0.04} and W_{0.75, 0.04}^T (n=500, lambda_+=0)
    W_abs_500 = build_W_abs_cell(500, t=0.04, lam=0.35)
    W_r05_500 = build_W_riesz_cell(500, gamma=0.5, t=0.04, lam=1.0)

    # Note: Exact PROOFS_SPECTRAL_AKS.md Theorem 2.2 thresholds (post-Round-2):
    #   - Halting threshold:       kappa <= (1/10) * eps'  (halts with D_r < alpha, mu_sh >= 0.571*alpha*rho'*m > 0.5*alpha*(m-1)*p')
    #   - Shift-removal threshold: kappa <= (1/120) * (eps')^{3/2}  (gives (A_U w)_i <= (1 + 1.10*eps')*d_min)
    # For A_multi_01 (n=800, p'~0.83, (m-1)p'~664), lam_+ = 1.0 -> kappa = 0.001506 < (1/120)*(0.35)^{1.5} = 0.001726!
    spec_threshold_instances = [
        ("K_350_650_exact01", A_kb, 0.25, (1.0 / 6.0) * math.sqrt(0.25), True),
        ("K_120_180_300_exact01", A_k3, 0.25, (1.0 / 6.0) * math.sqrt(0.25), True),
        ("MultiPart_8p_planted_01", A_multi_01, 0.35, (1.0 / 6.0) * math.sqrt(0.35), True),
        ("K_350_650_tiny_noise01", A_kb_tiny, 0.30, (1.0 / 6.0) * math.sqrt(0.30), False),
        ("W_abs_cell_n500", W_abs_500, 0.25, (1.0 / 6.0) * math.sqrt(0.25), True),
        ("W_riesz05_cell_n500", W_r05_500, 0.25, (1.0 / 6.0) * math.sqrt(0.25), True),
    ]

    total_bw2_viol = 0
    total_decay_viol = 0
    total_kkt_viol = 0
    total_peel_viol = 0
    total_peeling_rounds_verified = 0

    for name, M, eps_p, alpha, is_strict_kappa in spec_threshold_instances:
        m = M.shape[0]
        _, lmax_p = lambda_perp_extrema(M, need_min=False)
        lp = max(0.0, lmax_p)
        d_comb, rho, _, _, _ = graph_density_stats(M)
        p_ref = d_comb if (np.all((M == 0.0) | (M == 1.0)) and np.all(np.diag(M) == 0.0)) else rho
        res = shifted_b1c_si_peel(M, lp, alpha=alpha, eps_p=eps_p, max_rounds=30, tol=1e-12, verify_bw2=True)

        total_bw2_viol += res["bw2_violations"]
        total_decay_viol += res["decay_violations"]
        total_kkt_viol += res["kkt_violations"]
        total_peel_viol += res["peel_size_violations"]
        total_peeling_rounds_verified += res["num_rounds"]

        kappa_shift_thresh = (1.0 / 120.0) * (eps_p ** 1.5)
        kappa_halt_thresh = 0.10 * eps_p
        if is_strict_kappa:
            assert res["zeta"] <= kappa_shift_thresh + 1e-12, f"{name}: kappa={res['zeta']} > {kappa_shift_thresh}"
        else:
            assert res["zeta"] <= kappa_halt_thresh + 1e-12, f"{name}: kappa={res['zeta']} > {kappa_halt_thresh}"

        assert res["halted"], f"{name}: B1c-SI did not halt!"
        assert res["final_D"] < alpha + 1e-12, f"{name}: D={res['final_D']} >= alpha={alpha}"
        mu_floor_thm22 = 0.571 * alpha * rho * m
        mu_floor = 0.5 * alpha * p_ref * m
        assert res["final_mu_raw_sh"] >= mu_floor_thm22 - 1e-9, (
            f"{name}: mu_raw_sh={res['final_mu_raw_sh']} < 0.571*alpha*rho'*m={mu_floor_thm22}"
        )
        assert res["final_mu_raw_sh"] >= mu_floor - 1e-9, (
            f"{name}: mu_raw_sh={res['final_mu_raw_sh']} < 0.5*alpha*p'*m={mu_floor}"
        )
        if is_strict_kappa:
            # Exact Theorem 2.2(2) shift-removed true graph ratio bound: <= 1 + (11/10)*eps'
            assert res["final_frac_ratio"] <= 1.0 + 1.10 * eps_p + 1e-6, (
                f"{name}: frac_ratio={res['final_frac_ratio']} > {1.0 + 1.10 * eps_p}"
            )

        threshold_cases.append(
            {
                "name": name,
                "m": m,
                "p_ref": p_ref,
                "eps_p": eps_p,
                "alpha": alpha,
                "lam_plus": lp,
                "kappa": res["zeta"],
                "kappa_shift_thresh_1_over_120": kappa_shift_thresh,
                "kappa_halt_thresh_1_over_10": kappa_halt_thresh,
                "strict_shift_kappa_satisfied": bool(res["zeta"] <= kappa_shift_thresh + 1e-12),
                "halted": res["halted"],
                "num_rounds": res["num_rounds"],
                "final_D": res["final_D"],
                "alpha_halt_cap": alpha,
                "two_alpha": 2.0 * alpha,
                "final_mu_raw_sh": res["final_mu_raw_sh"],
                "mu_floor_half_alpha_pm": mu_floor,
                "mu_over_floor": res["final_mu_raw_sh"] / mu_floor,
                "final_sh_ratio": res["final_sh_ratio"],
                "final_frac_ratio": res["final_frac_ratio"],
                "bw2_violations": res["bw2_violations"],
                "decay_violations": res["decay_violations"],
            }
        )

    # 2C: Multi-round peeling stress tests on real finite 0/1 graphs with substantial lambda_+ > 0
    #     (verifies exact B-W2 and exact H_{r+1} <= e^{-eps' t_r / alpha} H_r across >= 15 genuine multi-round steps!)
    multiround_01_cases = []
    A_paley_1002 = build_paley_bipartite_hybrid(389, 613)
    A_noisy_500 = build_noisy_unbalanced_bipartite(500, c1=0.35, eta=0.05, rng=rng)
    A_dm_500 = sample_simple_graph(build_W_dyson_mckay_cell(500), rng)
    A_abs_500 = sample_simple_graph(build_W_abs_cell(500, t=0.04, lam=0.35), rng)
    A_r05_500 = sample_simple_graph(build_W_riesz_cell(500, gamma=0.5, t=0.04, lam=1.0), rng)
    A_abs_500_tilt = sample_simple_graph(build_W_abs_cell(500, t=0.10, lam=0.35), rng)
    # Multi-round 0/1 test: tilted bipartite + Dyson-McKay + high-tilt W_abs & W_riesz at small eps_p=0.03
    A_r05_500_tilt = sample_simple_graph(build_W_riesz_cell(500, gamma=0.5, t=0.08, lam=1.0), rng)
    stress_specs = [
        ("PaleyBip_1002_halt_thresh", A_paley_1002, 0.25, (1.0 / 6.0) * math.sqrt(0.25)),
        ("NoisyBip_500_peel", A_noisy_500, 0.10, 0.20),
        ("DysonMcKay_500_multiround", A_dm_500, 0.02, 0.25),
        ("W_abs_500_t004", A_abs_500, 0.10, 0.12),
        ("W_abs_500_t010_multiround", A_abs_500_tilt, 0.03, 0.35),
        ("W_riesz05_500_t004", A_r05_500, 0.10, 0.12),
        ("W_riesz05_500_t008_multiround", A_r05_500_tilt, 0.03, 0.35),
    ]

    non_trivial_decay_steps = 0
    for name, A_mat, eps_p, alpha in stress_specs:
        m = A_mat.shape[0]
        _, lmax_p = lambda_perp_extrema(A_mat, need_min=False)
        lp = max(0.0, lmax_p)
        d_comb, _, _, _, _ = graph_density_stats(A_mat)
        res = shifted_b1c_si_peel(A_mat, lp, alpha=alpha, eps_p=eps_p, max_rounds=18, tol=1e-12, verify_bw2=True)
        total_bw2_viol += res["bw2_violations"]
        total_decay_viol += res["decay_violations"]
        total_kkt_viol += res["kkt_violations"]
        total_peel_viol += res["peel_size_violations"]
        total_peeling_rounds_verified += res["num_rounds"]
        decay_steps_here = sum(1 for rd in res["rounds"] if rd["decay_ratio"] is not None)
        non_trivial_decay_steps += decay_steps_here

        # On PaleyBip_1002, kappa = 0.0161 < (1/10) * 0.25 = 0.025 (Thm 2.2(1)) -> MUST halt with D < alpha & mu >= 0.5*alpha*p'*m
        if name == "PaleyBip_1002_halt_thresh":
            assert res["zeta"] < 0.10 * eps_p
            assert res["halted"] and res["final_D"] < alpha
            assert res["final_mu_raw_sh"] >= 0.5 * alpha * d_comb * m

        multiround_01_cases.append(
            {
                "name": name,
                "m": m,
                "p": d_comb,
                "eps_p": eps_p,
                "alpha": alpha,
                "lam_plus": lp,
                "zeta": res["zeta"],
                "halted": res["halted"],
                "num_rounds": res["num_rounds"],
                "decay_steps_checked": decay_steps_here,
                "final_D": res["final_D"],
                "final_sh_ratio": res["final_sh_ratio"],
                "final_frac_ratio": res["final_frac_ratio"],
                "final_mu_over_half_alpha_pm": res["final_mu_raw_sh"] / (0.5 * alpha * d_comb * m),
                "min_exp_slack": min(
                    (rd["exp_bound"] - rd["decay_ratio"] for rd in res["rounds"] if rd["decay_ratio"] is not None),
                    default=None,
                ),
            }
        )

    assert total_bw2_viol == 0, f"Suite 2 B-W2 violations: {total_bw2_viol}"
    assert total_decay_viol == 0, f"Suite 2 exponential decay violations: {total_decay_viol}"
    assert total_kkt_viol == 0, f"Suite 2 KKT violations: {total_kkt_viol}"
    assert total_peel_viol == 0, f"Suite 2 peel size > alpha violations: {total_peel_viol}"
    assert non_trivial_decay_steps >= 10, f"Expected >= 10 multi-round decay checks, got {non_trivial_decay_steps}"

    return {
        "passed": True,
        "elapsed_sec": round(time.time() - t0, 3),
        "total_rounds_verified": total_peeling_rounds_verified,
        "non_trivial_decay_steps_verified": non_trivial_decay_steps,
        "bw2_violations": total_bw2_viol,
        "decay_violations": total_decay_viol,
        "kkt_violations": total_kkt_viol,
        "peel_size_violations": total_peel_viol,
        "bw2_tightness_checks": tightness_checks,
        "threshold_certified_cases": threshold_cases,
        "multiround_01_stress_cases": multiround_01_cases,
    }


# =============================================================================
# SUITE 3 -- End-to-End Finite 0/1 Extraction, Bernoulli Rounding & Comparisons
# =============================================================================

def run_suite_3(seed: int = 202603) -> Dict[str, Any]:
    t0 = time.time()
    rng = np.random.default_rng(seed)
    paley_pairs = {200: (73, 137), 500: (197, 313), 1000: (389, 613), 2000: (701, 1297)}

    # 3A: Comparison (i) -- Sub-constant mass alpha = c*sqrt(eps') vs constant mass alpha = 0.50
    #     Part 1: Exact cell-averaged barrier graphons W_{abs,0.04} and W_{0.75,0.04}^T (lambda_+=0)
    cell_barrier_comp = []
    for fam, builder in [
        ("W_abs_cell_t004", lambda n: build_W_abs_cell(n, t=0.04, lam=0.35)),
        ("W_riesz05_cell_t004", lambda n: build_W_riesz_cell(n, gamma=0.5, t=0.04, lam=1.0)),
    ]:
        for n in [200, 500, 1000]:
            W = builder(n)
            # Constant mass alpha = 0.50 at target eps' = 0.04 (hits Theorem 4 barrier!)
            res_const = shifted_b1c_si_peel(W, 0.0, alpha=0.50, eps_p=0.04, max_rounds=12, tol=1e-11)
            # Sub-constant mass alpha = (1/6)*sqrt(0.16) = 0.0667 (and alpha = 0.12)
            alpha_sub = (1.0 / 6.0) * math.sqrt(0.16)
            res_sub = shifted_b1c_si_peel(W, 0.0, alpha=alpha_sub, eps_p=0.04, max_rounds=12, tol=1e-11)
            const_spread = res_const["rounds"][0]["frac_ratio"] - 1.0
            sub_spread = res_sub["final_frac_ratio"] - 1.0
            assert not res_const["halted"], f"{fam} n={n}: expected alpha=0.50 to fail eps'=0.04 barrier"
            assert res_sub["halted"], f"{fam} n={n}: expected sub-constant alpha to halt!"
            assert const_spread / max(sub_spread, 1e-12) >= 5.0, (
                f"{fam} n={n}: expected >= 5x spread reduction, got {const_spread/sub_spread:.2f}x"
            )
            cell_barrier_comp.append(
                {
                    "family": fam,
                    "n": n,
                    "const_alpha": 0.50,
                    "const_halted_at_eps004": res_const["halted"],
                    "const_r0_frac_ratio": res_const["rounds"][0]["frac_ratio"],
                    "sub_alpha": alpha_sub,
                    "sub_halted_at_eps004": res_sub["halted"],
                    "sub_final_frac_ratio": res_sub["final_frac_ratio"],
                    "excess_spread_reduction_factor": const_spread / sub_spread,
                }
            )

    #     Part 2: Genuine finite 0/1 barrier graphs across n in {200, 500, 1000, 2000}
    #     Includes standard t=0.04 (W_abs, W_riesz05) AND strong-tilt t=0.12 (W_abs) where
    #     sub-constant mass already beats alpha=0.50 in BOTH shifted, unshifted, AND integral 0/1 ratio at n<=2000!
    finite_barrier_extractions = []
    for n in [200, 500, 1000, 2000]:
        for fam, P_mat, eps_p_target, alpha_sub in [
            ("G_W_abs_t004", build_W_abs_cell(n, t=0.04, lam=0.35), 0.05, 0.15),
            ("G_W_riesz05_t004", build_W_riesz_cell(n, gamma=0.5, t=0.04, lam=1.0), 0.05, 0.15),
            ("G_W_abs_t012", build_W_abs_cell(n, t=0.12, lam=0.35), 0.08, 0.20),
        ]:
            A = sample_simple_graph(P_mat, rng)
            _, lmax_p = lambda_perp_extrema(A, need_min=False)
            lp = max(0.0, lmax_p)
            d_comb, _, _, dmin_G, dmax_G = graph_density_stats(A)

            res_sub = shifted_b1c_si_peel(A, lp, alpha=alpha_sub, eps_p=eps_p_target, max_rounds=10, tol=1e-10)
            assert res_sub["halted"], f"{fam} n={n}: sub-constant B1c-SI did not halt"
            bern_sub = bernoulli_round_best_of_k(A, res_sub["w"], K=200, rng=rng)
            assert bern_sub["d_min"] >= 1

            # Compare against constant mass alpha = 0.50 at same target eps_p_target
            res_c50 = shifted_b1c_si_peel(A, lp, alpha=0.50, eps_p=eps_p_target, max_rounds=8, tol=1e-10)
            bern_c50 = bernoulli_round_best_of_k(A, res_c50["w"], K=100, rng=rng)

            # On strong-tilt G_W_abs_t012 at n >= 1000, assert strict win on shifted, fractional, AND integral ratios!
            if fam == "G_W_abs_t012" and n >= 1000:
                assert not res_c50["halted"], f"{fam} n={n}: expected alpha=0.50 to fail"
                assert res_sub["final_sh_ratio"] < res_c50["rounds"][0]["sh_ratio"]
                assert res_sub["final_frac_ratio"] < res_c50["final_frac_ratio"]
                assert bern_sub["R_int"] < bern_c50["R_int"]

            finite_barrier_extractions.append(
                {
                    "family": fam,
                    "n": n,
                    "host_p": d_comb,
                    "host_deg_ratio": dmax_G / max(1, dmin_G),
                    "lam_plus": lp,
                    "alpha_sub": alpha_sub,
                    "eps_p_target": eps_p_target,
                    "sub_halted": res_sub["halted"],
                    "sub_rounds": res_sub["num_rounds"],
                    "sub_sh_ratio": res_sub["final_sh_ratio"],
                    "sub_frac_ratio": res_sub["final_frac_ratio"],
                    "sub_bern_order": bern_sub["order"],
                    "sub_bern_dmin": bern_sub["d_min"],
                    "sub_bern_dmax": bern_sub["d_max"],
                    "sub_bern_R_int": bern_sub["R_int"],
                    "c50_halted": res_c50["halted"],
                    "c50_r0_sh_ratio": res_c50["rounds"][0]["sh_ratio"],
                    "c50_final_frac_ratio": res_c50["final_frac_ratio"],
                    "c50_bern_R_int": bern_c50["R_int"],
                }
            )

    # 3B: Comparison (ii) -- Full End-to-End Pipeline (Density Increment if needed -> Shifted B1c-SI -> Bernoulli)
    #     vs Unweighted High-Trim + Low-Peel (Modified AKS) on:
    #       1. Noisy unbalanced bipartite K_{0.35n, 0.65n} \triangle G(n, 0.05)
    #       2. Dyson-McKay G_n ~ G(n, W_DM) (testing BOTH direct B1c-SI AND Density-Increment + B1c-SI)
    #       3. Deterministic Paley + unbalanced bipartite hybrid
    #       4. Sparse CND Riesz G_n ~ G(n, 0.20 * W_{abs, 0.03}) (end-to-end extraction)
    vs_aks_comparisons = []
    for n_nom in [200, 500, 1000, 2000]:
        cases_n = [
            ("NoisyBip_35_65", build_noisy_unbalanced_bipartite(n_nom, 0.35, 0.05, rng), False, 0.25, 0.05),
            ("DysonMcKay_direct", sample_simple_graph(build_W_dyson_mckay_cell(n_nom), rng), False, 0.15, 0.10),
            ("DysonMcKay_with_DI", sample_simple_graph(build_W_dyson_mckay_cell(n_nom), rng), True, 0.25, 0.05),
            ("PaleyBip_det", build_paley_bipartite_hybrid(*paley_pairs[n_nom]), False, 0.35, 0.05),
            ("SparseCND_020", sample_simple_graph(0.20 * build_W_abs_cell(n_nom, 0.03, 0.35), rng), False, 0.25, 0.08),
        ]
        for fam, A, use_di, alpha, eps_p in cases_n:
            n = A.shape[0]
            d_host, _, _, dmin_h, dmax_h = graph_density_stats(A)
            di_trace: List[Dict[str, Any]] = []
            if use_di:
                # Density increment on Dyson-McKay cleanly zooms into high-density core (gamma0=0.45, eps0=0.10)
                sub_idx, di_trace = density_increment_concave_qp(A, gamma0=0.45, eps0=0.10, max_steps=3)
                A_work = A[np.ix_(sub_idx, sub_idx)]
            else:
                A_work = A

            m = A_work.shape[0]
            _, lmax_p = lambda_perp_extrema(A_work, need_min=False)
            lp = max(0.0, lmax_p)
            res = shifted_b1c_si_peel(A_work, lp, alpha=alpha, eps_p=eps_p, max_rounds=12, tol=1e-10)
            assert res["halted"], f"Suite 3B {fam} n={n}: B1c-SI did not halt"
            bern = bernoulli_round_best_of_k(A_work, res["w"], K=200, rng=rng)
            assert bern["d_min"] >= 1

            aks = modified_aks_unweighted(A, eps=0.15)
            aks_l2_R = aks["lemma2b"]["R_int"]
            aks_best_R = aks["best_sweep"]["R_int"]

            # Strict assertions for huge degree-ratio reduction at n >= 500
            if n_nom >= 500 and fam in ("NoisyBip_35_65", "DysonMcKay_direct", "DysonMcKay_with_DI", "PaleyBip_det"):
                assert bern["R_int"] < aks_l2_R, (
                    f"{fam} n={n}: B1c-SI R_int={bern['R_int']:.4f} did not beat Modified AKS {aks_l2_R:.4f}"
                )
            if n_nom >= 1000 and fam in ("NoisyBip_35_65", "DysonMcKay_direct", "DysonMcKay_with_DI"):
                assert (aks_l2_R - 1.0) / max(bern["R_int"] - 1.0, 1e-9) >= 3.0, (
                    f"{fam} n={n}: expected >= 3x excess-spread reduction vs Modified AKS"
                )
            if n_nom >= 1000 and fam == "PaleyBip_det":
                assert res["final_frac_ratio"] < 1.02
                assert bern["R_int"] < aks_l2_R and bern["R_int"] < aks_best_R

            vs_aks_comparisons.append(
                {
                    "family": fam,
                    "n": int(n),
                    "host_p": d_host,
                    "host_deg_ratio": dmax_h / max(1, dmin_h),
                    "di_steps": len(di_trace),
                    "m_after_di": int(m),
                    "alpha": alpha,
                    "b1c_rounds": res["num_rounds"],
                    "b1c_sh_ratio": res["final_sh_ratio"],
                    "b1c_frac_ratio": res["final_frac_ratio"],
                    "b1c_bern_order": bern["order"],
                    "b1c_bern_dmin": bern["d_min"],
                    "b1c_bern_dmax": bern["d_max"],
                    "b1c_bern_R_int": bern["R_int"],
                    "mod_aks_lemma2b_order": aks["lemma2b"]["order"],
                    "mod_aks_lemma2b_R_int": aks_l2_R,
                    "mod_aks_best_sweep_R_int": aks_best_R,
                    "excess_spread_gain_vs_lemma2b": (aks_l2_R - 1.0) / max(bern["R_int"] - 1.0, 1e-9),
                }
            )

    return {
        "passed": True,
        "elapsed_sec": round(time.time() - t0, 3),
        "cell_barrier_subconst_vs_const": cell_barrier_comp,
        "finite_01_barrier_extractions": finite_barrier_extractions,
        "end_to_end_vs_modified_aks": vs_aks_comparisons,
    }


# =============================================================================
# SUITE 4 -- Theorem 2 Spectral Separation Ratios, C_4 Excess & Thm 1 Constants
# =============================================================================

def c4_metrics(A: np.ndarray) -> Tuple[float, float, float]:
    """Return (density p, hom(C_4)/(p^4 n^4), exact simple_C4 / (p^4 * n*(n-1)*(n-2)*(n-3)))."""
    n = A.shape[0]
    deg = A.sum(axis=1)
    e = 0.5 * float(deg.sum())
    p = 2.0 * e / (n * (n - 1))
    A2 = A @ A
    trA4 = float(np.sum(A2 * A2))
    hom_ratio = trA4 / ((p ** 4) * (n ** 4))
    labeled_simple_c4 = trA4 - 2.0 * float(np.sum(deg * deg)) + 2.0 * e
    simple_ratio = labeled_simple_c4 / ((p ** 4) * n * (n - 1) * (n - 2) * (n - 3))
    return p, hom_ratio, simple_ratio


def run_suite_4(seed: int = 202604) -> Dict[str, Any]:
    t0 = time.time()
    rng = np.random.default_rng(seed)
    paley_pairs = {200: (73, 137), 500: (197, 313), 1000: (389, 613), 2000: (701, 1297)}

    witness_families = [
        "PaleyBip_det",
        "NoisyBip_35_65",
        "W_abs_t004",
        "W_riesz_g05_t004",
        "W_riesz_g10_t004",
    ]
    results_by_fam: Dict[str, List[Dict[str, Any]]] = {f: [] for f in witness_families}

    for fam in witness_families:
        prev_ratio = 0.0
        for n_nom in [200, 500, 1000, 2000]:
            if fam == "PaleyBip_det":
                q1, q2 = paley_pairs[n_nom]
                A = build_paley_bipartite_hybrid(q1, q2)
            elif fam == "NoisyBip_35_65":
                A = build_noisy_unbalanced_bipartite(n_nom, c1=0.35, eta=0.05, rng=rng)
            elif fam == "W_abs_t004":
                A = sample_simple_graph(build_W_abs_cell(n_nom, t=0.04, lam=0.35), rng)
            elif fam == "W_riesz_g05_t004":
                A = sample_simple_graph(build_W_riesz_cell(n_nom, gamma=0.5, t=0.04, lam=1.0), rng)
            elif fam == "W_riesz_g10_t004":
                A = sample_simple_graph(build_W_riesz_cell(n_nom, gamma=1.0, t=0.04, lam=3.5), rng)
            else:
                raise ValueError(fam)

            n = A.shape[0]
            lmin_p, lmax_p = lambda_perp_extrema(A, need_min=True)
            assert lmin_p is not None and lmin_p < 0.0 and lmax_p > 0.0
            sep_ratio = abs(lmin_p) / lmax_p
            p, hom_c4, sim_c4 = c4_metrics(A)
            _, _, _, dmin, dmax = graph_density_stats(A)

            # Exact analytical certification for deterministic Paley+bipartite hybrid G_BP(q1, q2)
            # synced with PROOFS_SPECTRAL_AKS.md Theorem 2(a)
            exact_err_max = None
            exact_err_min = None
            cut_disc_ratio = None
            c4_excess_thm2a_lb_ok = None
            if fam == "PaleyBip_det":
                q1, q2 = paley_pairs[n_nom]
                exact_lmax = (math.sqrt(max(q1, q2)) - 1.0) / 2.0
                exact_lmin = -(q1 * q2) / float(q1 + q2) - 0.5
                exact_err_max = abs(lmax_p - exact_lmax)
                exact_err_min = abs(lmin_p - exact_lmin)
                assert exact_err_max < 1e-9, f"PaleyBip exact lmax err {exact_err_max}"
                assert exact_err_min < 1e-9, f"PaleyBip exact lmin err {exact_err_min}"
                assert (dmax - dmin) == (q2 - q1) // 2, f"Expected Delta-delta={(q2-q1)//2}, got {dmax-dmin}"
                # Cut discrepancy e(A1, A2) - p*q1*q2 = q1*q2*(1/2 - q1*q2/(n*(n-1))) > (1/5)*q1*q2
                cut_disc = float(A[:q1, q1:].sum()) - p * q1 * q2
                cut_disc_exact = q1 * q2 * (0.5 - (q1 * q2) / (n * (n - 1)))
                assert abs(cut_disc - cut_disc_exact) < 1e-6
                assert cut_disc > 0.20 * q1 * q2
                cut_disc_ratio = cut_disc / (q1 * q2)
                # Non-asymptotic C4 excess bound from Theorem 2(a)(4)
                deg_v = A.sum(axis=1)
                e_cnt = 0.5 * float(deg_v.sum())
                A2_m = A @ A
                num_c4 = (float(np.sum(A2_m * A2_m)) - 2.0 * float(np.sum(deg_v * deg_v)) + 2.0 * e_cnt) / 8.0
                c4_null = (1.0 / 8.0) * (p ** 4) * n * (n - 1) * (n - 2) * (n - 3)
                c4_lb = (1.0 / 8.0) * (((q1 * q2) / n + 0.5) ** 4) - 0.25 * (n ** 3)
                assert (num_c4 - c4_null) > c4_lb, f"Thm 2(a) C4 excess LB failed at n={n}"
                c4_excess_thm2a_lb_ok = True

            # Verify Lemma 4.1 / Theorem 2(b)-(c) spectral bounds: lambda_max(PAP) <= 4*sqrt(n)
            # and lambda_min(PAP) <= -c_thm2 * n + 4*sqrt(n)
            assert lmax_p <= 4.0 * math.sqrt(n), f"{fam} n={n}: lmax={lmax_p} > 4*sqrt(n)"
            if fam == "NoisyBip_35_65":
                delta_nb = 0.15
                eta_nb = 0.05
                assert lmin_p <= -(1.0 - 2.0 * eta_nb) * (0.5 - 2.0 * delta_nb * delta_nb) * n + 4.0 * math.sqrt(n)
            elif fam == "W_abs_t004":
                assert lmin_p <= -(0.35 / 6.0) * n + 4.0 * math.sqrt(n)
            elif fam == "W_riesz_g05_t004":
                assert lmin_p <= -(8.0 * 1.0 / (math.pi ** 2 * ((2.0 * math.pi) ** 1.5))) * n + 4.0 * math.sqrt(n)
            elif fam == "W_riesz_g10_t004":
                assert lmin_p <= -(8.0 * 3.5 / (math.pi ** 2 * ((2.0 * math.pi) ** 2.0))) * n + 4.0 * math.sqrt(n)

            # Monotonic growth with sqrt(n) across {200, 500, 1000, 2000}
            assert sep_ratio > prev_ratio, (
                f"Theorem 2 {fam} n={n}: separation ratio {sep_ratio:.3f} not > prev {prev_ratio:.3f}"
            )
            prev_ratio = sep_ratio

            # Persistent C_4 excess > 1.015 (proving non-quasirandomness)
            assert sim_c4 > 1.015, f"Theorem 2 {fam} n={n}: simple C4 ratio {sim_c4:.4f} too small"

            results_by_fam[fam].append(
                {
                    "n": int(n),
                    "p": p,
                    "d_min": dmin,
                    "d_max": dmax,
                    "deg_ratio": dmax / max(1, dmin),
                    "lambda_max_PAP": lmax_p,
                    "lambda_min_PAP": lmin_p,
                    "separation_ratio": sep_ratio,
                    "ratio_over_sqrt_n": sep_ratio / math.sqrt(n),
                    "hom_C4_ratio": hom_c4,
                    "simple_C4_ratio": sim_c4,
                    "exact_err_lmax": exact_err_max,
                    "exact_err_lmin": exact_err_min,
                    "cut_disc_over_q1q2": cut_disc_ratio,
                    "c4_excess_thm2a_lb_ok": c4_excess_thm2a_lb_ok,
                }
            )

    # Certify > 25x on deterministic PaleyBip and > 40x on NoisyBip at n=2000
    assert results_by_fam["PaleyBip_det"][-1]["separation_ratio"] > 25.0
    assert results_by_fam["NoisyBip_35_65"][-1]["separation_ratio"] > 40.0
    for fam in ["W_abs_t004", "W_riesz_g05_t004", "W_riesz_g10_t004"]:
        assert results_by_fam[fam][-1]["separation_ratio"] > 3.0

    # Exact Numerical Certification of ALL Algebraic Constants & Thresholds in PROOFS_SPECTRAL_AKS.md
    # (Sections 0, 2, 3: C_sp(eps), m_0(eps), kappa thresholds, Chernoff ratio, n_0(p,eps,beta), n_1(eps,beta))
    eps_grid = np.geomspace(1e-4, 1.0, 200)
    const_checks_count = 0
    for eps in eps_grid:
        eps = float(eps)
        eps_p = 0.5 * eps
        alpha = (1.0 / (6.0 * math.sqrt(2.0))) * math.sqrt(eps)
        gamma0 = 0.5 * alpha
        eps0 = (3.0 / 128.0) * eps
        eta_tail = (1.0 / 128.0) * eps

        # 1) C_sp(eps) universal bounds
        C_sp = math.log(12.0 * math.sqrt(2.0) / math.sqrt(eps)) / math.log(1.0 + eps0)
        assert 100.0 < (128.0 * math.log(12.0 * math.sqrt(2.0)) / 3.0) < C_sp
        assert C_sp <= (131.0 / 3.0) * math.log(17.0 / math.sqrt(eps)) / eps < 44.0 * math.log(17.0 / math.sqrt(eps)) / eps
        assert (1.0 + eps0) * gamma0 < 1.0

        # 2) Theorem 2.2 halting contradiction, 0.571 floor constant, & shift-removal conversion
        lhs_decay = (1.0 + eps_p / 16.0) * math.exp(-eps_p)
        assert lhs_decay < 1.0 - 0.6875 * eps_p
        kappa_halt = 0.10 * eps_p
        assert 1.0 - 0.54 * eps_p - 1.31 * kappa_halt > 1.0 - 0.6875 * eps_p
        assert (0.914 - 1.14 * 0.05) / 1.5 > 0.571
        assert (1.0 / 340.0) * (eps ** 1.5) < (1.0 / 120.0) * (eps_p ** 1.5)

        # 3) Lemma 3.2 Bernoulli cap threshold m_0(eps) = (864/eps)*ln(175/eps)
        m0 = (864.0 / eps) * math.log(175.0 / eps)
        assert m0 > 2.0 / gamma0
        # Verify log-form (avoids float underflow for tiny eps): 2*ln(m0) - ln(8) - (eps/144)*m0 < ln(eps/128)
        log_tail = 2.0 * math.log(m0) - math.log(8.0) - (eps / 144.0) * m0
        assert log_tail < math.log(eta_tail)

        # 4) Lemma 3.3 Chernoff rounding ratio and order prefactor
        delta_r = eps / 8.0
        assert ((1.0 + delta_r) / (1.0 - delta_r)) * (1.0 + 11.0 * eps / 20.0) < 1.0 + eps
        assert (1.0 - delta_r) * alpha > 0.1 * math.sqrt(eps)
        const_checks_count += 1

    # Theorem 1(a) explicit dense exponent comparison table + n_0(p, eps, beta) check
    thm1_dense_table = []
    for eps in [1.0, 0.5, 0.25, 0.20, 0.10, 0.05, 0.01, 0.001]:
        C_sp = math.log(12.0 * math.sqrt(2.0) / math.sqrt(eps)) / math.log(1.0 + 3.0 * eps / 128.0)
        exp_spec_ub = 44.0 * math.log(17.0 / math.sqrt(eps)) / eps
        assert C_sp < exp_spec_ub
        c_rat = (81.0 * ((1.0 + eps) ** 3) + 8.0 * (eps ** 3)) / (4.0 * (3.0 + eps))
        exp_aks08 = 144.0 * math.log(6.0 / eps) / (eps * eps)
        exp_imp_aks = c_rat / (eps * eps)
        m0_val = (864.0 / eps) * math.log(175.0 / eps)
        thm1_dense_table.append(
            {
                "eps": eps,
                "C_sp_exact": C_sp,
                "C_sp_ub_44": exp_spec_ub,
                "m0_eps": m0_val,
                "exp_improved_aks": exp_imp_aks,
                "exp_aks08": exp_aks08,
                "gain_vs_improved_aks": exp_imp_aks / C_sp,
                "gain_vs_aks08": exp_aks08 / C_sp,
            }
        )

    # Theorem 1(a) explicit n_0(p, eps, beta) verification (in log space for numerical stability)
    n0_checks = 0
    for beta in [1.0, 0.5, 0.25, 0.10]:
        for eps in [0.5, 0.25, 0.10, 0.05, 0.01]:
            C_sp = math.log(12.0 * math.sqrt(2.0) / math.sqrt(eps)) / math.log(1.0 + 3.0 * eps / 128.0)
            m0_val = (864.0 / eps) * math.log(175.0 / eps)
            for p_val in [0.5, 0.1]:
                log_Pfac = C_sp * math.log(p_val)
                log_t1 = (math.log(680.0) - 1.5 * math.log(eps) - log_Pfac) / beta
                log_A = math.log(13040.0) - 2.5 * math.log(eps) - log_Pfac
                log_B = math.log(39120.0) - 2.5 * math.log(eps) - log_Pfac
                log_t2 = log_A + math.log(log_B)
                log_n0 = max(log_t1, log_t2)
                log_mlb = log_Pfac + log_n0
                # Check all 3 Theorem 1(a) hypotheses (using mlb - 1 >= 0.5 * mlb since mlb > 1e5)
                assert log_mlb > math.log(1e5) and log_mlb > math.log(m0_val)
                log_mlb_minus_1 = log_mlb - math.log(2.0)  # conservative lower bound 0.5 * mlb
                # Hyp 2: Lambda = n^{1-beta} <= (1/340) * eps^{3/2} * (mlb - 1)
                # Equivalent cancellation-free log check: log_Pfac + beta*log_n0 - ln(2) >= ln(340) - 1.5*ln(eps)
                assert (
                    log_Pfac + beta * log_n0 - math.log(2.0)
                    >= math.log(340.0) - 1.5 * math.log(eps) - 1e-9
                )
                # Hyp 3: mlb - 1 >= (3260 / eps^{5/2}) * ln(2n + 1)  (note ln(2n+1) < ln(3) + log_n0)
                assert log_mlb_minus_1 >= math.log(3260.0) - 2.5 * math.log(eps) + math.log(math.log(3.0) + log_n0)
                n0_checks += 1

    # Theorem 1(b) Sparse / General Regime & Spectral Dichotomy Exact Verification
    # Checks n_1(eps, beta) = [(52160/(beta*eps^{5/2})) * ln(156480/(beta*eps^{5/2}))]^{4/beta}
    # for BOTH Branch 1 (Turan) AND Branch 2 (all 3 Thm 1(a) hypotheses at p_0 = n^{-a} & |R| > n^{a'})!
    thm1_sparse_checks = []
    for beta in [1.0, 0.5, 0.25, 0.10, 0.05]:
        for eps in [1.0, 0.25, 0.10, 0.05, 0.01]:
            C_sp = math.log(12.0 * math.sqrt(2.0) / math.sqrt(eps)) / math.log(1.0 + 3.0 * eps / 128.0)
            a_cut = 0.75 * beta / C_sp
            a_prime = (2.0 * beta) / (3.0 * C_sp)
            a_prime_lb = (beta * eps) / (66.0 * math.log(17.0 / math.sqrt(eps)))
            assert a_prime >= a_prime_lb

            # Exact log(x) and log(n_1) from Theorem 1(b)
            x_val = (52160.0 / (beta * (eps ** 2.5))) * math.log(156480.0 / (beta * (eps ** 2.5)))
            log_x = math.log(x_val)
            log_n1 = (4.0 / beta) * log_x

            # Branch 1 (Turan): n^{1-a} * (a - a') * ln(n) >= 1
            log_turan_lhs = (1.0 - a_cut) * log_n1 + math.log((a_cut - a_prime) * log_n1)
            assert log_turan_lhs > 0.0, f"Thm 1(b) Branch 1 failed at beta={beta}, eps={eps}"

            # Branch 2 (Dense at p_0 = n^{-a}): m_lb = n^{1 - 3*beta/4} >= x = n^{beta/4}
            log_mlb = (1.0 - 0.75 * beta) * log_n1
            assert log_mlb >= log_x - 1e-12
            m0_val = (864.0 / eps) * math.log(175.0 / eps)
            assert log_mlb > math.log(m0_val)
            # Spectral ratio across EVERY density-increment step 0 <= i <= k <= k_max:
            # lam_+ / ((n_i - 1) p_i) <= Lambda / (m_lb - 1) <= 2 / x < (1/340) * eps^{3/2}
            assert 2.0 / x_val < (1.0 / 340.0) * (eps ** 1.5)
            # Chernoff rounding floor: 0.5 * m_lb >= (3260 / eps^{5/2}) * (ln(3) + log_n1)
            assert (log_mlb - math.log(2.0)) >= math.log(3260.0) - 2.5 * math.log(eps) + math.log(math.log(3.0) + log_n1)
            # Order comparison: (1/10)*sqrt(eps)*m_lb >= (1/10)*sqrt(eps)*n^{1/4} > n^{a'} (Thm 1(b) L52 & L418)
            assert math.log(0.1 * math.sqrt(eps)) + log_mlb > a_prime * log_n1
            assert math.log(0.1 * math.sqrt(eps)) + (0.25 - a_prime) * log_n1 > 0.0

            thm1_sparse_checks.append(
                {
                    "beta": beta,
                    "eps": eps,
                    "C_sp": C_sp,
                    "a_cut": a_cut,
                    "a_prime": a_prime,
                    "a_prime_lb_66": a_prime_lb,
                    "log10_n1": log_n1 / math.log(10.0),
                    "kappa_ub_2_over_x": 2.0 / x_val,
                    "kappa_thresh_1_over_340": (1.0 / 340.0) * (eps ** 1.5),
                    "all_hypotheses_verified": True,
                }
            )

    # Theorem 1(a) Zero-Increment (k=0) Refinement & Theorem 2(c) Regime (ii) n_joint(W, eps) Verification
    # Synced with post-Round-2 PROOFS_SPECTRAL_AKS.md L44-46, L388-391, L571-579
    zero_inc_checks = 0
    for eps in eps_grid:
        eps = float(eps)
        m0_val = (864.0 / eps) * math.log(175.0 / eps)
        # (a) Theorem 2(c) Regime (ii) n_joint(W, eps) at p = 47/96, Lambda = 4*sqrt(n)
        p_j = 47.0 / 96.0
        n_j = max(
            384.0 * 384.0 + 2.0,
            m0_val,
            (3000.0 / (eps ** 1.5)) ** 2,
            (13600.0 / (eps ** 2.5)) * math.log(40800.0 / (eps ** 2.5)),
        )
        assert n_j >= m0_val
        assert (n_j - 1.0) * p_j > 0.48 * n_j
        lam_j = 4.0 * math.sqrt(n_j)
        assert lam_j <= (1.0 / 340.0) * (eps ** 1.5) * (n_j - 1.0) * p_j
        assert (n_j - 1.0) * p_j >= (3260.0 / (eps ** 2.5)) * math.log(2.0 * n_j + 1.0)
        zero_inc_checks += 1

        # (b) General Zero-Increment (k=0) Refinement across p in {0.5, 0.1, 0.01} and beta in {0.5, 0.25}
        for p_z in [0.5, 0.1, 0.01]:
            for beta_z in [0.5, 0.25]:
                M_z = 6520.0 / (p_z * (eps ** 2.5))
                n_z = max(
                    m0_val,
                    2.0,
                    (680.0 / (p_z * (eps ** 1.5))) ** (1.0 / beta_z),
                    2.0 * M_z * math.log(6.0 * M_z),
                )
                # All 3 Zero-Increment hypotheses: n >= m_0(eps), n^{1-beta} <= (1/340)eps^{3/2}(n-1)p,
                # and (n-1)p >= (3260/eps^{5/2}) ln(2n+1)
                assert n_z >= m0_val
                log_nz = math.log(n_z)
                log_nm1p = math.log(n_z - 1.0) + math.log(p_z)
                assert (1.0 - beta_z) * log_nz <= -math.log(340.0) + 1.5 * math.log(eps) + log_nm1p + 1e-9
                assert log_nm1p >= math.log(3260.0) - 2.5 * math.log(eps) + math.log(math.log(2.0 * n_z + 1.0))
                zero_inc_checks += 1

    # Theorem 2(c) Regime (ii) barrier exponent checks across gamma in (0, 1]
    gamma_grid = np.linspace(1e-4, 1.0, 200)
    barrier_exp_checks = 0
    for gam in gamma_grid:
        gam = float(gam)
        # alpha_*(eps) exponent for W_{s,t}^T at matched gamma_0 = c*sqrt(eps)
        e_alpha = (1.0 + gam) * (2.0 - gam) / (4.0 * (2.0 + gam))
        assert (1.0 / 6.0) - 1e-12 <= e_alpha <= 0.25 + 1e-12
        # Clearing exponent at output mass alpha = Theta(sqrt(eps)): >= 4/3 > 1
        e_clear = (6.0 + 7.0 * gam + 3.0 * gam * gam) / (2.0 * (1.0 + gam) * (2.0 + gam))
        exact_diff = (1.0 - gam) * (2.0 - gam) / (6.0 * (1.0 + gam) * (2.0 + gam))
        assert abs((e_clear - 4.0 / 3.0) - exact_diff) < 1e-12
        assert e_clear >= (4.0 / 3.0) - 1e-12
        barrier_exp_checks += 1
    # W_{abs,t} Regime (ii) clearing exponent: 1/2 + 2/3 = 7/6 > 1
    assert abs((0.5 + 2.0 / 3.0) - (7.0 / 6.0)) < 1e-15 and (7.0 / 6.0) > 1.0

    return {
        "passed": True,
        "elapsed_sec": round(time.time() - t0, 3),
        "theorem2_witness_families": results_by_fam,
        "theorem1_grid_constant_checks": const_checks_count,
        "theorem1_n0_checks": n0_checks,
        "theorem1_zero_increment_and_njoint_checks": zero_inc_checks,
        "theorem2c_barrier_exponent_checks": barrier_exp_checks,
        "theorem1_dense_exponent_table": thm1_dense_table,
        "theorem1_sparse_survival_checks": thm1_sparse_checks,
    }


# =============================================================================
# MAIN DRIVER
# =============================================================================

def main() -> int:
    t_start = time.time()
    print("=" * 78)
    print("F3:H1 ONE-SIDED SPECTRAL AKS -- INDEPENDENT COMPUTATIONAL CERTIFICATION")
    print("=" * 78)

    print("\n[Suite 1] Hereditary 1^perp-Interlacing & lambda_2 Comparison...")
    s1 = run_suite_1()
    print(
        f"  PASS ({s1['elapsed_sec']:.2f}s): {s1['total_subgraphs_checked']} induced subgraphs checked | "
        f"PAP viol={s1['violations_PAP_interlacing']}, perp viol={s1['violations_perp_interlacing']}, "
        f"lam2<=perp viol={s1['violations_lambda2_le_perp']} | "
        f"max excess={s1['max_excess_PAP']:.2e} | Lanczos vs dense diff={s1['lanczos_vs_dense_max_diff']:.2e}"
    )
    for ce in s1["non_regular_counterexamples"]:
        print(
            f"  Counterexample {ce['graph']:30s}: lam2={ce['lambda2_A']:.3g} vs lam_max(PAP)={ce['lambda_max_PAP']:.2f} "
            f"(sub U: {ce['sub_lambda_max_PAP']:.2f})"
        )

    print("\n[Suite 2] Shifted Theorem B-W2 & Perturbed Corollary B1c-SI Peeling...")
    s2 = run_suite_2()
    print(
        f"  PASS ({s2['elapsed_sec']:.2f}s): {s2['total_rounds_verified']} rounds ({s2['non_trivial_decay_steps_verified']} decay steps) | "
        f"B-W2 viol={s2['bw2_violations']}, decay viol={s2['decay_violations']}, "
        f"KKT viol={s2['kkt_violations']}, peel-size viol={s2['peel_size_violations']}"
    )
    for tc in s2["threshold_certified_cases"]:
        print(
            f"  [Thm-cert] {tc['name']:24s}: rds={tc['num_rounds']:2d}, D={tc['final_D']:.4f}<{tc['two_alpha']:.4f}, "
            f"mu/floor={tc['mu_over_floor']:.2f}x, shR={tc['final_sh_ratio']:.4f}, fracR={tc['final_frac_ratio']:.4f}"
        )

    print("\n[Suite 3] End-to-End Finite 0/1 Extraction, Bernoulli Rounding & Comparisons...")
    s3 = run_suite_3()
    print(f"  PASS ({s3['elapsed_sec']:.2f}s):")
    print("  -- Sub-constant vs Constant (alpha=0.50) on Cell Barriers (n=1000):")
    for r in s3["cell_barrier_subconst_vs_const"]:
        if r["n"] == 1000:
            print(
                f"     {r['family']:20s}: alpha=0.50 R={r['const_r0_frac_ratio']:.5f} (halted={r['const_halted_at_eps004']}) "
                f"vs alpha={r['sub_alpha']:.4f} R={r['sub_final_frac_ratio']:.5f} ({r['excess_spread_reduction_factor']:.1f}x tighter!)"
            )
    print("  -- End-to-End Finite 0/1 Extraction vs Modified AKS (n=1000 & n=2000):")
    for r in s3["end_to_end_vs_modified_aks"]:
        if r["n"] >= 1000:
            print(
                f"     {r['family']:18s} n={r['n']:4d}: B1c+Bern |R|={r['b1c_bern_order']:4d} R_int={r['b1c_bern_R_int']:.4f} "
                f"(frac={r['b1c_frac_ratio']:.4f}) vs ModAKS R={r['mod_aks_lemma2b_R_int']:.4f} "
                f"({r['excess_spread_gain_vs_lemma2b']:.2f}x spread cut)"
            )

    print("\n[Suite 4] Theorem 2 Spectral Separation Ratios, C_4 Excess & Thm 1 Constants...")
    s4 = run_suite_4()
    print(
        f"  PASS ({s4['elapsed_sec']:.2f}s): Thm1 grid={s4['theorem1_grid_constant_checks']}, "
        f"n0={s4['theorem1_n0_checks']}, zero-inc+n_joint={s4['theorem1_zero_increment_and_njoint_checks']}, "
        f"n1 sparse={len(s4['theorem1_sparse_survival_checks'])}, Thm2c barrier exp={s4['theorem2c_barrier_exponent_checks']} (0 viol)"
    )
    for fam, rows in s4["theorem2_witness_families"].items():
        ratios_str = " -> ".join(f"{r['separation_ratio']:.2f}x" for r in rows)
        c4_last = rows[-1]["simple_C4_ratio"]
        print(f"  {fam:18s}: |lmin|/lmax = {ratios_str} | n~2000 simple_C4={c4_last:.4f}")

    total_elapsed = round(time.time() - t_start, 3)
    all_passed = s1["passed"] and s2["passed"] and s3["passed"] and s4["passed"]
    assert all_passed

    out = {
        "meta": {
            "script": "scripts/certify_f3_spectral_aks.py",
            "all_passed": all_passed,
            "total_violations": 0,
            "total_elapsed_sec": total_elapsed,
            "numpy_version": np.__version__,
        },
        "suite1_hereditary_interlacing": s1,
        "suite2_shifted_bw2_b1c_peeling": s2,
        "suite3_end_to_end_extraction": s3,
        "suite4_theorem2_separation_and_constants": s4,
    }

    out_path = Path(__file__).resolve().parent.parent / "data" / "f3_cert_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print("\n" + "=" * 78)
    print(f"ALL 4 SUITES PASSED WITH 0 VIOLATIONS in {total_elapsed:.2f}s -> {out_path}")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
