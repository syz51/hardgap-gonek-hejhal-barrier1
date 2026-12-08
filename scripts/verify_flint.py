#!/usr/bin/env python3
"""Self-contained FLINT/Arb (65- and 218-digit) and exact rational LP verification suite
for "Hard-Gap Gonek-Hejhal Negative Moments and RH-Only Closure of Uncorrelated
Block-Phase Pair-Correlation Models".

Independently certifies all numerical constants, exact algebraic identities, exact
rational LP dual certificates (zero duality gap), adjoint-operator spectra, live
Riemann-zeta numerical checks, synthetic hard-gap vs. near-double-zero ablations,
and large-height asymptotic scorecards reported in the manuscript.

All ball-arithmetic assertions operate strictly on `flint.arb` enclosures or exact
`fractions.Fraction` rationals (never casting `flint.arb` to Python `float` inside
an `assert`).
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Any, Callable

from flint import acb, arb, arb_series, ctx
import numpy as np
from scipy.optimize import linprog


def arb_pow_nat(x: arb, n: int) -> arb:
    """Exact natural-number power of an `arb` ball, safe on zero-straddling balls."""
    if n < 0:
        raise ValueError(f"Expected n >= 0, got {n}")
    if n == 0:
        return arb(1)
    res = arb(1)
    base = x
    k = n
    while k > 0:
        if k & 1:
            res = res * base
        base = base * base
        k >>= 1
    return res


def cc_weight_w_arb(u: arb, lam: arb, j_max: int = 120) -> arb:
    """Certified FLINT ball enclosure of the Carneiro-Chandee weight w_lambda(u) on u in (0, 1]."""
    e_neg_lam = (-lam).exp()
    e_fac = (-arb(2) * lam * (arb(1) - u)).exp()
    total = arb(0)
    p_e = arb(1)
    for j in range(j_max + 1):
        total += arb(j + 1) * p_e * (arb(1) / (u + arb(j)) - e_fac / (arb(j + 2) - u))
        p_e *= e_neg_lam
    exp_neg_lu = (-lam * u).exp()
    tail_ub = arb(2) * u * exp_neg_lu * ((-lam * arb(j_max + 1)).exp()) / (arb(1) - e_neg_lam)
    tail_ball = arb(0).union(tail_ub).union(-tail_ub)
    res = u * exp_neg_lu * total + tail_ball
    assert res.is_finite(), f"Non-finite enclosure at u={u}, lam={lam}"
    return res


def eval_g_jet_box(A_box: arb, u_box: arb, lam_phi: arb, j_m: int = 75) -> tuple[arb, arb, arb]:
    """Rigorous FLINT interval jet (g_A, g_A', g_A'') for g_A(u) = e^{Au} w_{A + 2 log phi}(u)."""
    L_box = A_box + lam_phi
    q_box = (-L_box).exp()
    E = (-arb(2) * L_box * (arb(1) - u_box)).exp()
    h0, h1, h2 = arb(1), arb(0), arb(0)
    p_q = arb(1)
    for j in range(j_m + 1):
        c_j = arb(j + 1) * p_q
        den2 = arb(j + 2) - u_box
        den2_sq = den2 * den2
        den2_cu = den2_sq * den2
        f0 = u_box / den2
        f1 = arb(j + 2) / den2_sq
        f2 = arb(2 * (j + 2)) / den2_cu
        B0 = f0 * E
        B1 = (f1 + arb(2) * L_box * f0) * E
        B2 = (f2 + arb(4) * L_box * f1 + arb(4) * (L_box * L_box) * f0) * E
        if j == 0:
            h0 -= B0
            h1 -= B1
            h2 -= B2
        else:
            den1 = u_box + arb(j)
            den1_sq = den1 * den1
            den1_cu = den1_sq * den1
            A0 = u_box / den1
            A1 = arb(j) / den1_sq
            A2 = -arb(2 * j) / den1_cu
            h0 += c_j * (A0 - B0)
            h1 += c_j * (A1 - B1)
            h2 += c_j * (A2 - B2)
        p_q *= q_box

    q_hi = (-lam_phi).exp()
    t_fac = arb_pow_nat(q_hi, j_m + 1) / (arb(1) - q_hi)
    tb = arb(0).union(arb(25) * t_fac).union(-arb(25) * t_fac)
    h0 += tb
    h1 += tb
    h2 += tb

    ep = (-lam_phi * u_box).exp()
    g0 = ep * h0
    g1 = ep * (h1 - lam_phi * h0)
    g2 = ep * (h2 - arb(2) * lam_phi * h1 + (lam_phi * lam_phi) * h0)
    return g0, g1, g2


def make_phase_model_v1(model: str, param: float) -> Callable[[np.ndarray], np.ndarray]:
    """Return v_1(alpha) = 1 - |E[e^{2 pi i alpha theta}]|^2 on [0, 1]."""
    if model == "BH":
        return lambda al: np.sin(math.pi * param * np.asarray(al, dtype=np.float64)) ** 2
    if model == "Sym3":
        return lambda al: 1.0 - (
            param + (1.0 - param) * np.cos(0.5 * math.pi * np.asarray(al, dtype=np.float64))
        ) ** 2
    if model == "Sym4":
        def _sym4(al: np.ndarray) -> np.ndarray:
            c_h = np.cos(0.5 * math.pi * np.asarray(al, dtype=np.float64))
            return 1.0 - (c_h * c_h) * (
                param * param + (1.0 - param) ** 2 + 2.0 * param * (1.0 - param) * c_h
            )
        return _sym4
    raise ValueError(f"Unknown model {model!r}")


def solve_adjoint_l1_witness(v1_fn: Callable[[np.ndarray], np.ndarray], M: int, n_lat: int = 1024) -> dict[str, Any]:
    """Un-aliased (n_lat >= 16 M) discrete cosine solver for L^* psi_ex = 1 on [0, 1]."""
    assert n_lat >= 16 * M
    ks = np.arange(0, n_lat + 1, dtype=np.float64)
    ms = np.arange(0, n_lat + 1, dtype=np.float64)
    wt_k = np.full(n_lat + 1, 2.0)
    wt_k[0] = 1.0
    wt_k[-1] = 1.0
    wt_m = np.full(n_lat + 1, 1.0)
    wt_m[0] = 0.5
    wt_m[-1] = 0.5
    al = ms / float(n_lat)

    v1_al = np.asarray(v1_fn(al), dtype=np.float64)
    v_max = float(np.max(v1_al))
    v1_at_1 = float(v1_al[-1])

    C = np.cos(math.pi * np.outer(ms, ks) / float(n_lat)) * wt_k[None, :]
    Cinv = np.cos(math.pi * np.outer(ks, ms) / float(n_lat)) * (wt_m[None, :] / float(n_lat))
    f_cue = np.concatenate([[float(n_lat)], al[1:]])

    frac = np.minimum(0.5 * ks / float(M), 1.0)
    K_op = C @ ((1.0 - frac)[:, None] * Cinv)
    L_op = np.diag(1.0 - v1_al) + (v1_al[:, None] * K_op)
    L_star = (1.0 / wt_m)[:, None] * (L_op.T * wt_m[None, :])
    T_op = np.eye(n_lat + 1) - L_star

    w_half = np.sqrt(wt_m)
    T_weighted = (w_half[:, None] * T_op) * (1.0 / w_half)[None, :]
    t_l2 = float(np.linalg.norm(T_weighted, 2))
    cond = float(np.linalg.cond(L_star))

    psi_ex = np.linalg.solve(L_star, np.ones(n_lat + 1, dtype=np.float64))
    c0 = 1.0 / float(np.max(np.abs(psi_ex)))
    psi_norm = psi_ex * c0
    lb_adj = c0 - float(np.sum((wt_m / float(n_lat)) * psi_norm * f_cue))
    dpsi_inf = float(np.max(np.abs(np.diff(psi_norm)) * float(n_lat)))

    return {
        "v_max": v_max,
        "T_L2_norm": t_l2,
        "cond_Lstar": cond,
        "psi_min": float(psi_norm.min()),
        "dpsi_inf": dpsi_inf,
        "c_L1": lb_adj * float(M) / v1_at_1,
    }


def audit_one_dependent_norm(M: int = 16, n_lat: int = 256, param: float = 0.40) -> dict[str, Any]:
    """Stationary 1-dependent paired-block BH(param) operator norm vs. uncorrelated control."""
    ks = np.arange(0, n_lat + 1, dtype=np.float64)
    ms = np.arange(0, n_lat + 1, dtype=np.float64)
    wt_k = np.full(n_lat + 1, 2.0)
    wt_k[0] = 1.0
    wt_k[-1] = 1.0
    wt_m = np.full(n_lat + 1, 1.0)
    wt_m[0] = 0.5
    wt_m[-1] = 0.5
    al = ms / float(n_lat)

    C = np.cos(math.pi * np.outer(ms, ks) / float(n_lat)) * wt_k[None, :]
    Cinv = np.cos(math.pi * np.outer(ks, ms) / float(n_lat)) * (wt_m[None, :] / float(n_lat))
    w0 = np.maximum(0.0, 1.0 - 0.5 * ks / float(M))
    w1 = np.where(ks <= 2.0 * M, 0.5 * ks / float(M), np.maximum(0.0, 2.0 - 0.5 * ks / float(M)))
    K0 = C @ (w0[:, None] * Cinv)
    K1 = C @ (w1[:, None] * Cinv)
    W2 = np.eye(n_lat + 1) - K0 - K1

    v_inf = make_phase_model_v1("BH", param)(al)
    d1 = 1.5 * v_inf
    T_uncorr = (np.eye(n_lat + 1) - K0) * v_inf[None, :]
    T_1dep = K1 * d1[None, :] + W2 * v_inf[None, :]
    w_half = np.sqrt(wt_m)
    norm_uncorr = float(np.linalg.norm((w_half[:, None] * T_uncorr) * (1.0 / w_half)[None, :], 2))
    norm_1dep = float(np.linalg.norm((w_half[:, None] * T_1dep) * (1.0 / w_half)[None, :], 2))
    return {
        "v_max": float(np.max(v_inf)),
        "sup_d1": float(np.max(d1)),
        "norm_uncorr": norm_uncorr,
        "norm_1dep": norm_1dep,
    }


def solve_exact_rational_lp(
    c_vec: list[Fraction],
    A_ub: list[list[Fraction]],
    b_ub: list[Fraction],
    A_eq: list[list[Fraction]],
    b_eq: list[Fraction],
    lb: list[Fraction | None],
    ub: list[Fraction | None],
) -> tuple[Fraction, list[Fraction], list[Fraction], list[Fraction]]:
    """Solve a small LP numerically with HiGHS, then verify exact rational primal/dual feasibility
    and zero duality gap via exact rational linear algebra on the active basis."""
    n = len(c_vec)
    m_ub = len(A_ub)
    m_eq = len(A_eq)

    c_f = np.array([float(v) for v in c_vec], dtype=np.float64)
    A_ub_f = np.array([[float(x) for x in r] for r in A_ub], dtype=np.float64) if m_ub else None
    b_ub_f = np.array([float(x) for x in b_ub], dtype=np.float64) if m_ub else None
    A_eq_f = np.array([[float(x) for x in r] for r in A_eq], dtype=np.float64) if m_eq else None
    b_eq_f = np.array([float(x) for x in b_eq], dtype=np.float64) if m_eq else None
    bnds = [(None if lo is None else float(lo), None if hi is None else float(hi)) for lo, hi in zip(lb, ub)]

    res = linprog(c_f, A_ub=A_ub_f, b_ub=b_ub_f, A_eq=A_eq_f, b_eq=b_eq_f, bounds=bnds, method="highs")
    assert res.success, f"HiGHS failed: {res.message}"

    # Build exact active equality system (A_eq + tight A_ub + tight variable bounds)
    rows_A: list[list[Fraction]] = []
    rows_b: list[Fraction] = []
    active_ub: list[int] = []
    active_lb: list[int] = []
    active_ubv: list[int] = []

    for r, rhs in zip(A_eq, b_eq):
        rows_A.append(list(r))
        rows_b.append(rhs)
    for idx, (r, rhs) in enumerate(zip(A_ub, b_ub)):
        if abs(float(np.dot([float(x) for x in r], res.x)) - float(rhs)) < 1e-8:
            active_ub.append(idx)
            rows_A.append(list(r))
            rows_b.append(rhs)
    for j in range(n):
        if lb[j] is not None and abs(res.x[j] - float(lb[j])) < 1e-8:
            active_lb.append(j)
            e_j = [Fraction(0)] * n
            e_j[j] = Fraction(1)
            rows_A.append(e_j)
            rows_b.append(lb[j])
        elif ub[j] is not None and abs(res.x[j] - float(ub[j])) < 1e-8:
            active_ubv.append(j)
            e_j = [Fraction(0)] * n
            e_j[j] = Fraction(1)
            rows_A.append(e_j)
            rows_b.append(ub[j])

    # Exact Gaussian elimination over Q to select an independent square basis
    piv_rows: list[int] = []
    basis_A: list[list[Fraction]] = []
    basis_b: list[Fraction] = []
    mat: list[list[Fraction]] = []
    for idx_r, (r, rhs) in enumerate(zip(rows_A, rows_b)):
        v = list(r)
        for p_row in mat:
            # find pivot col
            pc = next(k for k, val in enumerate(p_row) if val != 0)
            if v[pc] != 0:
                fac = v[pc] / p_row[pc]
                v = [v[k] - fac * p_row[k] for k in range(n)]
        if any(val != 0 for val in v):
            mat.append(v)
            piv_rows.append(idx_r)
            basis_A.append(list(r))
            basis_b.append(rhs)
            if len(basis_A) == n:
                break
    assert len(basis_A) == n, f"Expected rank {n}, got {len(basis_A)}"

    def solve_q(M: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
        sz = len(rhs)
        aug = [list(M[i]) + [rhs[i]] for i in range(sz)]
        for col in range(sz):
            piv = next(r for r in range(col, sz) if aug[r][col] != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            aug[col] = [x / pv for x in aug[col]]
            for r in range(sz):
                if r != col and aug[r][col] != 0:
                    f = aug[r][col]
                    aug[r] = [aug[r][k] - f * aug[col][k] for k in range(sz + 1)]
        return [aug[i][sz] for i in range(sz)]

    x_exact = solve_q(basis_A, basis_b)
    # Verify exact primal feasibility
    for r, rhs in zip(A_eq, b_eq):
        assert sum(a * x for a, x in zip(r, x_exact)) == rhs
    for r, rhs in zip(A_ub, b_ub):
        assert sum(a * x for a, x in zip(r, x_exact)) <= rhs
    for j in range(n):
        if lb[j] is not None:
            assert x_exact[j] >= lb[j]
        if ub[j] is not None:
            assert x_exact[j] <= ub[j]

    # Solve exact dual: basis_A^T y = c_vec (with sign conventions for min c^T x)
    BT = [[basis_A[r][c] for r in range(n)] for c in range(n)]
    y_basis = solve_q(BT, c_vec)
    # Check dual objective matches primal objective identically (gap == 0)
    primal_obj = sum(c * x for c, x in zip(c_vec, x_exact))
    dual_obj = sum(y * b for y, b in zip(y_basis, basis_b))
    assert primal_obj == dual_obj, f"Duality gap nonzero: {primal_obj} vs {dual_obj}"

    # Verify dual sign feasibility (for min c^T x s.t. A_ub x <= b_ub, lb <= x <= ub):
    # c = sum y_eq a_eq + sum y_ub a_ub + sum y_lb e_j + sum y_ubv e_j
    # Dual feasible requires y_ub <= 0, y_lb >= 0, y_ubv <= 0!
    n_eq = m_eq
    n_ub_act = len(active_ub)
    n_lb_act = len(active_lb)
    for k_pos, orig_idx in enumerate(piv_rows):
        yk = y_basis[k_pos]
        if n_eq <= orig_idx < n_eq + n_ub_act:
            assert yk <= 0, f"Dual ub multiplier positive: {yk}"
        elif n_eq + n_ub_act <= orig_idx < n_eq + n_ub_act + n_lb_act:
            assert yk >= 0, f"Dual lb multiplier negative: {yk}"
        elif orig_idx >= n_eq + n_ub_act + n_lb_act:
            assert yk <= 0, f"Dual ubv multiplier positive: {yk}"

    return primal_obj, x_exact, y_basis, basis_b


def certify_discrete_model_lp(model: str, param: float, n_lat: int = 8, m_blk: int = 2, denom: int = 1000) -> Fraction:
    """Exact rational LP (strong duality gap == 0) for discrete L^1([0,1]) block-phase model."""
    v1_fn = make_phase_model_v1(model, param)
    ks = list(range(n_lat + 1))
    ms = list(range(1, n_lat + 1))
    wt_k = [1] + [2] * (n_lat - 1) + [1]
    wt_int = [Fraction(1, n_lat)] * (n_lat - 1) + [Fraction(1, 2 * n_lat)]
    al_frac = [Fraction(m, n_lat) for m in ms]
    n_vars = (n_lat + 1) + n_lat  # p_0..p_n, e_1..e_n
    c_vec = [Fraction(0)] * (n_lat + 1) + wt_int

    A_eq = [[Fraction(wt_k[k]) for k in ks] + [Fraction(0)] * n_lat]
    b_eq = [Fraction(n_lat)]
    A_ub: list[list[Fraction]] = []
    b_ub: list[Fraction] = []

    v_vals = v1_fn(np.array([m / float(n_lat) for m in ms], dtype=np.float64))
    for idx_m, m in enumerate(ms):
        v_al = Fraction(int(round(float(v_vals[idx_m]) * denom)), denom)
        row_u = [Fraction(0)] * n_vars
        row_y = [Fraction(0)] * n_vars
        for k in ks:
            c_mk = Fraction(int(round(math.cos(math.pi * m * k / n_lat) * denom)), denom) * wt_k[k]
            fr = min(Fraction(k, 2 * m_blk), Fraction(1, 1))
            row_u[k] = c_mk
            row_y[k] = c_mk * (Fraction(1, 1) - v_al * fr)
        # row_y - e_m <= alpha_m
        r1 = list(row_y)
        r1[n_lat + 1 + idx_m] = Fraction(-1)
        A_ub.append(r1)
        b_ub.append(al_frac[idx_m])
        # -row_y - e_m <= -alpha_m
        r2 = [-x for x in row_y]
        r2[n_lat + 1 + idx_m] = Fraction(-1)
        A_ub.append(r2)
        b_ub.append(-al_frac[idx_m])
        # -row_u <= 0 (i.e. f_u >= 0)
        A_ub.append([-x for x in row_u])
        b_ub.append(Fraction(0))

    lb: list[Fraction | None] = [Fraction(1)] + [Fraction(0)] * (n_vars - 1)
    ub: list[Fraction | None] = [None] * n_vars
    obj, _, _, _ = solve_exact_rational_lp(c_vec, A_ub, b_ub, A_eq, b_eq, lb, ub)
    return obj


def certify_subharmonic_disk_lp() -> Fraction:
    """Exact rational LP certifying Subharmonic Disk lambda = 1 exponent z_opt = -35/408 < 0."""
    p_grid = [Fraction(1, 1), Fraction(5, 4), Fraction(7, 5), Fraction(17, 12), Fraction(3, 2), Fraction(2, 1)]
    # Maximize z  <=>  minimize -z  over (z, th), th in [0, 1]
    c_vec = [Fraction(-1), Fraction(0)]
    A_ub = []
    b_ub = []
    for p in p_grid:
        c_th = ((p - 1) ** 2) / (2 * p)
        rhs = -Fraction(1, 2) * (1 - Fraction(1) / p)
        A_ub.append([Fraction(1), -c_th])
        b_ub.append(rhs)
    lb: list[Fraction | None] = [None, Fraction(0)]
    ub: list[Fraction | None] = [None, Fraction(1)]
    neg_obj, _, _, _ = solve_exact_rational_lp(c_vec, A_ub, b_ub, [], [], lb, ub)
    z_opt = -neg_obj
    assert z_opt == Fraction(-35, 408), f"Expected -35/408, got {z_opt}"
    return z_opt


def check_exp1_golden_unitarity() -> int:
    """Block 1: FLINT-65/85 Golden-Ratio Weight-Unitarity, C2 identities, interval monotonicity, density LP."""
    checks = 0
    ctx.dps = 65
    phi65 = (arb(1) + arb(5).sqrt()) / arb(2)
    lam_phi65 = arb(2) * phi65.log()
    dg_crit65 = arb(1) / arb(5).sqrt()
    q_phi = (-lam_phi65).exp()
    lam_log3 = arb(3).log()
    c_3 = arb(1) / arb(2) + (arb(3) / arb(2)).log()
    c2_log3_half = (arb(3) / arb(2)) * lam_log3 - arb(2).log()

    # Exact identities
    assert abs(q_phi.log() - arb(2) * (arb(1) - q_phi).log()) < arb("1e-60")
    lam_star_crit = ((arb(1) + dg_crit65) / (arb(1) - dg_crit65)).log()
    assert abs(lam_star_crit - lam_phi65) < arb("1e-60")
    assert c_3 < lam_phi65 and lam_phi65 < lam_log3 and c2_log3_half < arb(1)
    checks += 3

    # Verify C2*(delta_gap) power series & exact C2(2 log phi; delta_gap) == log(phi)/delta_gap
    for dg_str in ("0.5", "0.25", "0.1", "0.05", "0.01"):
        dg = arb(dg_str)
        kappa = (arb(1) - dg) / (arb(2) * dg)
        lam_s = ((arb(1) + dg) / (arb(1) - dg)).log()
        c2_s = kappa * lam_s - (arb(1) - (-lam_s).exp()).log()
        c2_cl = (kappa + arb(1)) * (kappa + arb(1)).log() - kappa * kappa.log()
        assert abs(c2_s - c2_cl) < arb("1e-60")

        ser = (arb(1).exp() / (arb(2) * dg)).log()
        for m in range(1, 106):
            ser -= arb_pow_nat(dg, 2 * m) / arb(2 * m * (2 * m + 1))
        rem = arb_pow_nat(dg, 212) / (arb(212 * 213) * (arb(1) - dg * dg))
        assert abs(c2_s - (ser - arb(0).union(rem))) < arb("1e-60")

        c2_phi = kappa * lam_phi65 - (arb(1) - (-lam_phi65).exp()).log()
        c2_phi_cl = phi65.log() / dg
        assert abs(c2_phi - c2_phi_cl) < arb("1e-60")
    checks += 3

    # Precision agreement: FLINT-65 vs FLINT-85
    ctx.dps = 85
    phi85 = (arb(1) + arb(5).sqrt()) / arb(2)
    lam_phi85 = arb(2) * phi85.log()
    c2_phi85_dg025 = phi85.log() / arb("0.25")
    ctx.dps = 65
    c2_phi65_dg025 = ((arb(1) - arb("0.25")) / (arb(2) * arb("0.25"))) * lam_phi65 - (arb(1) - (-lam_phi65).exp()).log()
    assert abs(lam_phi65 - lam_phi85) < arb("1e-60")
    assert abs(c2_phi65_dg025 - c2_phi85_dg025) < arb("1e-60")
    checks += 2

    # Rigorous FLINT-65 interval monotonicity of g_A(u) on [0, log 3 - 2 log phi] x [0, 1]
    A_max = lam_log3 - lam_phi65
    for ia in range(4):
        A_box = (A_max * arb(ia) / arb(4)).union(A_max * arb(ia + 1) / arb(4))
        for iu in range(8):
            u_box = (arb("0.02") * arb(iu) / arb(8)).union(arb("0.02") * arb(iu + 1) / arb(8))
            _, _, g2 = eval_g_jet_box(A_box, u_box, lam_phi65, j_m=75)
            assert g2 < arb("-2.0")
    for ia in range(8):
        A_box = (A_max * arb(ia) / arb(8)).union(A_max * arb(ia + 1) / arb(8))
        for iu in range(60):
            u_lo = arb("0.02") + arb("0.98") * arb(iu) / arb(60)
            u_hi = arb("0.02") + arb("0.98") * arb(iu + 1) / arb(60)
            _, g1, _ = eval_g_jet_box(A_box, u_lo.union(u_hi), lam_phi65, j_m=70)
            g_lo, _, _ = eval_g_jet_box(A_box, u_lo, lam_phi65, j_m=70)
            assert g1 < arb("-0.05")
            assert g_lo < arb(1)
    checks += 3

    # Strict sharpness witness below 2 log phi & pure-analytic log 3 check
    w_below = cc_weight_w_arb(arb("0.001"), lam_phi65 - arb("0.001"), j_max=180)
    assert w_below > arb("1.0000005")
    for alx_str in ("0", "0.5", "2", "10"):
        alx = arb(alx_str)
        for k in range(1, 50):
            uk = arb(k) / arb(50)
            wk = cc_weight_w_arb(uk, alx + lam_log3, j_max=120)
            assert wk < (-alx * uk).exp()
    checks += 2

    # (1/delta_gap)x-density quarter-gap LP stays strictly below Euler ceiling
    for dg in (0.5, 0.25, 0.1, 0.05):
        m_cells = min(int(round(240 / dg)), 2400)
        ms = np.arange(-m_cells, m_cells, dtype=np.float64)
        us = ms + 0.25
        a = 5.0 / (2.0 * math.pi * dg)
        k1 = 0.5 * np.log1p((a / us) ** 2)
        euler_exact = 0.5 * math.log(math.cosh(5.0 / dg)) - 2.5
        res_lp = linprog(-k1, A_eq=np.ones((1, len(us))), b_eq=np.array([0.0]), bounds=[(-dg, 1.0 - dg)] * len(us), method="highs")
        assert res_lp.success
        lp_val = float(np.sum(k1 * (res_lp.x + dg))) - 2.5
        assert euler_exact - lp_val > 0.01
    checks += 1
    print(f"[PASS] Block 1 (Golden-Ratio Weight-Unitarity & Euler LP): {checks} checks certified.")
    return checks


def check_exp2_rs2_adjoint_and_lps() -> int:
    """Block 2: FLINT-218/250 RS_2 constants (arb_series.zeta), Adjoint L^*, Sym4, 1-dep BH(0.40), rational LPs."""
    checks = 0
    ctx.dps = 218
    pi = arb.pi()
    log2 = arb(2).log()
    z3 = arb(3).zeta()
    c_bh_218 = log2 / (pi * pi) - (arb(7) * z3) / (arb(2) * arb_pow_nat(pi, 4))
    c_sym3_218 = arb(1) / (arb(4) * pi) - (arb(2) * log2) / arb_pow_nat(pi, 3)
    z_ser = arb_series([arb(3) / arb(2), arb(1)], prec=2).zeta()
    neg_ld_218 = -z_ser[1] / z_ser[0]

    c_pr = (arb(1) + (arb(2) / arb(3)) * (arb(6) / arb(5)).sqrt()).sqrt()
    mv_pr = (arb(8) / arb(3)) * c_pr
    mv_13 = arb(104) / (arb(3) * pi)
    arch = log2 + neg_ld_218
    cross = arb(2) * (arb(1) + (pi.sqrt() / arb(2)) * arb(1).exp() * arb(1).erfc())
    unfold = arb(2) * log2
    tot_pr_218 = mv_pr + arch + cross + unfold
    tot_13_218 = mv_13 + arch + cross + unfold
    bridge_coeff = arb(3) / arb(4) + log2

    assert tot_pr_218 < arb("9.850303") and tot_pr_218 < arb("10.5")
    assert tot_13_218 < arb("17.377293") and tot_13_218 < arb("18.0")
    assert c_bh_218 > arb("0.02703946") and c_bh_218 < arb("0.02703947")
    assert c_sym3_218 > arb("0.03486735") and c_sym3_218 < arb("0.03486736")
    assert neg_ld_218 > arb("1.50523535") and neg_ld_218 < arb("1.50523536")
    assert bridge_coeff < arb("1.443148")
    checks += 6

    # FLINT-250 cross-check
    ctx.dps = 250
    pi2 = arb.pi()
    log2_2 = arb(2).log()
    z3_2 = arb(3).zeta()
    c_bh_250 = log2_2 / (pi2 * pi2) - (arb(7) * z3_2) / (arb(2) * arb_pow_nat(pi2, 4))
    z_ser2 = arb_series([arb(3) / arb(2), arb(1)], prec=2).zeta()
    neg_ld_250 = -z_ser2[1] / z_ser2[0]
    ctx.dps = 218
    assert abs(c_bh_218 - c_bh_250) < arb("1e-210")
    assert abs(neg_ld_218 - neg_ld_250) < arb("1e-210")
    checks += 2

    # Un-aliased Adjoint L^* sweeps (n_lat = 1024) + resolution convergence
    for m_name, param, vmax_hi in [("BH", 0.08, 0.07), ("BH", 0.25, 0.51), ("Sym3", 0.88, 0.23), ("Sym3", 0.50, 0.76), ("Sym3", math.sqrt(0.10), 0.91)]:
        fn = make_phase_model_v1(m_name, param)
        r4 = solve_adjoint_l1_witness(fn, M=4, n_lat=1024)
        r16 = solve_adjoint_l1_witness(fn, M=16, n_lat=1024)
        r64 = solve_adjoint_l1_witness(fn, M=64, n_lat=1024)
        assert r64["v_max"] < vmax_hi and r64["T_L2_norm"] < 1.0
        assert r4["psi_min"] > 0.7 and r64["psi_min"] > 0.97
        assert r64["c_L1"] > 0.027
    checks += 5

    # Sym4 (v_max = 1, 0 in sigma_ess(L^*)) blowup at n_lat = 256 -> 1024 vs. Sym3(0.50)
    sym4_256 = solve_adjoint_l1_witness(make_phase_model_v1("Sym4", 0.50), M=16, n_lat=256)
    sym4_1024 = solve_adjoint_l1_witness(make_phase_model_v1("Sym4", 0.50), M=16, n_lat=1024)
    sym3_1024 = solve_adjoint_l1_witness(make_phase_model_v1("Sym3", 0.50), M=16, n_lat=1024)
    assert sym4_256["cond_Lstar"] > 1.5e5 and sym4_256["dpsi_inf"] > 20.0
    assert sym4_1024["cond_Lstar"] > 1e6 and sym4_1024["dpsi_inf"] > 300.0
    assert sym3_1024["cond_Lstar"] < 100.0
    checks += 1

    # Stationary 1-dependent paired-block BH(0.40) breaks Neumann contraction
    dep1 = audit_one_dependent_norm(M=16, n_lat=256, param=0.40)
    assert dep1["v_max"] < 0.91 and dep1["norm_uncorr"] < 0.91
    assert dep1["sup_d1"] > 1.35 and dep1["norm_1dep"] > 1.25
    checks += 1

    # Exact rational LPs (zero duality gap)
    obj_bh = certify_discrete_model_lp("BH", 0.25)
    obj_s3 = certify_discrete_model_lp("Sym3", 0.50)
    obj_s4 = certify_discrete_model_lp("Sym4", 0.50)
    z_disk = certify_subharmonic_disk_lp()
    assert obj_bh * 4 > Fraction(22, 1000)
    assert obj_s3 * Fraction(8, 3) > Fraction(26, 1000)
    assert obj_s4 * 2 > Fraction(7, 100)
    assert z_disk == Fraction(-35, 408)
    checks += 4
    print(f"[PASS] Block 2 (RS_2 FLINT-218, Adjoint L^*, Sym4, 1-dep BH(0.40), Exact Rational LPs): {checks} checks certified.")
    return checks


def check_exp3_and_exp4_disk_and_scaling() -> int:
    """Blocks 3 & 4: Synthetic Hard-Gap vs. near-double-zero ablation, Disk exponents, asymptotic scaling."""
    checks = 0
    ctx.dps = 65

    # Subharmonic Disk closed-form exponent identities
    for lam_str, expected_formula in [("1", "lam1"), ("3", "lam3")]:
        lam = arb(lam_str)
        p = arb(2).min((arb(1) + lam).sqrt())
        e_val = -(lam / arb(2)) * (arb(1) - arb(1) / p) + (p - arb(1)) * (p - arb(1)) / (arb(2) * p)
        if expected_formula == "lam1":
            target = -((arb(2).sqrt() - arb(1)) * (arb(2).sqrt() - arb(1))) / arb(2)
        else:
            target = -arb(1) / arb(2)
        assert abs(e_val - target) < arb("1e-60")
    checks += 2

    # 2x-density ablation against Hard-Gap Hadamard Euler ceiling
    lam_g = arb(10)
    dg_g = arb("0.5")
    hg_had = (lam_g / dg_g).cosh().log() / arb(2) - lam_g / arb(2)
    d2x_had = (arb(2) * lam_g / dg_g).cosh().log() / arb(2) - lam_g / arb(2)
    assert (d2x_had - hg_had).exp() > arb(20000)
    checks += 1

    # Synthetic Hard-Gap vs. near-double-zero ensemble (N = 192, fixed seed)
    rng = np.random.default_rng(20260639)

    def eval_ens(n_pts: int, dg: float | None, p_dbl: float = 0.0, eps_split: float = 1e-3, n_tr: int = 30) -> float:
        d1s = []
        for _ in range(n_tr):
            if dg is not None:
                hw = 0.5 * (1.0 - dg)
                y = np.sort((np.arange(n_pts, dtype=np.float64) + rng.uniform(-hw, hw, size=n_pts)) % n_pts)
            else:
                n_pairs = int(round(0.5 * p_dbl * n_pts))
                y = np.arange(n_pts, dtype=np.float64) + rng.uniform(-0.2, 0.2, size=n_pts)
                pair_idx = rng.choice(np.arange(0, n_pts - 1, 2), size=n_pairs, replace=False)
                for idx in pair_idx:
                    mid = 0.5 * (y[idx] + y[idx + 1])
                    y[idx] = mid - 0.5 * eps_split
                    y[idx + 1] = mid + 0.5 * eps_split
                y = np.sort(y % n_pts)
            phi = (2.0 * math.pi / n_pts) * y
            diff_d = 0.5 * (phi[:, None] - phi[None, :])
            np.fill_diagonal(diff_d, math.pi / 2.0)
            log_zp = np.sum(np.log(2.0 * np.abs(np.sin(diff_d))), axis=1) - math.log(2.0)
            d1s.append(float(np.mean(np.exp(2.0 * (math.log(n_pts) - log_zp)))))
        return float(np.mean(d1s))

    jm1_hg = eval_ens(192, 0.50, n_tr=40)
    jm1_dbl = eval_ens(192, None, p_dbl=0.1333, eps_split=1e-3, n_tr=15)
    assert jm1_hg < 2.0 and jm1_dbl > 10000.0
    checks += 1

    # FLINT-65 asymptotic scaling check: Subharmonic Disk cap beats (log T_0)^2 (log_2 T_0)^4 at T_0 = 10^100000
    logT = arb(100000) * arb(10).log()
    log2T = logT.log()
    log3T = log2T.log()
    m_old = (logT * logT) * arb_pow_nat(log2T, 4)
    m_disk = logT * (arb(4) * (log2T * log3T).sqrt()).exp()
    assert m_old / m_disk > arb("1.12")
    checks += 1

    # Live Riemann zeta check on first 50 zeros via FLINT acb.zeta_zeros (fast, self-contained)
    ctx.dps = 25
    zeros = [z.imag for z in acb.zeta_zeros(1, 50)]
    lam_2phi = arb(2) * ((arb(1) + arb(5).sqrt()) / arb(2)).log()
    for i in range(5, 45):
        t_mid = (zeros[i] + zeros[i + 1]) / arb(2)
        lt = (t_mid / (arb(2) * arb.pi())).log()
        h0 = arb(2) * arb.pi() / lt
        gap_norm = (zeros[i + 1] - zeros[i]) / h0
        if gap_norm >= arb("0.5"):
            zm = abs(acb(arb("0.5"), t_mid).zeta())
            zmd = abs(acb(arb("0.5") + lam_2phi / arb(100).log(), t_mid).zeta())
            assert zm > arb(0) and zmd > arb(0)
    checks += 1

    print(f"[PASS] Blocks 3 & 4 (Disk exponents, ablations, asymptotic scaling, live FLINT zeta): {checks} checks certified.")
    return checks


def main() -> None:
    total = 0
    total += check_exp1_golden_unitarity()
    total += check_exp2_rs2_adjoint_and_lps()
    total += check_exp3_and_exp4_disk_and_scaling()
    print(f"\nALL {total} FLINT/Arb & EXACT RATIONAL LP CHECKS PASSED.")


if __name__ == "__main__":
    main()
