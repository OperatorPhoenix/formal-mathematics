r"""Exact-arithmetic discrete Hodge 4-corner square holonomy, inhabited CM Galois-Frobenius Wronskian shtukas, cubic Siegel cross-ratios & cyclotomic Habiro-Wronskian resonance / Higham flip engine.

Every certificate in this drawer executes in exact Python integer / ``fractions.Fraction`` /
exact ``Z[X]`` polynomial and Bareiss-determinant arithmetic (zero ``torch``, zero floating-point
trust, ``-B -O`` safe with zero bare ``assert``s), mirroring
``AtlasTheory.SelfReference.HodgeHolonomyGaloisWronskianAndCyclotomicHabiroResonanceEngine``.

Blind class (named at design time per Napkin 1.4):
- Certifies discrete Hodge ``2 x 2`` square 4-cycle residues and ``L^2`` harmonic projection floors
  across separable vertical gauges, per-place logarithmic-differential switches, and Habiro
  quotient evaluations; concrete ``Z[i]`` CM Galois-Frobenius Wronskian carry-free invariance,
  ``sigma``-invariant inert/ramified ideal divisibility, ``N(c) <= 4 N(a_sp) N(b_sp) N(c_sp)``, and
  ``HorizontalArakelovShtuka`` product-formula admissibility; global Brahmagupta place-product
  norm bounds paired with ``4 / b^2`` auxiliary-basis completion; cubic 3-root Siegel cross-ratio
  identities in ``Z[alpha]/(alpha^3 - 3*alpha - 1)`` and squarefree linear-``abc`` exponent
  transfer; exact ``Z[X]`` factorization ``W_R(a, b) = (X - 1) D_{a,b} Q_tilde`` with
  ``2 Q_tilde(1) = R(R - 1)`` and ``2^{v_2(abc)} |Q_tilde(-1)| = even_member(a, b, c)``; exact
  cyclotomic resultant/norm ``prod_{1 <= j < p} |Q_tilde(-omega^j)| > c^{p-1} / 2`` and
  ``||Q_tilde||_1 > c / sqrt(2)``; exact ``Z[X] mod Phi_{p^e}(X)`` prime-power derivative resonance
  identities on both ``c``-legs and three-way ``b``-legs; and Higham ``kappa`` explosion with
  certified ``HighamSumBound`` negative rounded sums. Does NOT claim an unconditional proof of the
  ``abc`` conjecture over ``Q``.
"""

from __future__ import annotations

from fractions import Fraction
import math


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _is_prime(n: int) -> bool:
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


def _prime_factorization(n: int) -> dict[int, int]:
    _check(n >= 1, f"Factorization requires n >= 1, got {n}")
    rem = n
    out: dict[int, int] = {}
    e2 = 0
    while rem % 2 == 0:
        rem //= 2
        e2 += 1
    if e2:
        out[2] = e2
    d = 3
    while d * d <= rem:
        if rem % d == 0:
            ed = 0
            while rem % d == 0:
                rem //= d
                ed += 1
            out[d] = ed
        d += 2
    if rem > 1:
        out[rem] = 1
    return out


# ---------------------------------------------------------------------------
# Exact Z[X] polynomial helpers (ascending coefficient lists, trimmed)
# ---------------------------------------------------------------------------


def _poly_trim(p: list[int]) -> list[int]:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_add(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    return _poly_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def _poly_sub(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    return _poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def _poly_scale(c: int, a: list[int]) -> list[int]:
    if c == 0 or not a:
        return []
    return _poly_trim([c * x for x in a])


def _poly_mul(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai != 0:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return _poly_trim(out)


def _poly_divmod_monic_or_exact(num: list[int], den: list[int]) -> tuple[list[int], list[int]]:
    """Exact polynomial division in Z[X] when leading coeff of den divides intermediate leads."""
    den = _poly_trim(den)
    _check(bool(den), "Division by zero polynomial in Z[X]")
    rem = list(_poly_trim(num))
    ddeg = len(den) - 1
    dlead = den[-1]
    if len(rem) - 1 < ddeg:
        return [], rem
    quo = [0] * (len(rem) - ddeg)
    while rem and len(rem) - 1 >= ddeg:
        shift = len(rem) - 1 - ddeg
        rlead = rem[-1]
        _check(rlead % dlead == 0, f"Non-exact Z[X] polynomial division: {rlead} not divisible by {dlead}")
        qcoeff = rlead // dlead
        quo[shift] = qcoeff
        for j, dj in enumerate(den):
            rem[shift + j] -= qcoeff * dj
        rem = _poly_trim(rem)
    return _poly_trim(quo), rem


def _poly_eval_int(p: list[int], x: int) -> int:
    acc = 0
    for coeff in reversed(p):
        acc = acc * x + coeff
    return acc


def _q_int(n: int) -> list[int]:
    _check(n >= 0, f"qInt requires n >= 0, got {n}")
    return [1] * n


def _q_frob(m: int, p: list[int]) -> list[int]:
    _check(m >= 0, f"qFrob requires m >= 0, got {m}")
    if not p:
        return []
    if m == 0:
        s = sum(p)
        return [s] if s != 0 else []
    out = [0] * (m * (len(p) - 1) + 1)
    for idx, coeff in enumerate(p):
        out[m * idx] = coeff
    return _poly_trim(out)


def _q_frob_wronskian(r_step: int, a: int, b: int) -> list[int]:
    qa = _q_int(a)
    qc = _q_int(a + b)
    left = _poly_mul(qa, _q_frob(r_step, qc))
    right = _poly_mul(_q_frob(r_step, qa), qc)
    return _poly_sub(left, right)


def _bareiss_det_int(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    n = len(mat)
    if n == 0:
        return 1
    m = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, n):
                if m[r][k] != 0:
                    swap_row = r
                    break
            if swap_row == -1:
                return 0
            m[k], m[swap_row] = m[swap_row], m[k]
            sign = -sign
        pivot = m[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = m[i][j] * pivot - m[i][k] * m[k][j]
                _check(num % prev_pivot == 0, "Bareiss exact division invariant violated")
                m[i][j] = num // prev_pivot
            m[i][k] = 0
        prev_pivot = pivot
    return sign * m[n - 1][n - 1]


def _cyclotomic_norm_at_neg_omega(poly: list[int], prime_p: int) -> int:
    """Exact algebraic norm prod_{1 <= j < p} poly(-omega_p^j) via Q[omega]/Phi_p(omega)."""
    _check(_is_prime(prime_p) and prime_p >= 3, f"Require odd prime p >= 3, got {prime_p}")
    dim = prime_p - 1
    phi_p = [1] * prime_p  # 1 + X + ... + X^{p-1}
    # Evaluate poly(-X) in Z[X], then reduce mod Phi_p(X)
    poly_neg = [coeff * (-1 if idx % 2 == 1 else 1) for idx, coeff in enumerate(poly)]
    _, alpha = _poly_divmod_monic_or_exact(poly_neg, phi_p)
    # Build multiplication matrix of alpha(omega) on basis [1, omega, ..., omega^{p-2}]
    cols: list[list[int]] = []
    for j in range(dim):
        basis_mul = ([0] * j + alpha) if alpha else []
        _, rem = _poly_divmod_monic_or_exact(basis_mul, phi_p)
        col = [rem[i] if i < len(rem) else 0 for i in range(dim)]
        cols.append(col)
    mat = [[cols[j][i] for j in range(dim)] for i in range(dim)]
    return _bareiss_det_int(mat)


# ---------------------------------------------------------------------------
# 1. Discrete Hodge 2 x 2 square holonomy (F07 x F14)
# ---------------------------------------------------------------------------


def certify_hodge_square_holonomy(
    jet_weight: tuple[Fraction, Fraction],
    twist_shift: tuple[Fraction, Fraction],
    l_pot: tuple[Fraction, Fraction],
    r_pot: tuple[Fraction, Fraction],
    m_mult: int,
    l_a: Fraction,
    l_b: Fraction,
    l_c: Fraction,
    log_abc_div_r: Fraction,
    log_r_pair: Fraction,
    log_q_cyc: Fraction,
    *,
    claim_nonzero_vertical: bool = False,
) -> dict:
    """Certify 4-corner discrete Hodge holonomy across vertical gauges, CanonicalLe & Habiro squares."""
    _check(len(jet_weight) == 2 and len(twist_shift) == 2, "Require 2-element vertical gauge tuples")
    _check(len(l_pot) == 2 and len(r_pot) == 2, "Require 2-element potential tuples")
    _check(m_mult >= 0, f"Require m_mult >= 0, got {m_mult}")

    h_vert = [[jet_weight[i] + twist_shift[j] for j in range(2)] for i in range(2)]
    res_vert = h_vert[1][1] - h_vert[0][1] - h_vert[1][0] + h_vert[0][0]
    _check(res_vert == 0, f"Separable vertical gauge must have 0 residue, got {res_vert}")
    _check(
        not claim_nonzero_vertical,
        "Separable vertical jet-plus-twist gauge is exact and cannot carry nonzero 4-cycle residue",
    )

    m_f = Fraction(m_mult)
    h_can = [
        [m_f * (l_a + l_b), m_f * (l_a + l_b)],
        [-2 * m_f * l_c, -m_f * l_c],
    ]
    res_can = h_can[1][1] - h_can[0][1] - h_can[1][0] + h_can[0][0]
    _check(res_can == m_f * l_c, f"CanonicalLe residue mismatch: {res_can} != {m_f * l_c}")

    l2_floor = (m_f * l_c) ** 2 / Fraction(4)
    l2_err = sum(
        (h_can[i][j] - (l_pot[i] + r_pot[j])) ** 2
        for i in range(2)
        for j in range(2)
    )
    _check(l2_err >= l2_floor, f"Hodge L2 floor violated: {l2_err} < {l2_floor}")

    h_hab = [
        [log_abc_div_r, log_r_pair],
        [Fraction(0), log_q_cyc],
    ]
    res_hab = h_hab[1][1] - h_hab[0][1] - h_hab[1][0] + h_hab[0][0]
    expected_hab = log_q_cyc + log_abc_div_r - log_r_pair
    _check(res_hab == expected_hab, f"Habiro square residue mismatch: {res_hab} != {expected_hab}")

    return {
        "vertical_residue": res_vert,
        "canonical_le_residue": res_can,
        "canonical_le_l2_floor": l2_floor,
        "canonical_le_l2_error": l2_err,
        "habiro_residue": res_hab,
    }


# ---------------------------------------------------------------------------
# 2. Concrete CM Z[i] Galois-Frobenius Wronskian & HorizontalArakelovShtuka
# ---------------------------------------------------------------------------


def _gauss_norm(z: tuple[int, int]) -> int:
    return z[0] * z[0] + z[1] * z[1]


def _gauss_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def _gauss_conj(z: tuple[int, int]) -> tuple[int, int]:
    return (z[0], -z[1])


def _nearest_int_div(num: int, den: int) -> int:
    """Nearest integer to num / den (ties rounded toward even/floor consistently)."""
    _check(den > 0, "Denominator must be positive")
    q, r = divmod(num, den)
    if 2 * r > den:
        return q + 1
    return q


def _gauss_gcd_norm(a: tuple[int, int], b: tuple[int, int]) -> int:
    """Norm of gcd(a, b) in the Euclidean domain Z[i]."""
    x, y = a, b
    while y != (0, 0):
        ny = _gauss_norm(y)
        prod = _gauss_mul(x, _gauss_conj(y))
        q = (_nearest_int_div(prod[0], ny), _nearest_int_div(prod[1], ny))
        qy = _gauss_mul(q, y)
        r = (x[0] - qy[0], x[1] - qy[1])
        _check(_gauss_norm(r) < ny, "Z[i] Euclidean remainder norm failed to decrease")
        x, y = y, r
    return _gauss_norm(x)


def _gauss_invariant_and_split_norms(z: tuple[int, int]) -> tuple[int, int]:
    """Decompose N(z) = N(z_inv) * N(z_sp) where z_inv is the largest conj-invariant ideal factor."""
    nz = _gauss_norm(z)
    _check(nz > 0, "Zero Gaussian integer has no nonzero ideal norm")
    g = math.gcd(abs(z[0]), abs(z[1]))
    xr, xi = z[0] // g, z[1] // g
    ram2 = 2 if (xr + xi) % 2 == 0 else 1
    n_inv = g * g * ram2
    _check(nz % n_inv == 0, "Invariant ideal norm must divide element norm")
    n_sp = nz // n_inv
    for p in _prime_factorization(n_sp):
        _check(p % 4 == 1, f"Split norm residual contained non-split prime {p}")
    return n_inv, n_sp


def certify_cm_gaussian_wronskian_shtuka(
    a_re: int,
    a_im: int,
    b_re: int,
    b_im: int,
) -> dict:
    """Certify Z[i] CM Galois-Frobenius Wronskian inert/ramified collapse and Shtuka admissibility."""
    a = (a_re, a_im)
    b = (b_re, b_im)
    c = (a_re + b_re, a_im + b_im)
    _check(a != (0, 0) and b != (0, 0) and c != (0, 0), "Require nonzero Gaussian triple a + b = c")
    _check(_gauss_gcd_norm(a, b) == 1, f"Require Z[i]-coprime (a, b), got gcd norm {_gauss_gcd_norm(a, b)}")

    # W_sigma(a, b) = a * conj(b) - b * conj(a) = (0, 2 * (a_im * b_re - a_re * b_im))
    ab_conj = _gauss_mul(a, _gauss_conj(b))
    ba_conj = _gauss_mul(b, _gauss_conj(a))
    w_ab = (ab_conj[0] - ba_conj[0], ab_conj[1] - ba_conj[1])

    ac_conj = _gauss_mul(a, _gauss_conj(c))
    ca_conj = _gauss_mul(c, _gauss_conj(a))
    w_ac = (ac_conj[0] - ca_conj[0], ac_conj[1] - ca_conj[1])

    _check(w_ac == w_ab, f"Additive carry-invariance failed: W(a, a+b)={w_ac} != W(a, b)={w_ab}")
    nw = _gauss_norm(w_ab)
    _check(nw > 0, "Q-collinear Gaussian pair (a / b in Q) produces vanishing CM Wronskian W_sigma = 0")

    na, nb, nc = _gauss_norm(a), _gauss_norm(b), _gauss_norm(c)
    na_inv, na_sp = _gauss_invariant_and_split_norms(a)
    nb_inv, nb_sp = _gauss_invariant_and_split_norms(b)
    nc_inv, nc_sp = _gauss_invariant_and_split_norms(c)

    inv_prod = na_inv * nb_inv * nc_inv
    _check(nw % inv_prod == 0, f"Product of conj-invariant norms {inv_prod} must divide N(W)={nw}")
    _check(nw <= 4 * na * nb, f"CM archimedean norm bound violated: {nw} > {4 * na * nb}")
    _check(
        nc <= 4 * na_sp * nb_sp * nc_sp,
        f"CM inert/ramified collapse bound violated: N(c)={nc} > {4 * na_sp * nb_sp * nc_sp}",
    )

    # Multiplicative certificate of HorizontalArakelovShtuka.IsProductFormulaAdmissible at d = 2:
    # det_int = nw / inv_prod >= 1 and det_int <= 4 * na_sp * nb_sp * nc_sp / nc.
    det_int = Fraction(nw, inv_prod)
    rhs_admissible = Fraction(4 * na_sp * nb_sp * nc_sp, nc)
    _check(det_int >= 1, f"Intersection determinant must be >= 1, got {det_int}")
    _check(det_int <= rhs_admissible, f"Admissibility ratio failed: {det_int} > {rhs_admissible}")

    return {
        "w_sigma": w_ab,
        "norm_w": nw,
        "norm_a": na,
        "norm_b": nb,
        "norm_c": nc,
        "invariant_norm_product": inv_prod,
        "split_norm_product": na_sp * nb_sp * nc_sp,
        "nc_over_split_ceiling": Fraction(nc, na_sp * nb_sp * nc_sp),
        "intersection_det": det_int,
        "shtuka_admissible": True,
    }


# ---------------------------------------------------------------------------
# 3. Brahmagupta place-permuting norm & LongForms 4/b^2 x b^2 completion
# ---------------------------------------------------------------------------


def certify_brahmagupta_and_longforms_completion(
    place_a: list[tuple[Fraction, Fraction]],
    place_b: list[tuple[Fraction, Fraction]],
    perm: list[int],
    d_t: int,
    n_short: int,
    n_aux: int,
    b_scale: Fraction,
    x1_bound: Fraction,
) -> dict:
    """Certify global constant-1 place-permuting Wronskian bound and 4/b^2 x b^2 completion."""
    m_places = len(place_a)
    _check(m_places >= 1 and len(place_b) == m_places, "Place vectors must be non-empty of equal length")
    _check(sorted(perm) == list(range(m_places)), f"perm must be a bijection on 0..{m_places - 1}")
    _check(d_t >= 1 and n_short >= 0 and n_aux >= 0, "Dimensions must be non-negative with d_t >= 1")
    _check(d_t == n_short + n_aux, f"Require d_t == n_short + n_aux, got {d_t} != {n_short} + {n_aux}")
    _check(b_scale > 0, f"Require b_scale > 0, got {b_scale}")

    min_short = (Fraction(1) - Fraction(4) / (b_scale * b_scale)) * Fraction(d_t)
    _check(
        Fraction(n_short) >= min_short,
        f"Short-form span hypothesis violated: n_short={n_short} < {min_short}",
    )

    # Exact squared-norm comparison: prod_phi ||W_phi||^2 <= (prod_phi (||a_phi||^2 + ||b_phi||^2))^2
    prod_w_sq = Fraction(1)
    prod_sum_sq = Fraction(1)
    for idx in range(m_places):
        ar, ai = place_a[idx]
        br, bi = place_b[idx]
        sar, sai = place_a[perm[idx]]
        sbr, sbi = place_b[perm[idx]]
        # tau_phi(a) * tau_phi(sigma b) - tau_phi(b) * tau_phi(sigma a)
        wr = (ar * sbr - ai * sbi) - (br * sar - bi * sai)
        wi = (ar * sbi + ai * sbr) - (br * sai + bi * sar)
        prod_w_sq *= wr * wr + wi * wi
        prod_sum_sq *= (ar * ar + ai * ai) + (br * br + bi * bi)

    _check(
        prod_w_sq <= prod_sum_sq * prod_sum_sq,
        f"Global Brahmagupta squared-norm bound failed: {prod_w_sq} > {prod_sum_sq * prod_sum_sq}",
    )

    aux_cost = Fraction(n_aux) * (2 * x1_bound * x1_bound * b_scale * b_scale + b_scale)
    aux_ceiling = Fraction(d_t) * (8 * x1_bound * x1_bound + Fraction(4) / b_scale)
    _check(aux_cost <= aux_ceiling, f"LongForms completion bound failed: {aux_cost} > {aux_ceiling}")

    return {
        "places": m_places,
        "prod_wronskian_norm_sq": prod_w_sq,
        "prod_sum_norm_sq_ceiling": prod_sum_sq * prod_sum_sq,
        "aux_cost": aux_cost,
        "aux_ceiling": aux_ceiling,
    }


# ---------------------------------------------------------------------------
# 4. Cubic 3-root Siegel identity in Z[alpha]/(alpha^3 - 3*alpha - 1) & exponent transfer
# ---------------------------------------------------------------------------


def _cubic_mul_3x1(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
    """Multiply in Z[alpha]/(alpha^3 - 3*alpha - 1) where alpha^3 = 1 + 3*alpha."""
    c0 = u[0] * v[0]
    c1 = u[0] * v[1] + u[1] * v[0]
    c2 = u[0] * v[2] + u[1] * v[1] + u[2] * v[0]
    c3 = u[1] * v[2] + u[2] * v[1]
    c4 = u[2] * v[2]
    return (c0 + c3, c1 + 3 * c3 + c4, c2 + 3 * c4)


def _cubic_sub(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def _cubic_add(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def _is_squarefree(n: int) -> bool:
    n_abs = abs(n)
    if n_abs == 0:
        return False
    return all(exp == 1 for exp in _prime_factorization(n_abs).values())


def certify_cubic_siegel_squarefree_abc(
    x_num: int,
    y_den: int,
    slope_a: Fraction,
    offset_b: Fraction,
    c0_const: Fraction,
    c1_const: Fraction,
    h_x: Fraction,
    rad_k: Fraction,
    log_y: Fraction,
    kappa_exp: Fraction,
) -> dict:
    """Certify 3-root Siegel identity over Z[alpha]/(alpha^3 - 3*alpha - 1) and slope-A transfer."""
    _check(y_den >= 1, f"Require y_den >= 1, got {y_den}")
    _check(math.gcd(abs(x_num), y_den) == 1, f"Require coprime (x, y), got ({x_num}, {y_den})")
    _check(slope_a > 0, f"Require linear abc slope A > 0, got {slope_a}")
    _check(log_y > 0, f"Require log_y > 0, got {log_y}")
    _check(log_y - c0_const <= h_x, f"Height lower bound violated: {log_y - c0_const} > {h_x}")
    _check(
        rad_k <= (Fraction(3) - kappa_exp) * log_y + c1_const,
        f"Radical upper bound violated: {rad_k} > {(Fraction(3) - kappa_exp) * log_y + c1_const}",
    )
    _check(h_x <= slope_a * rad_k + offset_b, f"Linear abc hypothesis violated: {h_x} > {slope_a * rad_k + offset_b}")

    # Three Galois conjugate roots of X^3 - 3X - 1 in Z[alpha]:
    # alpha_1 = alpha, alpha_2 = alpha^2 - 2, alpha_3 = 2 - alpha - alpha^2
    a1 = (0, 1, 0)
    a2 = (-2, 0, 1)
    a3 = (2, -1, -1)
    xv = (x_num, 0, 0)
    yv = (y_den, 0, 0)

    u_term = _cubic_mul_3x1(_cubic_sub(a3, a1), _cubic_sub(xv, _cubic_mul_3x1(yv, a2)))
    v_term = _cubic_mul_3x1(_cubic_sub(a2, a3), _cubic_sub(xv, _cubic_mul_3x1(yv, a1)))
    w_term = _cubic_mul_3x1(_cubic_sub(a2, a1), _cubic_sub(xv, _cubic_mul_3x1(yv, a3)))
    _check(_cubic_add(u_term, v_term) == w_term, f"Cubic 3-root Siegel identity failed: {u_term} + {v_term} != {w_term}")

    hom_cubic = x_num**3 - 3 * x_num * (y_den**2) - y_den**3
    excess_lhs = (kappa_exp - (Fraction(3) - Fraction(1) / slope_a)) * log_y
    excess_rhs = (offset_b + slope_a * c1_const + c0_const) / slope_a
    _check(excess_lhs <= excess_rhs, f"Irrationality exponent transfer failed: {excess_lhs} > {excess_rhs}")

    return {
        "u_siegel": u_term,
        "v_siegel": v_term,
        "w_siegel": w_term,
        "homogeneous_cubic_val": hom_cubic,
        "all_three_rational_legs_squarefree": (
            _is_squarefree(x_num) and _is_squarefree(y_den) and _is_squarefree(hom_cubic)
        ),
        "asymptotic_exponent_ceiling": Fraction(3) - Fraction(1) / slope_a,
        "excess_lhs": excess_lhs,
        "excess_rhs": excess_rhs,
    }


# ---------------------------------------------------------------------------
# 5 & 6. Reduced Habiro-Wronskian quotient Q_tilde(q) & composite-2p cyclotomic floor
# ---------------------------------------------------------------------------


def certify_habiro_reduced_quotient_and_2p_floor(a: int, b: int) -> dict:
    """Certify exact Z[X] factorization W_R(a,b) = (X-1) D Q_tilde, q=+-1 invariants & 2p norm floor."""
    _check(a >= 1 and b >= 1, f"Require positive integers a, b >= 1, got ({a}, {b})")
    _check(math.gcd(a, b) == 1, f"Require coprime (a, b), got gcd({a}, {b}) = {math.gcd(a, b)}")
    c = a + b
    _check(c >= 3, f"Composite-2p cyclotomic product requires c = a + b >= 3, got {c}")

    abc = a * b * c
    fac = _prime_factorization(abc)
    primes_s = sorted(fac.keys())
    r_rad = 1
    d_poly = [1]
    for p in primes_s:
        r_rad *= p
        d_poly = _poly_mul(d_poly, _q_frob(p, _q_int(p ** (fac[p] - 1))))

    w_poly = _q_frob_wronskian(r_rad, a, b)
    denom_poly = _poly_mul([-1, 1], d_poly)
    q_tilde, rem = _poly_divmod_monic_or_exact(w_poly, denom_poly)
    _check(not rem, f"Non-zero remainder in W_R / ((X - 1) D): {rem}")

    d_at_1 = _poly_eval_int(d_poly, 1)
    q_at_1 = _poly_eval_int(q_tilde, 1)
    q_at_neg1 = _poly_eval_int(q_tilde, -1)
    v2_abc = fac.get(2, 0)
    even_member = a if a % 2 == 0 else (b if b % 2 == 0 else c)

    _check(r_rad * d_at_1 == abc, f"R * D(1) mismatch: {r_rad * d_at_1} != {abc}")
    _check(2 * q_at_1 == r_rad * (r_rad - 1), f"2 * Q_tilde(1) mismatch: {2 * q_at_1} != {r_rad * (r_rad - 1)}")
    _check(
        (2**v2_abc) * abs(q_at_neg1) == even_member,
        f"q = -1 invariant mismatch: {2**v2_abc * abs(q_at_neg1)} != {even_member}",
    )

    # Select canonical witness odd prime p in S following the Lean theorem's parity split
    if c % 2 == 0:
        target = a if a >= 3 else b
        witness_p = min(p for p in _prime_factorization(target) if p != 2)
    else:
        witness_p = min(p for p in _prime_factorization(c) if p != 2)

    cyc_norm = abs(_cyclotomic_norm_at_neg_omega(q_tilde, witness_p))
    # Recall prod_{1 <= j < p} |Q_tilde(-omega^j)| == cyc_norm because complex conjugates pair up!
    # Check exact closed-form formula against Bareiss norm AND check 2 * cyc_norm > c^{p-1}:
    if c % 2 == 0:
        if a % witness_p == 0:
            expected_norm = ((c + b) ** witness_p + a**witness_p) // (2 * c)
        else:
            expected_norm = ((c + a) ** witness_p + b**witness_p) // (2 * c)
    else:
        if a % 2 == 0:
            expected_norm = (c**witness_p - (b - a) ** witness_p) // (2 * a)
        else:
            expected_norm = (c**witness_p - (a - b) ** witness_p) // (2 * b)

    _check(
        cyc_norm == expected_norm,
        f"Bareiss cyclotomic norm {cyc_norm} != closed-form {expected_norm} at p={witness_p}",
    )
    _check(
        2 * cyc_norm > c ** (witness_p - 1),
        f"Composite-2p product bound failed: 2 * {cyc_norm} <= {c ** (witness_p - 1)}",
    )

    l1_norm = sum(abs(coeff) for coeff in q_tilde)
    _check(2 * (l1_norm**2) > c * c, f"L1 lower bound ||Q_tilde||_1 > c / sqrt(2) failed: {l1_norm} vs c={c}")

    return {
        "a": a,
        "b": b,
        "c": c,
        "radical": r_rad,
        "q_tilde_degree": len(q_tilde) - 1,
        "q_tilde_eval_1": q_at_1,
        "q_tilde_eval_neg1": q_at_neg1,
        "witness_odd_prime": witness_p,
        "cyclotomic_2p_product": cyc_norm,
        "l1_norm": l1_norm,
        "q_tilde_coeffs": q_tilde,
    }


# ---------------------------------------------------------------------------
# 7 & 8. Prime-power p^e derivative resonance (c-leg & b-leg) and Higham flip
# ---------------------------------------------------------------------------


def certify_habiro_prime_power_derivative_resonance(
    a: int,
    b: int,
    prime_p: int,
    leg: str = "c",
) -> dict:
    """Certify exact Z[X] mod Phi_{p^e}(X) prime-power derivative resonance on c-leg or b-leg."""
    _check(a >= 1 and b >= 1 and math.gcd(a, b) == 1, f"Require coprime positive (a, b), got ({a}, {b})")
    _check(_is_prime(prime_p), f"Require prime p, got {prime_p}")
    _check(leg in ("c", "b"), f"leg must be 'c' or 'b', got {leg!r}")

    c = a + b
    target_val = c if leg == "c" else b
    fac_target = _prime_factorization(target_val)
    exp_e = fac_target.get(prime_p, 0)
    _check(exp_e >= 2, f"Prime-power resonance requires p^2 | {leg}, got v_{prime_p}({target_val}) = {exp_e}")

    abc = a * b * c
    fac = _prime_factorization(abc)
    primes_s = sorted(fac.keys())
    r_rad = 1
    d_p = _q_frob(prime_p, _q_int(prime_p ** (exp_e - 1)))
    d_rest = [1]
    for q in primes_s:
        r_rad *= q
        if q != prime_p:
            d_rest = _poly_mul(d_rest, _q_frob(q, _q_int(q ** (fac[q] - 1))))

    w_poly = _q_frob_wronskian(r_rad, a, b)
    d_full = _poly_mul(d_p, d_rest)
    q_tilde, rem = _poly_divmod_monic_or_exact(w_poly, _poly_mul([-1, 1], d_full))
    _check(not rem, "Exact factorization W_R = (X - 1) D_p D_rest Q_tilde failed")

    # Cyclotomic polynomial Phi_{p^e}(X) = sum_{j=0}^{p-1} X^{j * p^{e-1}}
    phi_pe = _q_frob(prime_p ** (exp_e - 1), _q_int(prime_p))

    def _x_pow_sub_1(deg: int) -> list[int]:
        if deg == 0:
            return []
        out = [0] * (deg + 1)
        out[0] = -1
        out[deg] = 1
        return out

    def _x_pow(deg: int) -> list[int]:
        out = [0] * (deg + 1)
        out[deg] = 1
        return out

    x_sub_1_sq = _poly_mul([-1, 1], [-1, 1])
    lhs_poly = _poly_scale(
        prime_p**exp_e,
        _poly_mul(_poly_mul(_poly_mul(x_sub_1_sq, _x_pow_sub_1(r_rad)), d_rest), q_tilde),
    )

    if leg == "c":
        inner = _poly_sub(_poly_scale(r_rad, _x_pow_sub_1(a)), _x_pow_sub_1(r_rad * a))
        rhs_poly = _poly_scale(c, _poly_mul(_x_pow_sub_1(prime_p), inner))
    else:
        term1 = _poly_scale(r_rad, _poly_mul(_x_pow(r_rad * a), _x_pow_sub_1(a)))
        term2 = _poly_mul(_x_pow(a), _x_pow_sub_1(r_rad * a))
        rhs_poly = _poly_scale(b, _poly_mul(_x_pow_sub_1(prime_p), _poly_sub(term1, term2)))

    _, diff_mod = _poly_divmod_monic_or_exact(_poly_sub(lhs_poly, rhs_poly), phi_pe)
    _check(not diff_mod, f"Prime-power {leg}-leg derivative resonance failed mod Phi_{{p^e}}: {diff_mod}")

    return {
        "a": a,
        "b": b,
        "c": c,
        "leg": leg,
        "prime_p": prime_p,
        "exponent_e": exp_e,
        "radical": r_rad,
        "phi_degree": len(phi_pe) - 1,
        "verified_mod_cyclotomic": True,
    }


def certify_habiro_higham_kappa_and_float_flip(
    a: int,
    b: int,
    gamma: Fraction,
) -> dict:
    """Certify Higham kappa explosion, forced negative coefficients, and HighamSumBound flip."""
    _check(gamma >= 0, f"Require rounding envelope gamma >= 0, got {gamma}")
    base = certify_habiro_reduced_quotient_and_2p_floor(a, b)
    c = base["c"]
    r_rad = base["radical"]
    q_tilde = base["q_tilde_coeffs"]

    margin = Fraction(base["q_tilde_eval_1"])
    gross_mass = Fraction(base["l1_norm"])
    _check(margin == Fraction(r_rad * (r_rad - 1), 2) and margin > 0, "Invalid Q_tilde(1) margin")

    kappa_val = gross_mass / margin
    # Check kappa > sqrt(2) * c / (R * (R - 1)) in exact Fraction arithmetic via squaring
    rr = Fraction(r_rad * (r_rad - 1))
    _check(
        kappa_val * kappa_val > Fraction(2 * c * c) / (rr * rr),
        f"Higham kappa lower bound failed: kappa={kappa_val}",
    )

    neg_threshold_triggered = (r_rad * (r_rad - 1)) ** 2 <= 2 * c * c
    min_coeff = min(q_tilde)
    if neg_threshold_triggered:
        _check(min_coeff < 0, f"Expected forced negative coefficient in Q_tilde, got min={min_coeff}")

    # Check rounding-only sign flip threshold R(R - 1) <= sqrt(2) * gamma * c
    _check(
        rr * rr <= Fraction(2) * (gamma * Fraction(c)) ** 2,
        f"Rounding envelope gamma={gamma} below sign-flip threshold for R={r_rad}, c={c}",
    )
    fl_sum = margin - gamma * gross_mass
    _check(abs(fl_sum - margin) <= gamma * gross_mass, "HighamSumBound witness violated")
    _check(fl_sum < 0, f"Expected negative rounded sum fl_sum < 0, got {fl_sum}")

    return {
        "c": c,
        "radical": r_rad,
        "margin": margin,
        "gross_mass": gross_mass,
        "kappa": kappa_val,
        "min_coeff": min_coeff,
        "neg_threshold_triggered": neg_threshold_triggered,
        "fl_sum": fl_sum,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'hodge_holonomy_galois_wronskian_resonance')
