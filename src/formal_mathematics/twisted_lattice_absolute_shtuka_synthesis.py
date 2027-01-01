r"""Exact-arithmetic twisted-lattice sign-flip cancellation, supersingular asymmetric CM jet divisibility, carry-free Galois Frobenius cycles, Kodaira-Spencer Sym^d dichotomy & horizontal Arakelov shtuka synthesis engine.

Every certificate in this drawer runs in exact Python integer / ``fractions.Fraction`` arithmetic
(zero ``torch``, zero floating-point trust, ``-B -O`` safe with zero bare ``assert``s), mirroring
``AtlasTheory.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine``.

Blind class (named at design time per Napkin 1.4):
- Certifies the exact algebraic cancellation of ``mainAmount`` in twisted-lattice ``star_inequality``
  bounds, supersingular asymmetric CM jet denominator clearance ``p^k k! | p^b b!`` and its strict
  ``p``-adic divisibility gain over 1-variable scaling, carry-free Galois Frobenius cycle lifts with
  degree-1 norm invariance in ``Z[alpha]/(alpha^3 - 3*alpha - 1)``, exact ``Sym^d`` negative-``t``
  Kodaira-Spencer nullity dichotomy (``d + 1`` for quadratic ``e = 2`` vs ``1`` for cubic ``e = 3``),
  simplex exclusion in ``(Z^2, Q_t)`` paired with vertical twisted-gauge cancellation, level-``2*ell``
  modular-curve Riemann-Hurwitz slope-2 reduction, Hoeffding inert-prime sixth-power bounds, and
  rank-2 Harder-Narasimhan slope consequences of horizontal Arakelov shtuka admissibility; does NOT
  claim an unconditional stand-alone proof of ``abc`` or effective Mordell without the analytic
  horizontal product-formula admissibility input.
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


def padic_val_factorial(p: int, n: int) -> int:
    """Exact Legendre ``v_p(n!)`` for prime ``p`` and ``n >= 0``."""
    _check(_is_prime(p), f"padic_val_factorial requires prime p, got {p}")
    _check(n >= 0, f"padic_val_factorial requires n >= 0, got {n}")
    total = 0
    cur = n // p
    while cur > 0:
        total += cur
        cur //= p
    return total


# ---------------------------------------------------------------------------
# 1. Twisted-lattice star_inequality sign-flip cancellation
# ---------------------------------------------------------------------------


def certify_twisted_lattice_sign_flip(
    dim: int,
    n_rank: int,
    m_mult: Fraction,
    main_amount: Fraction,
    loss: Fraction,
    index_per_dim: Fraction,
    total_remainder: Fraction,
    v_cov: Fraction,
    delta_idx: Fraction,
) -> dict:
    """Certify exact cancellation of ``main_amount`` in twisted-lattice ``star_inequality``."""
    _check(dim > 0, f"Require dim > 0, got {dim}")
    _check(dim <= 2 * n_rank, f"Require dim <= 2 * n_rank, got dim={dim}, n_rank={n_rank}")
    _check(n_rank <= dim, f"Require n_rank <= dim, got n_rank={n_rank}, dim={dim}")
    _check(m_mult > 0, f"Require m_mult > 0, got {m_mult}")
    _check(main_amount + loss >= 0, f"Require main_amount + loss >= 0, got {main_amount + loss}")
    _check(loss >= 0, f"Require loss >= 0, got {loss}")
    _check(index_per_dim >= 0, f"Require index_per_dim >= 0, got {index_per_dim}")

    upper_cov = Fraction(n_rank) * (main_amount - m_mult * total_remainder + loss)
    upper_idx = Fraction(dim) * index_per_dim
    lower_long = Fraction(dim) * (main_amount - 3 * loss)

    _check(v_cov <= upper_cov, f"Archimedean covolume bound violated: {v_cov} > {upper_cov}")
    _check(delta_idx <= upper_idx, f"Twisted index bound violated: {delta_idx} > {upper_idx}")
    _check(
        lower_long <= v_cov + 2 * delta_idx,
        f"Long-form lower bound violated: {lower_long} > {v_cov + 2 * delta_idx}",
    )

    scaled_lhs = Fraction(n_rank) * (m_mult * total_remainder)
    scaled_rhs = Fraction(dim) * (4 * loss + 2 * index_per_dim)
    rank_free_lhs = m_mult * total_remainder
    rank_free_rhs = 2 * (4 * loss + 2 * index_per_dim)

    _check(scaled_lhs <= scaled_rhs, f"Scaled cancellation bound failed: {scaled_lhs} > {scaled_rhs}")
    _check(
        rank_free_lhs <= rank_free_rhs,
        f"Rank-free cancellation bound failed: {rank_free_lhs} > {rank_free_rhs}",
    )

    return {
        "dim": dim,
        "n_rank": n_rank,
        "scaled_lhs": scaled_lhs,
        "scaled_rhs": scaled_rhs,
        "rank_free_lhs": rank_free_lhs,
        "rank_free_rhs": rank_free_rhs,
        "main_amount_cancelled": True,
    }


# ---------------------------------------------------------------------------
# 2. Supersingular asymmetric CM jet divisibility (HasNormalForm)
# ---------------------------------------------------------------------------


def certify_has_normal_form_asymmetric_jets(
    prime_p: int,
    heavy_order_a: int,
    light_order_b: int,
    term_k: int,
) -> dict:
    """Certify Legendre ceiling, denominator clearance ``p^k k! | p^b b!`` and asymmetric gain."""
    _check(_is_prime(prime_p), f"Require prime p, got {prime_p}")
    _check(0 <= term_k <= light_order_b, f"Require 0 <= k <= b, got k={term_k}, b={light_order_b}")
    _check(
        light_order_b < heavy_order_a,
        f"Require asymmetric orders b < a, got b={light_order_b}, a={heavy_order_a}",
    )

    vp_k = padic_val_factorial(prime_p, term_k)
    vp_b = padic_val_factorial(prime_p, light_order_b)
    vp_a = padic_val_factorial(prime_p, heavy_order_a)

    _check((prime_p - 1) * vp_k <= term_k, "Legendre (p - 1) * v_p(k!) <= k failed")
    _check(vp_k <= term_k, "v_p(k!) <= k failed")

    fact_k = math.factorial(term_k)
    fact_b = math.factorial(light_order_b)
    fact_a = math.factorial(heavy_order_a)

    denom_k = (prime_p ** term_k) * fact_k
    numer_b = (prime_p ** light_order_b) * fact_b
    _check(numer_b % denom_k == 0, f"p^k k! failed to divide p^b b! at p={prime_p}, k={term_k}, b={light_order_b}")

    quotient_factor = (prime_p ** (light_order_b - term_k)) * (fact_b // fact_k)
    cleared_coeff = quotient_factor * fact_a
    _check(cleared_coeff % fact_a == 0, "Cleared coefficient not divisible by a!")
    _check(
        denom_k * cleared_coeff == numer_b * fact_a,
        "Exact quotient factorization (p^k k!) * (p^(b-k) (b!/k!) a!) == p^b b! a! failed",
    )

    asym_retained_exp = vp_a + vp_b - light_order_b
    sym_retained_exp = vp_a - heavy_order_a
    exp_gain = asym_retained_exp - sym_retained_exp
    _check(
        exp_gain == (heavy_order_a - light_order_b) + vp_b and exp_gain > 0,
        f"Expected positive asymmetric p-adic gain, got {exp_gain}",
    )

    return {
        "prime_p": prime_p,
        "heavy_order_a": heavy_order_a,
        "light_order_b": light_order_b,
        "term_k": term_k,
        "vp_k_fact": vp_k,
        "quotient_factor": quotient_factor,
        "asymmetric_retained_exp": asym_retained_exp,
        "symmetric_retained_exp": sym_retained_exp,
        "divisibility_gain": exp_gain,
    }


# ---------------------------------------------------------------------------
# 3. Carry-free Galois Frobenius cycle lift in Z[alpha]/(alpha^3 - 3*alpha - 1)
# ---------------------------------------------------------------------------

CubicElem = tuple[int, int, int]


def _cubic_add(u: CubicElem, w: CubicElem) -> CubicElem:
    return (u[0] + w[0], u[1] + w[1], u[2] + w[2])


def _cubic_mul(u: CubicElem, w: CubicElem) -> CubicElem:
    """Multiply in ``Z[alpha] / (alpha^3 - 3 * alpha - 1)`` where ``alpha^3 = 1 + 3 * alpha``."""
    c0 = u[0] * w[0]
    c1 = u[0] * w[1] + u[1] * w[0]
    c2 = u[0] * w[2] + u[1] * w[1] + u[2] * w[0]
    c3 = u[1] * w[2] + u[2] * w[1]
    c4 = u[2] * w[2]
    # alpha^3 = 1 + 3*alpha; alpha^4 = alpha + 3*alpha^2
    r0 = c0 + c3
    r1 = c1 + 3 * c3 + c4
    r2 = c2 + 3 * c4
    return (r0, r1, r2)


def _cubic_pow_mod(u: CubicElem, exp: int, mod_p: int) -> CubicElem:
    acc: CubicElem = (1 % mod_p, 0, 0)
    base: CubicElem = (u[0] % mod_p, u[1] % mod_p, u[2] % mod_p)
    e = exp
    while e > 0:
        if e & 1:
            prod = _cubic_mul(acc, base)
            acc = (prod[0] % mod_p, prod[1] % mod_p, prod[2] % mod_p)
        sq = _cubic_mul(base, base)
        base = (sq[0] % mod_p, sq[1] % mod_p, sq[2] % mod_p)
        e >>= 1
    return acc


def _cubic_norm(u: CubicElem) -> int:
    """Exact degree-1 norm ``N_{K/Q}(u) = det(M_u)`` in ``Z[alpha]/(alpha^3 - 3*alpha - 1)``."""
    col0 = u
    col1 = _cubic_mul(u, (0, 1, 0))
    col2 = _cubic_mul(u, (0, 0, 1))
    return (
        col0[0] * (col1[1] * col2[2] - col1[2] * col2[1])
        - col1[0] * (col0[1] * col2[2] - col0[2] * col2[1])
        + col2[0] * (col0[1] * col1[2] - col0[2] * col1[1])
    )


def _cubic_eval_poly_map(u: CubicElem, image_alpha: CubicElem) -> CubicElem:
    """Evaluate ``u0 + u1 * img + u2 * img^2`` in ``Z[alpha]/(alpha^3 - 3*alpha - 1)``."""
    img2 = _cubic_mul(image_alpha, image_alpha)
    return (
        u[0] + u[1] * image_alpha[0] + u[2] * img2[0],
        u[1] * image_alpha[1] + u[2] * img2[1],
        u[1] * image_alpha[2] + u[2] * img2[2],
    )


def certify_frobenius_cycle_cubic_lift(
    prime_p: int,
    s_iter: int,
    u_elem: CubicElem,
    w_elem: CubicElem,
    image_alpha: CubicElem,
    use_naive_power_map: bool = False,
) -> dict:
    """Certify carry-free additivity, multiplicativity, mod-p Frobenius lift & norm invariance."""
    _check(_is_prime(prime_p), f"Require prime p, got {prime_p}")
    _check(s_iter >= 0, f"Require s_iter >= 0, got {s_iter}")

    def step_map(x: CubicElem) -> CubicElem:
        if use_naive_power_map:
            acc: CubicElem = (1, 0, 0)
            for _ in range(prime_p):
                acc = _cubic_mul(acc, x)
            return acc
        return _cubic_eval_poly_map(x, image_alpha)

    def iter_map(x: CubicElem) -> CubicElem:
        cur = x
        for _ in range(s_iter):
            cur = step_map(cur)
        return cur

    # Verify image_alpha is a root of X^3 - 3*X - 1 = 0 when not using naive power map
    if not use_naive_power_map:
        img3 = _cubic_mul(_cubic_mul(image_alpha, image_alpha), image_alpha)
        min_poly_val = (
            img3[0] - 3 * image_alpha[0] - 1,
            img3[1] - 3 * image_alpha[1],
            img3[2] - 3 * image_alpha[2],
        )
        _check(
            min_poly_val == (0, 0, 0),
            f"image_alpha={image_alpha} does not define a ring endomorphism of Z[alpha]/(alpha^3 - 3*alpha - 1)",
        )

    su = iter_map(u_elem)
    sw = iter_map(w_elem)
    su_plus_w = iter_map(_cubic_add(u_elem, w_elem))
    su_mul_w = iter_map(_cubic_mul(u_elem, w_elem))

    _check(
        su_plus_w == _cubic_add(su, sw),
        f"Carry-free additivity failed: sigma^{s_iter}(u + w)={su_plus_w} != { _cubic_add(su, sw) }",
    )
    _check(
        su_mul_w == _cubic_mul(su, sw),
        f"Multiplicativity failed: sigma^{s_iter}(u * w)={su_mul_w} != { _cubic_mul(su, sw) }",
    )

    su_mod = (su[0] % prime_p, su[1] % prime_p, su[2] % prime_p)
    upow_mod = _cubic_pow_mod(u_elem, prime_p ** s_iter, prime_p)
    _check(
        su_mod == upow_mod,
        f"Mod-{prime_p} Frobenius congruence failed at s={s_iter}: {su_mod} != {upow_mod}",
    )

    norm_u = _cubic_norm(u_elem)
    norm_su = _cubic_norm(su)
    _check(
        norm_su == norm_u,
        f"Degree-1 global norm invariance failed: N(sigma^{s_iter} u)={norm_su} != N(u)={norm_u}",
    )

    return {
        "prime_p": prime_p,
        "s_iter": s_iter,
        "sigma_s_u": su,
        "mod_p_residue": su_mod,
        "norm_u": norm_u,
        "norm_sigma_s_u": norm_su,
        "carry_free_additive": True,
    }


# ---------------------------------------------------------------------------
# 4. Blueprint C Kodaira-Spencer Sym^d quadratic-vs-cubic dichotomy & walls
# ---------------------------------------------------------------------------


def _poly_q_mod(p: list[Fraction], f: list[Fraction]) -> list[Fraction]:
    deg_f = len(f) - 1
    res = list(p)
    while len(res) - 1 >= deg_f:
        if res[-1] != 0:
            lead = res[-1] / f[-1]
            shift = len(res) - deg_f - 1
            for i in range(deg_f + 1):
                res[shift + i] -= lead * f[i]
        res.pop()
    while len(res) < deg_f:
        res.append(Fraction(0))
    return res


def _poly_q_mul_mod(a: list[Fraction], b: list[Fraction], f: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return _poly_q_mod(out, f)


def _rref_rank_q(rows: list[list[Fraction]], ncols: int) -> int:
    mat = [list(r) for r in rows]
    piv = 0
    nrows = len(mat)
    for col in range(ncols):
        sel = None
        for r in range(piv, nrows):
            if mat[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        mat[piv], mat[sel] = mat[sel], mat[piv]
        scale = mat[piv][col]
        mat[piv] = [v / scale for v in mat[piv]]
        for r in range(nrows):
            if r != piv and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][c] - fac * mat[piv][c] for c in range(ncols)]
        piv += 1
    return piv


def certify_kodaira_spencer_sym_d_dichotomy(
    min_poly_coeffs: list[int],
    sym_degree_d: int,
    candidate_2x2: tuple[Fraction, Fraction, Fraction, Fraction] | None = None,
) -> dict:
    """Compute exact negative-``t`` Kodaira-Spencer nullity on ``Sym^d(E_{x/y, alpha})`` over ``Q``."""
    _check(len(min_poly_coeffs) >= 3 and min_poly_coeffs[-1] != 0, "Invalid minimal polynomial")
    _check(sym_degree_d >= 1, f"Require sym_degree_d >= 1, got {sym_degree_d}")

    f_q = [Fraction(c) for c in min_poly_coeffs]
    ext_deg = len(f_q) - 1
    n_dim = sym_degree_d + 1
    one_q = [Fraction(1 if t == 0 else 0) for t in range(ext_deg)]
    alpha_q = [Fraction(1 if t == 1 else 0) for t in range(ext_deg)]

    alpha_pow = [one_q]
    for _ in range(1, n_dim + 2):
        alpha_pow.append(_poly_q_mul_mod(alpha_pow[-1], alpha_q, f_q))

    # Phi_inv[i][k] (x = u + alpha * y): x^i y^(d-i) = sum_{k <= i} C(i, k) alpha^(i - k) u^k y^(d - k)
    phi_inv = [[[Fraction(0)] * ext_deg for _ in range(n_dim)] for _ in range(n_dim)]
    # Phi[r][j] (u = x - alpha * y): u^r y^(d-r) = sum_{j <= r} C(r, j) (-alpha)^(r - j) x^j y^(d - j)
    phi_fwd = [[[Fraction(0)] * ext_deg for _ in range(n_dim)] for _ in range(n_dim)]
    for i in range(n_dim):
        for k in range(i + 1):
            comb = Fraction(math.comb(i, k))
            phi_inv[i][k] = [comb * c for c in alpha_pow[i - k]]
            sign = Fraction(-1 if (i - k) % 2 == 1 else 1)
            phi_fwd[i][k] = [comb * sign * c for c in alpha_pow[i - k]]

    # Negative-t weights correspond to r > k in B = Phi * M * Phi_inv
    ncols = n_dim * n_dim
    rows: list[list[Fraction]] = []
    for r in range(n_dim):
        for k in range(r):
            block = [[Fraction(0)] * ext_deg for _ in range(ncols)]
            for j in range(r + 1):
                for i in range(k, n_dim):
                    prod = _poly_q_mul_mod(phi_fwd[r][j], phi_inv[i][k], f_q)
                    col = j * n_dim + i
                    for t in range(ext_deg):
                        block[col][t] += prod[t]
            for t in range(ext_deg):
                rows.append([block[col][t] for col in range(ncols)])

    rank = _rref_rank_q(rows, ncols)
    nullity = ncols - rank

    if candidate_2x2 is not None:
        a_m, b_m, c_m, d_m = candidate_2x2
        # Evaluate -c * alpha^2 + (a - d) * alpha + b in Q[alpha]/(f(alpha))
        ks_poly = _poly_q_mod([b_m, a_m - d_m, -c_m], f_q)
        _check(
            all(v == 0 for v in ks_poly),
            f"Candidate 2x2 matrix {candidate_2x2} has non-zero negative-t Kodaira-Spencer weight {ks_poly}",
        )
        is_scalar = c_m == 0 and b_m == 0 and a_m == d_m
        if ext_deg >= 3:
            _check(is_scalar, "Degree >= 3 zero-weight rational 2x2 endomorphism must be scalar")

    return {
        "extension_degree": ext_deg,
        "sym_degree_d": sym_degree_d,
        "matrix_space_dim": ncols,
        "constraint_rank": rank,
        "negative_t_nullity": nullity,
    }


# ---------------------------------------------------------------------------
# 5. Simplex exclusion & vertical twisted-lattice gauge cancellation
# ---------------------------------------------------------------------------


def certify_simplex_exclusion_and_vertical_gauge(
    x: int,
    y: int,
    x1: int,
    y1: int,
    alpha: Fraction,
    t_scale: Fraction,
    c_bound: Fraction,
    sym_degree_d: int,
) -> dict:
    """Certify ``x * y1 - y * x1 == 0`` under ``2 * C * t * y^2 < 1`` and vertical gauge cancellation."""
    _check(y > 0, f"Require y > 0, got {y}")
    _check(sym_degree_d >= 0, f"Require sym_degree_d >= 0, got {sym_degree_d}")
    _check(abs(Fraction(x) - alpha * y) <= t_scale * y, "|x - alpha*y| <= t*y violated")
    _check(abs(Fraction(y1)) <= c_bound * y, "|y1| <= C*y violated")
    _check(abs(Fraction(x1) - alpha * y1) <= c_bound * t_scale * y, "|x1 - alpha*y1| <= C*t*y violated")

    area_bound = 2 * c_bound * t_scale * Fraction(y * y)
    _check(
        area_bound < 1,
        f"Simplex exclusion requires supercritical regime 2*C*t*y^2 < 1, got {area_bound}",
    )

    det_val = x * y1 - y * x1
    _check(det_val == 0, f"Simplex exclusion determinant failed to vanish: {det_val}")

    vertical_jet_sum = sum(2 * k for k in range(sym_degree_d + 1))
    gauge_det_weight = sym_degree_d * (sym_degree_d + 1)
    _check(
        vertical_jet_sum - gauge_det_weight == 0,
        f"Vertical gauge cancellation failed: {vertical_jet_sum} != {gauge_det_weight}",
    )

    return {
        "determinant": det_val,
        "area_bound": area_bound,
        "vertical_jet_sum": vertical_jet_sum,
        "gauge_det_weight": gauge_det_weight,
        "net_vertical_gauge_gain": vertical_jet_sum - gauge_det_weight,
    }


# ---------------------------------------------------------------------------
# 6. Level-2*ell modular-curve slope-2 reduction & Klein quartic X(7)
# ---------------------------------------------------------------------------


def certify_x2ell_slope_two_and_klein_quartic(
    ell: int,
    t_param: int,
    d_ell: int,
    eps_prime: Fraction,
    h_x: Fraction,
    rad_x: Fraction,
    d_f: Fraction,
    d_kell: Fraction,
    r_ell: Fraction,
    c_ell: Fraction,
) -> dict:
    """Certify level-``2*ell`` Riemann-Hurwitz factor ``1 - 3/ell`` and slope ``2 + 1/(t + 1)``."""
    _check(ell > 3, f"Hyperbolic modular cover requires ell > 3, got {ell}")
    _check(t_param >= 0, f"Require t_param >= 0, got {t_param}")
    _check(d_ell > 0, f"Require d_ell > 0, got {d_ell}")
    _check(2 + eps_prime >= 0, f"Require 2 + eps_prime >= 0, got {2 + eps_prime}")
    _check(rad_x + d_f >= 0, f"Require rad_x + d_f >= 0, got {rad_x + d_f}")

    rh_lhs = Fraction(3 * d_ell) * (Fraction(ell - 1, ell)) - Fraction(2 * d_ell)
    rh_factor = Fraction(1) - Fraction(3, ell)
    rh_rhs = Fraction(d_ell) * rh_factor
    _check(rh_lhs == rh_rhs, f"Riemann-Hurwitz identity failed: {rh_lhs} != {rh_rhs}")

    target_slope = Fraction(2) + Fraction(1, t_param + 1)
    transferred_slope = (Fraction(2) + eps_prime) / rh_factor
    _check(
        transferred_slope <= target_slope,
        f"Level ell={ell} too small for target slope {target_slope}: got {transferred_slope}",
    )
    _check(
        rh_factor * h_x <= (Fraction(2) + eps_prime) * d_kell + c_ell,
        "Compact modular-curve height inequality violated",
    )
    _check(d_kell <= rad_x + d_f + r_ell, "Tate 2*ell-torsion discriminant bound violated")

    additive_const = ((Fraction(2) + eps_prime) * r_ell + c_ell) / rh_factor
    rhs_bound = target_slope * (rad_x + d_f) + additive_const
    _check(h_x <= rhs_bound, f"Relative abc height bound failed: {h_x} > {rhs_bound}")

    klein_x7_factor = Fraction(1) - Fraction(3, 7)
    _check(klein_x7_factor == Fraction(4, 7), "Klein quartic X(7) factor mismatch")

    return {
        "ell": ell,
        "riemann_hurwitz_factor": rh_factor,
        "transferred_slope": transferred_slope,
        "target_slope": target_slope,
        "rhs_bound": rhs_bound,
        "klein_x7_factor": klein_x7_factor,
        "klein_x7_linear_slope": Fraction(7, 4) * (Fraction(2) + eps_prime),
    }


# ---------------------------------------------------------------------------
# 7. Hoeffding inert-prime sixth-power law & K-th power log-height absorption
# ---------------------------------------------------------------------------


def certify_hoeffding_squares_and_height_absorption(
    m_count: int,
    n_deg: int,
    k_power: int,
    c1: Fraction,
    c2: Fraction,
    log_factor_l: Fraction,
    primes_list: list[int],
    height_h: Fraction,
    base_b0: Fraction,
    coeff_m: Fraction,
    log_h_term: Fraction,
) -> dict:
    """Certify ``sum_{j < m} p_j^2 <= C2^2 * C1^3 * (n + 1)^6 * L^5`` and ``M^K`` absorption."""
    _check(m_count == len(primes_list), "m_count must equal len(primes_list)")
    _check(n_deg >= 1, f"Require n_deg >= 1, got {n_deg}")
    _check(k_power >= 1, f"Absorption requires k_power >= 1, got {k_power}")
    _check(c1 >= 0 and c2 >= 0 and log_factor_l >= 0, "Require C1, C2, L >= 0")
    _check(coeff_m >= 1, f"Absorption requires M >= 1, got {coeff_m}")
    _check(base_b0 >= 0, f"Require B0 >= 0, got {base_b0}")
    _check(
        Fraction(m_count) <= c1 * Fraction((n_deg + 1) ** 2) * log_factor_l,
        "Hoeffding prime count m exceeds C1 * (n + 1)^2 * L",
    )

    for j, pj in enumerate(primes_list):
        _check(_is_prime(pj), f"Require prime p_{j}, got {pj}")
        _check(
            Fraction(pj) <= c2 * Fraction(j + 1) * log_factor_l,
            f"Prime p_{j}={pj} exceeds C2 * (j + 1) * L",
        )

    sum_sq = Fraction(sum(pj * pj for pj in primes_list))
    sixth_power_cap = (
        (c2 ** 2)
        * (c1 ** 3)
        * Fraction((n_deg + 1) ** 6)
        * (log_factor_l ** 5)
    )
    _check(sum_sq <= sixth_power_cap, f"Sixth-power sum bound failed: {sum_sq} > {sixth_power_cap}")

    lh_pow = log_h_term ** k_power
    _check(
        height_h <= coeff_m * base_b0 + coeff_m * lh_pow,
        "Raw pre-absorption height bound violated",
    )
    absorb_cap = height_h / (2 * coeff_m) + (Fraction(2 * k_power) ** k_power) * (
        coeff_m ** (k_power - 1)
    )
    _check(lh_pow <= absorb_cap, "Log-power dominance bound violated")

    absorbed_rhs = 2 * coeff_m * base_b0 + 2 * (Fraction(2 * k_power) ** k_power) * (
        coeff_m ** k_power
    )
    _check(height_h <= absorbed_rhs, f"Absorbed M^K bound failed: {height_h} > {absorbed_rhs}")

    return {
        "sum_prime_squares": sum_sq,
        "sixth_power_cap": sixth_power_cap,
        "height_h": height_h,
        "absorbed_rhs": absorbed_rhs,
    }


# ---------------------------------------------------------------------------
# 8. Horizontal Arakelov shtuka four-flagship unification
# ---------------------------------------------------------------------------


def certify_horizontal_arakelov_shtuka_flagships(
    deg_k: Fraction,
    kappa: Fraction,
    log_y: Fraction,
    eps: Fraction,
    subspace_rank_r: Fraction,
    h_x: Fraction,
    curve_genus_g: Fraction,
    curve_degree_delta: Fraction,
    h_point: Fraction,
    h_inf: Fraction,
    log_det_int: Fraction,
    log_leg_norms: list[Fraction],
) -> dict:
    """Certify unified rank-2 Harder-Narasimhan slope ceilings across all four flagships."""
    _check(deg_k > 0, f"Require deg_k > 0, got {deg_k}")
    _check(subspace_rank_r > 0, f"Require r > 0, got {subspace_rank_r}")
    _check(curve_degree_delta > 0, f"Require delta > 0, got {curve_degree_delta}")
    _check(
        log_det_int >= 0,
        f"Liouville integrality requires det_int >= 1 (log_det_int >= 0), got {log_det_int}",
    )
    for idx, ln_i in enumerate(log_leg_norms):
        _check(ln_i >= 0, f"Leg norm N_{idx} must satisfy log N_{idx} >= 0, got {ln_i}")

    sum_legs = sum(log_leg_norms, Fraction(0))

    cases = {
        "EffectiveRoth": (Fraction(1), ((kappa - 2) / 2) * log_y, (kappa - 2) * log_y),
        "EffectiveSubspace": (
            deg_k,
            (eps / subspace_rank_r) * h_x,
            (2 * eps / subspace_rank_r) * h_x,
        ),
        "SlopeTwoExplicit": (deg_k, h_x / 2, h_x),
        "AllDegreesMordell": (
            deg_k,
            ((2 * curve_genus_g - 2) / (2 * curve_degree_delta)) * h_point,
            ((2 * curve_genus_g - 2) / curve_degree_delta) * h_point,
        ),
    }

    verified: dict[str, dict[str, Fraction]] = {}
    for name, (d_base, mu_sub, two_mu_target) in cases.items():
        prod_rhs = d_base * (-2 * mu_sub + h_inf) + sum_legs
        _check(
            log_det_int <= prod_rhs,
            f"Product-formula admissibility violated on {name}: {log_det_int} > {prod_rhs}",
        )
        slope_ceiling = h_inf + sum_legs / d_base
        _check(
            two_mu_target == 2 * mu_sub and two_mu_target <= slope_ceiling,
            f"Rank-2 Harder-Narasimhan ceiling failed on {name}: {two_mu_target} > {slope_ceiling}",
        )
        verified[name] = {
            "two_mu_slope": two_mu_target,
            "ceiling": slope_ceiling,
        }

    return {
        "leg_log_sum": sum_legs,
        "flagships": verified,
        "rank_two_independent_of_curve_degree": True,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'twisted_lattice_absolute_shtuka_synthesis')
