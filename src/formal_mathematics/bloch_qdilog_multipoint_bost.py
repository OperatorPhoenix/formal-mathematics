r"""Exact-arithmetic Garoufalidis-Scholze-Wheeler-Zagier Bloch-group finite quantum dilogarithm (x; q)_N, 5-term Bloch-Steinberg pentagon cocycle & Gasbarri-Herblot-Bost multi-point rational-point count engine.

Every certificate in this drawer runs in exact Python integer / ``fractions.Fraction`` arithmetic
(zero ``torch``, zero floating-point trust, ``-B -O`` safe with zero bare ``assert``s), mirroring
``AtlasTheory.SelfReference.GaroufalidisScholzeBlochQDilogAndGasbarriMultiPointSlopeEngine``.

Blind class (named at design time per Napkin 1.4):
- Certifies the algebraic ``q``-difference equation and Wagner ``q``-Hodge ``abc``-ratio residue of
  the finite quantum dilogarithm ``(x; q)_N in (Z[q])[x]``, exact 5-term Bloch-Steinberg pentagon
  wedge cancellation across prime valuations on ``Q \ {0, 1}``, and Gasbarri-Herblot-Bost
  multi-point Blaschke rank/root-count bounds given capacity factor ``gamma > 0`` and height cap
  ``h_max``; does NOT claim an unconditional proof of ``abc`` or effective Mordell without the
  analytic disc uniformization input ``gamma > 0``.
"""

from __future__ import annotations

from fractions import Fraction

from .wagner_qhodge_bost_slope import (
    BivPolyZX,
    PolyZ,
    biv_clean,
    biv_mul,
    biv_shift_qx,
    poly_z_divmod_unit_lead,
    poly_z_mul,
    q_int_z,
    wagner_qhodge_log_diff,
)


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def bloch_q_pochhammer_biv(n_order: int) -> BivPolyZX:
    """Construct ``(x; q)_N = prod_{0 <= k < N} (1 - q^k * x) in (Z[q])[x]``."""
    _check(n_order >= 0, f"bloch_q_pochhammer_biv requires N >= 0, got {n_order}")
    acc: BivPolyZX = {0: {0: 1}}
    for k in range(n_order):
        factor: BivPolyZX = {0: {0: 1}, 1: {k: -1}}
        acc = biv_mul(acc, factor)
    return biv_clean(acc)


def certify_bloch_qpochhammer_qhodge_and_flatness(n_order: int) -> dict:
    """Certify:
    1. ``(1 - x) * (q x; q)_N == (1 - q^N x) * (x; q)_N``,
    2. ``(1 - x) * D_{q,Hodge}((x; q)_N) == -(q - 1) [N]_q * x * (x; q)_N``,
    3. ``(q^N - 1) | coeff_m((1 - x) * D_{q,Hodge}((x; q)_N))`` in ``Z[q]`` for all ``m``.
    """
    _check(n_order >= 1, f"Require N >= 1 for cyclotomic flatness certificate, got {n_order}")
    pn = bloch_q_pochhammer_biv(n_order)
    pn_shifted = biv_shift_qx(pn)
    one_minus_x: BivPolyZX = {0: {0: 1}, 1: {0: -1}}
    one_minus_qnx: BivPolyZX = {0: {0: 1}, 1: {n_order: -1}}

    lhs_diff_eq = biv_mul(one_minus_x, pn_shifted)
    rhs_diff_eq = biv_mul(one_minus_qnx, pn)
    _check(lhs_diff_eq == rhs_diff_eq, f"(x; q)_{n_order} q-shift difference equation failed")

    dpn = wagner_qhodge_log_diff(pn)
    lhs_residue = biv_mul(one_minus_x, dpn)
    neg_qn_minus_1 = poly_z_mul({0: 1, 1: -1}, q_int_z(n_order))
    rhs_residue = biv_mul({1: neg_qn_minus_1}, pn)
    _check(lhs_residue == rhs_residue, f"Wagner q-Hodge abc-ratio residue failed at N={n_order}")

    qn_minus_1: PolyZ = {0: -1, n_order: 1}
    quotients: dict[int, PolyZ] = {}
    for m, cm in lhs_residue.items():
        quo, rem = poly_z_divmod_unit_lead(cm, qn_minus_1)
        _check(rem == {}, f"Cyclotomic (q^{n_order} - 1) flatness failed at x^{m}")
        quotients[m] = quo

    return {
        "order_N": n_order,
        "x_degree": max(pn.keys()) if pn else 0,
        "cyclotomic_quotients_count": len(quotients),
        "flat_mod_qN_minus_1": True,
    }


def _padic_ord_fraction(u: Fraction, p: int) -> int:
    _check(u != 0 and p >= 2, "Require non-zero Fraction and prime p >= 2")
    val = 0
    num = abs(u.numerator)
    den = u.denominator
    while num % p == 0:
        val += 1
        num //= p
    while den % p == 0:
        val -= 1
        den //= p
    return val


def certify_bloch_steinberg_pentagon(x: Fraction, y: Fraction, prime_p: int, prime_q: int) -> dict:
    """Certify the 5-term Bloch-Steinberg pentagon relation for p-adic and q-adic valuations on ``Q``."""
    _check(prime_p >= 2 and prime_q >= 2, "Require prime_p, prime_q >= 2")
    _check(
        x != 0 and x != 1 and y != 0 and y != 1 and x * y != 1,
        f"Degenerate Bloch pentagon point pair (x={x}, y={y}) hits {{0, 1}} or x*y == 1",
    )
    five_points = [
        x,
        y,
        (Fraction(1) - x) / (Fraction(1) - x * y),
        Fraction(1) - x * y,
        (Fraction(1) - y) / (Fraction(1) - x * y),
    ]
    terms: list[int] = []
    for u in five_points:
        _check(u != 0 and u != 1, f"Derived pentagon point {u} hit puncture {{0, 1}}")
        vp_u = _padic_ord_fraction(u, prime_p)
        vp_1u = _padic_ord_fraction(Fraction(1) - u, prime_p)
        vq_u = _padic_ord_fraction(u, prime_q)
        vq_1u = _padic_ord_fraction(Fraction(1) - u, prime_q)
        terms.append(vp_u * vq_1u - vp_1u * vq_u)

    total = sum(terms)
    _check(total == 0, f"Bloch-Steinberg 5-term pentagon failed: terms={terms}, sum={total}")
    return {
        "pentagon_points": five_points,
        "wedge_terms": terms,
        "pentagon_sum": total,
    }


def certify_gasbarri_multipoint_slope_and_point_count(
    point_ranks: list[int],
    step_degrees: list[Fraction],
    mu0: Fraction,
    mu_min: Fraction,
    h_max: Fraction,
    gamma: Fraction,
    restricted_rank_rc: int,
    section_degree_d: int,
    curve_degree: int,
    vanishing_poly_coeffs: list[Fraction],
    rational_points: list[Fraction],
) -> dict:
    """Certify Gasbarri-Herblot-Bost multi-point Blaschke exact quadratic weight, M-independent
    evaluated-rank ceiling, kernel non-vanishing ``R_C - R_eval >= 1``, and Bezout root bound.
    """
    m_pts = len(point_ranks)
    _check(len(step_degrees) == m_pts, "point_ranks and step_degrees length mismatch")
    _check(gamma > 0 and restricted_rank_rc >= 1, "Require gamma > 0 and R_C >= 1")
    _check(section_degree_d >= 0 and curve_degree >= 1, "Require D >= 0 and d_curve >= 1")

    blaschke_sum = 0
    prefix_rank = 0
    for s in range(m_pts):
        r_s = point_ranks[s]
        _check(r_s in (0, 1), f"Point-evaluation rank r_{s} must be in {{0, 1}}, got {r_s}")
        step_cap = Fraction(r_s) * (mu0 + h_max - gamma * Fraction(prefix_rank))
        _check(
            step_degrees[s] <= step_cap,
            f"Multi-point step {s} degree {step_degrees[s]} exceeds Blaschke cap {step_cap}",
        )
        blaschke_sum += r_s * prefix_rank
        prefix_rank += r_s

    r_eval = prefix_rank
    _check(
        2 * blaschke_sum == r_eval * (r_eval - 1),
        f"Exact multi-point Blaschke quadratic weight failed: 2*{blaschke_sum} != {r_eval}*{r_eval-1}",
    )

    total_deg = sum(step_degrees, Fraction(0))
    _check(Fraction(r_eval) * mu_min <= total_deg, "Harder-Narasimhan quotient lower bound violated")

    if r_eval >= 1:
        _check(
            gamma * Fraction(r_eval - 1) <= Fraction(2) * (mu0 - mu_min + h_max),
            "Gasbarri-Herblot multi-point rank ceiling violated",
        )

    _check(
        Fraction(2) * (mu0 - mu_min + h_max) < gamma * Fraction(restricted_rank_rc - 1),
        "Restricted section rank R_C below multi-point kernel domination threshold",
    )
    kernel_floor = restricted_rank_rc - r_eval
    _check(r_eval < restricted_rank_rc and kernel_floor >= 1, "Expected nonzero multi-point kernel")

    nonzero_degs = [idx for idx, c in enumerate(vanishing_poly_coeffs) if c != 0]
    _check(bool(nonzero_degs), "Vanishing section polynomial P must be non-zero")
    nat_deg = max(nonzero_degs)
    bezout_cap = section_degree_d * curve_degree
    _check(nat_deg <= bezout_cap, f"Polynomial degree {nat_deg} exceeds D*d_curve = {bezout_cap}")

    distinct_pts = set(rational_points)
    _check(len(distinct_pts) == len(rational_points), "Rational points list must contain distinct points")
    for z in rational_points:
        eval_z = sum(c * (z ** idx) for idx, c in enumerate(vanishing_poly_coeffs))
        _check(eval_z == 0, f"Section polynomial failed to vanish at point z={z}: P(z)={eval_z}")
    _check(len(rational_points) <= bezout_cap, "Bezout rational-point count bound violated")

    return {
        "num_points_filtered_M": m_pts,
        "evaluated_rank_R": r_eval,
        "blaschke_weight": blaschke_sum,
        "kernel_rank_floor": kernel_floor,
        "distinct_roots_count": len(rational_points),
        "bezout_point_cap": bezout_cap,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'bloch_qdilog_multipoint_bost')
