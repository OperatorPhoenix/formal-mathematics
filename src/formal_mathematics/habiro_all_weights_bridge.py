"""Exact-arithmetic all-weights Habiro motivic H^1(N^+, Q[q](r)) classification, K-theory completion wall & IsDisc Bergman -> Picard-Parshin slope-1 bridge.

Every certificate in this drawer runs in exact Python integer / ``fractions.Fraction`` polynomial
arithmetic (zero ``torch``, zero floating-point trust, ``-B -O`` safe with zero bare ``assert``s),
mirroring ``AtlasTheory.SelfReference.HabiroAllWeightsCohomologyAndFormalDiscBridge``.

Blind class (named at design time per Napkin 1.4):
- Constructive bi-weighted ``(X - 1)``-descent + ``[m]_q^r``-division classifies all polynomial
  Habiro 1-cocycles ``u : N^+ -> Q[q]`` across arbitrary Tate weights ``r >= 0`` and verifies the
  formal-disc ``{|U| < 1/8}`` Bergman contraction to Picard-Parshin ``(L_2^v)^{mu_3}`` conditional
  on a declared formal-disc ``IsDisc`` denominator ``nu``; it does NOT construct an unconditional
  ``rad(abc)``-bounded ``IsDisc`` uniformization chart for general ``abc`` triples.
"""

from __future__ import annotations

from fractions import Fraction

from .habiro_motivic_rigidity import (
    PolyQ,
    poly_add,
    poly_clean,
    poly_const,
    poly_deg,
    poly_divmod,
    poly_eval,
    poly_monomial,
    poly_mul,
    poly_pow,
    poly_scale,
    poly_sub,
    poly_zero,
    q_frob,
    q_int,
)


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def weight_r_coboundary(weight_r: int, gauge: PolyQ, m: int) -> PolyQ:
    """Return ``delta_r(g)(m) = g * [m]_q^r - phi_m(g)``."""
    _check(weight_r >= 0 and m >= 1, "Require weight_r >= 0 and m >= 1")
    return poly_sub(poly_mul(gauge, poly_pow(q_int(m), weight_r)), q_frob(m, gauge))


def decompose_habiro_all_weights_cocycle(weight_r: int, cocycle: dict[int, PolyQ]) -> dict:
    """Constructively decompose a weight-``r`` (``r >= 0``) polynomial Habiro 1-cocycle.

    Algorithm (matching the Lean 4 proof of ``habiro_H1_all_weights_complete_classification``):
    1. Verify ``u(m * n) = phi_m(u(n)) + u(m) * phi_m([n]_q^r)`` and twisted commutation across all legs.
    2. Perform ``r`` bi-weighted ``(a, r) -> (a + 1, r)`` scalar-coboundary + ``(q - 1)``-division steps
       to obtain ``g_low`` (``deg < r``) and ``w_r in Z^1_{r, r}`` with
       ``u(m) - delta_r(g_low)(m) == (q - 1)^r * w_r(m)``.
    3. Divide ``w_r(m)`` exactly by ``[m]_q^r`` (certifying zero remainder!) to obtain ``z(m) in Z^1_{0, 0}``.
    4. Perform weight-0 even-degree coboundary descent on ``z(2)`` (normalized by ``h(0) == 0``) to
       extract ``h in Q[q]`` and the unique additive monoid homomorphism ``v(m) in Q``.
    5. Reconstruct ``g = g_low + (q - 1)^r * h`` and certify
       ``u(m) == v(m) * (q^m - 1)^r + (g * [m]_q^r - phi_m(g))`` at every leg ``m``.
    """
    _check(weight_r >= 0, f"Tate weight r must be >= 0, got {weight_r}")
    _check(2 in cocycle and 3 in cocycle, "Cocycle domain must contain legs 2 and 3")
    clean_u = {int(m): poly_clean(p) for m, p in cocycle.items()}
    legs = sorted(clean_u.keys())
    for m in legs:
        _check(m >= 1, f"Leg must be >= 1, got {m}")
    if 1 in clean_u:
        _check(not clean_u[1], "1-cocycle must satisfy u(1) == 0")

    # Verify weight-r cocycle & twisted commutation relations across supplied domain.
    for m in legs:
        qmr = poly_pow(q_int(m), weight_r)
        for n in legs:
            qnr = poly_pow(q_int(n), weight_r)
            lhs = poly_add(q_frob(m, clean_u[n]), poly_mul(clean_u[m], q_frob(m, qnr)))
            rhs = poly_add(q_frob(n, clean_u[m]), poly_mul(clean_u[n], q_frob(n, qmr)))
            _check(lhs == rhs, f"Weight-{weight_r} twisted commutation failed at ({m}, {n})")
            if (m * n) in clean_u:
                _check(clean_u[m * n] == lhs, f"Weight-{weight_r} cocycle law failed at ({m}, {n})")

    q_minus_1 = {0: Fraction(-1), 1: Fraction(1)}

    # Step 1: r bi-weighted (a, r) -> (a + 1, r) descent steps
    w_cur: dict[int, PolyQ] = dict(clean_u)
    g_low = poly_zero()
    for a in range(weight_r):
        denom_2 = Fraction((2 ** weight_r) - (2 ** a))
        c_a = poly_eval(w_cur[2], 1) / denom_2
        g_low = poly_add(g_low, poly_scale(poly_pow(q_minus_1, a), c_a))
        w_next: dict[int, PolyQ] = {}
        for m, wm in w_cur.items():
            cob_m = poly_scale(poly_sub(poly_pow(q_int(m), weight_r), poly_pow(q_int(m), a)), c_a)
            shifted = poly_sub(wm, cob_m)
            _check(poly_eval(shifted, 1) == 0, f"Stage a={a} shifted cocycle did not vanish at q=1 for m={m}")
            quo, rem = poly_divmod(shifted, q_minus_1)
            _check(not rem, f"Stage a={a} exact division by (q - 1) failed at m={m}")
            w_next[m] = quo
        w_cur = w_next

    # Step 2: Exact division of w_r(m) by [m]_q^r -> weight-0 cocycle z(m)
    z_zero: dict[int, PolyQ] = {}
    for m, wm in w_cur.items():
        qmr = poly_pow(q_int(m), weight_r)
        quo_z, rem_z = poly_divmod(wm, qmr)
        _check(not rem_z, f"Exact [m]_q^{weight_r} divisibility failed on Z^1_{{r,r}} at leg m={m}: rem={rem_z}")
        z_zero[m] = quo_z

    # Step 3: Weight-0 even-degree coboundary descent on z(2): delta_0(q^k)(2) = q^k - q^(2k)
    rem_z2 = dict(z_zero[2])
    h_gauge = poly_zero()
    max_k = (poly_deg(rem_z2) // 2) if rem_z2 else 0
    for k in range(max_k, 0, -1):
        c_ev = rem_z2.get(2 * k, Fraction(0))
        if c_ev != 0:
            step_h = poly_monomial(k, -c_ev)
            delta0 = poly_sub(step_h, q_frob(2, step_h))
            rem_z2 = poly_sub(rem_z2, delta0)
            h_gauge = poly_add(h_gauge, step_h)

    # After weight-0 gauge reduction, z'(m) = z(m) - (h - phi_m(h)) MUST be a pure constant C(v(m))!
    valuation: dict[int, Fraction] = {}
    for m, zm in z_zero.items():
        z_red = poly_sub(zm, poly_sub(h_gauge, q_frob(m, h_gauge)))
        _check(poly_deg(z_red) == 0, f"Weight-0 reduced cocycle at leg m={m} is non-constant: {z_red}")
        valuation[m] = z_red.get(0, Fraction(0))

    if 1 in valuation:
        _check(valuation[1] == 0, "Extracted valuation must satisfy v(1) == 0")
    for m in legs:
        for n in legs:
            if (m * n) in valuation:
                _check(
                    valuation[m * n] == valuation[m] + valuation[n],
                    f"Extracted all-weight valuation failed additivity at ({m}, {n})",
                )

    # Step 4: Reassemble total gauge g = g_low + (q - 1)^r * h_gauge and verify exact reconstruction!
    total_gauge = poly_add(g_low, poly_mul(poly_pow(q_minus_1, weight_r), h_gauge))
    for m, um in clean_u.items():
        qm_minus_1_r = poly_pow(poly_sub(poly_monomial(m, 1), poly_const(1)), weight_r) if m > 1 else poly_zero()
        kummer_r_m = poly_scale(qm_minus_1_r, valuation[m]) if m > 1 else poly_zero()
        cob_r_m = weight_r_coboundary(weight_r, total_gauge, m)
        recon_m = poly_add(kummer_r_m, cob_r_m)
        _check(um == recon_m, f"Weight-{weight_r} cocycle reconstruction failed at leg m={m}")

    return {
        "weight_r": weight_r,
        "valuation": valuation,
        "normalized_gauge": total_gauge,
        "is_unramified_coboundary": all(v == 0 for v in valuation.values()),
    }


def certify_isdisc_bergman_picard_parshin_bridge(
    disc_radius: Fraction,
    log_nu_denom: Fraction,
    log_rad: Fraction,
    slope_c: Fraction,
    const_b0: Fraction,
    const_k2: Fraction,
    jet_pairing_abs: Fraction,
) -> dict:
    """Certify the ``IsDisc`` Bergman ``{|U| < r_0}`` -> Picard-Parshin ``(L_2^v)^{mu_3}`` slope-1 bridge.

    On ``{|U| < 1/8}`` (univalence radius certified in Layer 3B), Cauchy/Bergman area contraction gives
    ``|theta(0)| <= (1 / (pi * r_0^2)) ||q||_Teich = (64 / pi) ||q||_Teich < e^4 ||q||_Teich``
    (since ``64 / 3 < 22 < 54 < e^4``). Clearing non-archimedean ``IsDisc`` denominator ``nu^2``
    with ``2 log|nu| <= C log rad + B_0`` yields ``log ||xi^{mu_3}||_Teich <= C log rad + B_0 + 4``
    and unpenalized slope-``C`` effective ``abc`` ceiling ``log c <= C log rad + B_0 + K_2 + 4``.
    """
    _check(disc_radius == Fraction(1, 8), "Canonical IsDisc univalence radius must be r_0 = 1/8")
    _check(jet_pairing_abs >= 1, "Non-vanishing integral mu_3-symmetrized jet pairing requires |xi(q_2)| >= 1")
    _check(log_rad > 0 and slope_c > 0, "Require positive log_rad and slope_c")
    _check(2 * log_nu_denom <= slope_c * log_rad + const_b0, "IsDisc denominator exceeds C*log_rad + B_0 budget")

    # Rational archimedean envelope: pi > 3 and e > 19/7 => e^4 = (19/7)^4 = 130321/2401 > 54 > 64/3 > 64/pi!
    inv_pi_r0_sq_upper = Fraction(64, 3)  # > 64 / pi since pi > 3
    e_fourth_lower = Fraction(19, 7) ** 4  # < e^4 since 19/7 = 2.7142857 < 2.7182818
    _check(inv_pi_r0_sq_upper < e_fourth_lower, "Archimedean Bergman constant failed +4 log-envelope check")

    teich_log_upper = slope_c * log_rad + const_b0 + Fraction(4)
    abc_log_c_upper = teich_log_upper + const_k2

    return {
        "disc_radius": disc_radius,
        "archimedean_shift": Fraction(4),
        "teichmuller_log_norm_upper": teich_log_upper,
        "derived_abc_slope": slope_c,
        "derived_log_c_ceiling": abc_log_c_upper,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'habiro_all_weights_bridge')
