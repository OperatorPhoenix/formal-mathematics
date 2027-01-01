"""Exact-arithmetic Diophantine bootstrap engine: constructive Belyi folding, Bombieri-Belyi rational abc => EffectiveRoth, Kummer pole cancellation, |T|-free frame-bucketed Subspace/Ridout & Rademacher moment concentration.

Every certificate in this drawer runs in exact Python integer / ``fractions.Fraction`` arithmetic
(zero ``torch``, zero floating-point trust, ``-B -O`` safe with zero bare ``assert``s), mirroring
``AtlasTheory.SelfReference.DiophantineBootstrapBelyiRothAndTFreeSubspaceEngine``.

Blind class (named at design time per Napkin 1.4):
- Constructively builds and certifies Belyi monomial folding polynomials ``B_{a,b}(X) in Q[X]``,
  exact ``natRad`` multiplicity-``M`` drop, Bombieri-Belyi rational-``abc``-to-Effective-Roth
  degree-``e`` cancellation, Kummer pole-cancelled valuation lattices, ``|T|``-free frame-fiber
  pigeonhole + ``T``-truncated radical Ridout bounds, and hypercube Rademacher moments; the
  deductions to ``EffectiveRoth`` and ``|T|``-free ``EffectiveRidout`` take an explicit rational
  ``abc`` bound ``(delta, K_abc)`` as an input hypothesis and do NOT claim an unconditional proof
  of ``AbcInequalityRationals``.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math

from .habiro_motivic_rigidity import (
    PolyQ,
    poly_add,
    poly_clean,
    poly_const,
    poly_divmod,
    poly_eval,
    poly_monomial,
    poly_mul,
    poly_pow,
    poly_scale,
    poly_sub,
    poly_zero,
)


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def poly_derivative(p: PolyQ) -> PolyQ:
    """Exact formal derivative in ``Q[X]``."""
    out: PolyQ = {}
    for deg, coeff in p.items():
        if deg >= 1 and coeff != 0:
            out[deg - 1] = Fraction(deg) * coeff
    return poly_clean(out)


def belyi_folding_polynomial(a: int, b: int) -> dict:
    """Construct ``B_{a,b}(X) = ((a+b)^{a+b} / (a^a b^b)) X^a (1 - X)^b in Q[X]`` and certify:
    1. Exact derivative factorization ``c_{a,b} X^{a-1} (1 - X)^{b-1} (a - (a + b) X)``,
    2. Critical values at ``{0, 1, a/(a+b)}`` lie strictly inside ``{0, 1}``,
    3. Exact double-root divisibility ``(X - a/(a+b))^2 | (1 - B_{a,b}(X))`` in ``Q[X]``.
    """
    _check(a >= 1 and b >= 1, f"Belyi folding exponents must satisfy a, b >= 1, got ({a}, {b})")
    scale = Fraction((a + b) ** (a + b), (a ** a) * (b ** b))
    one_minus_x = poly_sub(poly_const(1), poly_monomial(1, 1))
    poly_b = poly_mul(poly_monomial(a, scale), poly_pow(one_minus_x, b))
    deriv_b = poly_derivative(poly_b)

    factored_deriv = poly_mul(
        poly_mul(poly_monomial(a - 1, scale), poly_pow(one_minus_x, b - 1)),
        poly_sub(poly_const(a), poly_monomial(1, a + b)),
    )
    _check(deriv_b == factored_deriv, "Belyi derivative factorization mismatch")

    crit_x = Fraction(a, a + b)
    val_0 = poly_eval(poly_b, 0)
    val_1 = poly_eval(poly_b, 1)
    val_crit = poly_eval(poly_b, crit_x)
    deriv_crit = poly_eval(deriv_b, crit_x)
    _check(val_0 == 0 and val_1 == 0 and val_crit == 1 and deriv_crit == 0, "Critical value {0, 1} failure")

    if a > 1:
        _check(poly_eval(deriv_b, 0) == 0, "Expected derivative root at 0 for a > 1")
    if b > 1:
        _check(poly_eval(deriv_b, 1) == 0, "Expected derivative root at 1 for b > 1")

    sq_factor = poly_pow(poly_sub(poly_monomial(1, 1), poly_const(crit_x)), 2)
    quo, rem = poly_divmod(poly_sub(poly_const(1), poly_b), sq_factor)
    _check(rem == poly_zero(), f"Double-root divisibility failed at critical point {crit_x}: rem={rem}")

    return {
        "a": a,
        "b": b,
        "degree": a + b,
        "critical_point": crit_x,
        "critical_values": {Fraction(0), Fraction(1)},
        "polynomial": poly_b,
        "derivative": deriv_b,
        "double_root_quotient": quo,
    }


def nat_radical(n: int) -> int:
    """Exact squarefree radical ``prod_{p | n} p`` for ``n >= 1``."""
    _check(n >= 1, f"nat_radical requires n >= 1, got {n}")
    rad = 1
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            rad *= d
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        rad *= rem
    return rad


def certify_belyi_radical_multiplicity_drop(c0: int, f_val: int, g_val: int, multiplicity_m: int) -> dict:
    """Certify ``natRad(c0 * F^M * G) | (c0 * F * G)`` for arbitrary ramification multiplicity ``M >= 1``."""
    _check(multiplicity_m >= 1, f"Multiplicity M must be >= 1, got {multiplicity_m}")
    _check(c0 >= 1 and f_val >= 1 and g_val >= 1, "All factors c0, F, G must be >= 1")
    n_val = c0 * (f_val ** multiplicity_m) * g_val
    rad_n = nat_radical(n_val)
    collapsed = c0 * f_val * g_val
    _check(collapsed % rad_n == 0 and rad_n <= collapsed, "Multiplicity-M radical drop failed")
    return {
        "N": n_val,
        "multiplicity_M": multiplicity_m,
        "nat_rad": rad_n,
        "collapsed_bound": collapsed,
        "exact_quotient": collapsed // rad_n,
    }


def certify_bombieri_belyi_roth_exponent_cancellation(
    degree_d: int, alg_degree_e: int, eps: Fraction, delta: Fraction
) -> dict:
    """Certify Riemann-Hurwitz degree-``e`` cancellation ``(e - 2 - eps) + (D + 2 - e) == D - eps``
    and positive net ``y``-exponent ``D - (1 + delta)(D - eps) > 0`` at ``FueterPolya`` precision
    ``delta <= eps / (2 * D)``.
    """
    _check(degree_d >= 2 and alg_degree_e >= 2, "Require Belyi degree D >= 2 and algebraic degree e >= 2")
    _check(degree_d + 2 >= alg_degree_e, "Riemann-Hurwitz requires D + 2 >= e")
    _check(eps > 0 and delta >= 0, "Require eps > 0 and delta >= 0")
    f_exp = Fraction(alg_degree_e - 2) - eps
    g_exp = Fraction(degree_d + 2 - alg_degree_e)
    rad_exp = f_exp + g_exp
    _check(rad_exp == Fraction(degree_d) - eps, "Degree-e cancellation failed")
    net_y_exp = Fraction(degree_d) - (Fraction(1) + delta) * rad_exp
    _check(net_y_exp > 0, f"Precision delta={delta} too coarse for Belyi degree D={degree_d} and eps={eps}")
    return {
        "belyi_degree_D": degree_d,
        "algebraic_degree_e": alg_degree_e,
        "rad_exponent": rad_exp,
        "net_y_exponent": net_y_exp,
    }


def certify_kummer_pole_cancelled_ramification(m: int, va: int, vb: int, vc: int) -> dict:
    """Certify coprime ``abc`` pole cancellation ``gcd(|va - vc|, |(vb - vc) - (va - vc)|) == max(va, vb, vc)``
    and ``1 <= e_v <= m`` (never ``m^2``).
    """
    _check(m >= 1 and va >= 0 and vb >= 0 and vc >= 0, "Require m >= 1 and non-negative valuations")
    zero_count = int(va == 0) + int(vb == 0) + int(vc == 0)
    _check(zero_count >= 2, f"Coprime homogeneous abc valuations must have >= 2 zeros, got ({va}, {vb}, {vc})")
    ex = va - vc
    e1x = vb - vc
    lattice_gen = math.gcd(abs(ex), abs(e1x - ex))
    max_v = max(va, vb, vc)
    _check(lattice_gen == max_v, f"Pole-cancelled Kummer generator {lattice_gen} != {max_v}")
    e_v = m // math.gcd(m, max_v)
    _check(1 <= e_v <= m, f"Ramification index {e_v} outside [1, {m}]")
    _check(m * (e_v - 1) <= (m - 1) * e_v, "Normalized Dedekind different ceiling failed")
    return {
        "m": m,
        "valuations": (va, vb, vc),
        "pole_cancelled_generator": lattice_gen,
        "ramification_index": e_v,
        "different_ratio": Fraction(e_v - 1, e_v),
    }


def certify_t_free_frame_bucketing_and_ridout(
    r: int,
    num_forms_r: int,
    frame_assignments: dict[int, tuple[int, ...]],
    place_gains: dict[int, Fraction],
    n_abc_prod: int,
    t_primes: set[int],
) -> dict:
    """Certify ``|T|``-free frame-fiber bucketing (``<= R^r`` non-empty buckets independent of ``|T|``)
    and exact ``T``-truncated integer radical factorization ``natRad(N) <= (prod_{p in T} p) * tFreePart(T, N)``.
    """
    _check(r >= 1 and num_forms_r >= 1, "Require r >= 1 and R >= 1")
    _check(set(frame_assignments.keys()) == set(place_gains.keys()), "Place domain mismatch")
    _check(n_abc_prod >= 1, "Require N >= 1")
    for p in t_primes:
        _check(p >= 2 and all(p % d != 0 for d in range(2, int(math.isqrt(p)) + 1)), f"Non-prime {p} in T")

    buckets: dict[tuple[int, ...], Fraction] = {}
    for v, frame in frame_assignments.items():
        _check(len(frame) == r and all(0 <= idx < num_forms_r for idx in frame), f"Invalid frame {frame}")
        buckets[frame] = buckets.get(frame, Fraction(0)) + place_gains[v]

    total_gain = sum(place_gains.values(), Fraction(0))
    bucket_sum = sum(buckets.values(), Fraction(0))
    max_frames = num_forms_r ** r
    _check(bucket_sum == total_gain, "Frame-fiber partition sum mismatch")
    _check(len(buckets) <= max_frames, "Bucket count exceeded R^r")

    best_gain = max(buckets.values()) if buckets else Fraction(0)
    if buckets:
        _check(best_gain >= total_gain / Fraction(max_frames), "Single-frame pigeonhole lower bound failed")

    t_part = 1
    t_free = n_abc_prod
    for p in sorted(t_primes):
        while t_free % p == 0:
            t_free //= p
            t_part *= p
    _check(t_part * t_free == n_abc_prod, "Exact T-part * T-free factorization failed")

    rad_n = nat_radical(n_abc_prod)
    prod_t = math.prod(t_primes) if t_primes else 1
    _check(rad_n <= prod_t * t_free, "natRad(N) <= prod(T) * tFreePart(T, N) failed")

    return {
        "num_places_T": len(frame_assignments),
        "max_frame_buckets_R_pow_r": max_frames,
        "active_buckets": len(buckets),
        "total_gain": total_gain,
        "best_bucket_gain": best_gain,
        "t_part": t_part,
        "t_free_part": t_free,
        "nat_rad": rad_n,
        "t_rad_upper_bound": prod_t * t_free,
    }


def certify_rademacher_moments_and_bounded_multiplicity_guard(
    m: int, prime_weights: dict[int, Fraction], valuations: dict[int, int], m0_cap: int, b_sub: Fraction, h_x: Fraction
) -> dict:
    """Certify exact hypercube Rademacher 2nd & 4th moments ``m * 2^m`` and ``m(3m - 2) * 2^m`` and
    the bounded-multiplicity Subspace saving ceiling ``sum v(p) w(p) <= (M0 / B_sub) h_x``.
    """
    _check(m >= 0 and m0_cap >= 0, "Require m >= 0 and M0 >= 0")
    _check(b_sub > 0 and h_x > 0, "Require B_sub > 0 and h_x > 0")
    _check(set(prime_weights.keys()) == set(valuations.keys()), "Prime set mismatch")

    m2 = 0
    m4 = 0
    for sigma in itertools.product((-1, 1), repeat=m):
        s = sum(sigma)
        m2 += s * s
        m4 += (s * s) * (s * s)
    exp_m2 = m * (2 ** m)
    exp_m4 = m * (3 * m - 2) * (2 ** m)
    _check(m2 == exp_m2 and m4 == exp_m4, f"Hypercube moment mismatch at m={m}: {(m2, m4)}")

    sum_w = Fraction(0)
    sum_vw = Fraction(0)
    for p, wp in prime_weights.items():
        vp = valuations[p]
        _check(wp >= 0, f"Negative prime weight at {p}")
        _check(0 <= vp <= m0_cap, f"Valuation {vp} at prime {p} exceeds M0={m0_cap}")
        sum_w += wp
        sum_vw += Fraction(vp) * wp
    _check(b_sub * sum_w < h_x, "Admissible Subspace prime set T must satisfy B_sub * sum(w) < h_x")
    ceiling = (Fraction(m0_cap) / b_sub) * h_x
    _check(sum_vw <= ceiling, "Bounded-multiplicity saving exceeded (M0 / B_sub) * h_x")

    return {
        "m": m,
        "moment_2": m2,
        "moment_4": m4,
        "total_saving": sum_vw,
        "saving_ceiling": ceiling,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'diophantine_bootstrap_engine')
