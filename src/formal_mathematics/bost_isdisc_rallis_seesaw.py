r"""Exact-arithmetic Bost supercritical IsDisc algebraicity engine, Rallis seesaw definite-theta bilinear duality & Wagner q-factorial dimension-prime inversion threshold.

Every certificate in this drawer runs in exact Python integer / ``fractions.Fraction`` arithmetic
(zero ``torch``, zero floating-point trust, ``-B -O`` safe with zero bare ``assert``s), mirroring
``AtlasTheory.SelfReference.BostSupercriticalIsDiscAlgebraicityAndRallisSeesawEngine``.

Blind class (named at design time per Napkin 1.4):
- Certifies Bost's ``N``-independent supercritical ``IsDisc`` evaluated-rank ceiling, explicit
  surface section algebraicity kernel thresholds ``(D + 1)^2 - R_eval >= 1``, Rallis seesaw split
  theta bilinear pairing & non-vanishing ``p^E``-divisibility archimedean floors, and Wagner's
  ``[d]_q!`` dimension-prime threshold ``p | d! <=> p <= d``; takes ``gamma > 0`` and slope spread
  ``(c1, c0)`` as input parameters and does NOT claim an unconditional proof of ``abc``.
"""

from __future__ import annotations

from fractions import Fraction
import math

from .wagner_qhodge_bost_slope import poly_z_eval, poly_z_mul, q_int_z


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def certify_bost_supercritical_isdisc_algebraicity(
    max_order_n: int,
    degree_d: int,
    jet_ranks: list[int],
    step_degrees: list[Fraction],
    mu0: Fraction,
    mu_min: Fraction,
    gamma: Fraction,
    c1: Fraction,
    c0: Fraction,
) -> dict:
    """Certify Bost's ``N``-independent supercritical ``IsDisc`` evaluated-rank ceiling and
    explicit surface algebraicity kernel dimension ``(D + 1)^2 - R_eval >= 1``.
    """
    _check(max_order_n >= 0 and degree_d >= 1, "Require max_order_n >= 0 and degree_d >= 1")
    _check(
        len(jet_ranks) == max_order_n + 1 and len(step_degrees) == max_order_n + 1,
        f"Expected length {max_order_n + 1} for jet_ranks and step_degrees",
    )
    _check(gamma > 0, f"Supercritical IsDisc capacity requires gamma > 0, got {gamma}")
    _check(c0 >= 0, f"Require c0 >= 0, got {c0}")

    for i, r_i in enumerate(jet_ranks):
        _check(r_i in (0, 1), f"1D curve-germ jet rank r_{i} must be in {{0, 1}}, got {r_i}")
        step_cap = Fraction(r_i) * (mu0 - Fraction(i) * gamma)
        _check(
            step_degrees[i] <= step_cap,
            f"Supercritical jet step {i} degree {step_degrees[i]} exceeds {step_cap}",
        )

    r_eval = sum(jet_ranks)
    total_deg = sum(step_degrees, Fraction(0))
    _check(
        Fraction(r_eval) * mu_min <= total_deg,
        f"Harder-Narasimhan quotient lower bound R_eval * mu_min <= sum(d_i) violated: {Fraction(r_eval) * mu_min} > {total_deg}",
    )
    spread = mu0 - mu_min
    linear_spread_cap = c1 * Fraction(degree_d) + c0
    _check(spread <= linear_spread_cap, f"Slope spread {spread} exceeds c1*D + c0 = {linear_spread_cap}")

    n_independent_rank_cap = Fraction(1) + (Fraction(2) * spread) / gamma
    if r_eval >= 1:
        _check(
            gamma * Fraction(r_eval - 1) <= Fraction(2) * spread,
            "N-independent supercritical rank bound violated",
        )
        _check(Fraction(r_eval) <= n_independent_rank_cap, "Evaluated rank exceeds N-independent ceiling")

    quad_rhs = gamma * Fraction(degree_d * (degree_d + 2))
    _check(
        Fraction(2) * linear_spread_cap < quad_rhs,
        f"Degree D={degree_d} below surface algebraicity threshold: 2*(c1*D+c0)={2*linear_spread_cap} >= {quad_rhs}",
    )

    surface_bundle_rank = (degree_d + 1) ** 2
    kernel_rank_floor = surface_bundle_rank - r_eval
    _check(
        r_eval < surface_bundle_rank and kernel_rank_floor >= 1,
        f"Expected nonzero algebraicity kernel: r_eval={r_eval}, bundle_rank={surface_bundle_rank}",
    )

    return {
        "truncation_order_N": max_order_n,
        "surface_degree_D": degree_d,
        "surface_bundle_rank": surface_bundle_rank,
        "evaluated_rank_R": r_eval,
        "n_independent_rank_ceiling": n_independent_rank_cap,
        "algebraic_kernel_rank_floor": kernel_rank_floor,
    }


def explicit_bost_surface_algebraicity_degree(c1: Fraction, c0: Fraction, gamma: Fraction) -> int:
    """Return an explicit closed-form degree ``D >= 1`` satisfying ``2 * (c1 + c0) < gamma * (D + 2)``."""
    _check(gamma > 0 and c0 >= 0, "Require gamma > 0 and c0 >= 0")
    ratio = (Fraction(2) * (c1 + c0)) / gamma
    d_cand = max(1, math.floor(ratio) + 1)
    _check(
        Fraction(2) * (c1 + c0) < gamma * Fraction(d_cand + 2),
        "Closed-form explicit Bost degree threshold check failed",
    )
    _check(
        Fraction(2) * (c1 * Fraction(d_cand) + c0) < gamma * Fraction(d_cand * (d_cand + 2)),
        "Quadratic Bost domination failed at explicit degree",
    )
    return d_cand


def certify_rallis_seesaw_and_divisibility_floor(
    k1_matrix: list[list[int]],
    k2_matrix: list[list[int]],
    f1_vec: list[int],
    f2_vec: list[int],
    g_vec: list[int],
    prime_p: int,
    divisibility_exp_e: int,
    archimedean_cap_b: int,
) -> dict:
    """Certify Rallis seesaw split-theta bilinear duality, diagonal ``L^2`` self-pairing positivity,
    and the ``p^E <= B`` archimedean floor on ``p^E``-divisible nonzero definite theta lifts.
    """
    _check(bool(k1_matrix) and bool(k2_matrix), "Kernel matrices must be non-empty")
    num_x1 = len(k1_matrix)
    num_x2 = len(k2_matrix)
    num_y = len(g_vec)
    _check(len(f1_vec) == num_x1 and len(f2_vec) == num_x2, "Vector length mismatch on X1/X2")
    _check(
        all(len(row) == num_y for row in k1_matrix) and all(len(row) == num_y for row in k2_matrix),
        "Kernel column count must equal |Y|",
    )
    _check(prime_p >= 2 and divisibility_exp_e >= 0, "Require prime_p >= 2 and E >= 0")

    theta1_y = [sum(k1_matrix[x1][y] * f1_vec[x1] for x1 in range(num_x1)) for y in range(num_y)]
    theta2_y = [sum(k2_matrix[x2][y] * f2_vec[x2] for x2 in range(num_x2)) for y in range(num_y)]

    lhs_y = sum(theta1_y[y] * theta2_y[y] * g_vec[y] for y in range(num_y))
    dual_on_x2 = [
        sum(k2_matrix[x2][y] * g_vec[y] * theta1_y[y] for y in range(num_y))
        for x2 in range(num_x2)
    ]
    rhs_x2 = sum(f2_vec[x2] * dual_on_x2[x2] for x2 in range(num_x2))
    _check(lhs_y == rhs_x2, f"Rallis seesaw bilinear identity failed: {lhs_y} != {rhs_x2}")

    diag_dual_x1 = [
        sum(k1_matrix[x2][y] * theta1_y[y] for y in range(num_y))
        for x2 in range(num_x1)
    ]
    diag_pairing = sum(f1_vec[x2] * diag_dual_x1[x2] for x2 in range(num_x1))
    l2_sq = sum(val * val for val in theta1_y)
    _check(diag_pairing == l2_sq, f"Diagonal seesaw self-pairing mismatch: {diag_pairing} != {l2_sq}")
    _check(l2_sq > 0, "Expected strictly positive seesaw self-pairing (non-vanishing theta lift)")

    p_pow = prime_p ** divisibility_exp_e
    witness_y = None
    for y, val in enumerate(theta1_y):
        _check(val % p_pow == 0, f"Theta lift coordinate y={y} value {val} is not divisible by p^E={p_pow}")
        _check(abs(val) <= archimedean_cap_b, f"|theta1({y})|={abs(val)} exceeds archimedean cap B={archimedean_cap_b}")
        if val != 0 and witness_y is None:
            witness_y = y
            _check(p_pow <= abs(val), f"Nonzero p^E-divisible witness failed p^E <= |v(y)|: {p_pow} > {abs(val)}")

    _check(witness_y is not None and p_pow <= archimedean_cap_b, "Missing nonzero witness or p^E > B")

    return {
        "seesaw_pairing": lhs_y,
        "diagonal_l2_norm_sq": l2_sq,
        "theta1_lift": theta1_y,
        "prime_power_floor": p_pow,
        "archimedean_cap_B": archimedean_cap_b,
        "nonzero_witness_y": witness_y,
    }


def q_factorial_z(d: int) -> dict[int, int]:
    """Habiro ``q``-factorial ``[d]_q! = prod_{1 <= j <= d} [j]_q in Z[q]``."""
    _check(d >= 0, f"q_factorial_z requires d >= 0, got {d}")
    acc: dict[int, int] = {0: 1}
    for j in range(1, d + 1):
        acc = poly_z_mul(acc, q_int_z(j))
    return acc


def certify_wagner_qfactorial_prime_threshold(dimension_d: int, test_primes: list[int]) -> dict:
    """Certify ``([d]_q!).eval(1) == d!`` and ``p | ([d]_q!).eval(1) <=> p <= d`` for primes ``p``."""
    _check(dimension_d >= 0 and bool(test_primes), "Require dimension_d >= 0 and non-empty test_primes")
    q_fact = q_factorial_z(dimension_d)
    eval_1 = poly_z_eval(q_fact, 1)
    expected_fact = math.factorial(dimension_d)
    _check(eval_1 == expected_fact, f"([d]_q!).eval(1)={eval_1} != {expected_fact}")

    inverted_primes: list[int] = []
    uninverted_primes: list[int] = []
    for p in test_primes:
        _check(_is_prime(p), f"Test modulus p={p} must be prime")
        divides = (eval_1 % p == 0)
        _check(divides == (p <= dimension_d), f"Prime threshold mismatch at d={dimension_d}, p={p}")
        if divides:
            inverted_primes.append(p)
        else:
            uninverted_primes.append(p)

    return {
        "dimension_d": dimension_d,
        "q_factorial_eval_1": eval_1,
        "inverted_primes": inverted_primes,
        "uninverted_primes": uninverted_primes,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'bost_isdisc_rallis_seesaw')
