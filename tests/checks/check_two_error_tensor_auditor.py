"""Standalone `-B -O`-safe planted-adversary verification suite for `two_error_tensor_auditor.py`.

Zero bare `assert` statements; validates all 5 mathematical cores against both passing
planted ground-truth constructions and adversarial counterexamples that MUST fail/separate.
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys

import numpy as np

# Ensure repo root is importable when run directly as a script.

from formal_mathematics.two_error_tensor_auditor import (
    audit_dyadic_halving_table,
    audit_exact_minor_divisibility,
    audit_ghz_vs_little_cw,
    audit_quadratic_copy_selector,
    audit_two_error_decomposition,
    two_error_rank_floor,
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _test_two_error_flattening_and_adversary() -> None:
    rng = np.random.default_rng(20261212)
    r, b, q = 16, 4, 12
    Y = np.eye(r, dtype=np.float64)

    # 1. Planted PASS: int8/fixed-point quantized Z in 2^{-4} Z + modular wrap G in 2^{12} Z
    #    with small Frobenius perturbation eps ~ 0.08.
    G = (rng.integers(-2, 3, size=(r, r)).astype(np.float64)) * float(2 ** q)
    # Build Z = I_r - G + small 2^{-b}-quantized perturbation so E = Y - Z - G is small
    noise_grid = rng.integers(-1, 2, size=(r, r)).astype(np.float64) * math.ldexp(1.0, -b)
    # Scale noise_grid only on a few entries so eps < 0.15
    mask = np.zeros((r, r), dtype=np.float64)
    mask[np.arange(r), (np.arange(r) + 1) % r] = 1.0
    Z_good = Y - G + mask * noise_grid
    # Add continuous residual E_cont with small Frobenius norm
    Z_good = np.rint(Z_good * float(2 ** b)) / float(2 ** b)
    res_good = audit_two_error_decomposition(Y, Z_good, G, b=b, q=q)
    _require(res_good["passed"], f"Planted valid Z+G+E must pass: {res_good}")
    _require(res_good["eps"] < 0.15, f"Expected small eps, got {res_good['eps']}")
    _require(res_good["rank_floor"] > 10.0, f"Expected nontrivial rank floor > 10, got {res_good['rank_floor']}")
    _require(res_good["rank_Z"] >= res_good["rank_floor"], "rank_Z must exceed floor")

    # 2. Planted ADVERSARY (rank-deficient Z): force rank(Z) = 4 < floor (~11) while keeping
    #    Z in 2^{-b} Z and G in 2^q Z. Theorem guarantees eps MUST blow up (cannot stay <= 0.15)!
    U = np.zeros((r, 4), dtype=np.float64)
    for j in range(4):
        U[j, j] = 1.0
    Z_low = U @ U.T  # rank 4, exact in 2^{-b} Z
    G_zero = np.zeros((r, r), dtype=np.float64)
    res_adv = audit_two_error_decomposition(Y, Z_low, G_zero, b=b, q=q)
    # For rank 4 approximation to I_16, ||E||_F = sqrt(12), eps = sqrt(12/16) = sqrt(0.75) = 0.866025
    _require(abs(res_adv["eps"] - math.sqrt(0.75)) < 1e-12, f"Unexpected eps for rank-4 Z: {res_adv}")
    _require(res_adv["eps"] > 0.85, "Rank-deficient adversary cannot achieve small eps")
    # Even at eps = 0.866, the theorem's own floor is obeyed (rank 4 >= floor ~ 2.55)
    _require(res_adv["passed"], f"Theorem bound must still hold at true eps: {res_adv}")
    # Check impossible target eps=0.10 directly against floor
    floor_at_01 = two_error_rank_floor(r, b, q, 0.10)
    _require(4 < floor_at_01, f"Rank 4 must fall strictly below floor at eps=0.10 ({floor_at_01})")

    # 3. Planted ADVERSARY (off-grid Z): violate 2^{-b} Z grid -> auditor MUST reject!
    Z_offgrid = Z_good + 1e-3 * np.eye(r)
    res_off = audit_two_error_decomposition(Y, Z_offgrid, G, b=b, q=q)
    _require(not res_off["passed"] and not res_off["grid_Z_ok"], "Off-grid Z must be rejected")

    # 4. Planted ADVERSARY (non-divisible G): violate 2^q Z -> auditor MUST reject!
    G_bad = G + np.eye(r)
    res_gbad = audit_two_error_decomposition(Y, Z_good, G_bad, b=b, q=q)
    _require(not res_gbad["passed"] and not res_gbad["mod_G_ok"], "Non-2^q G must be rejected")


def _test_exact_minor_divisibility() -> None:
    b, q = 2, 4
    # 3x3 matrix where Z_sub has rank R = 1 in 2^{-2} Z, and G_sub is 2^4 Z diagonal
    Z_sub = [
        [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)],
        [Fraction(2, 4), Fraction(2, 2), Fraction(6, 4)],
        [Fraction(3, 4), Fraction(3, 2), Fraction(9, 4)],
    ]
    G_sub = [
        [Fraction(16, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(16, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(32, 1)],
    ]
    res = audit_exact_minor_divisibility(Z_sub, G_sub, b=b, q=q)
    _require(res["passed"] and res["R"] == 1, f"Exact minor divisibility failed: {res}")
    # Floor is 2^{4*(3-1) - 2*1} = 2^6 = 64
    _require(res["div_floor"] == Fraction(64, 1), f"Wrong divisibility floor: {res['div_floor']}")
    _require(res["abs_det"] >= Fraction(64, 1), f"abs_det below floor: {res}")

    # Adversary: off-grid Z entry 1/3 breaks 2^{-2} Z
    Z_bad = [row[:] for row in Z_sub]
    Z_bad[0][0] = Fraction(1, 3)
    res_bad = audit_exact_minor_divisibility(Z_bad, G_sub, b=b, q=q)
    _require(not res_bad["passed"] and not res_bad["grid_Z_ok"], "Off-grid Fraction Z must fail")


def _test_dyadic_halving_and_adversary() -> None:
    rng = np.random.default_rng(383)
    # 500 random valid tables must ALL pass
    for _ in range(500):
        alpha = float(rng.uniform(0.0, 1.0))
        gamma = float(rng.uniform(0.0, alpha * (1.0 - alpha)))
        vals = rng.normal(0.0, 5.0, size=4)
        res = audit_dyadic_halving_table(alpha, gamma, *vals)
        _require(res["passed"], f"Valid CAR dyadic halving failed: {res}")

    # Planted adversary: biased non-midpoint shift breaks the gamma/2 halving bound!
    res_adv = audit_dyadic_halving_table(
        alpha=0.5, gamma=0.25, N0a=0.0, N0b=0.0, N1a=10.0, N1b=0.0, shift_override=9.0
    )
    _require(not res_adv["passed"], f"Biased shift adversary should fail halving bound: {res_adv}")


def _test_quadratic_copy_selector() -> None:
    # Matching vectors must yield exact 0 weight
    x = [3, -5, 7, 0, 11]
    i = [2, 9, -4, 6, 1]
    res_match = audit_quadratic_copy_selector(x, x, i)
    _require(res_match["passed"] and res_match["total_weight"] == 0, f"Exact match failed: {res_match}")

    # Single-coordinate mismatch adversary must yield strictly positive weight >= 1
    y_bad = [3, -5, 8, 0, 11]
    res_mis = audit_quadratic_copy_selector(x, y_bad, i)
    _require(res_mis["passed"] and res_mis["total_weight"] == 1 and not res_mis["exact_match"],
             f"Single-mismatch selector failed: {res_mis}")


def _test_ghz_vs_little_cw() -> None:
    # Small d = 4: both cuts = (4, 4, 4), gap still negative because (3/2) log2 3 ~ 2.377 > (1/2) log2 4 = 1
    r4 = audit_ghz_vs_little_cw(4)
    _require(r4["passed"] and r4["cuts_ghz"] == (4, 4, 4) and r4["cuts_cw"] == (4, 4, 4),
             f"d=4 check failed: {r4}")
    _require(not r4["strictly_separated"], "At d=4 ceiling exceeds GHZ")

    # Above threshold d = 28 and d = 64: cuts still IDENTICAL (d, d, d), spectral gap strictly > 0 & growing!
    r28 = audit_ghz_vs_little_cw(28)
    r64 = audit_ghz_vs_little_cw(64)
    _require(r28["passed"] and r28["strictly_separated"], f"d=28 must strictly separate: {r28}")
    _require(r64["passed"] and r64["strictly_separated"], f"d=64 must strictly separate: {r64}")
    _require(r64["spectral_gap"] > r28["spectral_gap"] + 0.5, "Gap must grow with d")


def main() -> bool:
    _test_two_error_flattening_and_adversary()
    _test_exact_minor_divisibility()
    _test_dyadic_halving_and_adversary()
    _test_quadratic_copy_selector()
    _test_ghz_vs_little_cw()
    print(
        "PASS: two_error_tensor_auditor (5/5 planted ground-truth & adversary checks passed under -O)"
    )
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
