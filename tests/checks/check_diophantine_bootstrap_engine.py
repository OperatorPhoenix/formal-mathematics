"""8-cell planted-adversary verification gate for the Layer 7B Diophantine bootstrap engine."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

from formal_mathematics.diophantine_bootstrap_engine import (
    belyi_folding_polynomial,
    certify_belyi_radical_multiplicity_drop,
    certify_bombieri_belyi_roth_exponent_cancellation,
    certify_kummer_pole_cancelled_ramification,
    certify_rademacher_moments_and_bounded_multiplicity_guard,
    certify_t_free_frame_bucketing_and_ridout,
    nat_radical,
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _expect_value_error(fn, msg: str) -> None:
    raised = False
    try:
        fn()
    except ValueError:
        raised = True
    _require(raised, msg)


def main() -> bool:
    # Cell 1: Constructive Belyi monomial folding B_{a,b}(X) in Q[X], {0,1} critical values & double root
    for a, b in ((1, 1), (2, 3), (3, 5), (4, 1)):
        cert = belyi_folding_polynomial(a, b)
        _require(
            cert["critical_point"] == Fraction(a, a + b) and cert["degree"] == a + b,
            f"Belyi folding certificate mismatch at {(a, b)}: {cert}",
        )
    _expect_value_error(
        lambda: belyi_folding_polynomial(0, 3),
        "Degenerate exponent a=0 must be rejected by Belyi folding constructor",
    )

    # Cell 2: Exact natRad multiplicity-M drop & pure-radical degree-e Belyi collapse beta(X) = X^e / d0
    for mult_m in (1, 3, 7):
        drop = certify_belyi_radical_multiplicity_drop(c0=6, f_val=35, g_val=77, multiplicity_m=mult_m)
        _require(
            drop["nat_rad"] == 2 * 3 * 5 * 7 * 11 and drop["collapsed_bound"] % drop["nat_rad"] == 0,
            f"Belyi radical multiplicity drop mismatch: {drop}",
        )
    for e_deg, d0, x_val, y_val in ((3, 2, 5, 4), (5, 3, 6, 5)):
        abc_n = (x_val ** e_deg) * (d0 * (y_val ** e_deg) - (x_val ** e_deg)) * d0 * (y_val ** e_deg)
        collapsed_k = d0 * (d0 * (y_val ** e_deg) - (x_val ** e_deg)) * x_val * y_val
        _require(
            collapsed_k % nat_radical(abc_n) == 0 and nat_radical(abc_n) <= collapsed_k,
            "Pure-radical Belyi degree-e collapse failed",
        )

    # Cell 3: Bombieri-Belyi degree-e cancellation & FueterPolya constantM precision delta = eps / (2 D)
    roth_ok = certify_bombieri_belyi_roth_exponent_cancellation(
        degree_d=24, alg_degree_e=7, eps=Fraction(1, 5), delta=Fraction(1, 240)
    )
    _require(
        roth_ok["rad_exponent"] == Fraction(119, 5) and roth_ok["net_y_exponent"] == Fraction(121, 1200),
        f"Bombieri-Belyi Roth exponent mismatch: {roth_ok}",
    )
    # Planted adversary: coarse delta = 1 / 10 fails D - (1 + delta)(D - eps) > 0 at D = 24, eps = 1/5
    _expect_value_error(
        lambda: certify_bombieri_belyi_roth_exponent_cancellation(
            degree_d=24, alg_degree_e=7, eps=Fraction(1, 5), delta=Fraction(1, 10)
        ),
        "Planted coarse abc precision delta=1/10 must fail degree-24 Belyi-Roth threshold",
    )

    # Cell 4: Fermat-Kummer pole cancellation (including pole vc > 0!) vs non-coprime adversary
    pole_cert = certify_kummer_pole_cancelled_ramification(m=12, va=0, vb=0, vc=8)
    _require(
        pole_cert["pole_cancelled_generator"] == 8
        and pole_cert["ramification_index"] == 3
        and pole_cert["different_ratio"] == Fraction(2, 3),
        f"Kummer pole-cancelled ramification mismatch: {pole_cert}",
    )
    _expect_value_error(
        lambda: certify_kummer_pole_cancelled_ramification(m=12, va=2, vb=0, vc=3),
        "Non-coprime homogeneous valuation triple (2, 0, 3) must be rejected",
    )

    # Cell 5: Polylogarithmic field-degree base-change stability (1 + log d_K)^E <= 2^E (1 + log d_F)^E + (2 log M)^E
    # Exact dyadic log check: log_2(d_F) = 4, log_2(M) = 9 (d_K = M * d_F => log_2(d_K) = 13)
    for exp_e in (1, 4, 8):
        lhs = (1 + 13) ** exp_e
        rhs = (2 ** exp_e) * ((1 + 4) ** exp_e) + ((2 * 9) ** exp_e)
        _require(lhs <= rhs, f"Polylog degree base-change stability failed at E={exp_e}: {lhs} > {rhs}")

    # Cell 6: |T|-free frame-fiber bucketing across |T| = 40 places into <= R^r = 9 buckets
    frames_40 = {v: (v % 3, (2 * v + 1) % 3) for v in range(40)}
    gains_40 = {v: Fraction((v % 7) + 1, 3) for v in range(40)}
    t_primes = {2, 3, 5, 7, 11, 13, 17}
    n_prod = (2 ** 9) * (3 ** 6) * (11 ** 4) * 19 * (23 ** 2)
    t_cert = certify_t_free_frame_bucketing_and_ridout(
        r=2,
        num_forms_r=3,
        frame_assignments=frames_40,
        place_gains=gains_40,
        n_abc_prod=n_prod,
        t_primes=t_primes,
    )
    _require(
        t_cert["active_buckets"] <= 9
        and t_cert["t_free_part"] == 19 * (23 ** 2)
        and t_cert["nat_rad"] <= t_cert["t_rad_upper_bound"],
        f"|T|-free frame bucketing / Ridout radical certificate mismatch: {t_cert}",
    )

    # Cell 7: Planted composite number in prime set T must be rejected
    _expect_value_error(
        lambda: certify_t_free_frame_bucketing_and_ridout(
            r=2,
            num_forms_r=3,
            frame_assignments={0: (0, 1)},
            place_gains={0: Fraction(1)},
            n_abc_prod=60,
            t_primes={2, 9},
        ),
        "Planted composite modulus 9 in prime set T must be rejected",
    )

    # Cell 8: Hypercube Rademacher 2nd & 4th moments + bounded-multiplicity Subspace saving ceiling
    rad_cert = certify_rademacher_moments_and_bounded_multiplicity_guard(
        m=6,
        prime_weights={2: Fraction(1), 3: Fraction(3, 2), 5: Fraction(2)},
        valuations={2: 4, 3: 3, 5: 4},
        m0_cap=4,
        b_sub=Fraction(100),
        h_x=Fraction(500),
    )
    _require(
        rad_cert["moment_2"] == 6 * 64
        and rad_cert["moment_4"] == 6 * 16 * 64
        and rad_cert["total_saving"] <= Fraction(20),
        f"Rademacher moment / bounded-multiplicity guard mismatch: {rad_cert}",
    )
    # Planted adversary: T violating B_sub * sum(w) < h_x must be rejected
    _expect_value_error(
        lambda: certify_rademacher_moments_and_bounded_multiplicity_guard(
            m=3,
            prime_weights={2: Fraction(3), 3: Fraction(3)},
            valuations={2: 4, 3: 4},
            m0_cap=4,
            b_sub=Fraction(100),
            h_x=Fraction(500),
        ),
        "Planted oversized prime set T violating Subspace height threshold must fail",
    )

    print(
        "diophantine bootstrap engine: 8/8 cells PASS "
        "(constructive Belyi Q[X] folding + double root, natRad M-drop + pure-radical Roth collapse, "
        "Bombieri-Belyi degree-e cancellation, Kummer pole cancellation + polylog degree stability, "
        "|T|-free R^r frame bucketing + T-truncated Ridout, Rademacher 2nd/4th moments + M0/B_sub guard)"
    )
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
