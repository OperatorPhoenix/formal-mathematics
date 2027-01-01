r"""8-cell planted-adversary verification gate for Layer 10B: Bloch quantum dilogarithm (x; q)_N, 5-term pentagon cocycle & Gasbarri-Herblot-Bost multi-point rational-point count engine."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

from formal_mathematics.bloch_qdilog_multipoint_bost import certify_bloch_qpochhammer_qhodge_and_flatness, certify_bloch_steinberg_pentagon, certify_gasbarri_multipoint_slope_and_point_count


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
    # Cell 1: Finite quantum dilogarithm (x; q)_N q-shift difference eq, Wagner abc residue & (q^N - 1) flatness
    for n_ord in (1, 2, 4, 6):
        q_cert = certify_bloch_qpochhammer_qhodge_and_flatness(n_ord)
        _require(
            q_cert["flat_mod_qN_minus_1"] and q_cert["x_degree"] == n_ord,
            f"(x; q)_{n_ord} certificate mismatch: {q_cert}",
        )
    _expect_value_error(
        lambda: certify_bloch_qpochhammer_qhodge_and_flatness(0),
        "Degenerate N=0 must be rejected by cyclotomic flatness certificate",
    )

    # Cell 2: 5-term Bloch-Steinberg pentagon cocycle across non-trivial abc cross-ratios & prime pairs
    pent_cert = certify_bloch_steinberg_pentagon(
        x=Fraction(3, 8),
        y=Fraction(4, 9),
        prime_p=2,
        prime_q=3,
    )
    _require(
        pent_cert["pentagon_sum"] == 0 and any(t != 0 for t in pent_cert["wedge_terms"]),
        f"Expected non-trivial 5-term Bloch-Steinberg cancellation, got {pent_cert}",
    )
    pent_cert2 = certify_bloch_steinberg_pentagon(
        x=Fraction(-5, 7),
        y=Fraction(14, 15),
        prime_p=5,
        prime_q=7,
    )
    _require(pent_cert2["pentagon_sum"] == 0, f"Pentagon cancellation failed: {pent_cert2}")

    # Cell 3: Planted degenerate Bloch pentagon points (x = 1 and x * y = 1) must be rejected
    _expect_value_error(
        lambda: certify_bloch_steinberg_pentagon(Fraction(1), Fraction(2, 3), 2, 3),
        "Puncture point x=1 must be rejected by Bloch pentagon gate",
    )
    _expect_value_error(
        lambda: certify_bloch_steinberg_pentagon(Fraction(3, 5), Fraction(5, 3), 3, 5),
        "Degenerate hyperbola x*y=1 must be rejected by Bloch pentagon gate",
    )

    # Cell 4: Gasbarri-Herblot-Bost multi-point Blaschke quadratic weight & Bezout rational-point count
    poly_coeffs = [Fraction(-6), Fraction(5), Fraction(5), Fraction(-5), Fraction(1)]
    pts = [Fraction(1), Fraction(2), Fraction(3), Fraction(-1)]
    p_ranks = [1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0]
    s_degs: list[Fraction] = []
    pref = 0
    for r_s in p_ranks:
        s_degs.append(Fraction(r_s) * (Fraction(3) - Fraction(pref)))
        pref += r_s
    gas_cert = certify_gasbarri_multipoint_slope_and_point_count(
        point_ranks=p_ranks,
        step_degrees=s_degs,
        mu0=Fraction(2),
        mu_min=Fraction(0),
        h_max=Fraction(1),
        gamma=Fraction(1),
        restricted_rank_rc=8,
        section_degree_d=2,
        curve_degree=3,
        vanishing_poly_coeffs=poly_coeffs,
        rational_points=pts,
    )
    _require(
        gas_cert["evaluated_rank_R"] == 5
        and gas_cert["blaschke_weight"] == 10
        and gas_cert["kernel_rank_floor"] == 3
        and gas_cert["distinct_roots_count"] == 4
        and gas_cert["bezout_point_cap"] == 6,
        f"Gasbarri-Herblot-Bost multi-point certificate mismatch: {gas_cert}",
    )

    # Cell 5: Planted identically-zero polynomial P = 0 must be rejected
    _expect_value_error(
        lambda: certify_gasbarri_multipoint_slope_and_point_count(
            point_ranks=p_ranks,
            step_degrees=s_degs,
            mu0=Fraction(2),
            mu_min=Fraction(0),
            h_max=Fraction(1),
            gamma=Fraction(1),
            restricted_rank_rc=8,
            section_degree_d=2,
            curve_degree=3,
            vanishing_poly_coeffs=[Fraction(0), Fraction(0)],
            rational_points=pts,
        ),
        "Identically zero polynomial P=0 must be rejected by Bezout point-count gate",
    )

    # Cell 6: Planted non-root rational point z = 5 where P(5) != 0 must be rejected
    _expect_value_error(
        lambda: certify_gasbarri_multipoint_slope_and_point_count(
            point_ranks=p_ranks,
            step_degrees=s_degs,
            mu0=Fraction(2),
            mu_min=Fraction(0),
            h_max=Fraction(1),
            gamma=Fraction(1),
            restricted_rank_rc=8,
            section_degree_d=2,
            curve_degree=3,
            vanishing_poly_coeffs=poly_coeffs,
            rational_points=[Fraction(1), Fraction(5)],
        ),
        "Non-root z=5 must be rejected by Bezout vanishing check",
    )

    # Cell 7: Planted duplicate point in rational_points list must be rejected
    _expect_value_error(
        lambda: certify_gasbarri_multipoint_slope_and_point_count(
            point_ranks=p_ranks,
            step_degrees=s_degs,
            mu0=Fraction(2),
            mu_min=Fraction(0),
            h_max=Fraction(1),
            gamma=Fraction(1),
            restricted_rank_rc=8,
            section_degree_d=2,
            curve_degree=3,
            vanishing_poly_coeffs=poly_coeffs,
            rational_points=[Fraction(1), Fraction(1)],
        ),
        "Duplicate rational point must be rejected by distinct-point Bezout check",
    )

    # Cell 8: Planted under-rank R_C = 7 failing strict kernel threshold 2*(mu0 - mu_min + h_max) < gamma*(R_C - 1)
    _expect_value_error(
        lambda: certify_gasbarri_multipoint_slope_and_point_count(
            point_ranks=p_ranks,
            step_degrees=s_degs,
            mu0=Fraction(2),
            mu_min=Fraction(0),
            h_max=Fraction(1),
            gamma=Fraction(1),
            restricted_rank_rc=7,
            section_degree_d=2,
            curve_degree=3,
            vanishing_poly_coeffs=poly_coeffs,
            rational_points=pts,
        ),
        "Boundary rank R_C=7 (6 < 6 false) must be rejected by strict kernel non-vanishing gate",
    )

    print("PASS: all 8 Bloch quantum dilogarithm / 5-term pentagon / Gasbarri-Herblot multi-point cells verified")
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
