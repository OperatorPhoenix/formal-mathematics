r"""8-cell planted-adversary verification gate for Layer 8B: Wagner q-Hodge Habiro complex, Bost IsDisc jet-evaluation slope engine, Hasse-Schmidt integrality & Lubin-Tate height-2 duality."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

from formal_mathematics.wagner_qhodge_bost_slope import (
    biv_add,
    biv_mul,
    certify_bost_isdisc_jet_slope_bound,
    certify_hasse_schmidt_vs_kahler_denominators,
    certify_jackson_qint_non_unit,
    certify_lubin_tate_height2_duality,
    certify_wagner_qhodge_complex,
    wagner_qhodge_log_diff,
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
    # Cell 1: Naive Jackson [n]_q non-unit obstruction in Z[q] for n >= 2 + degenerate n=1 rejection
    for n in (2, 3, 5, 6):
        for cand in ({0: 1}, {0: -1, 1: 2}, {0: 3, 2: -2}):
            cert_u = certify_jackson_qint_non_unit(n, cand)
            _require(not cert_u["is_unit_witness"], f"Expected non-unit certificate at n={n}")
    _expect_value_error(
        lambda: certify_jackson_qint_non_unit(1, {0: 1}),
        "n=1 ([1]_q = 1 IS a unit) must be rejected by non-unit obstruction gate",
    )

    # Cell 2: Wagner d=1 q-Hodge bivariate Frobenius commutation, (q;q)_N descent & Cartier kernel
    f_poly = {
        0: {0: 4, 1: -1},
        1: {0: 2, 2: 3},
        3: {0: -1, 1: 5},
        6: {0: 2, 1: -3},
    }
    g_poly = {
        0: {0: -2, 1: 1},
        2: {0: 3, 1: -1},
        3: {2: 1},
    }
    for frob_n, poch_n, prime_p in ((2, 4, 3), (3, 5, 2), (5, 3, 3)):
        w_cert = certify_wagner_qhodge_complex(
            f_poly=f_poly,
            g_poly=g_poly,
            frob_n=frob_n,
            pochhammer_n=poch_n,
            cartier_prime_p=prime_p,
        )
        _require(
            w_cert["cartier_multiples_checked"] >= 1
            and w_cert["de_rham_eval_one"][1] == 1 * 5
            and w_cert["de_rham_eval_one"][3] == 3 * 4,
            f"Wagner q-Hodge certificate mismatch: {w_cert}",
        )

    # Cell 3: Planted adversary — naive untwisted Leibniz D(F*G) != D(F)*G + F*D(G) for q != 1
    df = wagner_qhodge_log_diff(f_poly)
    dg = wagner_qhodge_log_diff(g_poly)
    naive_untwisted = biv_add(biv_mul(df, g_poly), biv_mul(f_poly, dg))
    actual_prod_diff = wagner_qhodge_log_diff(biv_mul(f_poly, g_poly))
    _require(
        naive_untwisted != actual_prod_diff,
        "Untwisted Leibniz must differ from q-twisted Leibniz on positive-degree polynomials over Z[q]",
    )

    # Cell 4: Bost 1D formal-disc IsDisc jet-filtration weight bracket & slope inequality
    bost_cert = certify_bost_isdisc_jet_slope_bound(
        max_order_n=6,
        jet_ranks=[1, 0, 1, 1, 0, 1, 0],
        step_degrees=[
            Fraction(3, 2),
            Fraction(0),
            Fraction(4),
            Fraction(11, 2),
            Fraction(0),
            Fraction(8),
            Fraction(0),
        ],
        mu0=Fraction(2),
        h_disc=Fraction(1, 2),
        log_inv_r0=Fraction(1),
    )
    _require(
        bost_cert["total_rank_R"] == 4
        and bost_cert["jet_weight_W"] == 10
        and bost_cert["total_arakelov_degree"] == Fraction(19)
        and bost_cert["weighted_slope_bound"] == Fraction(23)
        and bost_cert["order_N_slope_bound"] == Fraction(44),
        f"Bost IsDisc jet slope certificate mismatch: {bost_cert}",
    )

    # Cell 5: Planted Bost adversaries — rank r_i = 2 > 1 on 1D curve germ & local step cap violation
    _expect_value_error(
        lambda: certify_bost_isdisc_jet_slope_bound(
            max_order_n=2,
            jet_ranks=[1, 2, 0],
            step_degrees=[Fraction(1), Fraction(1), Fraction(0)],
            mu0=Fraction(2),
            h_disc=Fraction(1),
            log_inv_r0=Fraction(0),
        ),
        "1D curve-germ jet rank r_1 = 2 > 1 must be rejected",
    )
    _expect_value_error(
        lambda: certify_bost_isdisc_jet_slope_bound(
            max_order_n=2,
            jet_ranks=[1, 1, 0],
            step_degrees=[Fraction(1), Fraction(5), Fraction(0)],
            mu0=Fraction(2),
            h_disc=Fraction(1),
            log_inv_r0=Fraction(0),
        ),
        "Step degree d_1 = 5 > 1*(2 + 1*1) = 3 must be rejected",
    )

    # Cell 6: Hasse-Schmidt Z_{(p)}-integrality vs. naive Kahler (k!)^k factorial denominator blowup
    hs_cert = certify_hasse_schmidt_vs_kahler_denominators(
        coeffs=[Fraction(1, 2), Fraction(4, 5), Fraction(-3, 7), Fraction(2), Fraction(5, 4), Fraction(-1, 2)],
        prime_p=3,
        half_jets_k=4,
    )
    _require(
        hs_cert["hasse_max_denominator_vp"] == 0
        and hs_cert["kahler_denominator_vp"] > 0
        and hs_cert["kahler_lower_bound"] <= hs_cert["kahler_factorial_product"],
        f"Hasse-Schmidt vs Kahler denominator certificate mismatch: {hs_cert}",
    )
    _expect_value_error(
        lambda: certify_hasse_schmidt_vs_kahler_denominators(
            coeffs=[Fraction(1), Fraction(1, 6)],
            prime_p=3,
            half_jets_k=2,
        ),
        "Non-3-integral coefficient 1/6 must be rejected at prime p=3",
    )

    # Cell 7: Lubin-Tate height-2 inert-prime formal group [p](T) = p T + T^(p^2) across p in {2, 3, 5}
    for p_val, units in ((2, [1, 3, 5, -7]), (3, [1, 2, -4, 8]), (5, [1, 2, 3, -6])):
        for k_iter in (0, 1, 2, 3):
            lt_cert = certify_lubin_tate_height2_duality(
                p=p_val,
                k=k_iter,
                test_points_t=[-5, -2, 0, 1, 3, 7],
                uniformizer_units_z=units,
            )
            _require(
                lt_cert["global_mod_p_multiplicity"] == p_val ** (2 * k_iter)
                and lt_cert["local_padic_valuation"] == k_iter + 1,
                f"Lubin-Tate height-2 certificate mismatch: {lt_cert}",
            )

    # Cell 8: Planted height-1 collapse at p=2 (2*2 + 2^2 = 8 has v_2 = 3 != k+1 = 2) & non-unit z % p == 0 rejection
    height1_at_p2 = 2 * (2 * 1) + ((2 * 1) ** 2)
    height2_at_p2 = 2 * (2 * 1) + ((2 * 1) ** (2 ** 2))
    _require(
        height1_at_p2 == 8 and height1_at_p2 % (2 ** 3) == 0 and height2_at_p2 == 20 and height2_at_p2 % (2 ** 3) != 0,
        "Height-1 vs height-2 p=2 tangent contrast failed",
    )
    _expect_value_error(
        lambda: certify_lubin_tate_height2_duality(
            p=3,
            k=2,
            test_points_t=[1, 2],
            uniformizer_units_z=[1, 6],
        ),
        "Planted non-unit z=6 (3 | 6) must be rejected by uniformizer v_p == k+1 gate",
    )

    print("PASS: all 8 Wagner q-Hodge / Bost IsDisc jet slope / Lubin-Tate height-2 cells verified")
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
