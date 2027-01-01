r"""8-cell planted-adversary verification gate for discrete Hodge 4-corner square holonomy, inhabited CM Galois-Frobenius Wronskian shtukas, cubic Siegel cross-ratios & cyclotomic Habiro-Wronskian resonance / Higham flip."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

from formal_mathematics.hodge_holonomy_galois_wronskian_resonance import (
    certify_brahmagupta_and_longforms_completion,
    certify_cm_gaussian_wronskian_shtuka,
    certify_cubic_siegel_squarefree_abc,
    certify_habiro_higham_kappa_and_float_flip,
    certify_habiro_prime_power_derivative_resonance,
    certify_habiro_reduced_quotient_and_2p_floor,
    certify_hodge_square_holonomy,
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
    # Cell 1: Discrete Hodge 2 x 2 square holonomy across vertical gauges, CanonicalLe & Habiro excess
    # Optimal additive Hodge potentials achieving exact L^2 floor (m * L_c)^2 / 4:
    # h_can = [[14, 14], [-20, -10]] at m=2, l_a=3, l_b=4, l_c=5 -> residue = 10, floor = 100/4 = 25.
    # Choose l_pot = (33/2, -35/2), r_pot = (-5, 0) -> l+r = [[23/2, 33/2], [-45/2, -35/2]], errors (+5/2, -5/2, +5/2, +5/2), sum sq = 25!
    hodge_cert = certify_hodge_square_holonomy(
        jet_weight=(Fraction(7, 3), Fraction(-5, 2)),
        twist_shift=(Fraction(11, 5), Fraction(13, 7)),
        l_pot=(Fraction(33, 2), Fraction(-25, 2)),
        r_pot=(Fraction(-5), Fraction(0)),
        m_mult=2,
        l_a=Fraction(3),
        l_b=Fraction(4),
        l_c=Fraction(5),
        log_abc_div_r=Fraction(12, 5),
        log_r_pair=Fraction(19, 4),
        log_q_cyc=Fraction(31, 4),
    )
    _require(
        hodge_cert["vertical_residue"] == 0
        and hodge_cert["canonical_le_residue"] == Fraction(10)
        and hodge_cert["canonical_le_l2_error"] == hodge_cert["canonical_le_l2_floor"] == Fraction(25)
        and hodge_cert["habiro_residue"] == Fraction(27, 5),
        f"Cell 1 Hodge square holonomy mismatch: {hodge_cert}",
    )
    _expect_value_error(
        lambda: certify_hodge_square_holonomy(
            jet_weight=(Fraction(1), Fraction(2)),
            twist_shift=(Fraction(3), Fraction(4)),
            l_pot=(Fraction(0), Fraction(0)),
            r_pot=(Fraction(0), Fraction(0)),
            m_mult=1,
            l_a=Fraction(1),
            l_b=Fraction(1),
            l_c=Fraction(1),
            log_abc_div_r=Fraction(1),
            log_r_pair=Fraction(1),
            log_q_cyc=Fraction(1),
            claim_nonzero_vertical=True,
        ),
        "Separable vertical gauge claiming nonzero 4-cycle residue must be rejected",
    )

    # Cell 2: Concrete CM Z[i] Galois-Frobenius Wronskian & HorizontalArakelovShtuka inhabitation
    # Pure inert/ramified cases: (1, 0) + (0, 1) = (1, 1) [split product = 1, N(c) = 2 <= 4];
    # (3^2, 0) + (0, 7) = (9, 7) [inert 3^2 and inert 7i collapse: N(a_sp)=N(b_sp)=1, c=9+7i has N(c)=130=2*5*13, N(c_inv)=2, N(c_sp)=65, N(c)=130 <= 4*65=260]
    cm_unit = certify_cm_gaussian_wronskian_shtuka(1, 0, 0, 1)
    _require(
        cm_unit["shtuka_admissible"]
        and cm_unit["split_norm_product"] == 1
        and cm_unit["norm_c"] == 2 <= 4,
        f"Cell 2 unit ramified CM check failed: {cm_unit}",
    )
    cm_inert = certify_cm_gaussian_wronskian_shtuka(9, 0, 0, 7)
    _require(
        cm_inert["shtuka_admissible"]
        and cm_inert["invariant_norm_product"] == 81 * 49 * 2
        and cm_inert["norm_w"] % cm_inert["invariant_norm_product"] == 0,
        f"Cell 2 inert/ramified divisibility collapse failed: {cm_inert}",
    )
    _expect_value_error(
        lambda: certify_cm_gaussian_wronskian_shtuka(1, 0, 2, 0),
        "Q-collinear coprime pair (1, 2) with W_sigma = 0 must be rejected",
    )
    _expect_value_error(
        lambda: certify_cm_gaussian_wronskian_shtuka(3, 0, 0, 3),
        "Non-coprime Gaussian pair (3, 3i) must be rejected",
    )

    # Cell 3: Global Brahmagupta place-permuting norm & LongForms 4/b^2 x b^2 completion
    brahm_cert = certify_brahmagupta_and_longforms_completion(
        place_a=[(Fraction(3, 2), Fraction(1, 2)), (Fraction(-2), Fraction(1)), (Fraction(1), Fraction(-3, 2))],
        place_b=[(Fraction(1), Fraction(-2)), (Fraction(5, 2), Fraction(1, 2)), (Fraction(-1, 2), Fraction(2))],
        perm=[1, 2, 0],
        d_t=90,
        n_short=80,
        n_aux=10,
        b_scale=Fraction(6),
        x1_bound=Fraction(3, 2),
    )
    _require(
        brahm_cert["prod_wronskian_norm_sq"] <= brahm_cert["prod_sum_norm_sq_ceiling"]
        and brahm_cert["aux_cost"] == brahm_cert["aux_ceiling"],
        f"Cell 3 Brahmagupta / LongForms completion mismatch: {brahm_cert}",
    )
    _expect_value_error(
        lambda: certify_brahmagupta_and_longforms_completion(
            place_a=[(Fraction(1), Fraction(0))],
            place_b=[(Fraction(0), Fraction(1))],
            perm=[0],
            d_t=90,
            n_short=70,
            n_aux=20,
            b_scale=Fraction(6),
            x1_bound=Fraction(1),
        ),
        "Under-spanning short-form count n_short < (1 - 4/b^2) d_T must be rejected",
    )

    # Cell 4: Cubic 3-root Siegel cross-ratio identity in Z[alpha]/(alpha^3 - 3*alpha - 1) with squarefree legs
    # At (x, y) = (5, 2), x = 5, y = 2, and x^3 - 3*x*y^2 - y^3 = 57 = 3 * 19 are ALL squarefree!
    siegel_a1 = certify_cubic_siegel_squarefree_abc(
        x_num=5,
        y_den=2,
        slope_a=Fraction(1),
        offset_b=Fraction(1, 2),
        c0_const=Fraction(1, 4),
        c1_const=Fraction(1, 4),
        h_x=Fraction(19, 4),
        rad_k=Fraction(17, 4),
        log_y=Fraction(5),
        kappa_exp=Fraction(11, 5),
    )
    siegel_a2 = certify_cubic_siegel_squarefree_abc(
        x_num=5,
        y_den=2,
        slope_a=Fraction(2),
        offset_b=Fraction(1),
        c0_const=Fraction(1, 4),
        c1_const=Fraction(1, 4),
        h_x=Fraction(19, 4),
        rad_k=Fraction(9, 4),
        log_y=Fraction(5),
        kappa_exp=Fraction(13, 5),
    )
    _require(
        siegel_a1["all_three_rational_legs_squarefree"]
        and siegel_a1["homogeneous_cubic_val"] == 57
        and siegel_a1["asymptotic_exponent_ceiling"] == Fraction(2)
        and siegel_a2["asymptotic_exponent_ceiling"] == Fraction(5, 2),
        f"Cell 4 cubic Siegel squarefree transfer mismatch: {siegel_a1}, {siegel_a2}",
    )
    _expect_value_error(
        lambda: certify_cubic_siegel_squarefree_abc(
            5, 2, Fraction(0), Fraction(1), Fraction(0), Fraction(0),
            Fraction(5), Fraction(5), Fraction(5), Fraction(2),
        ),
        "Non-positive linear abc slope A <= 0 must be rejected",
    )

    # Cell 5: Reduced Habiro-Wronskian quotient Q_tilde(q) factorization & q = +-1 invariants across all 3 parity branches
    for a_val, b_val, expected_r in ((1, 2, 6), (2, 7, 42), (3, 5, 30)):
        hab_cert = certify_habiro_reduced_quotient_and_2p_floor(a_val, b_val)
        _require(
            hab_cert["radical"] == expected_r
            and 2 * hab_cert["q_tilde_eval_1"] == expected_r * (expected_r - 1),
            f"Cell 5 Habiro reduced quotient invariant mismatch at ({a_val}, {b_val}): {hab_cert}",
        )
    _expect_value_error(
        lambda: certify_habiro_reduced_quotient_and_2p_floor(2, 4),
        "Non-coprime (2, 4) must be rejected by Habiro quotient gate",
    )
    _expect_value_error(
        lambda: certify_habiro_reduced_quotient_and_2p_floor(1, 1),
        "Degenerate c = 2 triple (1, 1) lacking odd prime factor must be rejected",
    )

    # Cell 6: Composite-2p cyclotomic-unit norm product & universal ||Q_tilde||_1 > c / sqrt(2) floor on high-power triples
    for a_val, b_val in ((1, 8), (1, 80), (5, 27)):
        c_val = a_val + b_val
        cyc_cert = certify_habiro_reduced_quotient_and_2p_floor(a_val, b_val)
        p_wit = cyc_cert["witness_odd_prime"]
        _require(
            2 * cyc_cert["cyclotomic_2p_product"] > c_val ** (p_wit - 1)
            and 2 * (cyc_cert["l1_norm"] ** 2) > c_val * c_val,
            f"Cell 6 composite-2p floor failed at ({a_val}, {b_val}): {cyc_cert}",
        )

    # Cell 7: Prime-power p^e (e >= 2) polynomial-derivative resonance mod Phi_{p^e}(X) on BOTH c-legs and b-legs
    res_c_9 = certify_habiro_prime_power_derivative_resonance(1, 8, prime_p=3, leg="c")
    res_c_81 = certify_habiro_prime_power_derivative_resonance(1, 80, prime_p=3, leg="c")
    res_c_128 = certify_habiro_prime_power_derivative_resonance(3, 125, prime_p=2, leg="c")
    res_b_8 = certify_habiro_prime_power_derivative_resonance(1, 8, prime_p=2, leg="b")
    res_b_27 = certify_habiro_prime_power_derivative_resonance(5, 27, prime_p=3, leg="b")
    for cert in (res_c_9, res_c_81, res_c_128, res_b_8, res_b_27):
        _require(cert["verified_mod_cyclotomic"], f"Cell 7 resonance failed: {cert}")
    _expect_value_error(
        lambda: certify_habiro_prime_power_derivative_resonance(2, 3, prime_p=5, leg="c"),
        "Squarefree prime power e = 1 must be rejected by prime-power derivative resonance gate",
    )

    # Cell 8: Cross-family F01 x F02 x F14 Higham kappa explosion, negative coefficients & HighamSumBound flip
    # On (1, 8): R = 6, R(R-1) = 30, c = 9; gamma = 3 satisfies 30 <= sqrt(2) * 27 (~38.18) -> fl_sum < 0
    # On (3, 125): R = 30, R(R-1) = 870, c = 128; gamma = 5 satisfies 870 <= sqrt(2) * 640 (~905.10) -> fl_sum < 0
    flip_9 = certify_habiro_higham_kappa_and_float_flip(1, 8, gamma=Fraction(3))
    flip_128 = certify_habiro_higham_kappa_and_float_flip(3, 125, gamma=Fraction(5))
    _require(
        flip_9["min_coeff"] < 0
        and flip_9["fl_sum"] < 0
        and flip_128["min_coeff"] < 0
        and flip_128["fl_sum"] < 0,
        f"Cell 8 Higham flip failed: {flip_9}, {flip_128}",
    )
    _expect_value_error(
        lambda: certify_habiro_higham_kappa_and_float_flip(3, 125, gamma=Fraction(1)),
        "Sub-threshold rounding envelope gamma = 1 on (3, 125) must be rejected",
    )
    _expect_value_error(
        lambda: certify_habiro_higham_kappa_and_float_flip(1, 8, gamma=Fraction(-1, 2)),
        "Negative rounding envelope gamma < 0 must be rejected",
    )

    print(
        "PASS: hodge-holonomy-galois-wronskian-resonance "
        "(8/8 cells + planted adversaries green)"
    )
    return True


if __name__ == "__main__":
    if not main():
        sys.exit(1)
