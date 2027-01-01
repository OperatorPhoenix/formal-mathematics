"""8-cell planted-adversary verification gate for Habiro-Hecke correspondences & Picard-Parshin L2 selection."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

from formal_mathematics.habiro_hecke_picard_parshin import (
    build_disjoint_cyclotomic_gl2_matrix,
    certify_habiro_hecke_algebra_laws,
    certify_habiro_verschiebung_frob_adjunction,
    certify_naive_cleared_ks_blowup,
    certify_picard_parshin_mu3_ks_selection,
    certify_picard_parshin_slope_one_transfer,
    certify_x0_11_habiro_pochhammer_eigenform,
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
    sample_poly = {0: 3, 1: -5, 2: 7, 3: -11, 4: 13, 5: -17, 6: 19, 8: -23, 12: 29}

    # Cell 1: Verschiebung-Frobenius left-adjoint retraction, l^1 contraction & coprime base-change + planted gcd > 1
    for m, n in ((2, 3), (3, 5), (4, 9)):
        adj = certify_habiro_verschiebung_frob_adjunction(m=m, n=n, poly=sample_poly)
        _require(adj["coprime_base_change_holds"] is True and adj["l1_um_f"] <= adj["l1_f"],
                 f"Adjunction check failed at ({m},{n}): {adj}")
    _expect_value_error(
        lambda: certify_habiro_verschiebung_frob_adjunction(m=2, n=4, poly=sample_poly),
        "Non-coprime (2, 4) base-change must be rejected",
    )

    # Cell 2: Habiro-Hecke commutativity T_p T_l == T_l T_p, prime-square recursion & Wiener l^1 ceiling + planted scalar
    for wk in (2, 4, 6):
        hk = certify_habiro_hecke_algebra_laws(weight_k=wk, p=2, l=3, poly=sample_poly)
        _require(hk["commutes"] is True and hk["prime_sq_recursion_holds"] is True, f"Hecke law failed at k={wk}")
    _expect_value_error(
        lambda: certify_habiro_hecke_algebra_laws(
            weight_k=2, p=3, l=5, poly=sample_poly, prime_sq_scalar_override=9
        ),
        "Planted wrong prime-square scalar p^k instead of p^(k-1) must fail recursion check",
    )

    # Cell 3: Concrete X_0(11) Habiro q-Pochhammer simultaneous Hecke eigenform (a_2=-2, a_3=-1, a_5=+1, a_7=-2, a_13=+4)
    eig_res = certify_x0_11_habiro_pochhammer_eigenform(
        trunc_order=42,
        include_level_11_frob=True,
        expected_eigenvalues={2: -2, 3: -1, 5: 1, 7: -2, 13: 4},
    )
    _require(
        eig_res["coeff_12"] == -2
        and eig_res["verified_modes_per_prime"][2] == 21
        and eig_res["verified_modes_per_prime"][13] == 3,
        f"X_0(11) Habiro Pochhammer eigenform check mismatch: {eig_res}",
    )

    # Cell 4: Planted level-1 adversary omitting phi_11((q;q)_M^2) passes below q^12 (trunc=11) yet MUST fail at q^12 (trunc=13)!
    partial_no11 = certify_x0_11_habiro_pochhammer_eigenform(
        trunc_order=13,
        include_level_11_frob=True,
        expected_eigenvalues={2: -2},
    )
    _require(partial_no11["coeff_12"] == -2, "Expected coeff(12) == -2 with level-11 Frobenius leg")
    _expect_value_error(
        lambda: certify_x0_11_habiro_pochhammer_eigenform(
            trunc_order=13,
            include_level_11_frob=False,
            expected_eigenvalues={2: -2},
        ),
        "Omitting level-11 Frobenius leg phi_11((q;q)_M^2) must fail T_2 eigenform closure at n=6 (q^12)",
    )

    # Cell 5: Disjoint-cyclotomic-fiber Mat_2(Z[q]) realization of non-commuting X_0(11) Frobenius matrices + planted non-coprime
    crt = build_disjoint_cyclotomic_gl2_matrix(
        p=2,
        l=3,
        mat_p=((-1, -1), (1, -1)),
        mat_l=((0, -3), (1, -1)),
    )
    _require(
        crt["targets_commute"] is False and crt["eval_at_minus_one"] == ((-1, -1), (1, -1)),
        f"Disjoint-fiber X_0(11) matrix realization failed: {crt}",
    )
    _expect_value_error(
        lambda: build_disjoint_cyclotomic_gl2_matrix(
            p=2,
            l=6,
            mat_p=((-1, -1), (1, -1)),
            mat_l=((0, -3), (1, -1)),
        ),
        "Non-coprime legs (2, 6) must be rejected by disjoint-fiber Z[q] Bezout builder",
    )

    # Cell 6: Picard-Parshin mu_3 character selection & Kodaira-Spencer Wronskian pairing + planted non-abc triple
    ks_reyssat = certify_picard_parshin_mu3_ks_selection(
        a=2,
        b=(3 ** 10) * 109,
        c=23 ** 5,
        da=Fraction(5, 7),
        dc=Fraction(11, 3),
    )
    _require(
        ks_reyssat["mu3_selects_q2_exclusively"] is True and ks_reyssat["euler_scaling_vanishes"] is True,
        f"Picard-Parshin mu_3 KS selection failed: {ks_reyssat}",
    )
    _expect_value_error(
        lambda: certify_picard_parshin_mu3_ks_selection(a=2, b=7, c=10, da=1, dc=2),
        "Planted non-abc triple (2 + 7 != 10) must be rejected",
    )

    # Cell 7: Picard-Parshin Arakelov Noether budget & unpenalized slope-1 Teichmuller transfer + planted budget violation
    sl = certify_picard_parshin_slope_one_transfer(
        log_c=Fraction(157, 10),
        log_rad=Fraction(96, 10),
        slope_c=Fraction(11, 10),
        const_b0=Fraction(3),
        const_k2=Fraction(2),
        log_norm_xi=Fraction(13),
    )
    _require(
        sl["mu3_selected_abc_slope"] == Fraction(11, 10)
        and sl["layer4a_min_vector_slope"] == Fraction(33, 20)
        and sl["omega_hat_sq"] == Fraction(157, 5),
        f"Slope-1 Teichmuller transfer check failed: {sl}",
    )
    _expect_value_error(
        lambda: certify_picard_parshin_slope_one_transfer(
            log_c=Fraction(15),
            log_rad=Fraction(9),
            slope_c=Fraction(1),
            const_b0=Fraction(1),
            const_k2=Fraction(1),
            log_norm_xi=Fraction(12),
        ),
        "Planted functional exceeding Teichmuller log-norm budget must be rejected",
    )

    # Cell 8: Naive cleared-denominator Buium p-derivation blowup on Reyssat (2, 3^10*109, 23^5) + planted ramified p refusal
    blow = certify_naive_cleared_ks_blowup(a=2, b=(3 ** 10) * 109, p_deriv_prime=5)
    _require(
        blow["exceeds_rad_squared"] is True and blow["reduced_integer_pairing_W"] >= 1,
        f"Reyssat naive cleared-denominator blowup check failed: {blow}",
    )
    _expect_value_error(
        lambda: certify_naive_cleared_ks_blowup(a=2, b=(3 ** 10) * 109, p_deriv_prime=2),
        "Planted p=2 dividing a=2 must be rejected for unramified Buium p-derivation check",
    )

    print(
        "habiro hecke & picard-parshin: 8/8 cells PASS (U_m/V_n adjunction + l^1 contraction, "
        "Hecke T_p T_l==T_l T_p + T_p^2 recursion, X_0(11) Pochhammer eigenform + q^12 level-11 adversary, "
        "disjoint-fiber Z[q] GL2 CRT, Picard-Parshin mu_3 KS selection + slope-1 Teichmuller transfer + naive blowup)"
    )
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
