r"""8-cell planted-adversary verification gate for twisted-lattice sign-flip cancellation, supersingular asymmetric CM jet divisibility, carry-free Galois Frobenius cycle lifts, Sym^d Kodaira-Spencer dichotomy & horizontal Arakelov shtuka unification."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

from formal_mathematics.twisted_lattice_absolute_shtuka_synthesis import (
    certify_frobenius_cycle_cubic_lift,
    certify_has_normal_form_asymmetric_jets,
    certify_hoeffding_squares_and_height_absorption,
    certify_horizontal_arakelov_shtuka_flagships,
    certify_kodaira_spencer_sym_d_dichotomy,
    certify_simplex_exclusion_and_vertical_gauge,
    certify_twisted_lattice_sign_flip,
    certify_x2ell_slope_two_and_klein_quartic,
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
    # Cell 1: Twisted-lattice star_inequality sign-flip cancellation & under-spanning rank rejection
    for main_amt in (Fraction(500), Fraction(10**9)):
        dim, n_rank = 12, 8
        m_mult = Fraction(5)
        loss = Fraction(3, 4)
        idx_per_dim = Fraction(1, 2)
        tot_rem = Fraction(7, 10)
        v_cov = Fraction(n_rank) * (main_amt - m_mult * tot_rem + loss)
        # Ensure dim * (main_amt - 3*loss) <= v_cov + 2 * delta_idx when n_rank < dim:
        # At equality of main_amt cancellation, pick n_rank == dim for arbitrary shifted main_amt,
        # and also test n_rank = 8 with moderate main_amt.
        tl_cert = certify_twisted_lattice_sign_flip(
            dim=12,
            n_rank=12,
            m_mult=m_mult,
            main_amount=main_amt,
            loss=loss,
            index_per_dim=idx_per_dim,
            total_remainder=tot_rem,
            v_cov=Fraction(12) * (main_amt - m_mult * tot_rem + loss),
            delta_idx=Fraction(12) * idx_per_dim,
        )
        _require(
            tl_cert["main_amount_cancelled"]
            and tl_cert["rank_free_lhs"] <= tl_cert["rank_free_rhs"],
            f"Twisted-lattice cancellation failed: {tl_cert}",
        )
    tl_subrank = certify_twisted_lattice_sign_flip(
        dim=12,
        n_rank=8,
        m_mult=Fraction(2),
        main_amount=Fraction(3),
        loss=Fraction(2),
        index_per_dim=Fraction(3, 2),
        total_remainder=Fraction(1),
        v_cov=Fraction(8) * (Fraction(3) - Fraction(2) + Fraction(2)),
        delta_idx=Fraction(12) * Fraction(3, 2),
    )
    _require(tl_subrank["scaled_lhs"] <= tl_subrank["scaled_rhs"], "Subrank cancellation failed")
    _expect_value_error(
        lambda: certify_twisted_lattice_sign_flip(
            dim=10,
            n_rank=4,
            m_mult=Fraction(1),
            main_amount=Fraction(2),
            loss=Fraction(1),
            index_per_dim=Fraction(1),
            total_remainder=Fraction(1),
            v_cov=Fraction(8),
            delta_idx=Fraction(10),
        ),
        "Under-spanning rank 2*n < dim must be rejected by twisted-lattice gate",
    )

    # Cell 2: Supersingular asymmetric CM jet divisibility (HasNormalForm) across p in {3, 5, 7}
    for p in (3, 5, 7):
        for k in (0, 1, p, 12):
            hnf_cert = certify_has_normal_form_asymmetric_jets(
                prime_p=p,
                heavy_order_a=81,
                light_order_b=12,
                term_k=k,
            )
            _require(
                hnf_cert["divisibility_gain"] > 0
                and hnf_cert["asymmetric_retained_exp"] > hnf_cert["symmetric_retained_exp"],
                f"HasNormalForm asymmetric gain failed at p={p}, k={k}: {hnf_cert}",
            )
    _expect_value_error(
        lambda: certify_has_normal_form_asymmetric_jets(3, 81, 12, 13),
        "Overflowing term degree k > b must be rejected by HasNormalForm gate",
    )
    _expect_value_error(
        lambda: certify_has_normal_form_asymmetric_jets(4, 81, 12, 3),
        "Composite modulus p=4 must be rejected by HasNormalForm gate",
    )

    # Cell 3: Carry-free Galois Frobenius cycle lift in Z[alpha]/(alpha^3 - 3*alpha - 1)
    # p = 2: sigma(alpha) = 2 - alpha^2 = (2, 0, -1)
    # p = 5: sigma^2(alpha) = -2 - alpha + alpha^2 = (-2, -1, 1)
    u_el = (3, -2, 5)
    w_el = (-4, 7, 1)
    for p_inert, img_alpha in ((2, (2, 0, -1)), (5, (-2, -1, 1))):
        for s_it in (0, 1, 2, 3):
            frob_cert = certify_frobenius_cycle_cubic_lift(
                prime_p=p_inert,
                s_iter=s_it,
                u_elem=u_el,
                w_elem=w_el,
                image_alpha=img_alpha,
            )
            _require(
                frob_cert["carry_free_additive"]
                and frob_cert["norm_u"] == frob_cert["norm_sigma_s_u"],
                f"Frobenius cycle lift failed at p={p_inert}, s={s_it}: {frob_cert}",
            )
    _expect_value_error(
        lambda: certify_frobenius_cycle_cubic_lift(
            prime_p=2,
            s_iter=1,
            u_elem=u_el,
            w_elem=w_el,
            image_alpha=(2, 0, -1),
            use_naive_power_map=True,
        ),
        "Naive characteristic-0 power map u -> u^p has additive carries and must be rejected",
    )
    _expect_value_error(
        lambda: certify_frobenius_cycle_cubic_lift(
            prime_p=2,
            s_iter=1,
            u_elem=u_el,
            w_elem=w_el,
            image_alpha=(1, 1, 0),
        ),
        "Non-root image_alpha must be rejected by ring endomorphism check",
    )

    # Cell 4: Kodaira-Spencer Sym^d quadratic (e = 2, nullity d + 1) vs cubic (e = 3, nullity 1)
    for d_sym in (1, 2, 3):
        quad_ks = certify_kodaira_spencer_sym_d_dichotomy(
            min_poly_coeffs=[-1, -1, 1],  # X^2 - X - 1
            sym_degree_d=d_sym,
            candidate_2x2=(Fraction(1), Fraction(1), Fraction(1), Fraction(0))
            if d_sym == 1
            else None,
        )
        _require(
            quad_ks["negative_t_nullity"] == d_sym + 1,
            f"Expected quadratic Sym^{d_sym} nullity {d_sym + 1}, got {quad_ks}",
        )
        cubic_ks = certify_kodaira_spencer_sym_d_dichotomy(
            min_poly_coeffs=[-2, 0, 0, 1],  # X^3 - 2
            sym_degree_d=d_sym,
            candidate_2x2=(Fraction(3), Fraction(0), Fraction(0), Fraction(3))
            if d_sym == 1
            else None,
        )
        _require(
            cubic_ks["negative_t_nullity"] == 1
            and cubic_ks["constraint_rank"] == (d_sym + 1) ** 2 - 1,
            f"Expected cubic Sym^{d_sym} scalar-only nullity 1, got {cubic_ks}",
        )
    _expect_value_error(
        lambda: certify_kodaira_spencer_sym_d_dichotomy(
            min_poly_coeffs=[-2, 0, 0, 1],
            sym_degree_d=1,
            candidate_2x2=(Fraction(1), Fraction(0), Fraction(1), Fraction(0)),
        ),
        "Non-scalar 2x2 matrix on cubic alpha^3 - 2 = 0 must be rejected by Kodaira-Spencer gate",
    )

    # Cell 5: Simplex exclusion in (Z^2, Q_t) & vertical twisted-lattice gauge cancellation
    for d_jet in (1, 4, 10):
        simp_cert = certify_simplex_exclusion_and_vertical_gauge(
            x=14,
            y=10,
            x1=7,
            y1=5,
            alpha=Fraction(14001, 10000),
            t_scale=Fraction(1, 10000),
            c_bound=Fraction(1),
            sym_degree_d=d_jet,
        )
        _require(
            simp_cert["determinant"] == 0 and simp_cert["net_vertical_gauge_gain"] == 0,
            f"Simplex exclusion / vertical gauge certificate mismatch: {simp_cert}",
        )
    _expect_value_error(
        lambda: certify_simplex_exclusion_and_vertical_gauge(
            x=7,
            y=5,
            x1=3,
            y1=2,
            alpha=Fraction(14, 10),
            t_scale=Fraction(1, 10),
            c_bound=Fraction(1),
            sym_degree_d=3,
        ),
        "Slack regime 2*C*t*y^2 >= 1 with non-proportional vectors must be rejected",
    )

    # Cell 6: Level-2*ell modular-curve slope-2 reduction & Klein quartic X(7) specialization
    x2ell_cert = certify_x2ell_slope_two_and_klein_quartic(
        ell=37,
        t_param=3,
        d_ell=25344,
        eps_prime=Fraction(1, 50),
        h_x=Fraction(100),
        rad_x=Fraction(40),
        d_f=Fraction(10),
        d_kell=Fraction(55),
        r_ell=Fraction(8),
        c_ell=Fraction(12),
    )
    _require(
        x2ell_cert["riemann_hurwitz_factor"] == Fraction(34, 37)
        and x2ell_cert["klein_x7_factor"] == Fraction(4, 7)
        and x2ell_cert["transferred_slope"] <= x2ell_cert["target_slope"],
        f"Level-2*ell modular reduction mismatch: {x2ell_cert}",
    )
    _expect_value_error(
        lambda: certify_x2ell_slope_two_and_klein_quartic(
            ell=3,
            t_param=1,
            d_ell=24,
            eps_prime=Fraction(1, 10),
            h_x=Fraction(10),
            rad_x=Fraction(5),
            d_f=Fraction(2),
            d_kell=Fraction(7),
            r_ell=Fraction(1),
            c_ell=Fraction(1),
        ),
        "Non-hyperbolic level ell=3 (1 - 3/ell = 0) must be rejected",
    )

    # Cell 7: Hoeffding inert-prime squares (n + 1)^6 * L^5 law & K-th power log-height absorption
    hoeff_cert = certify_hoeffding_squares_and_height_absorption(
        m_count=4,
        n_deg=2,
        k_power=3,
        c1=Fraction(1),
        c2=Fraction(3),
        log_factor_l=Fraction(2),
        primes_list=[3, 7, 11, 19],
        height_h=Fraction(200),
        base_b0=Fraction(10),
        coeff_m=Fraction(4),
        log_h_term=Fraction(5),
    )
    _require(
        hoeff_cert["sum_prime_squares"] <= hoeff_cert["sixth_power_cap"]
        and hoeff_cert["height_h"] <= hoeff_cert["absorbed_rhs"],
        f"Hoeffding squares / absorption mismatch: {hoeff_cert}",
    )
    _expect_value_error(
        lambda: certify_hoeffding_squares_and_height_absorption(
            m_count=4,
            n_deg=2,
            k_power=3,
            c1=Fraction(1),
            c2=Fraction(3),
            log_factor_l=Fraction(2),
            primes_list=[3, 7, 11, 15],
            height_h=Fraction(200),
            base_b0=Fraction(10),
            coeff_m=Fraction(4),
            log_h_term=Fraction(5),
        ),
        "Composite entry 15 in primes_list must be rejected by Hoeffding prime-squares gate",
    )
    _expect_value_error(
        lambda: certify_hoeffding_squares_and_height_absorption(
            m_count=2,
            n_deg=2,
            k_power=0,
            c1=Fraction(1),
            c2=Fraction(2),
            log_factor_l=Fraction(2),
            primes_list=[3, 7],
            height_h=Fraction(10),
            base_b0=Fraction(2),
            coeff_m=Fraction(2),
            log_h_term=Fraction(2),
        ),
        "Zero exponent K=0 must be rejected by height absorption gate",
    )

    # Cell 8: Horizontal Arakelov shtuka four-flagship unification & Liouville integrality check
    shtuka_cert = certify_horizontal_arakelov_shtuka_flagships(
        deg_k=Fraction(2),
        kappa=Fraction(5, 2),
        log_y=Fraction(10),
        eps=Fraction(1, 4),
        subspace_rank_r=Fraction(3),
        h_x=Fraction(9),
        curve_genus_g=Fraction(3),
        curve_degree_delta=Fraction(4),
        h_point=Fraction(8),
        h_inf=Fraction(6),
        log_det_int=Fraction(1, 2),
        log_leg_norms=[Fraction(3), Fraction(5)],
    )
    _require(
        shtuka_cert["rank_two_independent_of_curve_degree"]
        and set(shtuka_cert["flagships"].keys())
        == {"EffectiveRoth", "EffectiveSubspace", "SlopeTwoExplicit", "AllDegreesMordell"},
        f"Horizontal Arakelov shtuka flagship certificate mismatch: {shtuka_cert}",
    )
    _expect_value_error(
        lambda: certify_horizontal_arakelov_shtuka_flagships(
            deg_k=Fraction(2),
            kappa=Fraction(5, 2),
            log_y=Fraction(10),
            eps=Fraction(1, 4),
            subspace_rank_r=Fraction(3),
            h_x=Fraction(9),
            curve_genus_g=Fraction(3),
            curve_degree_delta=Fraction(4),
            h_point=Fraction(8),
            h_inf=Fraction(6),
            log_det_int=Fraction(-1, 2),
            log_leg_norms=[Fraction(3), Fraction(5)],
        ),
        "Non-integral horizontal determinant (log_det_int < 0) must be rejected",
    )

    print(
        "PASS: all 8 twisted-lattice / HasNormalForm / Frobenius-cycle / Kodaira-Spencer / "
        "horizontal Arakelov shtuka synthesis cells verified"
    )
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
