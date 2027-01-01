"""8-cell planted-adversary verification gate for the ABC positive engine & Milnor-Wood formal-disc drawer."""

from __future__ import annotations

from fractions import Fraction
import math

from formal_mathematics.abc_positive_engine import (
    audit_canonical_le_and_frey_ceilings,
    audit_infiltration_traps,
    audit_mobius_four_root_cross_ratio,
    audit_sturm_hadamard_modular_average,
    audit_witt_artin_hasse_odd_moments,
    certify_isdisc_univalence_bound,
    certify_siegel_cross_ratio_thue_exponent,
    recover_weierstrass_from_isdisc_g1,
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _laurent_from_weierstrass(a1: int, a2: int, a3: int, a4: int, a6: int) -> tuple[dict[int, int], dict[int, int]]:
    w = [0] * 12
    w[3] = 1
    for k in range(4, 12):
        w2_k = sum(w[i] * w[k - i] for i in range(3, k - 2))
        w2_km1 = sum(w[i] * w[k - 1 - i] for i in range(3, k - 3))
        w3_k = sum(w[i] * w[j] * w[k - i - j] for i in range(3, k - 5) for j in range(3, k - i - 2))
        w[k] = a1 * w[k - 1] + a2 * w[k - 2] + a3 * w2_k + a4 * w2_km1 + a6 * w3_k
    q = [0] * 9
    q[0] = 1
    for m in range(1, 9):
        q[m] = -sum(w[3 + j] * q[m - j] for j in range(1, m + 1))
    c = {m - 2: q[m] for m in range(7)}
    d = {m - 3: q[m] for m in range(7)}
    return c, d


def main() -> bool:
    # Cell 1: IsDisc Noshiro-Warschawski univalence bracket [1/8, 1/4] + planted failures at 1/7 and > 1/4
    u8 = certify_isdisc_univalence_bound(Fraction(1, 8))
    _require(u8["univalence_certified"] is True and u8["max_deriv_deviation"] == Fraction(20, 21),
             f"r=1/8 univalence certificate mismatch: {u8}")
    _require(u8["re_deriv_floor"] == Fraction(1, 21) and u8["within_levent_plus_four_budget"] is True,
             "r=1/8 failed +4s subharmonic budget")
    u7 = certify_isdisc_univalence_bound(Fraction(1, 7))
    _require(u7["univalence_certified"] is False and u7["max_deriv_deviation"] == Fraction(91, 75),
             "planted r=1/7 should fail Noshiro-Warschawski series univalence bound")
    u3 = certify_isdisc_univalence_bound(Fraction(1, 3))
    _require(u3["univalence_certified"] is False and u3["extremal_quarter_folding_violated"] is True,
             "planted r=1/3 must trigger explicit psi_ext(U)=U(1-2U) non-injectivity")

    # Cell 2: Characteristic-free g=1 IsDisc Weierstrass recovery (including residue chars 2 and 3) + planted adversaries
    for a1, a2, a3, a4, a6 in [(1, -1, 1, -3, 5), (2, 3, 6, -2, 7), (0, 0, 1, -1, 0)]:
        c_ser, d_ser = _laurent_from_weierstrass(a1, a2, a3, a4, a6)
        rec = recover_weierstrass_from_isdisc_g1(c_ser, d_ser)
        _require(rec["weierstrass_coeffs"] == (Fraction(-a1), Fraction(a2), Fraction(-a3), Fraction(a4), Fraction(a6)),
                 f"Weierstrass recovery mismatch: {rec}")
        _require(rec["z_integral"] and rec["z2_integral"] and rec["z3_integral"],
                 "integral Laurent series failed Z / Z_(2) / Z_(3) integrality")
    # Planted 2-adic and 3-adic non-integral adversaries
    c_bad2, d_bad2 = _laurent_from_weierstrass(1, 0, 1, -1, 2)
    c_bad2[-1] = Fraction(1, 2)
    rec_bad2 = recover_weierstrass_from_isdisc_g1(c_bad2, d_bad2)
    _require(rec_bad2["z2_integral"] is False, "planted 2-adic pole in c_{-1} went undetected")
    c_bad3, d_bad3 = _laurent_from_weierstrass(1, 0, 1, -1, 2)
    d_bad3[-2] = Fraction(1, 3)
    rec_bad3 = recover_weierstrass_from_isdisc_g1(c_bad3, d_bad3)
    _require(rec_bad3["z3_integral"] is False, "planted 3-adic pole in d_{-2} went undetected")

    # Cell 3: 4-root Mobius cross-ratio law on Oesterle (m=4 exact d_K=0) & Reyssat (m=5) + planted non-power adversary
    oes = audit_mobius_four_root_cross_ratio(1, 2400, 2401, 4)
    _require(oes["triple_hit_ratio"] == Fraction(3, 4) and oes["tame_ac_all_vanish"] is True,
             f"Oesterle 1+2400=7^4 at m=4 should annihilate tame ac discriminant: {oes}")
    rey = audit_mobius_four_root_cross_ratio(2, (3 ** 10) * 109, 23 ** 5, 5)
    _require(rey["triple_hit_ratio"] == Fraction(3, 5), "Reyssat m=5 triple hit ratio wrong")
    _require(rey["tame_ac_ramification_weights"] == {2: Fraction(4, 5), 23: Fraction(0, 5)},
             f"Reyssat m=5 should annihilate 23^5 and retain 4/5 at p=2: {rey}")
    _require(rey["tame_ac_all_vanish"] is False, "planted non-5th-power a=2 must keep positive d_K weight")

    # Cell 4: 1-step SlopeTwo => Effective Cubic Thue (kappa <= 2.5 + eps < 3) vs planted e >= 4 linear drift
    thue_t0 = certify_siegel_cross_ratio_thue_exponent(3, Fraction(3, 1))
    _require(thue_t0["effective_exponent_cap"] == Fraction(8, 3) and thue_t0["beats_liouville"] is True,
             "even coarse slope 3 (t=0) must beat cubic Liouville 3 down to 8/3")
    thue_t100 = certify_siegel_cross_ratio_thue_exponent(3, Fraction(201, 100))
    _require(Fraction(5, 2) < thue_t100["effective_exponent_cap"] < Fraction(252, 100),
             f"SlopeTwo at t=99 failed to approach 5/2: {thue_t100}")
    deg6 = certify_siegel_cross_ratio_thue_exponent(6, Fraction(2, 1))
    _require(deg6["effective_exponent_cap"] == Fraction(5, 1) and deg6["near_roth"] is False,
             "planted degree-6 without multi-var Roth must remain at 5 >> 2")

    # Cell 5: CanonicalLe (m-1)-vs-m Slope-1 extraction + Frey 5/3 wall + Elliptic Belyi D <= 6 + planted failures
    can5 = audit_canonical_le_and_frey_ceilings(5, Fraction(2), Fraction(7), Fraction(8), cover_deg_d=7, belyi_deg_D=6)
    _require(can5["archimedean_integrable_nontrivial"] is True and can5["c_multiplier"] == 3,
             "m=5 CanonicalLe extraction failed")
    _require(can5["frey_bmy_rho"] == Fraction(36, 7) and can5["frey_strictly_below_five_sixths_d"] is True,
             f"Frey d=7 orbifold bmyRho mismatch: {can5}")
    _require(can5["elliptic_belyi_rh_feasible"] is True, "Belyi D=6 should be feasible")
    can2_bad = audit_canonical_le_and_frey_ceilings(2, Fraction(2), Fraction(7), Fraction(8), cover_deg_d=7, belyi_deg_D=7)
    _require(can2_bad["archimedean_integrable_nontrivial"] is False and can2_bad["c_multiplier"] == 0,
             "planted m=2 must fail archimedean integrability threshold m >= 3")
    _require(can2_bad["elliptic_belyi_rh_feasible"] is False, "planted Belyi D=7 must fail Riemann-Hurwitz ceiling D <= 6")

    # Cell 6: Big Witt V_p F_p odd-moment abc divisibility & prime integrality + planted even-m failure
    for m_odd in (3, 5, 7, 9, 11, 13):
        wm = audit_witt_artin_hasse_odd_moments(2, (3 ** 10) * 109, 23 ** 5, m_odd)
        _require(wm["abc_divides_power_defect"] is True, f"odd m={m_odd} failed abc divisibility")
        if wm["is_prime"] and math.gcd(m_odd, 2 * 3 * 109 * 23) == 1:
            _require(wm["gamma_is_z_integer"] is True, f"prime m={m_odd} coprime to abc failed Z-integrality")
    wm_even_bad = audit_witt_artin_hasse_odd_moments(2, (3 ** 10) * 109, 23 ** 5, 2)
    _require(wm_even_bad["abc_divides_power_defect"] is False, "planted even m=2 must fail abc divisibility")

    # Cell 7: Positive-attempt infiltration & dilution traps (P_trap, P_diag, Pade norm dilution)
    tr = audit_infiltration_traps(a=2, b=(3 ** 10) * 109, c=23 ** 5, mult_j=5, d1=9, dm=2, pade_m=3, pade_n=4)
    _require(tr["p_trap_degree"] == 13 and tr["p_trap_vanishes_at_ab"] is True, "P_trap degree/vanishing failure")
    _require(tr["p_trap_within_linear_c_ceiling"] is True and tr["p_trap_l1_norm"] < (23 ** 5) ** 2,
             f"P_trap failed O(c^1) height infiltration: {tr}")
    _require(tr["p_diag_strictly_beats_d1_budget"] is True and tr["pade_norm_diluted"] is True,
             "P_diag or Pade norm dilution check failed")

    # Cell 8: Modularity Petersson-area geometric-average polynomial abc vs planted single-form congruence spike
    # d = 6 eigenforms, conductor N_E = 30, exponent C = 2: 5 forms with r_i = 1 and 1 spike form with r_1 = 30^12
    mod_spike = audit_sturm_hadamard_modular_average([30 ** 12, 1, 1, 1, 1, 1], conductor_n=30, exponent_c=Fraction(2))
    _require(mod_spike["geometric_mean_within_poly_cap"] is True,
             "geometric average must obey polynomial N_E^C Sturm-Hadamard bound")
    _require(mod_spike["single_form_within_exponential_cap"] is True and mod_spike["single_form_exceeds_poly_cap"] is True,
             "planted single-form spectral congruence spike must exceed poly cap while obeying N_E^(C*d)")

    print("abc positive engine: 8/8 cells PASS (IsDisc [1/8,1/4] univalence, char-free g=1 Weierstrass, "
          "4-root Mobius cross-ratio, SlopeTwo=>Cubic Thue, CanonicalLe+Frey 5/3+Belyi<=6, Witt odd moments, "
          "P_trap/P_diag/Pade walls, Sturm-Hadamard modular average)")
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
