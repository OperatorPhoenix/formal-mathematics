"""8-cell planted-adversary verification gate for Habiro motivic cohomology & GL2 rigidity."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

from formal_mathematics.habiro_motivic_rigidity import (
    certify_cm_p5_habiro_lift_and_gaussian_obstruction,
    certify_gl2_habiro_specialization_rigidity,
    certify_habiro_h0_tate_weight,
    certify_missing_prime_pochhammer_idempotent,
    certify_non_cm_gl2_obstruction,
    certify_split_radical_habiro_det,
    decompose_habiro_weight_one_cocycle,
    poly_add,
    poly_const,
    poly_monomial,
    poly_mul,
    poly_pow,
    poly_scale,
    poly_sub,
    q_frob,
    q_int,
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
    # Cell 1: Motivic H^0(N^+, Q[q](r)) = Q * (q - 1)^r across Tate weights r = 0..4 + planted non-invariant
    for r in range(5):
        gen_r = poly_scale(poly_pow({0: Fraction(-1), 1: Fraction(1)}, r), Fraction(3, 2))
        res_h0 = certify_habiro_h0_tate_weight(weight_r=r, max_deg=10, candidate=gen_r)
        _require(res_h0["h0_dim"] == 1, f"H^0 dim mismatch at weight r={r}")
    _expect_value_error(
        lambda: certify_habiro_h0_tate_weight(
            weight_r=2,
            max_deg=8,
            candidate=poly_add(poly_pow({0: Fraction(-1), 1: Fraction(1)}, 2), poly_monomial(3, 1)),
        ),
        "Planted non-invariant degree-3 perturbation must fail H^0(2) check",
    )

    # Cell 2: Complete H^1(N^+, Q[q](1)) degree-descent decomposition (Kummer + high-degree coboundary)
    # Plant hidden gauge g(q) = -2 + 3 q - 5/2 q^2 + 4 q^3 - 7/3 q^5 and rational valuation v_{9/8}(m)
    # Note g + 2*(q - 1) has zero constant term and identical coboundary!
    raw_g = {0: Fraction(-2), 1: Fraction(3), 2: Fraction(-5, 2), 3: Fraction(4), 5: Fraction(-7, 3)}
    expected_g_norm = poly_add(raw_g, poly_scale({0: Fraction(-1), 1: Fraction(1)}, Fraction(-2)))

    def _val_9_div_8(m: int) -> Fraction:
        e2 = 0
        e3 = 0
        t = m
        while t % 2 == 0:
            e2 += 1
            t //= 2
        while t % 3 == 0:
            e3 += 1
            t //= 3
        return Fraction(-3 * e2 + 2 * e3)

    cocycle: dict[int, dict[int, Fraction]] = {}
    for m in (1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18):
        v_m = _val_9_div_8(m)
        kum_m = poly_scale(poly_sub(poly_monomial(m, 1), poly_const(1)), v_m) if m > 1 else {}
        cob_m = poly_sub(poly_mul(raw_g, q_int(m)), q_frob(m, raw_g))
        cocycle[m] = poly_add(kum_m, cob_m)

    dec = decompose_habiro_weight_one_cocycle(cocycle)
    _require(
        dec["valuation"][2] == Fraction(-3)
        and dec["valuation"][3] == Fraction(2)
        and dec["valuation"][5] == Fraction(0)
        and dec["valuation"][18] == Fraction(1),
        f"Extracted Kummer valuation mismatch: {dec['valuation']}",
    )
    _require(
        dec["gauge_g0_zero"] == expected_g_norm,
        f"Recovered normalized gauge mismatch: {dec['gauge_g0_zero']} vs {expected_g_norm}",
    )

    # Cell 3: Planted non-commuting odd-degree cocycle adversary (u(2) perturbed by q^3) MUST fail
    bad_cocycle = dict(cocycle)
    bad_cocycle[2] = poly_add(cocycle[2], poly_monomial(3, 1))
    _expect_value_error(
        lambda: decompose_habiro_weight_one_cocycle(bad_cocycle),
        "Planted odd-degree leg-2 cocycle violation must fail twisted commutation",
    )

    # Cell 4: Everywhere-unramified (v == 0) cocycle splits completely (Deligne-Soule Spec Z vanishing)
    unram_cocycle = {
        m: poly_sub(poly_mul(raw_g, q_int(m)), q_frob(m, raw_g))
        for m in (1, 2, 3, 4, 5, 6)
    }
    dec_unram = decompose_habiro_weight_one_cocycle(unram_cocycle)
    _require(
        all(v == 0 for v in dec_unram["valuation"].values()) and dec_unram["gauge_g0_zero"] == expected_g_norm,
        "Unramified cocycle must have identically zero Kummer class and exact splitting gauge",
    )

    # Cell 5: Missing-prime Pochhammer square idempotent E_p(q)^2 = ((q; q)_{p-1})^2 mod (q; q)_p
    for p in (3, 5, 7):
        mp = certify_missing_prime_pochhammer_idempotent(prime_p=p, frob_legs=[1, 2, 3, 4, 5, 6, 7])
        for m in (1, 2, 3, 4, 5, 6, 7):
            if m % p != 0:
                _require(mp["leg_invariance"][m] is True, f"Coprime leg m={m} must preserve E_{p}^2 mod (q;q)_{p}")
            else:
                _require(mp["leg_invariance"][m] is False, f"Multiple leg m={m} must kill E_{p}^2 invariance at zeta_{p}")
    _expect_value_error(
        lambda: certify_missing_prime_pochhammer_idempotent(prime_p=6, frob_legs=[2, 3]),
        "Composite modulus p=6 must be rejected by missing-prime Pochhammer check",
    )

    # Cell 6: CM elliptic curve y^2 = x^3 - x at p = 5: non-Z[i]-equivariant lift vs Gaussian sum-of-squares wall
    cm_res = certify_cm_p5_habiro_lift_and_gaussian_obstruction(
        m11={2: Fraction(-1)},
        m12={0: Fraction(-1), 3: Fraction(-1)},
        m21={0: Fraction(1), 1: Fraction(1)},
        m22={0: Fraction(-1)},
    )
    _require(
        cm_res["det_equals_qInt_5"] is True
        and cm_res["trace_at_one"] == Fraction(-2)
        and cm_res["det_at_one"] == Fraction(5),
        f"CM p=5 Habiro lift check failed: {cm_res}",
    )
    _expect_value_error(
        lambda: certify_cm_p5_habiro_lift_and_gaussian_obstruction(
            m11={2: Fraction(-1)},
            m12={0: Fraction(-1), 3: Fraction(-1)},
            m21={0: Fraction(1), 1: Fraction(1)},
            m22={0: Fraction(-1)},
            gaussian_pair=({0: Fraction(-1)}, {0: Fraction(1), 1: Fraction(1)}),
        ),
        "Planted Gaussian sum-of-squares pair must fail u^2 + v^2 == [5]_q",
    )

    # Cell 7: 2x2 centralizer discriminant rigidity (CM commuting pair passes; non-CM X_0(11) obstructed; non-commuting fails)
    # CM pair in Z[i]: A = [[-1, -2], [2, -1]] (p=5, Delta=-16? Wait: (-2)^2 - 20 = -16; use p=2: [[1, -1], [1, 1]], Delta = 4 - 8 = -4,
    # and B = [[-1, -2], [2, -1]], Delta = 4 - 20 = -16 = 2^2 * (-4)!)
    rig = certify_gl2_habiro_specialization_rigidity(
        mat_a=((1, -1), (1, 1)),
        mat_b=((-1, -2), (2, -1)),
    )
    _require(rig["disc_a"] == Fraction(-4) and rig["disc_b"] == Fraction(-16) and rig["beta"] == Fraction(2),
             f"CM centralizer rigidity check failed: {rig}")
    # Non-CM elliptic curve X_0(11): p = 2 (a_2 = -2, Delta_2 = -4) vs l = 3 (a_3 = -1, Delta_3 = -11), ratio 11/4 not square!
    obs_x011 = certify_non_cm_gl2_obstruction(trace_p=-2, prime_p=2, trace_l=-1, prime_l=3)
    _require(obs_x011["disc_ratio"] == Fraction(11, 4) and obs_x011["strict_q1_habiro_obstructed"] is True,
             f"X_0(11) non-CM obstruction check failed: {obs_x011}")
    # Planted CM ratio (16/4 = 4 = 2^2) MUST fail the non-CM obstruction check!
    _expect_value_error(
        lambda: certify_non_cm_gl2_obstruction(trace_p=2, prime_p=2, trace_l=-2, prime_l=5),
        "Planted CM Frobenius pair with square discriminant ratio must be rejected as non-obstructed",
    )

    # Cell 8: Split-radical Habiro determinant Wiener l^1 ceiling <= 2*a*b and exact q=1 derivative + planted M1 == M2 refusal
    for m1, m2, a, b in ((2, 3, 1, 8), (6, 5, 3, 125), (30, 7, 1, 2400)):
        sr = certify_split_radical_habiro_det(m1=m1, m2=m2, a=a, b=b)
        _require(sr["l1_norm"] <= 2 * a * b and sr["l1_norm"] > 0, f"Split-radical l^1 bound failed: {sr}")
    _expect_value_error(
        lambda: certify_split_radical_habiro_det(m1=6, m2=6, a=1, b=8),
        "Planted equal-leg M1 == M2 degenerate determinant must be rejected",
    )

    print(
        "habiro motivic rigidity: 8/8 cells PASS (H^0(r)=Q(q-1)^r, complete H^1 degree-descent + Spec Z vanishing, "
        "missing-prime (q;q)_{p-1}^2 idempotent, CM p=5 lift vs Z[i] wall, GL2 q=1 centralizer X_0(11) no-go, "
        "split-radical Wiener l^1 <= 2ab)"
    )
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
