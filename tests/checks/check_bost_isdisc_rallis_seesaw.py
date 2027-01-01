r"""8-cell planted-adversary verification gate for Layer 9B: Bost supercritical IsDisc algebraicity engine, Rallis seesaw definite-theta duality & Wagner q-factorial prime threshold."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

from formal_mathematics.bost_isdisc_rallis_seesaw import (
    certify_bost_supercritical_isdisc_algebraicity,
    certify_rallis_seesaw_and_divisibility_floor,
    certify_wagner_qfactorial_prime_threshold,
    explicit_bost_surface_algebraicity_degree,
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
    # Cell 1: Bost supercritical IsDisc N-independent evaluated-rank ceiling & explicit surface algebraicity
    d_explicit = explicit_bost_surface_algebraicity_degree(
        c1=Fraction(1), c0=Fraction(1, 2), gamma=Fraction(1)
    )
    _require(d_explicit == 4, f"Expected explicit Bost surface degree D=4, got {d_explicit}")
    ranks_30 = [1 if i in (0, 1, 2, 3, 4, 5, 6, 7, 8) else 0 for i in range(31)]
    degs_30 = [Fraction(ranks_30[i]) * (Fraction(3) - Fraction(i)) for i in range(31)]
    bost_alg = certify_bost_supercritical_isdisc_algebraicity(
        max_order_n=30,
        degree_d=d_explicit,
        jet_ranks=ranks_30,
        step_degrees=degs_30,
        mu0=Fraction(3),
        mu_min=Fraction(-3, 2),
        gamma=Fraction(1),
        c1=Fraction(1),
        c0=Fraction(1, 2),
    )
    _require(
        bost_alg["evaluated_rank_R"] == 9
        and bost_alg["n_independent_rank_ceiling"] == Fraction(10)
        and bost_alg["surface_bundle_rank"] == 25
        and bost_alg["algebraic_kernel_rank_floor"] == 16,
        f"Bost supercritical algebraicity certificate mismatch: {bost_alg}",
    )

    # Cell 2: Planted subcritical capacity gamma <= 0 must be rejected
    _expect_value_error(
        lambda: certify_bost_supercritical_isdisc_algebraicity(
            max_order_n=2,
            degree_d=4,
            jet_ranks=[1, 1, 0],
            step_degrees=[Fraction(1), Fraction(1), Fraction(0)],
            mu0=Fraction(2),
            mu_min=Fraction(0),
            gamma=Fraction(0),
            c1=Fraction(1),
            c0=Fraction(1),
        ),
        "Zero/subcritical capacity gamma=0 must be rejected by supercritical algebraicity gate",
    )

    # Cell 3: Planted under-degree D = 1 failing quadratic domination 2*(c1*D + c0) < gamma*D*(D + 2)
    _expect_value_error(
        lambda: certify_bost_supercritical_isdisc_algebraicity(
            max_order_n=2,
            degree_d=1,
            jet_ranks=[1, 0, 0],
            step_degrees=[Fraction(2), Fraction(0), Fraction(0)],
            mu0=Fraction(2),
            mu_min=Fraction(-2),
            gamma=Fraction(1),
            c1=Fraction(4),
            c0=Fraction(1),
        ),
        "Under-threshold degree D=1 (2*(4+1)=10 >= 1*1*3=3) must be rejected",
    )

    # Cell 4: Rallis seesaw split-theta bilinear duality & p^E <= B archimedean divisibility floor
    k1 = [
        [9, 0, -18, 27],
        [9, 27, 9, 0],
        [9, 0, 9, -27],
    ]
    f1 = [1, 2, 0]
    k2 = [
        [2, -1, 3, 1],
        [-1, 4, 0, 2],
    ]
    f2 = [3, -2]
    g_vec = [1, -1, 5, 2]
    seesaw_cert = certify_rallis_seesaw_and_divisibility_floor(
        k1_matrix=k1,
        k2_matrix=k2,
        f1_vec=f1,
        f2_vec=f2,
        g_vec=g_vec,
        prime_p=3,
        divisibility_exp_e=3,
        archimedean_cap_b=60,
    )
    _require(
        seesaw_cert["theta1_lift"] == [27, 54, 0, 27]
        and seesaw_cert["diagonal_l2_norm_sq"] == 27 * 27 + 54 * 54 + 27 * 27
        and seesaw_cert["prime_power_floor"] == 27,
        f"Rallis seesaw certificate mismatch: {seesaw_cert}",
    )

    # Cell 5: Planted zero theta lift (violating seesaw non-vanishing) must be rejected
    _expect_value_error(
        lambda: certify_rallis_seesaw_and_divisibility_floor(
            k1_matrix=[[3, -3], [3, -3]],
            k2_matrix=[[1, 1]],
            f1_vec=[1, -1],
            f2_vec=[1],
            g_vec=[1, 1],
            prime_p=3,
            divisibility_exp_e=2,
            archimedean_cap_b=10,
        ),
        "Identically zero theta lift (seesaw self-pairing = 0) must be rejected",
    )

    # Cell 6: Planted impossible archimedean cap B < p^E on nonzero lift
    _expect_value_error(
        lambda: certify_rallis_seesaw_and_divisibility_floor(
            k1_matrix=k1,
            k2_matrix=k2,
            f1_vec=f1,
            f2_vec=f2,
            g_vec=g_vec,
            prime_p=3,
            divisibility_exp_e=3,
            archimedean_cap_b=20,
        ),
        "Archimedean cap B=20 < p^E=27 on nonzero divisible theta lift must be rejected",
    )

    # Cell 7: Wagner q-factorial [d]_q! prime-inversion threshold across d = 1 (curves), d = 2 (surfaces), d = 5
    primes = [2, 3, 5, 7, 11]
    c_d1 = certify_wagner_qfactorial_prime_threshold(1, primes)
    c_d2 = certify_wagner_qfactorial_prime_threshold(2, primes)
    c_d5 = certify_wagner_qfactorial_prime_threshold(5, primes)
    _require(
        c_d1["inverted_primes"] == []
        and c_d2["inverted_primes"] == [2]
        and c_d5["inverted_primes"] == [2, 3, 5]
        and c_d5["uninverted_primes"] == [7, 11],
        f"Wagner q-factorial prime threshold mismatch: d1={c_d1}, d2={c_d2}, d5={c_d5}",
    )

    # Cell 8: Planted composite modulus in prime-inversion test list must be rejected
    _expect_value_error(
        lambda: certify_wagner_qfactorial_prime_threshold(3, [2, 3, 4]),
        "Composite modulus 4 in prime-inversion threshold test must be rejected",
    )

    print("PASS: all 8 Bost supercritical IsDisc algebraicity / Rallis seesaw / Wagner q-factorial cells verified")
    return True


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
