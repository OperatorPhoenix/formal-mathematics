r"""6-cell planted-adversary -B -O gate for the Brandt isotropic-Jordan, adjugate congruence, QUE crest & Wall W16b engine.

Mirrors ``AtlasTheory.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine``.
"""

from __future__ import annotations

from fractions import Fraction
import sys

from formal_mathematics.brandt_isotropic_jordan_congruence import (
    certify_brandt_eigenform_and_parity,
    certify_crest_ipr_and_arakelov_defect,
    certify_gross_waldspurger_cm_loops,
    certify_kronecker_wall_w16b,
    certify_mod_q_isotropic_jordan_flag,
    certify_sym_m_khatri_rao_separation,
    certify_weighted_adjugate_trace_divisibility,
    _mat_shift_int,
)


def _expect_fail(label: str, fn) -> None:
    try:
        fn()
    except ValueError:
        return
    raise RuntimeError(f"Planted adversary unexpectedly passed in {label}")


def _cell1_brandt_lattice_and_parity() -> dict:
    # 389a (rank 2, h = 33, exact ||v||_w^2 = 40, pure even Frobenius parity: v(Frob j) = +v(j))
    c389 = certify_brandt_eigenform_and_parity(389, -2, -2, expected_norm_sq=40)
    if c389["h"] != 33 or c389["parity_even_norm"] != 40 or c389["parity_odd_norm"] != 0:
        raise RuntimeError(f"Unexpected 389a parity split: {c389['parity_even_norm']}, {c389['parity_odd_norm']}")

    # 37a (rank 1, h = 3, exact ||v||_w^2 = 2, pure odd Frobenius parity: v(Frob j) = -v(j))
    c37 = certify_brandt_eigenform_and_parity(37, -2, -3, expected_norm_sq=2)
    if c37["h"] != 3 or c37["parity_even_norm"] != 0 or c37["parity_odd_norm"] != 2:
        raise RuntimeError(f"Unexpected 37a parity split: {c37['parity_even_norm']}, {c37['parity_odd_norm']}")

    # 11a (rank 0, h = 2, exact ||v||_w^2 = 5)
    c11 = certify_brandt_eigenform_and_parity(11, -2, -1, expected_norm_sq=5)
    if c11["h"] != 2:
        raise RuntimeError(f"Unexpected h for p=11: {c11['h']}")

    # Planted adversary: wrong expected congruence norm must fail loudly
    _expect_fail(
        "cell1_wrong_norm",
        lambda: certify_brandt_eigenform_and_parity(389, -2, -2, expected_norm_sq=41),
    )
    return {"c389": c389, "c37": c37, "c11": c11}


def _cell2_mod_q_isotropic_jordan_flag(c389: dict, c11: dict) -> None:
    # 389a at congruence prime q = 5 (5 | 40) on B3_T (a3 = -2 != 4 mod 5 avoids Eisenstein collision):
    # isotropic flag + exact size-2 Jordan block!
    j5 = certify_mod_q_isotropic_jordan_flag(c389["B3_T"], c389["w"], -2, c389["v"], 5)
    if not (j5["is_isotropic"] and j5["dim_ker1"] == 1 and j5["dim_ker2"] == 2 and j5["Mu_nonzero"]):
        raise RuntimeError(f"Unexpected 389a mod-5 B3 Jordan flag: {j5}")

    # 389a at non-dividing control prime q = 7 (7 \nmid 40): non-isotropic, semisimple!
    j7 = certify_mod_q_isotropic_jordan_flag(c389["B3_T"], c389["w"], -2, c389["v"], 7)
    if not ((not j7["is_isotropic"]) and j7["dim_ker1"] == 1 and j7["dim_ker2"] == 1):
        raise RuntimeError(f"Unexpected 389a mod-7 B3 semisimple control: {j7}")

    # 11a at Eisenstein congruence prime q = 5 (5 | 5): isotropic + size-2 Jordan block!
    j11_5 = certify_mod_q_isotropic_jordan_flag(c11["B2_T"], c11["w"], -2, c11["v"], 5)
    if not (j11_5["is_isotropic"] and j11_5["dim_ker1"] == 1 and j11_5["dim_ker2"] == 2):
        raise RuntimeError(f"Unexpected 11a mod-5 Jordan flag: {j11_5}")

    # Planted adversary: break W-self-adjointness of B2_T -> must fail loudly
    bad_B = [list(row) for row in c389["B2_T"]]
    bad_B[0][1] += 1
    _expect_fail(
        "cell2_broken_symmetry",
        lambda: certify_mod_q_isotropic_jordan_flag(bad_B, c389["w"], -2, c389["v"], 5),
    )


def _cell3_weighted_adjugate_trace_divisibility(c37: dict, c11: dict) -> None:
    # Exact weighted Brandt pencil at p = 37 (h = 3)
    M37 = _mat_shift_int(c37["B2_T"], -2)
    res37 = certify_weighted_adjugate_trace_divisibility(M37, c37["w"], c37["v"])
    if res37["norm_sq"] != 2:
        raise RuntimeError(f"Unexpected p=37 adjugate norm_sq: {res37}")

    # Exact weighted Brandt pencil at p = 11 (h = 2)
    M11 = _mat_shift_int(c11["B2_T"], -2)
    res11 = certify_weighted_adjugate_trace_divisibility(M11, c11["w"], c11["v"])
    if res11["norm_sq"] != 5:
        raise RuntimeError(f"Unexpected p=11 adjugate norm_sq: {res11}")

    # Unweighted symmetric 4x4 integer matrix with primitive kernel vector v = [1, -2, 1, 0]
    # M = I_4 * 6 - v v^T gives kernel v and symmetric integer entries
    v_sym = [1, -2, 1, 0]
    M_sym = [[(6 if i == j else 0) - v_sym[i] * v_sym[j] for j in range(4)] for i in range(4)]
    res_sym = certify_weighted_adjugate_trace_divisibility(M_sym, [1, 1, 1, 1], v_sym)
    if not (res_sym["unweighted_exact"] and res_sym["norm_sq"] == 6 and res_sym["tr_adj"] % 6 == 0):
        raise RuntimeError(f"Unexpected unweighted adjugate result: {res_sym}")

    # Planted adversary: non-primitive scaled vector 2 * v must fail loudly
    _expect_fail(
        "cell3_non_primitive_v",
        lambda: certify_weighted_adjugate_trace_divisibility(M_sym, [1, 1, 1, 1], [2 * x for x in v_sym]),
    )


def _cell4_crest_ipr_and_arakelov_defect(c389: dict) -> None:
    # 389a eigenvector
    r389 = certify_crest_ipr_and_arakelov_defect(c389["v"])
    if not (Fraction(1) <= r389["h_ipr"] <= r389["crest_sq"] <= Fraction(33)):
        raise RuntimeError(f"389a crest sandwich failed: {r389}")

    # Flat constant vector -> exact lower equality h * IPR = crest^2 = 1 and Arakelov defect = 0
    r_flat = certify_crest_ipr_and_arakelov_defect([3, -3, 3, -3, 3])
    if r_flat["h_ipr"] != Fraction(1) or r_flat["crest_sq"] != Fraction(1) or r_flat["arakelov_err"] is None:
        raise RuntimeError(f"Flat equality check failed: {r_flat}")

    # Nonzero spiked vector -> exact Arakelov-Tropical defect identity
    r_spike_nz = certify_crest_ipr_and_arakelov_defect([10, 1, -1, 1, -1])
    if r_spike_nz["arakelov_err"] is None or r_spike_nz["arakelov_err"] >= 1e-12:
        raise RuntimeError(f"Arakelov defect check failed: {r_spike_nz}")

    # Pure unit spike -> exact upper equality h * IPR = crest^2 = h
    r_unit = certify_crest_ipr_and_arakelov_defect([1, 0, 0, 0])
    if r_unit["h_ipr"] != Fraction(4) or r_unit["crest_sq"] != Fraction(4):
        raise RuntimeError(f"Unit spike upper equality failed: {r_unit}")

    # Planted adversary: zero vector must fail loudly
    _expect_fail("cell4_zero_vector", lambda: certify_crest_ipr_and_arakelov_defect([0, 0, 0]))


def _cell5_kronecker_wall_w16b() -> None:
    # G1 = K_4 (h1 = 4, d1 = 3), G2 = K_{3,3} (h2 = 6, d2 = 3)
    G1 = [[0 if i == j else 1 for j in range(4)] for i in range(4)]
    G2 = [[1 if (i < 3) != (j < 3) else 0 for j in range(6)] for i in range(6)]
    v1 = [1, -1, 0, 0]  # eigenvalue -1
    v2 = [1, 1, 1, -1, -1, -1]  # eigenvalue -3
    res = certify_kronecker_wall_w16b(G1, G2, v1, -1, v2, -3, d1=3, d2=3, u2=v2, mu2=-3)
    if not (res["h_prod"] == 24 and res["norm_prod"] == 12 and res["lam_leak"] == -9 and res["breaks_ramanujan"]):
        raise RuntimeError(f"Unexpected Kronecker W16b result: {res}")

    # Planted adversary: non-breaching eigenvector u2 = [1, -1, 0, 0, 0, 0] (mu2 = 0) must fail breach check
    _expect_fail(
        "cell5_no_ramanujan_breach",
        lambda: certify_kronecker_wall_w16b(G1, G2, v1, -1, v2, -3, d1=3, d2=3, u2=[1, -1, 0, 0, 0, 0], mu2=0),
    )


def _cell6_sym_m_khatri_rao_and_cm_loops(c389: dict, c11: dict) -> None:
    # Overcomplete dictionary k = 6 > d = 4 with exact pairwise squared coherence max_coh_sq = 1/4 (mu = 1/2):
    # fails at m = 1, 2 ((k-1)^2 * (1/4)^m >= 1), certifies cleanly at m = 3 (25/64 < 1) and m = 5 (25/1024 < 1)!
    cols = [
        [1, 1, 0, 0],
        [1, -1, 0, 0],
        [0, 0, 1, 1],
        [0, 0, 1, -1],
        [1, 0, 1, 0],
        [0, 1, 0, 1],
    ]
    r_m3 = certify_sym_m_khatri_rao_separation(cols, m=3)
    if not (r_m3["max_coh_sq"] == Fraction(1, 4) and r_m3["gershgorin_sq"] == Fraction(25, 64)):
        raise RuntimeError(f"Unexpected Sym^3 Khatri-Rao separation: {r_m3}")
    r_m5 = certify_sym_m_khatri_rao_separation(cols, m=5)
    if not (r_m5["max_coh_sq"] == Fraction(1, 4) and r_m5["gershgorin_sq"] == Fraction(25, 1024)):
        raise RuntimeError(f"Unexpected Sym^5 Khatri-Rao separation: {r_m5}")

    # Planted adversary: m = 2 must fail Welch-Gershgorin certification on this overcomplete dictionary
    _expect_fail("cell6_sym2_insufficient", lambda: certify_sym_m_khatri_rao_separation(cols, m=2))

    # Wall W17a Gross-Waldspurger CM short-cycle loop pinning:
    # 389a (rank 2, L(E,1)=0) vanishes on ALL four short CM loops (D = -3, -4, -7/-8, -11/-12)
    cm389 = certify_gross_waldspurger_cm_loops(
        c389["B2_T"], c389["B3_T"], c389["w"], c389["js"], 389, c389["v"]
    )
    if cm389["any_short_cycle_nonzero"]:
        raise RuntimeError(f"Expected 389a (rank 2) to vanish on all short CM loops: {cm389}")

    # 11a (rank 0, L(E,1) != 0) has nonzero short-cycle CM loop pairing
    cm11 = certify_gross_waldspurger_cm_loops(
        c11["B2_T"], c11["B3_T"], c11["w"], c11["js"], 11, c11["v"]
    )
    if not cm11["any_short_cycle_nonzero"]:
        raise RuntimeError(f"Expected 11a (rank 0) to hit nonzero short CM loop: {cm11}")


def main() -> bool:
    c = _cell1_brandt_lattice_and_parity()
    _cell2_mod_q_isotropic_jordan_flag(c["c389"], c["c11"])
    _cell3_weighted_adjugate_trace_divisibility(c["c37"], c["c11"])
    _cell4_crest_ipr_and_arakelov_defect(c["c389"])
    _cell5_kronecker_wall_w16b()
    _cell6_sym_m_khatri_rao_and_cm_loops(c["c389"], c["c11"])
    print("PASS: brandt-isotropic-jordan-congruence-check (6/6 planted-adversary cells green)")
    return True


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
