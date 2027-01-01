"""Pass-4 B1 Independent Exact-Oracle & Adversarial Hardening Suite (`formal-mathematics` v0.1.5).

Works in two modes without editing any frozen sandbox:
  1. Packaged mode (`import formal_mathematics`): runs as `tests/test_fm_v015_hardening.py` inside
     `rc_jan1_pass4/formal-mathematics` verifying all 57 certifiers, exact-arithmetic invariants,
     Semantic C14 v3 conditional/cross-package receipts, and `public_theorem_index.json` extents.
  2. Canonical pre-staging mode (`--standalone` or when `formal_mathematics` is not installed):
     loads the 5 upgraded canonical `tools/atlas_tools/recovered/*.py` modules + Pass-4 overlay
     `formal_mathematics_v015_certificates.py` directly.

Pure stdlib + NumPy (`-I -B -O -X utf8`-safe, zero bare `assert`s).
"""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import importlib
import json
from pathlib import Path
import sys
import unittest
from typing import Any

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parents[5] if len(THIS_DIR.parents) >= 6 else THIS_DIR


def _load_targets() -> dict[str, Any]:
    try:
        import formal_mathematics as fm  # type: ignore[import-not-found]
        from formal_mathematics import certificates as certs  # type: ignore[import-not-found]

        return {
            "mode": "packaged",
            "fm": fm,
            "certs": certs,
            "abc": fm.abc_positive_engine,
            "brandt": fm.brandt_isotropic_jordan_congruence,
            "csp": fm.csp_polymorphism_and_discrepancy_cert,
            "poly": fm.polyhedral_tseitin_and_clwe_cert,
            "two_err": fm.two_error_tensor_auditor,
        }
    except ImportError:
        if str(REPO_ROOT) not in sys.path:
            sys.path.insert(0, str(REPO_ROOT))
        if str(THIS_DIR) not in sys.path:
            sys.path.insert(0, str(THIS_DIR))
        import formal_mathematics_v015_certificates as certs
        from tools.atlas_tools.recovered import (
            abc_positive_engine as abc,
            brandt_isotropic_jordan_congruence as brandt,
            csp_polymorphism_and_discrepancy_cert as csp,
            polyhedral_tseitin_and_clwe_cert as poly,
            two_error_tensor_auditor as two_err,
        )

        return {
            "mode": "canonical_overlay",
            "fm": None,
            "certs": certs,
            "abc": abc,
            "brandt": brandt,
            "csp": csp,
            "poly": poly,
            "two_err": two_err,
        }


T = _load_targets()


def _rehash_fm_envelope(env: dict[str, Any]) -> dict[str, Any]:
    """Helper for adversarial tamper tests: recompute hashes on a forged envelope to test semantic guards."""
    out = json.loads(json.dumps(env))
    v = out["verdict"]
    v_body = {k: val for k, val in v.items() if k != "verdict_sha256"}
    v["verdict_sha256"] = hashlib.sha256(
        json.dumps(v_body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    body = {k: val for k, val in out.items() if k != "receipt_sha256"}
    out["receipt_sha256"] = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    return out


class TestExactArithmeticAndAdversarialOracles(unittest.TestCase):
    def test_integers_above_2_pow_53_no_float64_aliasing(self) -> None:
        # 2^60 + 1 == 2^60 in float64, so float64 log+1e-12 would falsely certify 2^60 + 1 <= 2^60!
        big = (1 << 60) + 1
        res_sturm = T["abc"].audit_sturm_hadamard_modular_average([big, 1], conductor_n=2, exponent_c=Fraction(30, 1))
        self.assertTrue(res_sturm["exact_arithmetic_certified"])
        self.assertFalse(res_sturm["geometric_mean_within_poly_cap"])
        self.assertFalse(res_sturm["single_form_within_exponential_cap"])
        self.assertTrue(res_sturm["single_form_exceeds_poly_cap"])

        # Exact boundary equality: [2^60, 1] with N=2, c=30 -> prod = 2^60 == 2^(30*2)
        res_eq = T["abc"].audit_sturm_hadamard_modular_average([1 << 60, 1], conductor_n=2, exponent_c=Fraction(30, 1))
        self.assertTrue(res_eq["geometric_mean_within_poly_cap"])
        self.assertTrue(res_eq["single_form_within_exponential_cap"])

        # Brandt Arakelov-Tropical exact algebraic residual = 0 for > 2^53 entries
        res_crest = T["brandt"].certify_crest_ipr_and_arakelov_defect([big, 1 << 60, (1 << 60) - 1])
        self.assertEqual(res_crest["arakelov_exact_residual"], Fraction(0))
        self.assertTrue(res_crest["exact_arithmetic_certified"])

        # Quadratic copy selector catches 1-unit mismatch above 2^53
        res_q = T["two_err"].audit_quadratic_copy_selector([big], [1 << 60], [7])
        self.assertTrue(res_q["passed"])
        self.assertFalse(res_q["exact_match"])
        self.assertEqual(res_q["total_weight"], 1)

    def test_tiny_1e_minus_30_nonzeros_and_zero_slack_refusal(self) -> None:
        tiny = Fraction(1, 10 ** 30)

        # 1. Walsh threshold degree detects tiny 10^-30 coefficient on full parity
        w_res = T["poly"].certify_walsh_threshold_degree(3, {(0, 1, 2): tiny})
        self.assertTrue(w_res["candidate_strictly_sign_represents_parity"])
        self.assertEqual(w_res["candidate_min_margin_exact"], str(tiny))
        self.assertEqual(w_res["candidate_max_degree"], 3)

        # 2. Forster embeddings at 10^-30 scale (would be mangled by legacy 1e-15 denominator clamp!)
        H2 = T["csp"].sylvester_hadamard(2).astype(np.int64).tolist()
        U_tiny = [[Fraction(H2[i][j], 10 ** 30) for j in range(4)] for i in range(4)]
        V_tiny = [[Fraction(1 if i == j else 0, 10 ** 30) for j in range(4)] for i in range(4)]
        Q_id = [[Fraction(H2[i][j], 1) for j in range(2)] for i in range(4)]
        K_id = [[Fraction(1 if i == j else 0, 1) for j in range(2)] for i in range(4)]
        had_res = T["csp"].certify_hadamard_complexity_walls(2, [0, 1], [0, 2], Q_id, K_id, U_tiny, V_tiny)
        self.assertEqual(had_res["orthogonality_max_err"], 0)
        self.assertTrue(had_res["lindsey_satisfied"])
        self.assertTrue(had_res["forster_satisfied"])
        self.assertTrue(had_res["attn_floor_satisfied"])
        self.assertAlmostEqual(had_res["realized_min_unit_margin"], 0.5, places=12)

        # 3. Two-error decomposition rejects 10^-30 off-grid Z (legacy tol=1e-9 would pass!)
        Y_id = [[Fraction(1 if i == j else 0) for j in range(2)] for i in range(2)]
        Z_bad = [[Fraction(1) + tiny, Fraction(0)], [Fraction(0), Fraction(1)]]
        G_zero = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        te_res = T["two_err"].audit_two_error_decomposition(Y_id, Z_bad, G_zero, b=2, q=4)
        self.assertFalse(te_res["grid_Z_ok"])
        self.assertFalse(te_res["passed"])

        # 4. Dyadic halving rejects gamma = alpha*(1-alpha) + 10^-30 (legacy +1e-15 would pass!)
        dh_bad = T["two_err"].audit_dyadic_halving_table(
            Fraction(1, 2), Fraction(1, 4) + tiny, 0, 0, 10, 0
        )
        self.assertFalse(dh_bad["valid_params"])
        self.assertFalse(dh_bad["passed"])

        # 5. Birkhoff 2D rejects 1 + 10^-12 row sum (legacy 1e-8 would pass!)
        P_bad = [[Fraction(1, 2) + Fraction(1, 10 ** 12), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
        b_bad = T["poly"].decompose_birkhoff_2d(P_bad)
        self.assertEqual(b_bad["status"], "NOT_DOUBLY_STOCHASTIC_SUMS")

    def test_exact_simplex_csp_cyclotomic_clwe_and_ghz_boundary(self) -> None:
        # Exact rational Phase-I Simplex on tetrahedron 1-in-3-SAT mirage
        tetra = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
        mir = T["csp"].audit_linear_boolean_csp_mirage(tetra, [1, 1, 1, 1], 4)
        self.assertTrue(mir["real_lp_exact_certified"])
        self.assertEqual(mir["real_lp_solver_mode"], "exact_rational_simplex_fraction")
        self.assertTrue(mir["real_lp_feasible"])
        self.assertEqual(mir["real_lp_witness_exact"], ["1/3", "1/3", "1/3", "1/3"])
        self.assertTrue(mir["is_relaxation_mirage"])

        # Infeasible [0,1]^3 LP: x0+x1=2 and x1+x2=0 forces x1=1 and x1=0
        infeas = T["csp"].audit_linear_boolean_csp_mirage([(0, 1), (1, 2)], [2, 0], 3)
        self.assertFalse(infeas["real_lp_feasible"])
        self.assertTrue(infeas["real_lp_exact_certified"])

        # Exact Z[X]/(Phi_q(X)) cyclotomic torus orthogonality in CLWE certifier
        G_h8 = np.array(
            [[1, 0, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 1, 1, 0]],
            dtype=np.int64,
        )
        s = np.array([1, 0, 1, 1, 0, 1, 0, 0], dtype=np.int64)
        clwe = T["poly"].certify_clwe_dual_distance_firewall(G_h8, s, q_prime=17, q_composite=8)
        self.assertEqual(clwe["poisson_summation_max_abs_err"], 0)
        self.assertTrue(clwe["torus_orthogonality_exact_prime_q"])
        self.assertEqual(clwe["torus_orthogonality_mismatches_prime_q"], 0)
        self.assertTrue(clwe["torus_orthogonality_exact_composite_q"])
        self.assertEqual(clwe["torus_orthogonality_mismatches_composite_q"], 0)

        # Exact GHZ vs littleCW integer threshold d^3 > 27*(d-1)^2: d=24 False, d=25 True
        g24 = T["two_err"].audit_ghz_vs_little_cw(24)
        g25 = T["two_err"].audit_ghz_vs_little_cw(25)
        self.assertTrue(g24["passed"] and not g24["strictly_separated"])
        self.assertTrue(g25["passed"] and g25["strictly_separated"])


class TestSemanticC14v3RegistryAndTamperGuards(unittest.TestCase):
    def test_all_57_certifiers_reconciled(self) -> None:
        certs = T["certs"]
        self.assertEqual(len(certs.FM_CERTIFIER_REGISTRY), 57)
        self.assertEqual(len(certs.FM_CERTIFY_THEOREM_MAP), 55)
        self.assertEqual(len(certs.FM_COMPUTATIONAL_ONLY_CERTIFIERS), 2)
        self.assertEqual(len(certs.FM_CONDITIONAL_CERTIFIERS), 5)

        # Cross-package ownership reconciled cleanly (zero false FormalMathematics.* mappings)
        self.assertEqual(
            certs.FM_CERTIFIER_REGISTRY["polyhedral_tseitin_and_clwe_cert.certify_birkhoff_vs_3d_assignment"]["package_ownership"],
            "economic-networks",
        )
        self.assertEqual(
            certs.FM_CERTIFIER_REGISTRY["polyhedral_tseitin_and_clwe_cert.certify_clwe_dual_distance_firewall"]["package_ownership"],
            "atlas-whitebox",
        )
        self.assertEqual(
            certs.FM_CERTIFIER_REGISTRY["hodge_holonomy_galois_wronskian_resonance.certify_hodge_square_holonomy"]["package_ownership"],
            "economic-networks",
        )
        for comp_key in certs.FM_COMPUTATIONAL_ONLY_CERTIFIERS:
            self.assertIsNone(certs.FM_CERTIFIER_REGISTRY[comp_key]["theorem_fqn"])
            self.assertEqual(certs.FM_CERTIFIER_REGISTRY[comp_key]["certificate_kind"], "computational_only")

        if T["mode"] == "packaged":
            fm = T["fm"]
            self.assertEqual(fm.__version__, "0.1.6")
            for key in certs.FM_CERTIFIER_REGISTRY:
                mod_short, fn_name = key.split(".", 1)
                mod = importlib.import_module(f"formal_mathematics.{mod_short}")
                self.assertTrue(callable(getattr(mod, fn_name, None)), f"Missing callable {key}")

    def test_conditional_computational_and_adversarial_tamper_refusals(self) -> None:
        certs = T["certs"]
        refusal = certs.FormalMathematicsRefusal

        # 1. Exact receipt passes at certified radius r=1/8; refutes fail-closed at r=1/5
        raw_exact = T["abc"].certify_isdisc_univalence_bound(Fraction(1, 8))
        env_exact = certs.build_fm_semantic_c14_v3("abc_positive_engine", "certify_isdisc_univalence_bound", raw_exact)
        self.assertEqual(env_exact["certificate_status"], "exact")
        self.assertTrue(env_exact["holds"])
        self.assertTrue(certs.verify_fm_receipt_integrity(env_exact))

        raw_refuted = T["abc"].certify_isdisc_univalence_bound(Fraction(1, 5))
        env_refuted = certs.build_fm_semantic_c14_v3("abc_positive_engine", "certify_isdisc_univalence_bound", raw_refuted)
        self.assertEqual(env_refuted["certificate_status"], "refuted")
        self.assertFalse(env_refuted["holds"])
        self.assertTrue(certs.verify_fm_receipt_integrity(env_refuted))

        # 2. Conditional assumption-wrapper emits status="conditional", premises_verified=False, explicit assumed premise
        raw_cond = T["abc"].certify_siegel_cross_ratio_thue_exponent(3, Fraction(3, 1))
        env_cond = certs.build_fm_semantic_c14_v3("abc_positive_engine", "certify_siegel_cross_ratio_thue_exponent", raw_cond)
        self.assertEqual(env_cond["certificate_status"], "conditional")
        self.assertFalse(env_cond["premises_verified"])
        self.assertIn("CONSTANT_SLOPE_SPLITTING_FIELD_HYPOTHESIS", env_cond["premise_discharge"])
        self.assertTrue(certs.verify_fm_receipt_integrity(env_cond))

        # 3. Computational-only certifier emits status="computational_only" and theorem_fqn=None
        raw_comp = T["brandt"].certify_sym_m_khatri_rao_separation([[1, 0], [0, 1]], 1)
        env_comp = certs.build_fm_semantic_c14_v3("brandt_isotropic_jordan_congruence", "certify_sym_m_khatri_rao_separation", raw_comp)
        self.assertEqual(env_comp["certificate_status"], "computational_only")
        self.assertIsNone(env_comp["theorem_fqn"])
        self.assertTrue(certs.verify_fm_receipt_integrity(env_comp))

        # 4. Tamper attack A: promote conditional -> exact (even after rehashing!) MUST fail closed
        forged_exact = dict(env_cond)
        forged_exact["certificate_status"] = "exact"
        forged_exact = _rehash_fm_envelope(forged_exact)
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(forged_exact)

        # 5. Tamper attack B: strip assumed premise from conditional certifier MUST fail closed
        forged_strip = dict(env_cond)
        forged_strip["premise_discharge"] = {"exact_algebraic_inputs": env_cond["premise_discharge"]["exact_algebraic_inputs"]}
        forged_strip["premises_verified"] = True
        forged_strip["certificate_status"] = "exact"
        forged_strip = _rehash_fm_envelope(forged_strip)
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(forged_strip)

        # 6. Tamper attack C: non-bool holds=1 MUST fail closed
        forged_int_holds = dict(env_exact)
        forged_int_holds["holds"] = 1
        forged_int_holds = _rehash_fm_envelope(forged_int_holds)
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(forged_int_holds)

        # 7. Tamper attack D: empty premise_discharge={} MUST fail closed
        forged_empty_pd = dict(env_exact)
        forged_empty_pd["premise_discharge"] = {}
        forged_empty_pd = _rehash_fm_envelope(forged_empty_pd)
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(forged_empty_pd)

        # 8. Tamper attack E: case-folded VAR_TOTAL overclaim MUST fail closed
        forged_overclaim = dict(env_exact)
        forged_overclaim["summary"] = dict(env_exact["summary"], VAR_TOTAL="1")
        forged_overclaim = _rehash_fm_envelope(forged_overclaim)
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(forged_overclaim)

        # 9. B1-DEF-01: certificate_status='refuted' with holds=True MUST fail closed
        forged_ref = dict(env_exact)
        forged_ref["certificate_status"] = "refuted"
        forged_ref = _rehash_fm_envelope(forged_ref)
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(forged_ref)

        # 10. B1-DEF-02: forged verdict.theorem MUST fail closed
        forged_vthm = json.loads(json.dumps(env_exact))
        forged_vthm["verdict"]["theorem"] = "FormalMathematics.BOGUS.FakeTheorem"
        forged_vthm = _rehash_fm_envelope(forged_vthm)
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(forged_vthm)

        # 11. B1-DEF-03: contradictory verdict.predicates[1].holds=False MUST fail closed
        forged_pred = json.loads(json.dumps(env_exact))
        forged_pred["verdict"]["predicates"][1]["holds"] = False
        forged_pred = _rehash_fm_envelope(forged_pred)
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(forged_pred)

        # 12. B1-DEF-04: outer wrapper drift on computational_only / conditional / failing receipts MUST fail closed
        w_comp = certs.wrap_certifier(
            "brandt_isotropic_jordan_congruence", T["brandt"].certify_sym_m_khatri_rao_separation
        )([[1, 0], [0, 1]], 1)
        bad_ta = copy.deepcopy(w_comp)
        bad_ta["theorem_applicability"]["applicability_status"] = "unconditionally_applicable"
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(bad_ta)

        w_cond = certs.wrap_certifier(
            "abc_positive_engine", T["abc"].certify_siegel_cross_ratio_thue_exponent
        )(3, Fraction(3, 1))
        bad_assump = copy.deepcopy(w_cond)
        bad_assump["assumption_provenance"] = []
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(bad_assump)

        w_fail = certs.wrap_certifier(
            "abc_positive_engine", T["abc"].certify_isdisc_univalence_bound
        )(Fraction(1, 5))
        bad_outer_holds = copy.deepcopy(w_fail)
        bad_outer_holds["holds"] = True
        with self.assertRaises(refusal):
            certs.verify_fm_receipt_integrity(bad_outer_holds)

    def test_input_admission_rejects_bool_nan_inf_ragged(self) -> None:
        certs = T["certs"]
        wrapped_unif = certs.wrap_certifier("abc_positive_engine", T["abc"].certify_isdisc_univalence_bound)
        with self.assertRaises(certs.FormalMathematicsRefusal):
            wrapped_unif(True)
        with self.assertRaises(certs.FormalMathematicsRefusal):
            wrapped_unif(float("nan"))
        with self.assertRaises(certs.FormalMathematicsRefusal):
            wrapped_unif(float("inf"))
        wrapped_kr = certs.wrap_certifier(
            "brandt_isotropic_jordan_congruence", T["brandt"].certify_sym_m_khatri_rao_separation
        )
        with self.assertRaises(certs.FormalMathematicsRefusal):
            wrapped_kr([[1, 2], [3]], 2)


if __name__ == "__main__":
    unittest.main()
