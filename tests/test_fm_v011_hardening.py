"""Regression tests for `formal-mathematics` v0.1.5 Semantic C14 v3 receipts, 57/57 registry, and B4 admission."""
from __future__ import annotations

from fractions import Fraction
import importlib
import unittest

import formal_mathematics as fm
from formal_mathematics.certificates import (
    FM_CERTIFIER_REGISTRY,
    FM_CERTIFY_THEOREM_MAP,
    FM_COMPUTATIONAL_ONLY_CERTIFIERS,
    FormalMathematicsRefusal,
    verify_fm_receipt_integrity,
)

VALID_FQN_PREFIXES = ("FormalMathematics.", "EconomicNetworks.", "AtlasWhitebox.")


class TestFormalMathematicsV011Hardening(unittest.TestCase):
    def test_version_and_all_57_certify_functions_mapped(self) -> None:
        self.assertEqual(fm.__version__, "0.1.6")
        self.assertEqual(len(FM_CERTIFIER_REGISTRY), 57)
        self.assertEqual(len(FM_CERTIFY_THEOREM_MAP), 55)
        self.assertEqual(len(FM_COMPUTATIONAL_ONLY_CERTIFIERS), 2)
        for key, meta in FM_CERTIFIER_REGISTRY.items():
            mod_short, fn_name = key.split(".", 1)
            mod = importlib.import_module(f"formal_mathematics.{mod_short}")
            self.assertTrue(callable(getattr(mod, fn_name, None)), f"Missing callable {key}")
            fqn = meta["theorem_fqn"]
            if fqn is not None:
                self.assertTrue(fqn.startswith(VALID_FQN_PREFIXES), f"Invalid FQN {fqn}")

    def test_semantic_c14_v3_receipt_and_tamper_rejection(self) -> None:
        res = fm.abc_positive_engine.certify_isdisc_univalence_bound(Fraction(1, 8))
        self.assertIn("semantic_c14_v3", res)
        self.assertIn("theorem_applicability", res)
        self.assertEqual(res["theorem_applicability"]["interpretation_tier"], "algebraic_identity")
        self.assertEqual(res["interpretation_tier"], "algebraic_identity")
        self.assertEqual(res["certificate_status"], "exact")
        self.assertTrue(res["theorem_fqn"].startswith("FormalMathematics."))
        self.assertTrue(verify_fm_receipt_integrity(res))

        # Tamper summary -> must fail verification
        bad = dict(res)
        bad_env = dict(res["semantic_c14_v3"])
        bad_env["summary"] = dict(bad_env["summary"])
        bad_env["summary"]["radius"] = "999"
        bad["semantic_c14_v3"] = bad_env
        with self.assertRaises(FormalMathematicsRefusal):
            verify_fm_receipt_integrity(bad)

        # Sample across 3 additional modules
        r_bloch = fm.bloch_qdilog_multipoint_bost.certify_bloch_qpochhammer_qhodge_and_flatness(3)
        self.assertTrue(verify_fm_receipt_integrity(r_bloch))
        r_walsh = fm.polyhedral_tseitin_and_clwe_cert.certify_walsh_threshold_degree(5)
        self.assertTrue(verify_fm_receipt_integrity(r_walsh))
        r_birk = fm.polyhedral_tseitin_and_clwe_cert.certify_birkhoff_vs_3d_assignment()
        self.assertTrue(verify_fm_receipt_integrity(r_birk))
        self.assertEqual(r_birk["package_ownership"], "economic-networks")

    def test_b4_input_admission_rejects_bool_nan_inf_ragged(self) -> None:
        with self.assertRaises(FormalMathematicsRefusal):
            fm.abc_positive_engine.certify_isdisc_univalence_bound(True)  # type: ignore[arg-type]
        with self.assertRaises(FormalMathematicsRefusal):
            fm.abc_positive_engine.certify_isdisc_univalence_bound(float("nan"))  # type: ignore[arg-type]
        with self.assertRaises(FormalMathematicsRefusal):
            fm.abc_positive_engine.certify_isdisc_univalence_bound(float("inf"))  # type: ignore[arg-type]
        with self.assertRaises(FormalMathematicsRefusal):
            fm.brandt_isotropic_jordan_congruence.certify_sym_m_khatri_rao_separation([[1, 2], [3]], 2)

    def test_b4_critic_targets_closed(self) -> None:
        with self.assertRaises(ValueError):
            fm.two_error_tensor_auditor.audit_quadratic_copy_selector([1.1], [1.9], [0])  # type: ignore[list-item]
        with self.assertRaises(ValueError):
            fm.two_error_tensor_auditor.audit_quadratic_copy_selector([True], [1], [False])  # type: ignore[list-item]
        ok_q = fm.two_error_tensor_auditor.audit_quadratic_copy_selector([2, 3], [2, 3], [1, 0])
        self.assertTrue(ok_q["passed"] and ok_q["exact_match"])

        with self.assertRaises(ValueError):
            fm.csp_polymorphism_and_discrepancy_cert.audit_schaefer_polymorphisms([[0.9, 0.1], [0.0, 1.0]])  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            fm.csp_polymorphism_and_discrepancy_cert.audit_schaefer_polymorphisms([[True, False]])  # type: ignore[arg-type]

        # Pass-4 B1 upgrade: exact rational Phase-I Simplex over Fraction
        mir = fm.csp_polymorphism_and_discrepancy_cert.audit_linear_boolean_csp_mirage([(0, 1), (1, 2), (2, 0)], [1, 1, 1], 3)
        self.assertTrue(mir["real_lp_exact_certified"])
        self.assertEqual(mir["real_lp_solver_mode"], "exact_rational_simplex_fraction")

        ghz = fm.two_error_tensor_auditor.audit_ghz_vs_little_cw(4)
        self.assertTrue(ghz["passed"])


if __name__ == "__main__":
    unittest.main()
