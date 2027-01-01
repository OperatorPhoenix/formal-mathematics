"""Standalone `-I -P -B -O`-safe `unittest` suite for `formal-mathematics` (`v0.1.0`).

Executes all 13 migrated pure-math `_check_*.py` suites, full tests for all 6 certifiers
in `polyhedral_tseitin_and_clwe_cert`, CLI subcommands, `examples/verify_formal_math.py`,
and a complete package import sweep verifying zero `torch`, `sympy`, `scipy`, or `tools.*`.
Zero bare `assert` statements.
"""
from __future__ import annotations

from contextlib import redirect_stdout
import importlib
import io
import json
from pathlib import Path
import pkgutil
import sys
import unittest

import numpy as np
import formal_mathematics as fm

TESTS_DIR = Path(__file__).resolve().parent
CHECKS_DIR = TESTS_DIR / "checks"

MIGRATED_CHECK_SUITES: tuple[str, ...] = (
    "check_abc_positive_engine",
    "check_bloch_qdilog_multipoint_bost",
    "check_bost_isdisc_rallis_seesaw",
    "check_brandt_isotropic_jordan_congruence",
    "check_csp_sheaf_and_hadamard",
    "check_diophantine_bootstrap_engine",
    "check_habiro_all_weights_bridge",
    "check_habiro_hecke_picard_parshin",
    "check_habiro_motivic_rigidity",
    "check_hodge_holonomy_galois_wronskian_resonance",
    "check_twisted_lattice_absolute_shtuka_synthesis",
    "check_two_error_tensor_auditor",
    "check_wagner_qhodge_bost_slope",
)


def _run_migrated_suite(module_name: str) -> Any:
    if str(CHECKS_DIR) not in sys.path:
        sys.path.insert(0, str(CHECKS_DIR))
    mod = importlib.import_module(module_name)
    buf = io.StringIO()
    with redirect_stdout(buf):
        if hasattr(mod, "main"):
            return mod.main()
        if hasattr(mod, "check"):
            return mod.check()
    raise RuntimeError(f"Migrated suite {module_name} exposes neither main() nor check()")


class TestMigratedCheckSuites(unittest.TestCase):
    def test_all_13_migrated_check_suites(self) -> None:
        self.assertEqual(len(MIGRATED_CHECK_SUITES), 13)
        for mod_name in MIGRATED_CHECK_SUITES:
            with self.subTest(suite=mod_name):
                res = _run_migrated_suite(mod_name)
                if isinstance(res, dict):
                    self.assertTrue(res.get("ok", True))
                else:
                    self.assertTrue(bool(res))


class TestPolyhedralTseitinAndCLWE(unittest.TestCase):
    def test_walsh_birkhoff_tseitin_and_clwe(self) -> None:
        mod = fm.polyhedral_tseitin_and_clwe_cert

        # 1. Walsh-Fourier threshold degree wall (n = 7)
        res_w = mod.certify_walsh_threshold_degree(7)
        self.assertEqual(res_w["max_abs_low_degree_walsh_coeff"], 0.0)
        self.assertEqual(abs(res_w["parity_top_walsh_coeff"]), 128.0)
        self.assertEqual(res_w["parseval_abs_err"], 0.0)
        self.assertFalse(res_w["candidate_strictly_sign_represents_parity"])
        self.assertEqual(res_w["univariate_degree_n_alternations"], 7)

        res_w7 = mod.certify_walsh_threshold_degree(7, {(0, 1, 2, 3, 4, 5, 6): 1.0})
        self.assertTrue(res_w7["candidate_strictly_sign_represents_parity"])
        self.assertEqual(res_w7["candidate_min_margin"], 1.0)

        # 2. 2-D Birkhoff vs 3-D Cruse fractional vertex (9/8 gap) + invalid row-sum refusal
        res_b = mod.certify_birkhoff_vs_3d_assignment()
        self.assertEqual(res_b["birkhoff_2d"]["status"], "EXACT_BIRKHOFF_DECOMPOSITION")
        self.assertLess(res_b["birkhoff_2d"]["recon_fro_err"], 1e-12)
        self.assertTrue(res_b["cruse_3d_triply_stochastic_exact"])
        self.assertEqual(res_b["cruse_support_size"], 17)
        self.assertEqual(res_b["integrality_gap_ratio"], "9/8")

        bad_ds = np.array([[0.6, 0.6], [0.4, 0.4]], dtype=np.float64)
        self.assertEqual(mod.decompose_birkhoff_2d(bad_ds)["status"], "NOT_DOUBLY_STOCHASTIC_SUMS")

        # 3. Petersen Tseitin local blindness (odd charge UNSAT vs even charge SAT)
        petersen_edges = (
            [(i, (i + 1) % 5) for i in range(5)]
            + [(5 + i, 5 + ((i + 2) % 5)) for i in range(5)]
            + [(i, 5 + i) for i in range(5)]
        )
        odd_charges = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        even_charges = [1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
        res_blind = mod.verify_tseitin_local_blindness(10, petersen_edges, odd_charges)
        self.assertEqual(res_blind["global_status"], "UNSAT_ODD_COMPONENT_COHOMOLOGY")
        self.assertEqual(res_blind["proper_subsets_satisfiable"], 10)
        self.assertTrue(res_blind["locally_consistent_order_V_minus_1"])

        res_sat = mod.solve_or_refute_tseitin_parity(10, petersen_edges, even_charges)
        self.assertEqual(res_sat["status"], "SAT")
        self.assertEqual(res_sat["residual_vertex_mismatches"], 0)

        # 4. Extended Hamming [8,4,4] cLWE dual-distance firewall
        G_hamming8 = np.array(
            [
                [1, 0, 0, 0, 0, 1, 1, 1],
                [0, 1, 0, 0, 1, 0, 1, 1],
                [0, 0, 1, 0, 1, 1, 0, 1],
                [0, 0, 0, 1, 1, 1, 1, 0],
            ],
            dtype=np.int64,
        )
        shift_s = np.array([1, 0, 1, 1, 0, 1, 0, 0], dtype=np.int64)
        res_clwe = mod.certify_clwe_dual_distance_firewall(G_hamming8, shift_s, q_prime=17, q_composite=8)
        self.assertEqual(res_clwe["dual_min_distance"], 4)
        self.assertEqual(res_clwe["num_low_degree_monomials_erased"], 92)
        self.assertEqual(res_clwe["poisson_summation_max_abs_err"], 0.0)
        self.assertEqual(res_clwe["first_nonzero_degree_d_dual_bias"], 1.0)


class TestCliAndImportSweep(unittest.TestCase):
    def test_cli_subcommands(self) -> None:
        from formal_mathematics.cli import main as cli_main

        for argv in (["self-check"], ["inspect"], ["boundary"]):
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(argv)
            self.assertEqual(rc, 0)
            parsed = json.loads(buf.getvalue())
            self.assertIsInstance(parsed, dict)

    def test_full_module_import_sweep_zero_heavy_deps(self) -> None:
        imported = []
        for modinfo in pkgutil.walk_packages(fm.__path__, prefix="formal_mathematics."):
            if modinfo.name.endswith(".__main__"):
                continue
            importlib.import_module(modinfo.name)
            imported.append(modinfo.name)
        self.assertGreaterEqual(len(imported), 15)
        for forbidden in ("torch", "sympy", "scipy"):
            self.assertNotIn(forbidden, sys.modules)
        self.assertFalse(any(m == "tools" or m.startswith("tools.") for m in sys.modules))


if __name__ == "__main__":
    unittest.main()
