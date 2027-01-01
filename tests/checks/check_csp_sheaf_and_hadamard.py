"""--csp-sheaf-hadamard-check — Algebraic CSP Polymorphism / Sheaf Mirage &
Sylvester-Hadamard Discrepancy / Margin / Low-Rank Attention Gate (`-B -O`-safe, zero bare `assert`s).

Validates the computational counterparts of:
  - `AtlasTheory.Descent.SheafCSPCohomologyAndPolymorphismWall` (`CSP1`-`CSP4`)
  - `AtlasTheory.RDT.BooleanHadamardDiscrepancyAndMarginWalls` (`HAD1`-`HAD5`)

Cells:
  Cell 1: Schaefer polymorphism audit (`CSP1`-`CSP3`) — verifies `2-SAT` closes under `maj3`,
          `3-XOR-SAT` closes under `xorMaltsev3`, Horn `x0 & x1 -> x2` closes under `AND`,
          while `1-in-3-SAT` simultaneously refutes all 6 Schaefer polymorphism classes.
  Cell 2: Tetrahedron `1-in-3-SAT` Cohomology / LP / `GF(2)` Mirage (`CSP4`) — verifies
          simultaneous pairwise 2-consistency + `[0,1]^4` cellular-sheaf LP witness `(1/3)^4`
          + `GF(2)` parity witness `(1,1,1,1)` vs. `0` Boolean global sections, contrasted
          against a satisfiable 3-face open-pyramid control.
  Cell 3: Sylvester-Hadamard Orthogonality, Lindsey Rectangle Discrepancy & `2^n` Monochromatic
          Subspace Sharpness (`HAD1`-`HAD3`) at `n = 6` (`N = 64`).
  Cell 4: Forster Universal Dimension-Free Halfspace Margin Wall (`HAD4`, tested up to
          overparameterized `d = 256 = 4 * N`) & Exact Low-Rank Attention `Q K^T` Frobenius
          Floor (`HAD5`, tight SVD attainment `64 * (64 - d_k)` vs. random `Q, K`).
"""
from __future__ import annotations

import json
import math
from typing import Any

import numpy as np

from formal_mathematics.csp_polymorphism_and_discrepancy_cert import (
    audit_linear_boolean_csp_mirage,
    audit_schaefer_polymorphisms,
    certify_hadamard_complexity_walls,
    sylvester_hadamard,
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def check() -> dict[str, Any]:
    rng = np.random.default_rng(20261203)

    # ------------------------------------------------------------------
    # Cell 1: Schaefer Polymorphism Classification (CSP1-CSP3)
    # ------------------------------------------------------------------
    rel_2sat = np.array([[0, 1], [1, 0], [1, 1]], dtype=np.int64)  # x0 v x1
    res_2sat = audit_schaefer_polymorphisms(rel_2sat)
    _require(
        res_2sat["maj3_closed"] and res_2sat["or_closed"] and res_2sat["classification"] == "SCHAEFER_TRACTABLE",
        f"Expected 2-SAT clause to be maj3/or tractable, got {res_2sat}",
    )

    rel_xor3 = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]], dtype=np.int64)  # x0 ^ x1 ^ x2 == 1
    res_xor3 = audit_schaefer_polymorphisms(rel_xor3)
    _require(
        res_xor3["maltsev_xor_closed"]
        and not res_xor3["maj3_closed"]
        and res_xor3["classification"] == "SCHAEFER_TRACTABLE",
        f"Expected 3-XOR-SAT to be affine-Mal'tsev tractable only, got {res_xor3}",
    )

    rel_horn = np.array(
        [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 1]],
        dtype=np.int64,
    )  # (x0 & x1) -> x2
    res_horn = audit_schaefer_polymorphisms(rel_horn)
    _require(res_horn["and_closed"] and not res_horn["or_closed"], f"Horn AND check failed: {res_horn}")

    rel_1in3 = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=np.int64)
    res_1in3 = audit_schaefer_polymorphisms(rel_1in3)
    _require(
        res_1in3["classification"] == "SCHAEFER_NP_COMPLETE_BARRIER"
        and res_1in3["tractable_classes"] == [],
        f"Expected 1-in-3-SAT to refute all 6 Schaefer classes, got {res_1in3}",
    )

    # ------------------------------------------------------------------
    # Cell 2: Tetrahedron 1-in-3-SAT Cohomology / LP / GF(2) Mirage (CSP4)
    # ------------------------------------------------------------------
    tetra_scopes = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    mirage_res = audit_linear_boolean_csp_mirage(tetra_scopes, [1, 1, 1, 1], n_vars=4)
    _require(mirage_res["pairwise_2consistent"], "Tetrahedron must be pairwise 2-consistent")
    _require(mirage_res["real_lp_feasible"], "Tetrahedron must be real-[0,1]^4 LP feasible")
    _require(mirage_res["gf2_feasible"], "Tetrahedron must be GF(2) parity feasible")
    _require(
        mirage_res["num_boolean_global_sections"] == 0 and mirage_res["is_relaxation_mirage"],
        f"Expected Tetrahedron relaxation mirage (0 global sections), got {mirage_res}",
    )
    lp_err = max(abs(v - (1.0 / 3.0)) for v in mirage_res["real_lp_witness"])
    _require(lp_err < 1e-12, f"Expected unique symmetric LP point (1/3)^4, err={lp_err}")

    # Control: dropping 1 face (3-face pyramid) restores satisfiable Boolean global sections!
    open_pyr = audit_linear_boolean_csp_mirage(tetra_scopes[:3], [1, 1, 1], n_vars=4)
    _require(
        open_pyr["boolean_satisfiable"] and not open_pyr["is_relaxation_mirage"],
        f"Expected 3-face open pyramid to have valid Boolean global sections, got {open_pyr}",
    )

    # ------------------------------------------------------------------
    # Cell 3 & 4: Sylvester-Hadamard Walls at n = 6 (N = 64) (HAD1-HAD5)
    # ------------------------------------------------------------------
    n = 6
    N = 1 << n  # 64
    H = sylvester_hadamard(n)

    # Tight monochromatic rectangle: S = first 2^3=8 rows (low 3 bits), T = multiples of 2^3 (high 3 bits) -> <x, y> == 0!
    S_mono = np.arange(8, dtype=np.int64)
    T_mono = np.arange(0, 64, 8, dtype=np.int64)

    # Overparameterized unit-ball embeddings in d = 256 = 4 * N (trying to beat Forster margin via high dimension!)
    d_over = 256
    U_rand = rng.standard_normal((N, d_over))
    V_rand = rng.standard_normal((N, d_over))
    Q_rand = rng.standard_normal((N, 16))
    K_rand = rng.standard_normal((N, 16))

    cert_mono = certify_hadamard_complexity_walls(n, S_mono, T_mono, Q_rand, K_rand, U_rand, V_rand)
    _require(cert_mono["orthogonality_max_err"] == 0.0, f"Hadamard orthogonality failed: {cert_mono['orthogonality_max_err']}")
    _require(
        cert_mono["rect_is_monochromatic"]
        and cert_mono["rect_area"] == N
        and abs(cert_mono["rect_discrepancy_abs"] - cert_mono["lindsey_ceiling"]) < 1e-12,
        f"Lagrangian subspace rectangle should saturate Lindsey ceiling 2^n={N}: {cert_mono}",
    )
    _require(cert_mono["forster_satisfied"], f"Forster margin ceiling violated: {cert_mono}")
    _require(cert_mono["attn_floor_satisfied"], f"Low-rank attention floor violated: {cert_mono}")

    # Verify random combinatorial rectangles never violate Lindsey & monochromatic check catches larger rectangles
    for _ in range(25):
        S_r = rng.choice(N, size=int(rng.integers(1, N + 1)), replace=False)
        T_r = rng.choice(N, size=int(rng.integers(1, N + 1)), replace=False)
        sub = H[np.ix_(S_r, T_r)]
        disc = abs(float(np.sum(sub)))
        ceil = math.sqrt(float(N * S_r.size * T_r.size))
        _require(disc <= ceil + 1e-11, f"Lindsey violated: {disc} > {ceil}")
        if S_r.size * T_r.size > N:
            _require(not bool(np.all(sub == sub.flat[0])), "Area > 2^n rectangle cannot be monochromatic!")

    # Verify exact attainment of BOTH Forster's margin ceiling (gamma = 2^{-n/2} = 1/8) AND
    # the low-rank attention Frobenius floor 2^n * (2^n - d_k) = 64 * (64 - 16) = 3072!
    d_k = 16
    U_tight = H / math.sqrt(float(N))
    V_tight = np.eye(N, dtype=np.float64)
    Q_opt = H[:, :d_k]
    K_opt = np.zeros((N, d_k), dtype=np.float64)
    for j in range(d_k):
        K_opt[j, j] = 1.0  # Q_opt @ K_opt.T == [H[:, :d_k], 0], matching first d_k cols with 0 error!

    cert_tight = certify_hadamard_complexity_walls(n, S_mono, T_mono, Q_opt, K_opt, U_tight, V_tight)
    _require(
        abs(cert_tight["realized_min_unit_margin"] - cert_tight["forster_margin_ceiling"]) < 1e-14,
        f"Tight Forster witness did not hit 2^(-n/2): {cert_tight}",
    )
    _require(
        abs(cert_tight["attn_frob_sq"] - cert_tight["attn_frob_floor"]) < 1e-10,
        f"Tight rank-{d_k} Hadamard projector did not hit Frobenius floor {cert_tight['attn_frob_floor']}: {cert_tight['attn_frob_sq']}",
    )

    return {
        "status": "PASS",
        "gate": "csp-sheaf-hadamard-check",
        "schaefer_1in3": res_1in3["classification"],
        "tetrahedron_mirage": mirage_res["is_relaxation_mirage"],
        "tetrahedron_lp_err": lp_err,
        "hadamard_N": N,
        "lindsey_tight_area": cert_mono["rect_area"],
        "forster_tight_margin": cert_tight["realized_min_unit_margin"],
        "attn_rank16_frob_floor": cert_tight["attn_frob_floor"],
        "attn_rank16_tight_err": abs(cert_tight["attn_frob_sq"] - cert_tight["attn_frob_floor"]),
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
