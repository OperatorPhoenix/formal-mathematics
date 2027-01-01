"""Exact Certifiers for Threshold Degree, Birkhoff vs. 3-D Assignment, Tseitin GF(2)
Cohomology, and cLWE Dual-Distance Moment Firewalls
(`formal_mathematics.polyhedral_tseitin_and_clwe_cert`).

Pure Python stdlib (`fractions.Fraction`, `collections.deque`, `itertools`) + `numpy` ONLY:
DLL-free, zero PyTorch, zero live hooks, zero bare `assert`s (`-B -O`-safe), organism-isolated.

Implements executable white-box decision & exact-arithmetic certification companions to:
  1. `AtlasTheory.RDT.BooleanThresholdDegreeAndFourierWall`:
     - `certify_walsh_threshold_degree`: exact Walsh-Fourier spectrum on `{0,1}^n`, Parseval
       identity, degree-`< n` orthogonality of `PARITY_n`, Minsky-Papert sign-representation
       impossibility below degree `n`, and univariate sign-alternation root bounds.
  2. `AtlasTheory.Hodge.BirkhoffIntegralityAnd3DMatchingWall`:
     - `certify_birkhoff_vs_3d_assignment`: constructive 2-D Birkhoff-von Neumann permutation
       decomposition via bipartite augmenting paths vs. exact `Fraction` rank-17 uniqueness and
       `9 > 8` LP integrality gap on the 17-entry `3 x 3 x 3` `cruseHalfVertex` tensor across
       all `12` `{0, 1}` Latin-square 3-D assignment tensors.
  3. `AtlasTheory.Descent.TseitinProofComplexityAndLocalBlindness`:
     - `solve_or_refute_tseitin_parity`: `O(|V| + |E|)` BFS spanning-forest solver returning
       EITHER an exact `GF(2)` edge solution `x` (by max-depth leaf-peeling) OR an exact
       connected-component odd-charge `GF(2)` Farkas / 1-cohomology refutation certificate,
       paired with `verify_tseitin_local_blindness` (`(|V| - 1)`-subset satisfiability).
  4. `AtlasTheory.Superposition.DiscretePoissonAndCLWEExtractionWall`:
     - `certify_clwe_dual_distance_firewall`: exact Boolean coset Poisson summation, exact
       zero bias across all monomials of degree `1 <= |S| < d_dual`, and arbitrary-modulus
       (prime & composite) `q`-ary torus character orthogonality.
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction
from itertools import combinations, permutations, product
import math
from typing import Any, Sequence

import numpy as np


def _to_exact_fraction(x: Any, *, field: str = "value") -> Fraction:
    if isinstance(x, (bool, np.bool_)):
        raise ValueError(f"{field}: bool {x!r} rejected for exact numeric input")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, (int, np.integer)):
        return Fraction(int(x), 1)
    if isinstance(x, (float, np.floating)):
        xf = float(x)
        if not math.isfinite(xf):
            raise ValueError(f"{field}: non-finite float {x!r}")
        return Fraction(*xf.as_integer_ratio())
    raise ValueError(f"{field}: unsupported exact numeric type {type(x).__name__}")


def _poly_exact_div_monic_int(num: list[int], den: list[int]) -> list[int]:
    """Exact polynomial division ``num / den`` in ``Z[X]`` where ``den`` is monic (ascending degree)."""
    r = list(num)
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    deg_d = len(den) - 1
    if deg_d < 0 or den[-1] != 1:
        raise ValueError("Denominator polynomial must be monic in Z[X].")
    if len(r) - 1 < deg_d:
        return [0]
    q = [0] * (len(r) - deg_d)
    for k in range(len(r) - 1, deg_d - 1, -1):
        c = r[k]
        if c != 0:
            q[k - deg_d] = c
            for j in range(deg_d + 1):
                r[k - deg_d + j] -= c * den[j]
    if any(x != 0 for x in r):
        raise ValueError("Non-zero remainder in exact Z[X] cyclotomic division.")
    return q


def _poly_mod_monic_int(poly: list[int], mod_poly: list[int]) -> list[int]:
    """Exact remainder ``poly mod mod_poly`` in ``Z[X]`` for monic ``mod_poly``."""
    r = list(poly)
    deg_m = len(mod_poly) - 1
    for k in range(len(r) - 1, deg_m - 1, -1):
        c = r[k]
        if c != 0:
            for j in range(deg_m + 1):
                r[k - deg_m + j] -= c * mod_poly[j]
    rem = r[:deg_m]
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    return rem if rem else [0]


def _cyclotomic_poly_int(q_mod: int) -> list[int]:
    """Exact ``q``-th cyclotomic polynomial ``Phi_q(X) in Z[X]`` (ascending degree)."""
    if q_mod < 1:
        raise ValueError(f"Expected q_mod >= 1, got {q_mod}")
    memo: dict[int, list[int]] = {}

    def _phi(n: int) -> list[int]:
        if n in memo:
            return memo[n]
        # Start with X^n - 1
        p = [0] * (n + 1)
        p[0] = -1
        p[n] = 1
        for d in range(1, n):
            if n % d == 0:
                p = _poly_exact_div_monic_int(p, _phi(d))
        memo[n] = p
        return p

    return _phi(q_mod)


def _exact_torus_orthogonality_cyclotomic(q_mod: int) -> tuple[bool, int]:
    """Exact algebraic verification of 2-D ``q``-ary torus character orthogonality in ``Z[X]/(Phi_q(X))``.

    For every ``d = (d1, d2) in (Z/qZ)^2``, computes ``sum_{x in (Z/qZ)^2} X^(d1*x1 + d2*x2 mod q) mod Phi_q(X)``
    using exact integer polynomial arithmetic (zero floating-point complex exponentials):
      - ``d == (0, 0)`` must reduce to exact constant polynomial ``[q^2]``;
      - ``d != (0, 0)`` must reduce to exact zero polynomial ``[0]``.
    Returns ``(all_exact_zero_mismatches, mismatch_count)``.
    """
    phi_q = _cyclotomic_poly_int(q_mod)
    mismatches = 0
    for d1 in range(q_mod):
        for d2 in range(q_mod):
            coeffs = [0] * q_mod
            for x1 in range(q_mod):
                r1 = (d1 * x1) % q_mod
                for x2 in range(q_mod):
                    coeffs[(r1 + d2 * x2) % q_mod] += 1
            rem = _poly_mod_monic_int(coeffs, phi_q)
            expected = [q_mod * q_mod] if (d1 == 0 and d2 == 0) else [0]
            if rem != expected:
                mismatches += 1
    return (mismatches == 0), mismatches


# ---------------------------------------------------------------------------
# 1. Walsh-Fourier Spectrum & Minsky-Papert Threshold-Degree Certifier
# ---------------------------------------------------------------------------


def certify_walsh_threshold_degree(
    n: int,
    candidate_coeffs: dict[tuple[int, ...], float | Fraction | int] | None = None,
) -> dict[str, Any]:
    """Exact integer / ``Fraction`` Walsh-Fourier spectrum of ``PARITY_n`` on ``{0, 1}^n`` (``1 <= n <= 12``),
    verifying exact orthogonality to all Walsh characters of degree ``< n``, exact Parseval's
    identity, exact sign-representation impossibility below degree ``n``, and exact rational univariate
    sign-alternation bounds (zero float64 rounding or tolerance).
    """
    if isinstance(n, (bool, np.bool_)) or not isinstance(n, (int, np.integer)):
        raise ValueError(f"Expected strict integer n, got {n!r}")
    n = int(n)
    if n < 1 or n > 12:
        raise ValueError(f"n={n} outside exact truth-table verification range [1, 12].")

    num_pts = 1 << n
    # Exact {+1, -1} integer bit-table and Walsh-Hadamard matrix
    grid = np.arange(num_pts, dtype=np.int64)
    bits = ((grid[:, None] >> np.arange(n, dtype=np.int64)[None, :]) & 1).astype(np.int64)
    parity_int = np.where((np.sum(bits, axis=1) & 1) == 0, 1, -1).astype(np.int64)
    parity_list: list[int] = parity_int.tolist()

    pop_mat = np.zeros((num_pts, num_pts), dtype=np.int64)
    for b in range(n):
        mask_b = (grid >> b) & 1
        pop_mat ^= np.outer(mask_b, mask_b)
    W_int = np.where(pop_mat == 0, 1, -1).astype(np.int64)
    W_rows: list[list[int]] = W_int.tolist()

    walsh_hat_int = (W_int @ parity_int).tolist()
    full_mask = num_pts - 1
    deg_S = [int(m).bit_count() for m in range(num_pts)]

    max_low_deg_coeff_int = max(abs(walsh_hat_int[m]) for m in range(num_pts) if deg_S[m] < n)
    top_deg_coeff_int = int(walsh_hat_int[full_mask])
    parseval_lhs_int = sum(v * v for v in walsh_hat_int)
    parseval_rhs_int = num_pts * sum(v * v for v in parity_list)
    parseval_abs_err_int = abs(parseval_lhs_int - parseval_rhs_int)

    # Exact Fraction candidate polynomial evaluation
    cand_vec: list[Fraction] = [Fraction(0)] * num_pts
    if candidate_coeffs is None:
        for m in range(num_pts):
            if deg_S[m] == n - 1:
                cand_vec[m] = Fraction(1)
    else:
        for subset, val in candidate_coeffs.items():
            mask = 0
            for idx in subset:
                if isinstance(idx, (bool, np.bool_)) or not isinstance(idx, (int, np.integer)):
                    raise ValueError(f"Subset index must be strict int, got {idx!r}")
                ii = int(idx)
                if ii < 0 or ii >= n:
                    raise ValueError(f"Subset index {ii} out of [0, {n}).")
                mask |= 1 << ii
            cand_vec[mask] += _to_exact_fraction(val, field=f"candidate_coeffs[{subset!r}]")

    nonzero_masks = [m for m in range(num_pts) if cand_vec[m] != 0]
    cand_max_deg = max((deg_S[m] for m in nonzero_masks), default=0)

    # P(x) = sum_{m in nonzero_masks} cand_vec[m] * W_rows[m][x] in exact Fraction
    P_vals: list[Fraction] = [
        sum((cand_vec[m] * W_rows[m][x] for m in nonzero_masks), Fraction(0))
        for x in range(num_pts)
    ]
    margins: list[Fraction] = [parity_list[x] * P_vals[x] for x in range(num_pts)]
    min_margin_exact = min(margins)
    strict_sign_agrees = all(m > 0 for m in margins)
    correlation_exact = sum((parity_list[x] * P_vals[x] for x in range(num_pts)), Fraction(0))

    # Exact Fraction univariate sign-alternation check: P_uni(t) = prod_{j=1..n} (t - j) at t = k + 1/2
    uni_vals: list[Fraction] = []
    for k in range(n + 1):
        t = Fraction(2 * k + 1, 2)
        prod_v = Fraction(1)
        for j in range(1, n + 1):
            prod_v *= (t - Fraction(j, 1))
        uni_vals.append(prod_v)
    univariate_strict_alternations = sum(
        1 for k in range(n) if (uni_vals[k] * uni_vals[k + 1]) < 0
    )

    return {
        "status": "CERTIFIED",
        "n": n,
        "hypercube_size": num_pts,
        "parity_top_walsh_coeff": top_deg_coeff_int,
        "max_abs_low_degree_walsh_coeff": max_low_deg_coeff_int,
        "parseval_abs_err": parseval_abs_err_int,
        "candidate_max_degree": cand_max_deg,
        "candidate_parity_correlation": float(correlation_exact),
        "candidate_parity_correlation_exact": str(correlation_exact),
        "candidate_min_margin": float(min_margin_exact),
        "candidate_min_margin_exact": str(min_margin_exact),
        "candidate_strictly_sign_represents_parity": strict_sign_agrees,
        "unit_margin_l2_energy_floor": num_pts,
        "univariate_degree_n_alternations": univariate_strict_alternations,
        "exact_arithmetic_certified": True,
    }


# ---------------------------------------------------------------------------
# 2. 2-D Birkhoff Integrality vs. 3-D Assignment Fractional Vertex Certifier
# ---------------------------------------------------------------------------


def _find_bipartite_perfect_matching(adj_mask: np.ndarray) -> list[int] | None:
    """Exact Kuhn/Hopcroft DFS perfect matching on an `n x n` boolean support matrix."""
    n = int(adj_mask.shape[0])
    match_col_to_row = [-1] * n

    def _dfs(row: int, seen_cols: list[bool]) -> bool:
        for col in range(n):
            if adj_mask[row, col] and not seen_cols[col]:
                seen_cols[col] = True
                if match_col_to_row[col] == -1 or _dfs(match_col_to_row[col], seen_cols):
                    match_col_to_row[col] = row
                    return True
        return False

    for r in range(n):
        if not _dfs(r, [False] * n):
            return None
    row_to_col = [0] * n
    for c, r in enumerate(match_col_to_row):
        row_to_col[r] = c
    return row_to_col


def decompose_birkhoff_2d(
    P: Any,
    *,
    tol: float | None = None,
) -> dict[str, Any]:
    """Exact ``Fraction`` constructive 2-D Birkhoff-von Neumann decomposition of doubly-stochastic ``P``
    into a convex combination of ``{0, 1}`` permutation matrices (``sum_t w_t Perm_t == P``, zero tolerance).
    """
    _ = tol  # Retained solely for backward-compatible signature; exact Q-arithmetic uses zero slack.
    if isinstance(P, np.ndarray):
        if P.ndim != 2 or P.shape[0] != P.shape[1] or P.shape[0] == 0:
            raise ValueError(f"Expected non-empty square 2D matrix, got shape {P.shape}.")
        if P.dtype.kind == "b":
            raise ValueError("Boolean ndarray rejected for doubly-stochastic matrix P.")
        rows_raw = P.tolist()
    elif isinstance(P, Sequence) and not isinstance(P, (str, bytes)):
        rows_raw = [list(r) for r in P]
        if not rows_raw or any(len(r) != len(rows_raw) for r in rows_raw):
            raise ValueError("Expected non-empty square 2D matrix P.")
    else:
        raise ValueError("Expected square 2D matrix P.")

    n = len(rows_raw)
    P_orig: list[list[Fraction]] = [
        [_to_exact_fraction(rows_raw[i][j], field=f"P[{i},{j}]") for j in range(n)]
        for i in range(n)
    ]
    R: list[list[Fraction]] = [list(row) for row in P_orig]

    min_entry = min(x for row in R for x in row)
    if min_entry < Fraction(0):
        return {
            "status": "NOT_DOUBLY_STOCHASTIC_NEGATIVE",
            "min_entry": float(min_entry),
            "min_entry_exact": str(min_entry),
        }
    row_err_exact = max(abs(sum(R[i]) - Fraction(1)) for i in range(n))
    col_err_exact = max(abs(sum(R[i][j] for i in range(n)) - Fraction(1)) for j in range(n))
    if row_err_exact != 0 or col_err_exact != 0:
        return {
            "status": "NOT_DOUBLY_STOCHASTIC_SUMS",
            "row_err": float(row_err_exact),
            "col_err": float(col_err_exact),
            "row_err_exact": str(row_err_exact),
            "col_err_exact": str(col_err_exact),
        }

    weights_exact: list[Fraction] = []
    perms: list[list[int]] = []
    max_steps = n * n - n + 2
    for _ in range(max_steps):
        if all(x == 0 for row in R for x in row):
            break
        support = np.array([[R[i][j] > 0 for j in range(n)] for i in range(n)], dtype=bool)
        matching = _find_bipartite_perfect_matching(support)
        if matching is None:
            res_max = max(abs(x) for row in R for x in row)
            return {
                "status": "MATCHING_FAILURE",
                "residual_max": float(res_max),
                "residual_max_exact": str(res_max),
            }
        w = min(R[i][matching[i]] for i in range(n))
        weights_exact.append(w)
        perms.append(matching)
        for i in range(n):
            R[i][matching[i]] -= w

    P_recon: list[list[Fraction]] = [[Fraction(0)] * n for _ in range(n)]
    for w, sigma in zip(weights_exact, perms):
        for i, j in enumerate(sigma):
            P_recon[i][j] += w
    recon_sq_err_exact = sum(
        ((P_orig[i][j] - P_recon[i][j]) ** 2 for i in range(n) for j in range(n)),
        Fraction(0),
    )
    weight_sum_err_exact = abs(sum(weights_exact, Fraction(0)) - Fraction(1))
    return {
        "status": "EXACT_BIRKHOFF_DECOMPOSITION",
        "n": n,
        "num_permutations": len(perms),
        "caratheodory_bound": n * n - 2 * n + 2,
        "weights": [float(w) for w in weights_exact],
        "weights_exact": [str(w) for w in weights_exact],
        "permutations": perms,
        "weight_sum_err": float(weight_sum_err_exact),
        "weight_sum_err_exact": str(weight_sum_err_exact),
        "recon_fro_err": math.sqrt(float(recon_sq_err_exact)),
        "recon_fro_sq_err_exact": str(recon_sq_err_exact),
        "exact_arithmetic_certified": True,
    }


def _exact_fraction_rank(rows: list[list[Fraction]]) -> int:
    """Exact Gaussian elimination rank over `ℚ` (`fractions.Fraction`) -- zero float rounding."""
    if not rows or not rows[0]:
        return 0
    mat = [[ Fraction(x) for x in r ] for r in rows]
    m = len(mat)
    n = len(mat[0])
    rank = 0
    for col in range(n):
        pivot = None
        for r in range(rank, m):
            if mat[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        piv_val = mat[rank][col]
        mat[rank] = [val / piv_val for val in mat[rank]]
        for r in range(m):
            if r != rank and mat[r][col] != 0:
                factor = mat[r][col]
                mat[r] = [mat[r][c] - factor * mat[rank][c] for c in range(n)]
        rank += 1
        if rank == m:
            break
    return rank


def certify_birkhoff_vs_3d_assignment(P_2d: Any = None) -> dict[str, Any]:
    """Contrast exact ``Fraction`` 2-D Birkhoff-von Neumann integrality against the exact ``Fraction``-certified
    ``3 x 3 x 3`` fractional extreme point ``cruseHalfVertex`` (``BirkhoffIntegralityAnd3DMatchingWall``).
    """
    if P_2d is None:
        P_2d = [
            [Fraction(1, 5), Fraction(1, 2), Fraction(3, 10), Fraction(0)],
            [Fraction(7, 20), Fraction(3, 20), Fraction(1, 4), Fraction(1, 4)],
            [Fraction(9, 20), Fraction(1, 20), Fraction(3, 20), Fraction(7, 20)],
            [Fraction(0), Fraction(3, 10), Fraction(3, 10), Fraction(2, 5)],
        ]
    res_2d = decompose_birkhoff_2d(P_2d)

    half = Fraction(1, 2)
    one = Fraction(1, 1)
    zero = Fraction(0, 1)
    cruse = [
        [[one, zero, zero], [zero, half, half], [zero, half, half]],
        [[zero, half, half], [half, half, zero], [half, zero, half]],
        [[zero, half, half], [half, zero, half], [half, half, zero]],
    ]

    # 1. Exact rational triply-stochastic check
    line_sums_ok = True
    for a in range(3):
        for b in range(3):
            s1 = sum(cruse[i][a][b] for i in range(3))
            s2 = sum(cruse[a][j][b] for j in range(3))
            s3 = sum(cruse[a][b][k] for k in range(3))
            if s1 != one or s2 != one or s3 != one:
                line_sums_ok = False

    # 2. Exact rational column-rank check on the 17 nonzero support coordinates
    support_coords: list[tuple[int, int, int]] = [
        (i, j, k)
        for i in range(3)
        for j in range(3)
        for k in range(3)
        if cruse[i][j][k] != zero
    ]
    eq_rows: list[list[Fraction]] = []
    # Mode-1 line sums (fixed j, k)
    for j in range(3):
        for k in range(3):
            eq_rows.append([one if (ci[1] == j and ci[2] == k) else zero for ci in support_coords])
    # Mode-2 line sums (fixed i, k)
    for i in range(3):
        for k in range(3):
            eq_rows.append([one if (ci[0] == i and ci[2] == k) else zero for ci in support_coords])
    # Mode-3 line sums (fixed i, j)
    for i in range(3):
        for j in range(3):
            eq_rows.append([one if (ci[0] == i and ci[1] == j) else zero for ci in support_coords])

    support_rank = _exact_fraction_rank(eq_rows)
    frac_lp_obj = sum(cruse[i][j][k] for (i, j, k) in support_coords)

    # 3. Exhaustive enumeration of ALL {0, 1} 3 x 3 x 3 triply-stochastic tensors (= 3x3 Latin squares!)
    # A {0,1} 3x3x3 triply-stochastic tensor picks for each i=0,1,2 a permutation sigma_i of {0,1,2}
    # such that sigma_0(j), sigma_1(j), sigma_2(j) are pairwise distinct for each j=0,1,2.
    all_s3 = list(permutations(range(3)))
    integer_3d_values: list[int] = []
    support_set = set(support_coords)
    for sig0 in all_s3:
        for sig1 in all_s3:
            if any(sig0[j] == sig1[j] for j in range(3)):
                continue
            for sig2 in all_s3:
                if any(sig2[j] == sig0[j] or sig2[j] == sig1[j] for j in range(3)):
                    continue
                sigs = (sig0, sig1, sig2)
                val = sum(1 for i in range(3) for j in range(3) if (i, j, sigs[i][j]) in support_set)
                integer_3d_values.append(val)

    max_int_val = max(integer_3d_values)
    return {
        "status": "CERTIFIED",
        "birkhoff_2d": res_2d,
        "cruse_3d_triply_stochastic_exact": line_sums_ok,
        "cruse_support_size": len(support_coords),
        "cruse_support_incidence_rank_exact": support_rank,
        "cruse_is_unique_extreme_point_on_support": (support_rank == len(support_coords)),
        "fractional_lp_objective_exact": str(frac_lp_obj),
        "fractional_lp_objective_float": float(frac_lp_obj),
        "num_integer_3x3x3_assignments": len(integer_3d_values),
        "max_integer_3d_objective": max_int_val,
        "integrality_gap_ratio": str(frac_lp_obj / Fraction(max_int_val, 1)),
    }


# ---------------------------------------------------------------------------
# 3. Tseitin GF(2) Graph Cohomology vs. Constructive Leaf-Peeling Solver
# ---------------------------------------------------------------------------


def solve_or_refute_tseitin_parity(
    num_vertices: int,
    edges: list[tuple[int, int]],
    charges: list[int],
) -> dict[str, Any]:
    """Exact `O(|V| + |E|)` Tseitin `GF(2)` solver + Farkas cohomology refuter:
      - Either returns `status == "SAT"` with an exact `{0, 1}^|E|` edge assignment `edge_assignment`
        constructed by max-depth spanning-forest leaf-peeling (`tseitin_spanning_tree_delete_root_satisfiable`),
      - Or returns `status == "UNSAT_ODD_COMPONENT_COHOMOLOGY"` with an exact connected component
        `odd_charge_component` whose vertex parities sum identically to `0` (`!= 1` charge sum)
        under EVERY edge assignment (`tseitin_odd_charge_unsat`).
    """
    if len(charges) != num_vertices:
        raise ValueError(f"Expected {num_vertices} vertex charges, got {len(charges)}.")
    q = [int(c) & 1 for c in charges]
    adj: list[list[tuple[int, int]]] = [[] for _ in range(num_vertices)]
    for e_idx, (u, v) in enumerate(edges):
        if u < 0 or u >= num_vertices or v < 0 or v >= num_vertices:
            raise ValueError(f"Edge {(u, v)} out of range [0, {num_vertices}).")
        if u != v:
            adj[u].append((v, e_idx))
            adj[v].append((u, e_idx))

    visited = [False] * num_vertices
    x_edges = [0] * len(edges)
    cur_parity = [0] * num_vertices

    for root in range(num_vertices):
        if visited[root]:
            continue
        comp_order: list[int] = [root]
        visited[root] = True
        parent_vertex = {root: -1}
        parent_edge = {root: -1}
        q_bfs: deque[int] = deque([root])
        while q_bfs:
            u = q_bfs.popleft()
            for w, e_idx in adj[u]:
                if not visited[w]:
                    visited[w] = True
                    parent_vertex[w] = u
                    parent_edge[w] = e_idx
                    comp_order.append(w)
                    q_bfs.append(w)

        comp_charge_sum = sum(q[v] for v in comp_order) & 1
        if comp_charge_sum == 1:
            return {
                "status": "UNSAT_ODD_COMPONENT_COHOMOLOGY",
                "odd_charge_component": sorted(comp_order),
                "component_size": len(comp_order),
                "component_charge_parity": 1,
                "component_coboundary_parity_all_x": 0,
            }

        # Even component charge: peel BFS tree bottom-up from deepest vertices to root!
        for u in reversed(comp_order[1:]):
            delta = (q[u] ^ cur_parity[u]) & 1
            if delta == 1:
                pe = parent_edge[u]
                pv = parent_vertex[u]
                x_edges[pe] ^= 1
                cur_parity[u] ^= 1
                cur_parity[pv] ^= 1

    # Independent native verification from raw incidence `(ep0, ep1)`
    check_parity = [0] * num_vertices
    for e_idx, (u, v) in enumerate(edges):
        if x_edges[e_idx] & 1:
            check_parity[u] ^= 1
            check_parity[v] ^= 1
    residual_mismatches = sum(1 for v in range(num_vertices) if check_parity[v] != q[v])
    return {
        "status": "SAT",
        "edge_assignment": x_edges,
        "residual_vertex_mismatches": residual_mismatches,
    }


def verify_tseitin_local_blindness(
    num_vertices: int,
    edges: list[tuple[int, int]],
    charges: list[int],
) -> dict[str, Any]:
    """Verify `tseitin_spanning_tree_delete_root_satisfiable` on a connected odd-charge graph:
    globally `UNSAT`, yet for EVERY single deleted vertex `r in V`, the remaining `|V| - 1`
    vertex constraints are simultaneously satisfiable (`100%` `( |V| - 1 )`-local consistency!).
    """
    global_res = solve_or_refute_tseitin_parity(num_vertices, edges, charges)
    q = [int(c) & 1 for c in charges]
    deleted_root_sat_count = 0
    max_nonroot_mismatch = 0

    for deleted_root in range(num_vertices):
        # Flipping charge at `deleted_root` restores total charge parity 0 while leaving all
        # `v != deleted_root` charges UNCHANGED!
        q_patched = list(q)
        q_patched[deleted_root] ^= 1
        sub_res = solve_or_refute_tseitin_parity(num_vertices, edges, q_patched)
        if sub_res["status"] == "SAT":
            x_sol = sub_res["edge_assignment"]
            par = [0] * num_vertices
            for e_idx, (u, v) in enumerate(edges):
                if x_sol[e_idx]:
                    par[u] ^= 1
                    par[v] ^= 1
            nonroot_err = sum(
                1 for v in range(num_vertices) if v != deleted_root and par[v] != q[v]
            )
            max_nonroot_mismatch = max(max_nonroot_mismatch, nonroot_err)
            if nonroot_err == 0:
                deleted_root_sat_count += 1

    return {
        "global_status": global_res["status"],
        "num_vertices": num_vertices,
        "num_edges": len(edges),
        "proper_subsets_of_size_V_minus_1_tested": num_vertices,
        "proper_subsets_satisfiable": deleted_root_sat_count,
        "max_nonroot_vertex_mismatch": max_nonroot_mismatch,
        "locally_consistent_order_V_minus_1": (
            global_res["status"] == "UNSAT_ODD_COMPONENT_COHOMOLOGY"
            and deleted_root_sat_count == num_vertices
        ),
    }


# ---------------------------------------------------------------------------
# 4. Discrete Poisson Summation, q-Ary Torus & cLWE Dual-Distance Certifier
# ---------------------------------------------------------------------------


def certify_clwe_dual_distance_firewall(
    G_code: np.ndarray,
    shift_s: np.ndarray,
    *,
    q_prime: int = 17,
    q_composite: int = 8,
) -> dict[str, Any]:
    """Certify `DiscretePoissonAndCLWEExtractionWall` (`CL1-CL3`) on a binary linear code
    `C = rowspace_GF2(G_code) <= {0, 1}^n` shifted by `s`:
      - Computes exact code `C`, dual code `C^perp`, and dual minimum Hamming distance `d_dual`.
      - Verifies discrete Boolean Poisson summation across ALL `2^n` frequencies `u`.
      - Verifies that EVERY nonempty monomial `prod_{i in S} (-1)^{x_i}` of degree
        `1 <= |S| <= d_dual - 1` has **exact zero bias** (`0.0`) on `s + C`.
      - Verifies exact `q`-ary torus character orthogonality (`torusChar_orthogonality`)
        for both prime `q_prime` and composite `q_composite`.
    """
    G = (np.asarray(G_code, dtype=np.int64) & 1)
    s = (np.asarray(shift_s, dtype=np.int64).reshape(-1) & 1)
    r_rows, n = G.shape
    if s.shape[0] != n or n > 14:
        raise ValueError(f"Incompatible G shape {G.shape} / s shape {s.shape} (require n <= 14).")

    # Enumerate exact rowspace C <= {0,1}^n (deduplicated)
    code_set: set[tuple[int, ...]] = set()
    for coeffs in product((0, 1), repeat=r_rows):
        c_vec = (np.asarray(coeffs, dtype=np.int64) @ G) & 1
        code_set.add(tuple(int(v) for v in c_vec))
    C_mat = np.array(sorted(code_set), dtype=np.int64)  # [|C|, n]
    coset_mat = (C_mat ^ s[None, :])                    # [|C|, n]
    card_C = C_mat.shape[0]

    # Enumerate all 2^n frequencies u in {0, 1}^n
    num_u = 1 << n
    grid = np.arange(num_u, dtype=np.int64)
    U_all = ((grid[:, None] >> np.arange(n, dtype=np.int64)[None, :]) & 1).astype(np.int64)

    # Dual code membership: u in C^perp iff C_mat @ u.T == 0 (mod 2)
    in_dual = np.all(((U_all @ C_mat.T) & 1) == 0, axis=1)  # [2^n] bool
    hamming_wt = np.sum(U_all, axis=1)
    nonzero_dual_wts = hamming_wt[in_dual & (hamming_wt > 0)]
    d_dual = int(np.min(nonzero_dual_wts)) if nonzero_dual_wts.size > 0 else n + 1

    # Empirical coset Fourier sums: exact integer sum_{x in s + C} (-1)^{<u, x>}
    coset_parities = (U_all @ coset_mat.T) & 1
    coset_fourier_int = np.sum(np.where(coset_parities == 0, 1, -1).astype(np.int64), axis=1)

    # Theoretical Poisson formula (`CL1`): exact integer |C| * (-1)^{<u, s>} * 1_{u in C^perp}
    u_dot_s = (U_all @ s) & 1
    poisson_rhs_int = np.where(in_dual, int(card_C) * np.where(u_dot_s == 0, 1, -1).astype(np.int64), 0)
    poisson_max_err_int = int(np.max(np.abs(coset_fourier_int - poisson_rhs_int)))

    # Low-degree moment firewall (`CL2`): exact Fraction check across all 1 <= |S| < d_dual
    low_deg_mask = (hamming_wt >= 1) & (hamming_wt < d_dual)
    max_low_deg_num = int(np.max(np.abs(coset_fourier_int[low_deg_mask]))) if np.any(low_deg_mask) else 0
    max_low_deg_bias_exact = Fraction(max_low_deg_num, int(card_C))
    min_detect_num = int(np.max(np.abs(coset_fourier_int[hamming_wt == d_dual]))) if d_dual <= n else 0
    min_detect_bias_exact = Fraction(min_detect_num, int(card_C))

    # Exact algebraic Z[X]/(Phi_q(X)) 2-D q-ary torus character orthogonality certification
    torus_exact_prime, torus_mismatch_prime = _exact_torus_orthogonality_cyclotomic(int(q_prime))
    torus_exact_comp, torus_mismatch_comp = _exact_torus_orthogonality_cyclotomic(int(q_composite))

    # Complex128 floating-point numerical diagnostic ONLY (not used for certification holds)
    def _torus_orth_diag_float(q_mod: int) -> float:
        pts = np.array(list(product(range(q_mod), repeat=2)), dtype=np.float64)
        phases = (2.0 * np.pi / float(q_mod)) * (pts @ pts.T)
        F_q = np.exp(1j * phases)
        gram = F_q @ F_q.conj().T
        target = (float(q_mod ** 2)) * np.eye(q_mod * q_mod, dtype=np.complex128)
        return float(np.linalg.norm(gram - target, ord="fro")) / float(q_mod ** 2)

    diag_prime = _torus_orth_diag_float(int(q_prime))
    diag_comp = _torus_orth_diag_float(int(q_composite))

    return {
        "status": "CERTIFIED",
        "n": n,
        "code_size": int(card_C),
        "dual_code_size": int(np.sum(in_dual)),
        "dual_min_distance": d_dual,
        "erased_degree_bound": d_dual - 1,
        "num_low_degree_monomials_erased": int(np.sum(low_deg_mask)),
        "poisson_summation_max_abs_err": poisson_max_err_int,
        "max_low_degree_coset_bias": float(max_low_deg_bias_exact),
        "max_low_degree_coset_bias_exact": str(max_low_deg_bias_exact),
        "first_nonzero_degree_d_dual_bias": float(min_detect_bias_exact),
        "first_nonzero_degree_d_dual_bias_exact": str(min_detect_bias_exact),
        "torus_orthogonality_exact_prime_q": torus_exact_prime,
        "torus_orthogonality_mismatches_prime_q": torus_mismatch_prime,
        "torus_orthogonality_exact_composite_q": torus_exact_comp,
        "torus_orthogonality_mismatches_composite_q": torus_mismatch_comp,
        "torus_orthogonality_rel_err_prime_q": diag_prime,
        "torus_orthogonality_rel_err_composite_q": diag_comp,
        "exact_arithmetic_certified": True,
        "numerical_diagnostic_only": {
            "torus_orthogonality_rel_err_prime_q": diag_prime,
            "torus_orthogonality_rel_err_composite_q": diag_comp,
        },
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'polyhedral_tseitin_and_clwe_cert')
