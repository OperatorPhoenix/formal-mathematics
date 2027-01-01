"""White-box exact-read auditor for Two-Error Flattening Rank Stability & Planar Tensor Convexity.

Pure stdlib + NumPy, DLL-free, `-B -O`-safe, zero organism imports (`cut/LAYER.md` compliant).
Companion executable certifier for:
  `kernel/lean/AtlasTheory/TensorSpectrum/TwoErrorFlatteningAndPlanarConvexity.lean`
covering:
  1. Two-error flattening rank floor `Y = Z + G + E` (`Z ∈ 2^{-b} ℤ`, `G ∈ 2^q ℤ`, `‖E‖_F ≤ ε ‖Y‖_F`),
  2. Exact `Fraction` minor divisibility `|det(Z_sub + G_sub)| ≥ 2^{q(s - R) - b R}`,
  3. 2×2 CAR dyadic halving `max(F(NU), F(NV)) ≤ F_{γ/2}(N)` & rectangular two-rank bound,
  4. Exact quadratic-weight copying selector `∑ ((x² + 2xi) + y² - 2x(i + y)) = ∑ (x - y)²`,
  5. GHZ vs. little Coppersmith–Winograd cut-rank blindness audit across all 3 flattenings.
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any, Dict, Iterable, List, Sequence, Tuple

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


def _matrix_to_exact_fractions(mat: Any, *, field: str) -> list[list[Fraction]]:
    if isinstance(mat, np.ndarray):
        if mat.ndim != 2:
            raise ValueError(f"{field}: expected 2D array, got shape {mat.shape}")
        if mat.dtype.kind == "b":
            raise ValueError(f"{field}: boolean ndarray rejected")
        rows = mat.tolist()
    elif isinstance(mat, Sequence) and not isinstance(mat, (str, bytes)):
        rows = [list(r) for r in mat]
    else:
        raise ValueError(f"{field}: expected 2D matrix")
    if not rows or not rows[0]:
        raise ValueError(f"{field}: matrix must be nonempty")
    ncols = len(rows[0])
    out: list[list[Fraction]] = []
    for r_idx, row in enumerate(rows):
        if len(row) != ncols:
            raise ValueError(f"{field}: ragged row {r_idx}")
        out.append([_to_exact_fraction(v, field=f"{field}[{r_idx},{c_idx}]") for c_idx, v in enumerate(row)])
    return out


def _exact_fraction_matrix_rank(mat: Sequence[Sequence[Fraction]]) -> int:
    """Exact Gaussian elimination rank over Q (works for rectangular matrices; zero SVD tolerance)."""
    m = len(mat)
    if m == 0:
        return 0
    n = len(mat[0])
    if n == 0:
        return 0
    # Scale each row to integers by row denominator lcm for fast exact elimination
    rows_int: list[list[int]] = []
    for row in mat:
        lcm_d = 1
        for x in row:
            lcm_d = math.lcm(lcm_d, x.denominator)
        rows_int.append([x.numerator * (lcm_d // x.denominator) for x in row])
    rank = 0
    for col in range(n):
        pivot = None
        for r in range(rank, m):
            if rows_int[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        rows_int[rank], rows_int[pivot] = rows_int[pivot], rows_int[rank]
        piv = rows_int[rank][col]
        for r in range(rank + 1, m):
            rv = rows_int[r][col]
            if rv != 0:
                g = math.gcd(abs(piv), abs(rv))
                a_mul = piv // g
                b_mul = rv // g
                row_r = rows_int[r]
                row_p = rows_int[rank]
                for c in range(col, n):
                    row_r[c] = row_r[c] * a_mul - row_p[c] * b_mul
                # Keep row integers small via row gcd reduction
                row_g = 0
                for c in range(col, n):
                    if row_r[c] != 0:
                        row_g = math.gcd(row_g, abs(row_r[c]))
                        if row_g == 1:
                            break
                if row_g > 1:
                    for c in range(col, n):
                        row_r[c] //= row_g
        rank += 1
        if rank == m:
            break
    return rank


def _exact_pow2_rational_bracket(alpha: Fraction, prec_bits: int = 128) -> tuple[Fraction, Fraction]:
    """Rigorous exact rational bracket ``lo <= 2^alpha <= hi`` with width ``<= 2^(floor(alpha) - prec_bits)``."""
    p = alpha.numerator
    q = alpha.denominator
    int_part, rem = divmod(p, q)
    # 2^alpha = 2^int_part * (2^rem)^(1/q), with 0 <= rem < q
    scale = Fraction(1 << int_part, 1) if int_part >= 0 else Fraction(1, 1 << (-int_part))
    if rem == 0:
        return scale, scale
    # Compute integer a = floor( (2^rem)^(1/q) * 2^prec_bits ) via exact binary search:
    #   a^q <= 2^(rem + q * prec_bits) < (a + 1)^q
    target = 1 << (rem + q * prec_bits)
    lo_i = 1 << prec_bits
    hi_i = 1 << (prec_bits + 1)
    while lo_i + 1 < hi_i:
        mid = (lo_i + hi_i) >> 1
        if pow(mid, q) <= target:
            lo_i = mid
        else:
            hi_i = mid
    denom = 1 << prec_bits
    lo_f = scale * Fraction(lo_i, denom)
    hi_f = scale * Fraction(lo_i + 1, denom)
    return lo_f, hi_f


def _exact_rank_z_meets_two_error_floor(rank_z: int, rank_y: int, b: int, q: int, eps_sq: Fraction) -> tuple[bool, bool]:
    """Exact decision of ``rank_z >= (1 - eps^2) * rank_y * (q - log2(1 + eps / sqrt(1 - eps^2))) / (q + b)``.

    Returns ``(holds, exact_decided)`` using exact rational arithmetic and integer-root brackets (zero float slack).
    """
    if rank_y == 0:
        return True, True
    one_m = Fraction(1) - eps_sq
    if one_m <= 0:
        return False, True
    # Rearranged exact condition:
    #   log2(1 + eps / sqrt(1 - eps^2)) >= q - rank_z * (q + b) / (one_m * rank_y) =: alpha
    alpha = Fraction(q, 1) - Fraction(rank_z * (q + b), 1) / (one_m * rank_y)
    if alpha <= 0:
        return True, True
    # Exact check: 1 + eps / sqrt(1 - eps^2) >= 2^alpha
    # <=> eps / sqrt(1 - eps^2) >= 2^alpha - 1  (both sides >= 0 since alpha > 0)
    # <=> eps^2 >= (2^alpha - 1)^2 * (1 - eps^2)
    pow_lo, pow_hi = _exact_pow2_rational_bracket(alpha, prec_bits=128)
    rhs_hi = (pow_hi - Fraction(1)) ** 2 * one_m
    rhs_lo = (pow_lo - Fraction(1)) ** 2 * one_m
    if eps_sq >= rhs_hi:
        return True, True
    if eps_sq < rhs_lo:
        return False, True
    # Increase precision once if extraordinarily close
    pow_lo, pow_hi = _exact_pow2_rational_bracket(alpha, prec_bits=256)
    rhs_hi = (pow_hi - Fraction(1)) ** 2 * one_m
    rhs_lo = (pow_lo - Fraction(1)) ** 2 * one_m
    if eps_sq >= rhs_hi:
        return True, True
    if eps_sq < rhs_lo:
        return False, True
    return False, False


def two_error_rank_floor(r: int, b: int, q: int, eps: float) -> float:
    """Floating-point diagnostic formula for ``two_error_flattening_rank_lower_bound``.

    Returns `max(0.0, (1 - eps^2) * r * (q - log2(1 + eps / sqrt(1 - eps^2))) / (q + b))`.
    """
    if r < 0 or b < 0 or q < 1:
        raise ValueError(f"Expected r >= 0, b >= 0, q >= 1; got {(r, b, q)}")
    if not (0.0 <= eps < 1.0):
        raise ValueError(f"Expected 0 <= eps < 1; got {eps}")
    if r == 0:
        return 0.0
    one_m = 1.0 - eps * eps
    num = float(q) - math.log2(1.0 + eps / math.sqrt(one_m))
    if num <= 0.0:
        return 0.0
    return one_m * float(r) * (num / float(q + b))


def audit_two_error_decomposition(
    Y: Any,
    Z: Any,
    G: Any,
    b: int,
    q: int,
    *,
    tol: float | None = None,
    rank_tol: float | None = None,
) -> Dict[str, Any]:
    """Exact-arithmetic audit of a two-error matrix decomposition ``Y = Z + G + E``.

    Checks (in exact ``Fraction`` / arbitrary-precision integer arithmetic, zero float64 tolerance):
      - ``Z in 2^{-b} Z`` entrywise (``(2^b * Z_ij).denominator == 1``),
      - ``G in 2^q Z`` entrywise (``(2^{-q} * G_ij).denominator == 1``),
      - Exact relative Frobenius error squared ``eps^2 = ||Y - Z - G||_F^2 / ||Y||_F^2 < 1``,
      - Exact Q-ranks ``rank(Y), rank(Z), rank(Z + G)`` via integer-scaled Gaussian elimination,
      - Exact inequality ``rank(Z + G) >= (1 - eps^2) * rank(Y)``,
      - Exact rational-interval verification of ``rank(Z) >= two_error_rank_floor(rank(Y), b, q, eps)``.
    """
    _ = tol, rank_tol  # Retained solely for backward-compatible call signatures; exact arithmetic uses zero slack.
    if isinstance(b, bool) or isinstance(q, bool) or not isinstance(b, int) or not isinstance(q, int):
        raise ValueError(f"Expected strict integer b >= 0 and q >= 1; got {(b, q)}")
    if b < 0 or q < 1:
        raise ValueError(f"Expected b >= 0 and q >= 1; got {(b, q)}")

    Y_q = _matrix_to_exact_fractions(Y, field="Y")
    Z_q = _matrix_to_exact_fractions(Z, field="Z")
    G_q = _matrix_to_exact_fractions(G, field="G")
    nrows, ncols = len(Y_q), len(Y_q[0])
    if len(Z_q) != nrows or len(Z_q[0]) != ncols or len(G_q) != nrows or len(G_q[0]) != ncols:
        raise ValueError("Y, Z, G must be 2D arrays of identical shape")

    norm_Y_sq = sum((x * x for row in Y_q for x in row), Fraction(0))
    if norm_Y_sq == 0:
        raise ValueError("Target matrix Y must be nonzero")

    ZG_q = [[Z_q[i][j] + G_q[i][j] for j in range(ncols)] for i in range(nrows)]
    norm_E_sq = sum(((Y_q[i][j] - ZG_q[i][j]) ** 2 for i in range(nrows) for j in range(ncols)), Fraction(0))
    eps_sq = norm_E_sq / norm_Y_sq
    eps_valid = eps_sq < Fraction(1)

    scale_Z = Fraction(1 << b, 1)
    scale_G = Fraction(1, 1 << q)
    max_Z_grid_err = Fraction(0)
    grid_Z_ok = True
    for row in Z_q:
        for x in row:
            sx = x * scale_Z
            if sx.denominator != 1:
                grid_Z_ok = False
                nearest = round(sx)
                err = abs(sx - Fraction(nearest, 1))
                if err > max_Z_grid_err:
                    max_Z_grid_err = err

    max_G_grid_err = Fraction(0)
    mod_G_ok = True
    for row in G_q:
        for x in row:
            sx = x * scale_G
            if sx.denominator != 1:
                mod_G_ok = False
                nearest = round(sx)
                err = abs(sx - Fraction(nearest, 1))
                if err > max_G_grid_err:
                    max_G_grid_err = err

    rank_Y = _exact_fraction_matrix_rank(Y_q)
    rank_Z = _exact_fraction_matrix_rank(Z_q)
    rank_ZG = _exact_fraction_matrix_rank(ZG_q)

    min_zg_rank_exact = (Fraction(1) - eps_sq) * rank_Y if eps_valid else Fraction(0)
    rank_ZG_ok = eps_valid and (Fraction(rank_ZG, 1) >= min_zg_rank_exact)
    if eps_valid:
        rank_Z_ok, rank_Z_exact_decided = _exact_rank_z_meets_two_error_floor(rank_Z, rank_Y, b, q, eps_sq)
    else:
        rank_Z_ok, rank_Z_exact_decided = False, True

    eps_float = math.sqrt(float(eps_sq))
    floor_float = two_error_rank_floor(rank_Y, b, q, eps_float) if eps_valid else 0.0
    margin_float = float(rank_Z) - floor_float

    return {
        "passed": bool(grid_Z_ok and mod_G_ok and eps_valid and rank_Z_ok and rank_ZG_ok),
        "eps": eps_float,
        "eps_sq_exact": str(eps_sq),
        "eps_valid": eps_valid,
        "grid_Z_ok": grid_Z_ok,
        "grid_Z_err": float(max_Z_grid_err),
        "grid_Z_err_exact": str(max_Z_grid_err),
        "mod_G_ok": mod_G_ok,
        "mod_G_err": float(max_G_grid_err),
        "mod_G_err_exact": str(max_G_grid_err),
        "rank_Y": rank_Y,
        "rank_Z": rank_Z,
        "rank_ZG": rank_ZG,
        "min_zg_rank": float(min_zg_rank_exact),
        "min_zg_rank_exact": str(min_zg_rank_exact),
        "rank_floor": floor_float,
        "margin": margin_float,
        "rank_Z_exact_decided": rank_Z_exact_decided,
        "exact_arithmetic_certified": True,
        "numerical_diagnostic_only": {
            "eps_float": eps_float,
            "rank_floor_float": floor_float,
            "margin_float": margin_float,
        },
    }


def _exact_fraction_rref_rank_and_det(mat: Sequence[Sequence[Fraction]]) -> Tuple[int, Fraction]:
    """Exact Gaussian elimination over `ℚ` returning `(rank, det)` for a square matrix."""
    n = len(mat)
    if n == 0:
        return 0, Fraction(1)
    A = [[Fraction(x) for x in row] for row in mat]
    if any(len(row) != n for row in A):
        raise ValueError("Expected square matrix")
    det = Fraction(1)
    rank = 0
    for col in range(n):
        pivot = None
        for r in range(rank, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            det = Fraction(0)
            continue
        if pivot != rank:
            A[rank], A[pivot] = A[pivot], A[rank]
            det = -det
        pv = A[rank][col]
        det *= pv
        for r in range(rank + 1, n):
            if A[r][col] != 0:
                factor = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= factor * A[rank][c]
        rank += 1
    if rank < n:
        det = Fraction(0)
    return rank, det


def audit_exact_minor_divisibility(
    Z_sub: Sequence[Sequence[Fraction]],
    G_sub: Sequence[Sequence[Fraction]],
    b: int,
    q: int,
) -> Dict[str, Any]:
    """Exact `Fraction` audit of `two_error_minor_divisibility_lower_bound`.

    Verifies `2^b * Z_sub ∈ ℤ`, `2^{-q} * G_sub ∈ ℤ`, and `|det(Z_sub + G_sub)| ≥ 2^{q(s-R) - bR}`.
    """
    s = len(Z_sub)
    if s == 0 or len(G_sub) != s:
        raise ValueError("Expected nonempty square matrices of identical size")
    if b < 0 or q < 1:
        raise ValueError(f"Expected b >= 0 and q >= 1; got {(b, q)}")
    scale_Z = Fraction(2 ** b, 1)
    scale_G = Fraction(1, 2 ** q)

    grid_Z_ok = all((Fraction(x) * scale_Z).denominator == 1 for row in Z_sub for x in row)
    mod_G_ok = all((Fraction(x) * scale_G).denominator == 1 for row in G_sub for x in row)

    R, _ = _exact_fraction_rref_rank_and_det(Z_sub)
    ZG = [[Fraction(Z_sub[i][j]) + Fraction(G_sub[i][j]) for j in range(s)] for i in range(s)]
    _, det_ZG = _exact_fraction_rref_rank_and_det(ZG)
    abs_det = abs(det_ZG)

    exp = q * (s - R) - b * R
    div_floor = Fraction(2 ** exp, 1) if exp >= 0 else Fraction(1, 2 ** (-exp))
    nonzero_ok = abs_det > 0
    bound_ok = nonzero_ok and (abs_det >= div_floor)

    return {
        "passed": bool(grid_Z_ok and mod_G_ok and bound_ok),
        "s": s,
        "R": R,
        "grid_Z_ok": grid_Z_ok,
        "mod_G_ok": mod_G_ok,
        "det_ZG": det_ZG,
        "abs_det": abs_det,
        "div_floor": div_floor,
        "ratio": (abs_det / div_floor) if (nonzero_ok and div_floor > 0) else Fraction(0),
    }


def audit_dyadic_halving_table(
    alpha: float | Fraction | int,
    gamma: float | Fraction | int,
    N0a: float | Fraction | int,
    N0b: float | Fraction | int,
    N1a: float | Fraction | int,
    N1b: float | Fraction | int,
    *,
    shift_override: float | Fraction | int | None = None,
) -> Dict[str, Any]:
    """Exact ``Fraction`` audit of Paper 5 ``Prop 10.1`` 2x2 CAR dyadic halving ``max(F(NU), F(NV)) <= F_{gamma/2}(N)``."""
    a_q = _to_exact_fraction(alpha, field="alpha")
    g_q = _to_exact_fraction(gamma, field="gamma")
    n0a_q = _to_exact_fraction(N0a, field="N0a")
    n0b_q = _to_exact_fraction(N0b, field="N0b")
    n1a_q = _to_exact_fraction(N1a, field="N1a")
    n1b_q = _to_exact_fraction(N1b, field="N1b")

    valid_params = (Fraction(0) <= a_q <= Fraction(1)) and (Fraction(0) <= g_q <= a_q * (Fraction(1) - a_q))
    c_q = ((n0a_q - n0b_q) + (n1a_q - n1b_q)) / Fraction(2) if shift_override is None else _to_exact_fraction(shift_override, field="shift_override")

    def F(a0: Fraction, b0: Fraction, a1: Fraction, b1: Fraction, g: Fraction) -> Fraction:
        return (Fraction(1) - a_q) * a0 + a_q * b1 + g * ((a1 - b1) - (a0 - b0))

    FU = F(min(n0a_q, n0b_q + c_q), n0b_q, min(n1a_q, n1b_q + c_q), n1b_q, g_q)
    FV = F(n0a_q, min(n0b_q, n0a_q - c_q), n1a_q, min(n1b_q, n1a_q - c_q), g_q)
    rhs = F(n0a_q, n0b_q, n1a_q, n1b_q, g_q / Fraction(2))
    lhs = max(FU, FV)
    slack = rhs - lhs
    return {
        "passed": bool(valid_params and (lhs <= rhs)),
        "valid_params": valid_params,
        "c": float(c_q),
        "c_exact": str(c_q),
        "FU": float(FU),
        "FV": float(FV),
        "lhs": float(lhs),
        "rhs": float(rhs),
        "slack": float(slack),
        "lhs_exact": str(lhs),
        "rhs_exact": str(rhs),
        "slack_exact": str(slack),
        "exact_arithmetic_certified": True,
    }


def audit_quadratic_copy_selector(
    x: Sequence[int],
    y: Sequence[int],
    i: Sequence[int],
) -> Dict[str, Any]:
    """Exact integer audit of Paper 5 `Lem 10.2` quadratic-weight copying selector."""
    if not (len(x) == len(y) == len(i)):
        raise ValueError("x, y, i must have identical length")
    total_weight = 0
    sq_diff_sum = 0
    for idx_k, (xt, yt, it) in enumerate(zip(x, y, i, strict=True)):
        for name_c, val_c in (("x", xt), ("y", yt), ("i", it)):
            if isinstance(val_c, (bool, np.bool_)) or not isinstance(val_c, (int, np.integer)):
                raise ValueError(f"audit_quadratic_copy_selector: {name_c}[{idx_k}] must be strict int, got {type(val_c).__name__}({val_c!r})")
        xi, yi, ii = int(xt), int(yt), int(it)
        ji = ii + yi
        w_a = xi * xi + 2 * xi * ii
        w_z = yi * yi
        w_b = -2 * xi * ji
        total_weight += w_a + w_z + w_b
        sq_diff_sum += (xi - yi) * (xi - yi)
    exact_match = all(int(a) == int(b) for a, b in zip(x, y))
    identity_ok = (total_weight == sq_diff_sum)
    selector_ok = (total_weight == 0) == exact_match
    return {
        "passed": bool(identity_ok and selector_ok),
        "total_weight": total_weight,
        "sq_diff_sum": sq_diff_sum,
        "exact_match": exact_match,
        "exact_arithmetic_certified": True,
    }


def build_ghz_and_little_cw(d: int) -> Tuple[np.ndarray, np.ndarray]:
    """Construct exact 3-tensors `GHZ_d` and `littleCW_d` of shape `(d, d, d)`."""
    if isinstance(d, (bool, np.bool_)) or not isinstance(d, (int, np.integer)) or int(d) < 2:
        raise ValueError(f"Expected strict integer d >= 2; got {d!r}")
    d = int(d)
    ghz = np.zeros((d, d, d), dtype=np.int64)
    cw = np.zeros((d, d, d), dtype=np.int64)
    for j in range(d):
        ghz[j, j, j] = 1
    for j in range(1, d):
        cw[0, j, j] = 1
        cw[j, 0, j] = 1
        cw[j, j, 0] = 1
    return ghz, cw


def _exact_sparse_binary_rank(rows_cols: list[set[int]]) -> int:
    """Exact rank over Q for sparse {0,1} row matrices via exact Fraction elimination on active columns."""
    used_cols = sorted({c for s in rows_cols for c in s})
    if not used_cols:
        return 0
    col_map = {c: idx for idx, c in enumerate(used_cols)}
    # Notice: if every row has a unique active column (unit pivot), rank == number of distinct unit pivots;
    # otherwise fall back to exact sparse integer Gaussian elimination.
    mat: list[dict[int, Fraction]] = [{col_map[c]: Fraction(1) for c in s} for s in rows_cols if s]
    pivots: dict[int, dict[int, Fraction]] = {}
    for row in mat:
        cur = dict(row)
        while cur:
            lead = min(cur.keys())
            if lead not in pivots:
                lv = cur[lead]
                pivots[lead] = {k: v / lv for k, v in cur.items()}
                break
            piv_row = pivots[lead]
            fac = cur[lead]
            for k, pv in piv_row.items():
                nv = cur.get(k, Fraction(0)) - fac * pv
                if nv == 0:
                    cur.pop(k, None)
                else:
                    cur[k] = nv
    return len(pivots)


def _three_cut_ranks(T: np.ndarray) -> Tuple[int, int, int]:
    """Exact Q-ranks of all 3 matricizations (zero float64 SVD tolerance)."""
    d0, d1, d2 = T.shape
    nz = np.argwhere(T != 0)
    rows0: list[set[int]] = [set() for _ in range(d0)]
    rows1: list[set[int]] = [set() for _ in range(d1)]
    rows2: list[set[int]] = [set() for _ in range(d2)]
    for i0, i1, i2 in nz:
        a, b, c = int(i0), int(i1), int(i2)
        rows0[a].add(b * d2 + c)
        rows1[b].add(a * d2 + c)
        rows2[c].add(a * d1 + b)
    return (
        _exact_sparse_binary_rank(rows0),
        _exact_sparse_binary_rank(rows1),
        _exact_sparse_binary_rank(rows2),
    )


def audit_ghz_vs_little_cw(d: int) -> Dict[str, Any]:
    """Exact-arithmetic verification of cut-rank equality ``d`` on all 3 cuts vs. diverging spectral separation."""
    if isinstance(d, (bool, np.bool_)) or not isinstance(d, (int, np.integer)) or int(d) < 2:
        raise ValueError(f"Expected strict integer d >= 2; got {d!r}")
    d = int(d)
    ghz, cw = build_ghz_and_little_cw(d)
    cuts_ghz = _three_cut_ranks(ghz)
    cuts_cw = _three_cut_ranks(cw)
    cuts_equal_d = (cuts_ghz == (d, d, d)) and (cuts_cw == (d, d, d))

    # Exact algebraic equivalents of the logarithmic spectral separation inequalities:
    #   1. spectral_gap >= asymptotic_floor  <=>  log2(d) >= log2(d - 1)  <=>  d >= d - 1
    #   2. spectral_gap > 0  <=>  (3/2)*log2(d) > log2(d - 1) + (3/2)*log2(3)  <=>  d^3 > 27 * (d - 1)^2
    gap_exceeds_floor = (d >= d - 1)
    strictly_separated_exact = (d ** 3) > 27 * ((d - 1) ** 2)

    w_ghz = 1.5 * math.log2(float(d))
    p_cw_ceiling = math.log2(float(d - 1)) + 1.5 * math.log2(3.0)
    spectral_gap = w_ghz - p_cw_ceiling
    asymptotic_floor = 0.5 * math.log2(float(d)) - 1.5 * math.log2(3.0)

    return {
        "passed": bool(cuts_equal_d and gap_exceeds_floor),
        "d": d,
        "cuts_ghz": cuts_ghz,
        "cuts_cw": cuts_cw,
        "w_ghz": w_ghz,
        "p_cw_ceiling": p_cw_ceiling,
        "spectral_gap": spectral_gap,
        "asymptotic_floor": asymptotic_floor,
        "strictly_separated": strictly_separated_exact,
        "separation_lhs_int": d ** 3,
        "separation_rhs_int": 27 * ((d - 1) ** 2),
        "exact_arithmetic_certified": True,
        "numerical_diagnostic_only": {
            "w_ghz": w_ghz,
            "p_cw_ceiling": p_cw_ceiling,
            "spectral_gap": spectral_gap,
            "asymptotic_floor": asymptotic_floor,
        },
    }
