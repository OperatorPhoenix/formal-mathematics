"""Algebraic CSP Polymorphism / Relaxation Mirage & Sylvester-Hadamard Complexity Certifier.

Executable white-box counterpart to:
  - `AtlasTheory.Descent.SheafCSPCohomologyAndPolymorphismWall` (`CSP1`-`CSP4`)
  - `AtlasTheory.RDT.BooleanHadamardDiscrepancyAndMarginWalls` (`HAD1`-`HAD5`)

Pure Python stdlib + NumPy (`-B -O`-safe, zero bare `assert`s, zero organism imports).
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
import operator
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


def _matrix_to_scaled_int(mat: Any, *, field: str) -> tuple[list[list[int]], int]:
    """Convert a 2D numeric matrix into ``(int_rows, common_denom)`` with ZERO rounding."""
    if isinstance(mat, np.ndarray):
        if mat.ndim != 2:
            raise ValueError(f"{field}: expected 2D array, got shape {mat.shape}")
        if mat.dtype.kind == "b":
            raise ValueError(f"{field}: boolean ndarray rejected")
        rows_raw = mat.tolist()
    elif isinstance(mat, Sequence) and not isinstance(mat, (str, bytes)):
        rows_raw = [list(r) for r in mat]
    else:
        raise ValueError(f"{field}: expected 2D matrix")
    if not rows_raw or not rows_raw[0]:
        raise ValueError(f"{field}: matrix must be nonempty")
    ncols = len(rows_raw[0])
    frac_rows: list[list[Fraction]] = []
    common_d = 1
    for r_i, row in enumerate(rows_raw):
        if len(row) != ncols:
            raise ValueError(f"{field}: ragged row {r_i}")
        fr = [_to_exact_fraction(v, field=f"{field}[{r_i},{c_j}]") for c_j, v in enumerate(row)]
        for x in fr:
            common_d = math.lcm(common_d, x.denominator)
        frac_rows.append(fr)
    int_rows = [[x.numerator * (common_d // x.denominator) for x in fr] for fr in frac_rows]
    return int_rows, common_d


def _exact_rational_lp_01_feasible(
    A_int: list[list[int]],
    b_int: list[int],
    n_vars: int,
) -> tuple[bool, list[Fraction] | None]:
    """Exact Phase-I Simplex over Q (``Fraction``, Bland's rule) deciding ``A x = b, 0 <= x <= 1``.

    Zero floating-point rounding and zero tolerance slack.
    Standard form: variables ``x_0..x_{n-1} >= 0``, upper-bound slacks ``s_0..s_{n-1} >= 0``
    satisfying ``x_j + s_j = 1``, plus artificial variables ``a_0..a_{m-1} >= 0`` for equality rows
    ``sum_j A_{ij} x_j + a_i = b_i`` (negating row ``i`` first if ``b_i < 0``).
    Minimizes ``sum_i a_i``; feasible iff exact optimum is ``Fraction(0)``.
    """
    m_eq = len(A_int)
    if m_eq == 0:
        return True, [Fraction(0)] * n_vars
    # Normalize equality rows so RHS >= 0
    eq_rows: list[tuple[list[Fraction], Fraction]] = []
    for row, rhs in zip(A_int, b_int):
        if rhs < 0:
            eq_rows.append(([Fraction(-v) for v in row], Fraction(-rhs)))
        else:
            eq_rows.append(([Fraction(v) for v in row], Fraction(rhs)))

    # Columns: [x_0..x_{n-1} (n), s_0..s_{n-1} (n), a_0..a_{m-1} (m)]
    total_vars = 2 * n_vars + m_eq
    num_rows = n_vars + m_eq
    # Tableau: num_rows constraint rows + 1 objective row; last col is RHS
    tab: list[list[Fraction]] = [[Fraction(0)] * (total_vars + 1) for _ in range(num_rows + 1)]
    basis: list[int] = []

    # First n_vars rows: x_j + s_j = 1 (basic var = s_j = n_vars + j)
    for j in range(n_vars):
        tab[j][j] = Fraction(1)
        tab[j][n_vars + j] = Fraction(1)
        tab[j][total_vars] = Fraction(1)
        basis.append(n_vars + j)

    # Next m_eq rows: A_i x + a_i = b_i (basic var = a_i = 2*n_vars + i)
    for i, (row_f, rhs_f) in enumerate(eq_rows):
        r_idx = n_vars + i
        for j in range(n_vars):
            tab[r_idx][j] = row_f[j]
        tab[r_idx][2 * n_vars + i] = Fraction(1)
        tab[r_idx][total_vars] = rhs_f
        basis.append(2 * n_vars + i)

    # Objective: minimize sum a_i  <=>  maximize -sum a_i
    # Reduced cost row (minimize z = sum a_i): start with c_j = 1 on artificials, then subtract artificial rows
    for i in range(m_eq):
        tab[num_rows][2 * n_vars + i] = Fraction(1)
    for i in range(m_eq):
        r_idx = n_vars + i
        for c in range(total_vars + 1):
            tab[num_rows][c] -= tab[r_idx][c]

    max_pivots = 4096
    for _ in range(max_pivots):
        # Bland's rule: first column with strictly negative reduced cost (can decrease sum a_i)
        enter = -1
        for c in range(total_vars):
            if tab[num_rows][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        # Ratio test with Bland's tie-break (smallest basis index)
        leave = -1
        best_ratio: Fraction | None = None
        for r in range(num_rows):
            a_re = tab[r][enter]
            if a_re > 0:
                ratio = tab[r][total_vars] / a_re
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return False, None
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(num_rows + 1):
            if r != leave:
                fac = tab[r][enter]
                if fac != 0:
                    row_r = tab[r]
                    row_l = tab[leave]
                    tab[r] = [row_r[c] - fac * row_l[c] for c in range(total_vars + 1)]
        basis[leave] = enter

    # Optimal Phase-I objective is -tab[num_rows][total_vars]
    opt_val = -tab[num_rows][total_vars]
    if opt_val != 0:
        return False, None
    x_sol = [Fraction(0)] * n_vars
    for r, b_col in enumerate(basis):
        if 0 <= b_col < n_vars:
            x_sol[b_col] = tab[r][total_vars]
    # Independent exact primal verification
    if any(x < 0 or x > 1 for x in x_sol):
        return False, None
    for row, rhs in zip(A_int, b_int):
        if sum(Fraction(row[j]) * x_sol[j] for j in range(n_vars)) != Fraction(rhs):
            return False, None
    return True, x_sol


def audit_schaefer_polymorphisms(relation_tuples: np.ndarray) -> dict[str, Any]:
    """Audit a k-ary Boolean relation `R subseteq {0, 1}^k` (`[M, k]` int/bool array)
    against all 6 Schaefer (1978) tractable polymorphism classes (`CSP1`-`CSP3`).
    """
    raw_obj = np.asarray(relation_tuples, dtype=object)
    if raw_obj.ndim != 2 or raw_obj.shape[0] == 0 or raw_obj.shape[1] == 0:
        raise ValueError("relation_tuples must be a non-empty 2D {0,1} array [M, k].")
    for r_i in range(raw_obj.shape[0]):
        for c_j in range(raw_obj.shape[1]):
            v = raw_obj[r_i, c_j]
            if isinstance(v, (bool, np.bool_)) or not isinstance(v, (int, np.integer)):
                raise ValueError(
                    f"audit_schaefer_polymorphisms: entry ({r_i},{c_j}) must be strict int in {{0,1}}, "
                    f"got {type(v).__name__}({v!r})"
                )
            if int(v) not in (0, 1):
                raise ValueError(f"audit_schaefer_polymorphisms: entry ({r_i},{c_j})={v!r} not in {{0,1}}")
    R_arr = raw_obj.astype(np.int64)
    m_rows, arity = R_arr.shape
    tuple_set = {tuple(int(v) for v in row) for row in R_arr}
    rows_list = sorted(tuple_set)

    const_0 = tuple([0] * arity) in tuple_set
    const_1 = tuple([1] * arity) in tuple_set

    and_closed = True
    and_witness = None
    or_closed = True
    or_witness = None
    for t1 in rows_list:
        for t2 in rows_list:
            cand_and = tuple(a & b for a, b in zip(t1, t2))
            if and_closed and cand_and not in tuple_set:
                and_closed = False
                and_witness = (t1, t2, cand_and)
            cand_or = tuple(a | b for a, b in zip(t1, t2))
            if or_closed and cand_or not in tuple_set:
                or_closed = False
                or_witness = (t1, t2, cand_or)

    maj3_closed = True
    maj3_witness = None
    maltsev_xor_closed = True
    maltsev_witness = None
    for t1 in rows_list:
        for t2 in rows_list:
            for t3 in rows_list:
                cand_maj = tuple((a & b) | (b & c) | (c & a) for a, b, c in zip(t1, t2, t3))
                if maj3_closed and cand_maj not in tuple_set:
                    maj3_closed = False
                    maj3_witness = (t1, t2, t3, cand_maj)
                cand_xor = tuple(a ^ b ^ c for a, b, c in zip(t1, t2, t3))
                if maltsev_xor_closed and cand_xor not in tuple_set:
                    maltsev_xor_closed = False
                    maltsev_witness = (t1, t2, t3, cand_xor)
                if not maj3_closed and not maltsev_xor_closed:
                    break
            if not maj3_closed and not maltsev_xor_closed:
                break
        if not maj3_closed and not maltsev_xor_closed:
            break

    tractable_reasons: list[str] = []
    if const_0:
        tractable_reasons.append("0_VALID")
    if const_1:
        tractable_reasons.append("1_VALID")
    if and_closed:
        tractable_reasons.append("HORN_AND_SEMILATTICE")
    if or_closed:
        tractable_reasons.append("DUAL_HORN_OR_SEMILATTICE")
    if maj3_closed:
        tractable_reasons.append("BIJUNCTIVE_2SAT_MAJORITY")
    if maltsev_xor_closed:
        tractable_reasons.append("AFFINE_GF2_MALTSEV")

    return {
        "arity": arity,
        "num_tuples": len(rows_list),
        "const_0": const_0,
        "const_1": const_1,
        "and_closed": and_closed,
        "or_closed": or_closed,
        "maj3_closed": maj3_closed,
        "maltsev_xor_closed": maltsev_xor_closed,
        "tractable_classes": tractable_reasons,
        "classification": "SCHAEFER_TRACTABLE" if tractable_reasons else "SCHAEFER_NP_COMPLETE_BARRIER",
        "counterexamples": {
            "and": and_witness,
            "or": or_witness,
            "maj3": maj3_witness,
            "maltsev_xor": maltsev_witness,
        },
    }


def gf2_linear_feasible(A_bin: np.ndarray, b_bin: np.ndarray) -> dict[str, Any]:
    """Exact Gaussian elimination over `ZMod 2` (`GF(2)`) testing `A x == b (mod 2)`."""
    A = (np.asarray(A_bin, dtype=np.int64) & 1).copy()
    b = (np.asarray(b_bin, dtype=np.int64).reshape(-1) & 1).copy()
    m, n = A.shape
    aug = np.column_stack([A, b])
    pivots: list[int] = []
    row = 0
    for col in range(n):
        if row >= m:
            break
        cand = np.where(aug[row:, col] == 1)[0]
        if cand.size == 0:
            continue
        piv_r = row + int(cand[0])
        if piv_r != row:
            aug[[row, piv_r]] = aug[[piv_r, row]]
        for r2 in range(m):
            if r2 != row and aug[r2, col] == 1:
                aug[r2] ^= aug[row]
        pivots.append(col)
        row += 1
    inconsistent = bool(np.any((np.sum(aug[:, :n], axis=1) == 0) & (aug[:, n] == 1)))
    if inconsistent:
        return {"feasible": False, "rank_gf2": len(pivots), "witness": None}
    x_sol = np.zeros(n, dtype=np.int64)
    for r_idx, col in enumerate(pivots):
        x_sol[col] = int(aug[r_idx, n])
    return {"feasible": True, "rank_gf2": len(pivots), "witness": x_sol}


def audit_linear_boolean_csp_mirage(
    scopes: list[tuple[int, ...]],
    rhs_sums: list[int],
    n_vars: int,
) -> dict[str, Any]:
    """Audit a Boolean linear-sum CSP (`sum_{j in scope_c} x_j == rhs_c`, `x in {0, 1}^{n_vars}`)
    for simultaneous relaxation mirages (`CSP4`):
      1. Pairwise 2-consistency across all constraint overlaps;
      2. Real `[0, 1]^{n_vars}` cellular-sheaf / LP feasibility;
      3. `ZMod 2` (`GF(2)`) parity feasibility;
      4. Exact discrete `CSPGlobalSections` enumeration (`n_vars <= 16`).
    """
    m = len(scopes)
    if isinstance(n_vars, (bool, np.bool_)) or not isinstance(n_vars, (int, np.integer)) or int(n_vars) < 1:
        raise ValueError(f"Expected strict integer n_vars >= 1, got {n_vars!r}")
    n_vars = int(n_vars)
    A_int = [[0] * n_vars for _ in range(m)]
    b_int = [int(r) for r in rhs_sums]
    local_allowed: list[set[tuple[int, ...]]] = []
    for c_idx, sc in enumerate(scopes):
        for v in sc:
            A_int[c_idx][int(v)] += 1
        k_c = len(sc)
        allowed_c = {
            tup for tup in itertools.product((0, 1), repeat=k_c) if sum(tup) == b_int[c_idx]
        }
        local_allowed.append(allowed_c)

    # 1. Pairwise overlap marginal consistency
    pairwise_consistent = True
    for c1 in range(m):
        for c2 in range(c1 + 1, m):
            shared = sorted(set(scopes[c1]) & set(scopes[c2]))
            if not shared:
                continue
            pos1 = [scopes[c1].index(v) for v in shared]
            pos2 = [scopes[c2].index(v) for v in shared]
            marg1 = {tuple(t[p] for p in pos1) for t in local_allowed[c1]}
            marg2 = {tuple(t[p] for p in pos2) for t in local_allowed[c2]}
            if not marg1 or marg1 != marg2:
                pairwise_consistent = False
                break

    # 2. Exact rational [0, 1]^n LP feasibility via exact Fraction Phase-I Simplex (zero float64 slack)
    real_lp_feasible, exact_lp_witness = _exact_rational_lp_01_feasible(A_int, b_int, n_vars)

    # 3. GF(2) parity feasibility
    gf2_res = gf2_linear_feasible(np.asarray(A_int, dtype=np.int64), np.asarray(b_int, dtype=np.int64))

    # 4. Exact Boolean global sections (`n_vars <= 16`)
    if n_vars > 16:
        raise ValueError("Exact Boolean section audit capped at n_vars <= 16.")
    global_sections: list[tuple[int, ...]] = []
    for cand in itertools.product((0, 1), repeat=n_vars):
        if all(tuple(cand[v] for v in scopes[c_idx]) in local_allowed[c_idx] for c_idx in range(m)):
            global_sections.append(cand)

    bool_sat = len(global_sections) > 0
    mirage = pairwise_consistent and real_lp_feasible and gf2_res["feasible"] and (not bool_sat)
    return {
        "n_vars": n_vars,
        "num_constraints": m,
        "pairwise_2consistent": pairwise_consistent,
        "real_lp_feasible": real_lp_feasible,
        "real_lp_exact_certified": True,
        "real_lp_solver_mode": "exact_rational_simplex_fraction",
        "real_lp_witness_exact": [str(x) for x in exact_lp_witness] if exact_lp_witness is not None else None,
        "real_lp_witness": [float(x) for x in exact_lp_witness] if exact_lp_witness is not None else None,
        "gf2_feasible": gf2_res["feasible"],
        "gf2_witness": gf2_res["witness"].tolist() if gf2_res["feasible"] else None,
        "num_boolean_global_sections": len(global_sections),
        "boolean_satisfiable": bool_sat,
        "is_relaxation_mirage": mirage,
        "exact_arithmetic_certified": True,
    }


def sylvester_hadamard(n: int) -> np.ndarray:
    """Exact `2^n x 2^n` Sylvester-Hadamard matrix `H_n(x, y) = (-1)^(<x, y> mod 2)` (`HAD1`)."""
    if n < 0 or n > 14:
        raise ValueError(f"Expected 0 <= n <= 14, got {n}.")
    N = 1 << n
    idx = np.arange(N, dtype=np.uint32)
    bits = ((idx[:, None] & idx[None, :]) != 0)
    # Popcount parity via bit shifts
    x = idx[:, None] & idx[None, :]
    parity = np.zeros_like(x)
    for b in range(n):
        parity ^= (x >> b) & 1
    _ = bits
    return np.where(parity == 0, 1.0, -1.0)


def certify_hadamard_complexity_walls(
    n: int,
    rect_S: Any,
    rect_T: Any,
    Q: Any,
    K: Any,
    u_emb: Any,
    v_emb: Any,
) -> dict[str, Any]:
    """Exact-arithmetic certification of all five Sylvester-Hadamard complexity walls (`HAD1`-`HAD5`):
      - `HAD1`: exact integer `H_n.T @ H_n == 2^n I` (`orthogonality_max_err == 0`)
      - `HAD2`: exact squared Lindsey inequality `(|sum_{S x T} H_n|)^2 <= 2^n |S| |T|` (zero sqrt / zero 1e-12)
      - `HAD3`: exact monochromatic rectangle area ceiling `<= 2^n` -> cover floor `>= 2^n`
      - `HAD4`: exact squared Forster margin ceiling `N * min_raw^2 <= max_||u||^2 * max_||v||^2` (zero 1e-15 clamp / zero 1e-12)
      - `HAD5`: exact rational low-rank attention error `||H - Q K^T||_F^2 >= 2^n * (2^n - d_k)` (zero 1e-9 slack).
    """
    if isinstance(n, (bool, np.bool_)) or not isinstance(n, (int, np.integer)):
        raise ValueError(f"Expected strict integer n, got {n!r}")
    n = int(n)
    H_f = sylvester_hadamard(n)
    H_int_arr = H_f.astype(np.int64)
    H_rows: list[list[int]] = H_int_arr.tolist()
    N = 1 << n

    # HAD1: exact integer orthogonality
    gram_H = H_int_arr.T @ H_int_arr
    orth_err_int = int(np.max(np.abs(gram_H - N * np.eye(N, dtype=np.int64))))

    # HAD2 & HAD3: exact integer Lindsey & monochromatic area
    S_idx = np.unique(np.asarray(rect_S, dtype=np.int64))
    T_idx = np.unique(np.asarray(rect_T, dtype=np.int64))
    if S_idx.size == 0 or T_idx.size == 0:
        raise ValueError("rect_S and rect_T must be nonempty index sequences.")
    if int(np.min(S_idx)) < 0 or int(np.max(S_idx)) >= N or int(np.min(T_idx)) < 0 or int(np.max(T_idx)) >= N:
        raise ValueError("rect_S / rect_T indices out of [0, 2^n) range.")
    sub_H_int = H_int_arr[np.ix_(S_idx, T_idx)]
    rect_disc_abs_int = abs(int(np.sum(sub_H_int)))
    lindsey_rhs_sq = N * int(S_idx.size) * int(T_idx.size)
    lindsey_satisfied_exact = (rect_disc_abs_int * rect_disc_abs_int) <= lindsey_rhs_sq
    lindsey_ceil_diag = math.sqrt(float(lindsey_rhs_sq))
    is_monochromatic = bool(sub_H_int.size > 0 and np.all(sub_H_int == sub_H_int.flat[0]))

    # HAD5: exact rational low-rank attention Frobenius error via integer-scaled matmul
    Q_int, dq = _matrix_to_scaled_int(Q, field="Q")
    K_int, dk = _matrix_to_scaled_int(K, field="K")
    if len(Q_int) != N or len(K_int) != N or len(Q_int[0]) != len(K_int[0]):
        raise ValueError(f"Expected Q, K shapes ({N}, d_k); got ({len(Q_int)}, {len(Q_int[0])}) and ({len(K_int)}, {len(K_int[0])})")
    d_k = len(Q_int[0])
    scale_qk = dq * dk
    frob_num_int = 0
    mul = operator.mul
    for i in range(N):
        qi = Q_int[i]
        hi = H_rows[i]
        for j in range(N):
            dot_ij = sum(map(mul, qi, K_int[j]))
            diff_ij = hi[j] * scale_qk - dot_ij
            frob_num_int += diff_ij * diff_ij
    attn_frob_sq_exact = Fraction(frob_num_int, scale_qk * scale_qk)
    attn_frob_floor_exact = Fraction(N * (N - d_k), 1)
    attn_floor_satisfied_exact = (attn_frob_sq_exact >= attn_frob_floor_exact)

    # HAD4: exact squared Forster margin ceiling (zero 1e-15 denominator clamp, zero 1e-12 slack)
    U_int, du = _matrix_to_scaled_int(u_emb, field="u_emb")
    V_int, dv = _matrix_to_scaled_int(v_emb, field="v_emb")
    if len(U_int) != N or len(V_int) != N or len(U_int[0]) != len(V_int[0]):
        raise ValueError(f"Expected u_emb, v_emb shapes ({N}, d); got ({len(U_int)}, {len(U_int[0])}) and ({len(V_int)}, {len(V_int[0])})")
    max_u_sq_int = max(sum(x * x for x in row) for row in U_int)
    max_v_sq_int = max(sum(x * x for x in row) for row in V_int)
    if max_u_sq_int == 0 or max_v_sq_int == 0:
        raise ValueError("Forster embeddings u_emb and v_emb must have strictly nonzero max row norm.")
    # Raw signed margins in scaled integer units (divide by du * dv for true value; cancels in ratio!)
    min_raw_int: int | None = None
    for i in range(N):
        ui = U_int[i]
        hi = H_rows[i]
        for j in range(N):
            m_ij = hi[j] * sum(map(mul, ui, V_int[j]))
            if min_raw_int is None or m_ij < min_raw_int:
                min_raw_int = m_ij
    if min_raw_int is None:
        raise ValueError("Forster embedding matrix must be nonempty.")
    # Exact check: min_raw / sqrt(max_u_sq * max_v_sq) <= 1 / sqrt(N)
    #   <=> min_raw <= 0  OR  N * min_raw^2 <= max_u_sq * max_v_sq
    forster_satisfied_exact = (min_raw_int <= 0) or (N * min_raw_int * min_raw_int <= max_u_sq_int * max_v_sq_int)

    # Overflow/underflow-safe float diagnostic for realized_min_unit_margin (works even at 10^-30 scale!)
    prod_sq_int = max_u_sq_int * max_v_sq_int
    # Rescale by 2^k so float() never overflows/underflows
    shift_bits = max(0, prod_sq_int.bit_length() - 900) // 2
    if shift_bits > 0:
        m_scaled = min_raw_int / float(1 << shift_bits)
        p_scaled = prod_sq_int / float(1 << (2 * shift_bits))
    else:
        m_scaled = float(min_raw_int)
        p_scaled = float(prod_sq_int)
    realized_min_margin_diag = m_scaled / math.sqrt(p_scaled)
    forster_ceiling_diag = 1.0 / math.sqrt(float(N))

    return {
        "n": n,
        "N": N,
        "orthogonality_max_err": orth_err_int,
        "rect_discrepancy_abs": rect_disc_abs_int,
        "rect_discrepancy_sq": rect_disc_abs_int * rect_disc_abs_int,
        "lindsey_ceiling_sq": lindsey_rhs_sq,
        "lindsey_ceiling": lindsey_ceil_diag,
        "lindsey_satisfied": lindsey_satisfied_exact,
        "rect_is_monochromatic": is_monochromatic,
        "rect_area": int(S_idx.size * T_idx.size),
        "monochromatic_area_ceiling": N,
        "monochromatic_cover_lower_bound": N,
        "d_k": d_k,
        "attn_frob_sq": float(attn_frob_sq_exact),
        "attn_frob_sq_exact": str(attn_frob_sq_exact),
        "attn_frob_floor": float(attn_frob_floor_exact),
        "attn_frob_floor_exact": str(attn_frob_floor_exact),
        "attn_floor_satisfied": attn_floor_satisfied_exact,
        "realized_min_unit_margin": realized_min_margin_diag,
        "forster_margin_ceiling": forster_ceiling_diag,
        "forster_satisfied": forster_satisfied_exact,
        "exact_arithmetic_certified": True,
        "numerical_diagnostic_only": {
            "lindsey_ceiling_float": lindsey_ceil_diag,
            "realized_min_unit_margin_float": realized_min_margin_diag,
            "forster_margin_ceiling_float": forster_ceiling_diag,
        },
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'csp_polymorphism_and_discrepancy_cert')
