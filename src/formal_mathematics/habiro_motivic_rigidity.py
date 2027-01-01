"""Exact-arithmetic Habiro motivic cohomology, Pochhammer connectedness & GL2 rigidity diagnostics.

Every certificate in this drawer runs in exact Python integer / ``fractions.Fraction`` polynomial
arithmetic (zero ``torch``, zero floating-point trust, ``-B -O`` safe with zero bare ``assert``s),
mirroring ``AtlasTheory.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity``.

Blind class (named at design time per Napkin 1.4):
- Polynomial and truncated ``(q; q)_N`` quotient certificates decide exact motivic cohomology
  ``H^0`` / ``H^1`` on ``K[q]``, missing-prime Pochhammer idempotents, ``2 x 2`` centralizer
  discriminant rigidity at ``q = 1``, and Wiener ``l^1`` norms of split-radical Habiro determinants;
  they do NOT certify analytic convergence or global height bounds of infinite-rank ``q``-series
  Hecke operators outside finite Habiro quotients.
"""

from __future__ import annotations

from fractions import Fraction
import math


PolyQ = dict[int, Fraction]


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def poly_clean(p: dict[int, Fraction | int]) -> PolyQ:
    """Return sparse canonical polynomial over ``Q`` with zero coefficients stripped."""
    out: PolyQ = {}
    for deg, coeff in p.items():
        _check(deg >= 0, f"Polynomial degree must be non-negative, got {deg}")
        fc = coeff if isinstance(coeff, Fraction) else Fraction(coeff)
        if fc != 0:
            out[int(deg)] = fc
    return out


def poly_zero() -> PolyQ:
    return {}


def poly_const(c: Fraction | int) -> PolyQ:
    fc = c if isinstance(c, Fraction) else Fraction(c)
    return {0: fc} if fc != 0 else {}


def poly_monomial(deg: int, c: Fraction | int = 1) -> PolyQ:
    _check(deg >= 0, "Negative monomial degree")
    fc = c if isinstance(c, Fraction) else Fraction(c)
    return {deg: fc} if fc != 0 else {}


def poly_add(a: PolyQ, b: PolyQ) -> PolyQ:
    out = dict(a)
    for d, c in b.items():
        nv = out.get(d, Fraction(0)) + c
        if nv == 0:
            out.pop(d, None)
        else:
            out[d] = nv
    return out


def poly_sub(a: PolyQ, b: PolyQ) -> PolyQ:
    out = dict(a)
    for d, c in b.items():
        nv = out.get(d, Fraction(0)) - c
        if nv == 0:
            out.pop(d, None)
        else:
            out[d] = nv
    return out


def poly_scale(a: PolyQ, s: Fraction | int) -> PolyQ:
    fs = s if isinstance(s, Fraction) else Fraction(s)
    if fs == 0:
        return {}
    return {d: c * fs for d, c in a.items()}


def poly_mul(a: PolyQ, b: PolyQ) -> PolyQ:
    if not a or not b:
        return {}
    out: dict[int, Fraction] = {}
    for d1, c1 in a.items():
        for d2, c2 in b.items():
            d = d1 + d2
            out[d] = out.get(d, Fraction(0)) + c1 * c2
    return poly_clean(out)


def poly_pow(a: PolyQ, exp: int) -> PolyQ:
    _check(exp >= 0, "Negative polynomial exponent")
    res = poly_const(1)
    base = dict(a)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        e >>= 1
        if e > 0:
            base = poly_mul(base, base)
    return res


def poly_deg(a: PolyQ) -> int:
    return max(a.keys()) if a else 0


def poly_eval(a: PolyQ, x: Fraction | int) -> Fraction:
    fx = x if isinstance(x, Fraction) else Fraction(x)
    total = Fraction(0)
    for d, c in a.items():
        total += c * (fx ** d)
    return total


def poly_deriv(a: PolyQ) -> PolyQ:
    return poly_clean({d - 1: c * d for d, c in a.items() if d >= 1})


def poly_l1_norm(a: PolyQ) -> Fraction:
    return sum((abs(c) for c in a.values()), Fraction(0))


def poly_divmod(num: PolyQ, den: PolyQ) -> tuple[PolyQ, PolyQ]:
    """Exact Euclidean polynomial division over ``Q[q]``."""
    _check(bool(den), "Division by zero polynomial")
    rem = dict(num)
    quo: dict[int, Fraction] = {}
    d_den = poly_deg(den)
    lc_den = den[d_den]
    while rem and poly_deg(rem) >= d_den:
        d_rem = poly_deg(rem)
        shift = d_rem - d_den
        factor = rem[d_rem] / lc_den
        quo[shift] = quo.get(shift, Fraction(0)) + factor
        for d, c in den.items():
            td = d + shift
            nv = rem.get(td, Fraction(0)) - factor * c
            if nv == 0:
                rem.pop(td, None)
            else:
                rem[td] = nv
    return poly_clean(quo), poly_clean(rem)


def q_int(n: int) -> PolyQ:
    """Return ``[n]_q = sum_{k=0}^{n-1} q^k``."""
    _check(n >= 0, "q_int requires n >= 0")
    return {k: Fraction(1) for k in range(n)}


def q_pochhammer(n: int) -> PolyQ:
    """Return ``(q; q)_n = prod_{k=1}^n (1 - q^k)``."""
    _check(n >= 0, "q_pochhammer requires n >= 0")
    res = poly_const(1)
    for k in range(1, n + 1):
        res = poly_mul(res, {0: Fraction(1), k: Fraction(-1)})
    return res


def q_frob(m: int, f: PolyQ) -> PolyQ:
    """Return ``phi_m(f)(q) = f(q^m)`` for ``m >= 1``."""
    _check(m >= 1, "q_frob requires m >= 1")
    return {m * d: c for d, c in f.items()}


def rref_nullspace_dim_and_basis(cols_as_dicts: list[dict[int, Fraction]], num_rows: int) -> list[list[Fraction]]:
    """Compute exact ``Q``-nullspace basis vectors for column-sparse ``num_rows x num_cols`` matrix."""
    num_cols = len(cols_as_dicts)
    mat = [[Fraction(0)] * num_cols for _ in range(num_rows)]
    for j, col in enumerate(cols_as_dicts):
        for i, val in col.items():
            mat[i][j] = val

    pivot_cols: list[int] = []
    row = 0
    for col in range(num_cols):
        piv = None
        for r in range(row, num_rows):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[row], mat[piv] = mat[piv], mat[row]
        pv = mat[row][col]
        mat[row] = [x / pv for x in mat[row]]
        for r in range(num_rows):
            if r != row and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][c] - fac * mat[row][c] for c in range(num_cols)]
        pivot_cols.append(col)
        row += 1
        if row == num_rows:
            break

    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(num_cols) if c not in pivot_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * num_cols
        vec[fc] = Fraction(1)
        for r_idx, pc in enumerate(pivot_cols):
            vec[pc] = -mat[r_idx][fc]
        basis.append(vec)
    return basis


def certify_habiro_h0_tate_weight(weight_r: int, max_deg: int, candidate: PolyQ | None = None) -> dict:
    """Certify ``H^0(N^+, Q[q](r)) = Q * (q - 1)^r`` up to degree ``max_deg``."""
    _check(weight_r >= 0 and max_deg >= weight_r, "require max_deg >= weight_r >= 0")
    q2_pow = poly_pow(q_int(2), weight_r)
    num_rows = max(2 * max_deg, max_deg + weight_r) + 1
    cols: list[dict[int, Fraction]] = []
    for k in range(max_deg + 1):
        xk = poly_monomial(k, 1)
        img = poly_sub(poly_mul(xk, q2_pow), q_frob(2, xk))
        cols.append(img)

    basis = rref_nullspace_dim_and_basis(cols, num_rows)
    _check(len(basis) == 1, f"Expected dim H^0(r={weight_r}) == 1, got {len(basis)}")

    gen = poly_pow({0: Fraction(-1), 1: Fraction(1)}, weight_r)
    b_poly = poly_clean({k: basis[0][k] for k in range(max_deg + 1)})
    scale = b_poly[weight_r] / gen[weight_r]
    _check(b_poly == poly_scale(gen, scale), "Nullspace generator mismatch against (q - 1)^r")

    for m in (1, 2, 3, 5, 6):
        lhs = poly_mul(gen, poly_pow(q_int(m), weight_r))
        rhs = q_frob(m, gen)
        _check(lhs == rhs, f"Generator (q - 1)^{weight_r} failed invariance at m={m}")

    if candidate is not None:
        cand = poly_clean(candidate)
        lhs_c = poly_mul(cand, q2_pow)
        rhs_c = q_frob(2, cand)
        _check(lhs_c == rhs_c, "Candidate polynomial is not H^0(r)-invariant at m=2")
        c_scale = cand.get(weight_r, Fraction(0)) if cand else Fraction(0)
        _check(cand == poly_scale(gen, c_scale), "Candidate is not a scalar multiple of (q - 1)^r")

    return {
        "weight_r": weight_r,
        "max_deg": max_deg,
        "h0_dim": len(basis),
        "generator": gen,
    }


def decompose_habiro_weight_one_cocycle(cocycle: dict[int, PolyQ]) -> dict:
    """Constructively decompose a weight-1 Habiro 1-cocycle into Kummer valuation + coboundary.

    Verifies ``u(m * n) = phi_m(u(n)) + u(m) * phi_m([n]_q)`` on all pairs ``(m, n)`` with ``m, n, m*n``
    in ``cocycle`` (requiring ``2`` and ``3`` in ``cocycle``), extracts ``v(m)`` via the gauge-invariant
    functional ``(2 u_m'(1) - m u_m(1)) / (2 m)``, recovers the unique gauge ``g`` with ``g(0) = 0``
    by exact degree descent on ``u(2)``, and certifies exact reconstruction at every leg ``m``.
    """
    _check(2 in cocycle and 3 in cocycle, "Cocycle domain must contain legs 2 and 3")
    clean_u = {int(m): poly_clean(p) for m, p in cocycle.items()}
    for m in clean_u:
        _check(m >= 1, f"Cocycle leg must be >= 1, got {m}")

    if 1 in clean_u:
        _check(not clean_u[1], "1-cocycle must satisfy u(1) = 0")

    # Check all multiplicative cocycle relations and pairwise commutations present in domain.
    legs = sorted(clean_u.keys())
    for m in legs:
        for n in legs:
            lhs_mn = poly_add(q_frob(m, clean_u[n]), poly_mul(clean_u[m], q_frob(m, q_int(n))))
            rhs_nm = poly_add(q_frob(n, clean_u[m]), poly_mul(clean_u[n], q_frob(n, q_int(m))))
            _check(lhs_mn == rhs_nm, f"Twisted commutation failed between legs m={m} and n={n}")
            if (m * n) in clean_u:
                _check(clean_u[m * n] == lhs_mn, f"Multiplicative cocycle law failed at ({m}, {n}) -> {m * n}")

    # Extract unique additive valuation v(m) = (2 u_m'(1) - m u_m(1)) / (2 m)
    valuation: dict[int, Fraction] = {}
    for m, um in clean_u.items():
        if m == 1:
            valuation[1] = Fraction(0)
        else:
            u1 = poly_eval(um, 1)
            du1 = poly_eval(poly_deriv(um), 1)
            valuation[m] = (2 * du1 - m * u1) / Fraction(2 * m)

    for m in legs:
        for n in legs:
            if (m * n) in valuation:
                _check(
                    valuation[m * n] == valuation[m] + valuation[n],
                    f"Extracted valuation failed additivity at ({m}, {n})",
                )

    # Subtract Kummer part v(m) * (q^m - 1) at leg 2 and perform exact degree-descent gauge solve!
    kummer_2 = poly_scale({0: Fraction(-1), 2: Fraction(1)}, valuation[2])
    rem2 = poly_sub(clean_u[2], kummer_2)

    # Eliminate even degrees 2*k (k >= 2) from top down using g_0 = -c * q^k (since q^k(1+q) - q^(2k) has -q^(2k))
    gauge = poly_zero()
    max_k = (poly_deg(rem2) // 2) if rem2 else 0
    for k in range(max_k, 1, -1):
        c_even = rem2.get(2 * k, Fraction(0))
        if c_even != 0:
            step_g = poly_monomial(k, -c_even)
            delta_step = poly_sub(poly_mul(step_g, q_int(2)), q_frob(2, step_g))
            rem2 = poly_sub(rem2, delta_step)
            gauge = poly_add(gauge, step_g)

    # Eliminate degree 1 using g_0 = c_1 * q^1 (normalized so gauge(0) == 0!)
    c_one = rem2.get(1, Fraction(0))
    if c_one != 0:
        step_g1 = poly_monomial(1, c_one)
        delta_g1 = poly_sub(poly_mul(step_g1, q_int(2)), q_frob(2, step_g1))
        rem2 = poly_sub(rem2, delta_g1)
        gauge = poly_add(gauge, step_g1)

    _check(not rem2, f"Residual non-Kummer part at leg 2 did not vanish after gauge descent: {rem2}")
    _check(gauge.get(0, Fraction(0)) == 0, "Normalized gauge must satisfy g(0) == 0")

    # Certify exact identity u(m) == v(m)*(q^m - 1) + g*[m]_q - phi_m(g) at EVERY leg m!
    for m, um in clean_u.items():
        kummer_m = poly_scale(poly_sub(poly_monomial(m, 1), poly_const(1)), valuation[m]) if m > 1 else poly_zero()
        cob_m = poly_sub(poly_mul(gauge, q_int(m)), q_frob(m, gauge))
        recon_m = poly_add(kummer_m, cob_m)
        _check(um == recon_m, f"Cocycle reconstruction failed at leg m={m}")

    return {
        "valuation": valuation,
        "gauge_g0_zero": gauge,
        "verified_legs": legs,
    }


def certify_missing_prime_pochhammer_idempotent(prime_p: int, frob_legs: list[int]) -> dict:
    """Certify ``E_p(q)^2 = ((q; q)_{p-1})^2`` disconnects ``zeta_p`` when prime ``p`` is omitted.

    Verifies in ``Q[q]``:
    1. ``(q; q)_p`` does NOT divide ``E_p^2`` (non-trivial in ``Q[q]/((q; q)_p)`` with ``E_p(1)^2 = 0``).
    2. For each ``m`` in ``frob_legs``: ``(q; q)_p | (phi_m(E_p^2) - E_p^2)`` iff ``gcd(m, p) == 1``.
    """
    _check(prime_p >= 2, "prime_p must be >= 2")
    _check(all(prime_p % d != 0 for d in range(2, int(math.isqrt(prime_p)) + 1)), f"{prime_p} is not prime")
    _check(bool(frob_legs), "frob_legs must be non-empty")

    poch_pm1 = q_pochhammer(prime_p - 1)
    poch_p = q_pochhammer(prime_p)
    ep_sq = poly_mul(poch_pm1, poch_pm1)

    _check(poly_eval(ep_sq, 1) == 0, "E_p(1)^2 must equal 0")
    _, rem_self = poly_divmod(ep_sq, poch_p)
    _check(bool(rem_self), "(q; q)_p must not divide E_p^2")

    # Also evaluate E_p^2 mod [p]_q: since [p]_q is irreducible, E_p^2 mod [p]_q must be nonzero
    # and in fact its resultant / norm or direct mod-[p]_q check confirms non-vanishing on mu_p.
    _, rem_cycl = poly_divmod(ep_sq, q_int(prime_p))
    _check(bool(rem_cycl), "[p]_q must not divide E_p^2")

    leg_results: dict[int, bool] = {}
    for m in frob_legs:
        _check(m >= 1, "Frobenius leg m must be >= 1")
        diff = poly_sub(q_frob(m, ep_sq), ep_sq)
        _, rem_m = poly_divmod(diff, poch_p)
        is_inv = not bool(rem_m)
        cop = math.gcd(m, prime_p) == 1
        _check(
            is_inv == cop,
            f"Pochhammer invariance mismatch at p={prime_p}, m={m}: invariant={is_inv}, coprime={cop}",
        )
        leg_results[m] = is_inv

    return {
        "prime_p": prime_p,
        "ep_sq_deg": poly_deg(ep_sq),
        "nontrivial_mod_poch_p": True,
        "leg_invariance": leg_results,
    }


def _is_rational_square(val: Fraction) -> bool:
    if val < 0:
        return False
    if val == 0:
        return True
    num = val.numerator
    den = val.denominator
    sn = math.isqrt(num)
    sd = math.isqrt(den)
    return sn * sn == num and sd * sd == den


def certify_gl2_habiro_specialization_rigidity(
    mat_a: tuple[tuple[Fraction | int, Fraction | int], tuple[Fraction | int, Fraction | int]],
    mat_b: tuple[tuple[Fraction | int, Fraction | int], tuple[Fraction | int, Fraction | int]],
) -> dict:
    """Certify ``2 x 2`` rational centralizer discriminant rigidity ``Delta_B = beta^2 * Delta_A``.

    For commuting ``A, B in Mat_2(Q)`` where ``Delta_A = (Tr A)^2 - 4 det A`` is NOT a square in ``Q``,
    extracts ``(alpha, beta)`` with ``B = alpha * I_2 + beta * A`` and verifies ``Delta_B = beta^2 * Delta_A``.
    """
    a11, a12 = Fraction(mat_a[0][0]), Fraction(mat_a[0][1])
    a21, a22 = Fraction(mat_a[1][0]), Fraction(mat_a[1][1])
    b11, b12 = Fraction(mat_b[0][0]), Fraction(mat_b[0][1])
    b21, b22 = Fraction(mat_b[1][0]), Fraction(mat_b[1][1])

    ab = (
        (a11 * b11 + a12 * b21, a11 * b12 + a12 * b22),
        (a21 * b11 + a22 * b21, a21 * b12 + a22 * b22),
    )
    ba = (
        (b11 * a11 + b12 * a21, b11 * a12 + b12 * a22),
        (b21 * a11 + b22 * a21, b21 * a12 + b22 * a22),
    )
    _check(ab == ba, "Matrices A and B do not commute at q = 1")

    tr_a = a11 + a22
    det_a = a11 * a22 - a12 * a21
    disc_a = tr_a * tr_a - 4 * det_a
    _check(not _is_rational_square(disc_a), f"Expected non-square discriminant Delta_A in Q, got {disc_a}")

    tr_b = b11 + b22
    det_b = b11 * b22 - b12 * b21
    disc_b = tr_b * tr_b - 4 * det_b

    # Since disc_a is not a rational square, A is not scalar (a12 != 0 or a21 != 0 or a11 != a22).
    if a12 != 0:
        beta = b12 / a12
    elif a21 != 0:
        beta = b21 / a21
    else:
        _check(a11 != a22, "Scalar matrix cannot have non-square discriminant")
        beta = (b11 - b22) / (a11 - a22)
    alpha = b11 - beta * a11

    recon_b = (
        (alpha + beta * a11, beta * a12),
        (beta * a21, alpha + beta * a22),
    )
    _check(recon_b == ((b11, b12), (b21, b22)), "Centralizer decomposition B = alpha*I + beta*A failed")
    _check(disc_b == (beta * beta) * disc_a, "Discriminant ratio law Delta_B == beta^2 * Delta_A failed")

    return {
        "disc_a": disc_a,
        "disc_b": disc_b,
        "alpha": alpha,
        "beta": beta,
    }


def certify_non_cm_gl2_obstruction(trace_p: int, prime_p: int, trace_l: int, prime_l: int) -> dict:
    """Certify whether two elliptic Frobenius pairs ``(a_p, p)``, ``(a_l, l)`` are obstructed at ``q = 1``.

    If ``Delta_p = a_p^2 - 4 p < 0`` and ``Delta_l = a_l^2 - 4 l < 0`` have non-square ratio
    ``Delta_l / Delta_p`` in ``Q``, NO strict commuting ``HabiroAbsoluteShtuka 2`` over ``Z[q]`` can
    simultaneously specialize to ``(Tr, det) = (a_p, p)`` and ``(a_l, l)`` at ``q = 1``.
    """
    disc_p = Fraction(trace_p * trace_p - 4 * prime_p)
    disc_l = Fraction(trace_l * trace_l - 4 * prime_l)
    _check(disc_p != 0 and disc_l != 0, "Require non-zero Frobenius discriminants")
    _check(not _is_rational_square(disc_p), f"Delta_p={disc_p} is a square in Q")
    ratio = disc_l / disc_p
    obstructed = not _is_rational_square(ratio)
    _check(obstructed, f"Expected distinct quadratic Frobenius fields (non-square ratio), got ratio={ratio}")
    return {
        "prime_p": prime_p,
        "disc_p": disc_p,
        "prime_l": prime_l,
        "disc_l": disc_l,
        "disc_ratio": ratio,
        "strict_q1_habiro_obstructed": True,
    }


def certify_cm_p5_habiro_lift_and_gaussian_obstruction(
    m11: PolyQ,
    m12: PolyQ,
    m21: PolyQ,
    m22: PolyQ,
    gaussian_pair: tuple[PolyQ, PolyQ] | None = None,
) -> dict:
    """Certify the non-``Z[i]``-equivariant CM ``p = 5`` Habiro lift and Gaussian sum-of-squares obstruction.

    Verifies ``det M(q) == [5]_q``, ``M(1) == ((-1, -2), (2, -1))`` (``Tr = -2 = a_5(E)``, ``det = 5``),
    and rejects any rational polynomial pair ``(u, v)`` claiming ``u(q)^2 + v(q)^2 == [5]_q``.
    """
    p11, p12, p21, p22 = poly_clean(m11), poly_clean(m12), poly_clean(m21), poly_clean(m22)
    det_m = poly_sub(poly_mul(p11, p22), poly_mul(p12, p21))
    _check(det_m == q_int(5), f"Expected det M(q) == [5]_q, got {det_m}")

    m_at_1 = (
        (poly_eval(p11, 1), poly_eval(p12, 1)),
        (poly_eval(p21, 1), poly_eval(p22, 1)),
    )
    expected_at_1 = ((Fraction(-1), Fraction(-2)), (Fraction(2), Fraction(-1)))
    _check(m_at_1 == expected_at_1, f"Expected M(1) == {expected_at_1}, got {m_at_1}")

    # Certify Z[i]-equivariance is intentionally broken away from q = 1: M_11(q) != M_22(q) or M_12(q) != -M_21(q)
    is_gaussian_equivariant = (p11 == p22) and (p12 == poly_scale(p21, -1))
    _check(not is_gaussian_equivariant, "Z[i]-equivariant polynomial matrix over Q[q] cannot have det == [5]_q")

    if gaussian_pair is not None:
        u_poly, v_poly = poly_clean(gaussian_pair[0]), poly_clean(gaussian_pair[1])
        sos = poly_add(poly_mul(u_poly, u_poly), poly_mul(v_poly, v_poly))
        _check(sos == q_int(5), "Gaussian pair u^2 + v^2 != [5]_q (expected algebraic obstruction)")

    return {
        "det_equals_qInt_5": True,
        "trace_at_one": m_at_1[0][0] + m_at_1[1][1],
        "det_at_one": m_at_1[0][0] * m_at_1[1][1] - m_at_1[0][1] * m_at_1[1][0],
        "breaks_gaussian_equivariance_off_one": True,
    }


def certify_split_radical_habiro_det(m1: int, m2: int, a: int, b: int) -> dict:
    """Certify Wiener ``l^1`` ceiling ``||Delta_Hab||_1 <= 2 a b`` and exact ``q = 1`` derivative.

    ``Delta_Hab(M1, M2; a, b)(q) = q^(M2 * a) * phi_{M1}([a]_q) * phi_{M2}([b]_q)
                                 - q^(M1 * a) * phi_{M2}([a]_q) * phi_{M1}([b]_q)``.
    """
    _check(m1 >= 1 and m2 >= 1 and a >= 1 and b >= 1, "Require M1, M2, a, b >= 1")
    _check(m1 != m2, "Require distinct Frobenius legs M1 != M2 for nonzero split-radical determinant")

    term1 = poly_mul(poly_monomial(m2 * a, 1), poly_mul(q_frob(m1, q_int(a)), q_frob(m2, q_int(b))))
    term2 = poly_mul(poly_monomial(m1 * a, 1), poly_mul(q_frob(m2, q_int(a)), q_frob(m1, q_int(b))))
    delta = poly_sub(term1, term2)

    # Also verify three-way (a, c) form: phi_{M1}([a]_q) * phi_{M2}([a+b]_q) - phi_{M2}([a]_q) * phi_{M1}([a+b]_q)
    ac_form = poly_sub(
        poly_mul(q_frob(m1, q_int(a)), q_frob(m2, q_int(a + b))),
        poly_mul(q_frob(m2, q_int(a)), q_frob(m1, q_int(a + b))),
    )
    _check(delta == ac_form, "Split-radical three-way (a, b) vs (a, a+b) identity failed")

    val_one = poly_eval(delta, 1)
    _check(val_one == 0, f"Delta_Hab(1) must vanish, got {val_one}")

    deriv_one = poly_eval(poly_deriv(delta), 1)
    expected_two_deriv = Fraction((m2 - m1) * a * b * (a + b))
    _check(2 * deriv_one == expected_two_deriv, "Exact q = 1 derivative formula failed")

    l1_term1 = poly_l1_norm(term1)
    l1_term2 = poly_l1_norm(term2)
    l1_delta = poly_l1_norm(delta)
    _check(l1_term1 == a * b and l1_term2 == a * b, "Frobenius Wiener l^1 product norm must equal a*b")
    _check(l1_delta <= 2 * a * b, f"Wiener l^1 ceiling violated: {l1_delta} > {2 * a * b}")
    _check(l1_delta > 0, "Split-radical determinant must be nonzero when M1 != M2")

    return {
        "m1": m1,
        "m2": m2,
        "a": a,
        "b": b,
        "c": a + b,
        "l1_norm": l1_delta,
        "l1_ceiling": Fraction(2 * a * b),
        "deriv_at_one": deriv_one,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'habiro_motivic_rigidity')
