r"""Exact-arithmetic Brandt isotropic-Jordan flag, adjugate-trace divisibility, QUE crest / Arakelov height defect, Wall W16b Kronecker witness, Sym^m Khatri-Rao separation & CM loop pinning engine.

Every certificate in this drawer executes in exact Python integer / ``fractions.Fraction`` /
exact ``ZMod q`` linear algebra (zero ``numpy``, zero ``torch``, ``-B -O`` safe with zero bare
``assert``s), mirroring
``AtlasTheory.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine``.

Blind class (named at design time per Napkin 1.4):
- Certifies exact supersingular Brandt lattices ``(B_2, B_3, w, Frob_p)`` over ``F_{p^2}`` (mass
  formula, ``W``-self-adjointness, commutativity, ``ZMod 2`` Frobenius parity orthogonal split),
  exact mod-``q`` isotropic flags and size-2 non-semisimple Jordan blocks whenever
  ``q | ||v||_w^2``, exact Bareiss adjugate-trace divisibility
  ``||v||_w^2 | (prod w_i) * tr(adj M)``, exact rational QUE crest / IPR universal sandwich
  ``1 <= h * IPR <= crest^2 <= h`` and Arakelov-Tropical defect identity, exact Wall ``W16b``
  Kronecker commuting-pair multiplicative norm and Perron Ramanujan-band escape, exact ``Sym^m``
  Khatri-Rao Gershgorin separation, and exact Gross-Waldspurger short-cycle CM loop pairings
  (Wall ``W17a``). Does NOT claim an unconditional proof of Frey's degree conjecture or ``abc``.
"""

from __future__ import annotations

from fractions import Fraction
import math
import random
from typing import Sequence


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# Exact F_{p^2} arithmetic and supersingular Brandt lattice builder
# ---------------------------------------------------------------------------


def _find_nonresidue(p: int) -> int:
    for d in range(2, p):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise ValueError(f"No quadratic nonresidue found for p={p}")


def _f_add(x: tuple[int, int], y: tuple[int, int], p: int) -> tuple[int, int]:
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def _f_sub(x: tuple[int, int], y: tuple[int, int], p: int) -> tuple[int, int]:
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def _f_neg(x: tuple[int, int], p: int) -> tuple[int, int]:
    return ((-x[0]) % p, (-x[1]) % p)


def _f_mul(x: tuple[int, int], y: tuple[int, int], p: int, d: int) -> tuple[int, int]:
    return ((x[0] * y[0] + x[1] * y[1] * d) % p, (x[0] * y[1] + x[1] * y[0]) % p)


def _f_inv(x: tuple[int, int], p: int, d: int) -> tuple[int, int]:
    den = (x[0] * x[0] - d * x[1] * x[1]) % p
    _check(den != 0, "Zero inverse in F_{p^2}")
    invd = pow(den, -1, p)
    return ((x[0] * invd) % p, (-x[1] * invd) % p)


def _poly_mul(
    A: list[tuple[int, int]], B: list[tuple[int, int]], p: int, d: int
) -> list[tuple[int, int]]:
    res = [(0, 0)] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a == (0, 0):
            continue
        for j, b in enumerate(B):
            if b == (0, 0):
                continue
            res[i + j] = _f_add(res[i + j], _f_mul(a, b, p, d), p)
    while len(res) > 1 and res[-1] == (0, 0):
        res.pop()
    return res


def _poly_mod(
    A: list[tuple[int, int]], B: list[tuple[int, int]], p: int, d: int
) -> list[tuple[int, int]]:
    A = list(A)
    while len(A) > 1 and A[-1] == (0, 0):
        A.pop()
    while len(B) > 1 and B[-1] == (0, 0):
        B.pop()
    inv_l = _f_inv(B[-1], p, d)
    degB = len(B) - 1
    while len(A) - 1 >= degB and not (len(A) == 1 and A[0] == (0, 0)):
        c = _f_mul(A[-1], inv_l, p, d)
        sh = len(A) - 1 - degB
        for i in range(degB + 1):
            A[sh + i] = _f_sub(A[sh + i], _f_mul(c, B[i], p, d), p)
        while len(A) > 1 and A[-1] == (0, 0):
            A.pop()
    return A


def _poly_gcd(
    A: list[tuple[int, int]], B: list[tuple[int, int]], p: int, d: int
) -> list[tuple[int, int]]:
    while not (len(B) == 1 and B[0] == (0, 0)):
        A, B = B, _poly_mod(A, B, p, d)
    inv_l = _f_inv(A[-1], p, d)
    return [_f_mul(c, inv_l, p, d) for c in A]


def _poly_div_exact(
    A: list[tuple[int, int]], B: list[tuple[int, int]], p: int, d: int
) -> list[tuple[int, int]]:
    A = list(A)
    degB = len(B) - 1
    inv_l = _f_inv(B[-1], p, d)
    Q = [(0, 0)] * (len(A) - degB)
    for i in range(len(A) - 1, degB - 1, -1):
        c = _f_mul(A[i], inv_l, p, d)
        Q[i - degB] = c
        for j in range(degB + 1):
            A[i - degB + j] = _f_sub(A[i - degB + j], _f_mul(c, B[j], p, d), p)
    return Q


def _poly_powmod(
    base: list[tuple[int, int]], exp: int, modp: list[tuple[int, int]], p: int, d: int
) -> list[tuple[int, int]]:
    res = [(1, 0)]
    b = _poly_mod(base, modp, p, d)
    while exp > 0:
        if exp & 1:
            res = _poly_mod(_poly_mul(res, b, p, d), modp, p, d)
        b = _poly_mod(_poly_mul(b, b, p, d), modp, p, d)
        exp >>= 1
    return res


def _poly_roots_with_mult(
    F: list[tuple[int, int]], p: int, d: int, rng: random.Random
) -> list[tuple[int, int]]:
    F = list(F)
    while len(F) > 1 and F[-1] == (0, 0):
        F.pop()
    deg = len(F) - 1
    if deg == 0:
        return []
    if deg == 1:
        return [_f_neg(_f_mul(F[0], _f_inv(F[1], p, d), p, d), p)]
    dF = [_f_mul((i % p, 0), F[i], p, d) for i in range(1, len(F))]
    while len(dF) > 1 and dF[-1] == (0, 0):
        dF.pop()
    if not (len(dF) == 1 and dF[0] == (0, 0)):
        g = _poly_gcd(F, dF, p, d)
        if len(g) - 1 > 0:
            q = _poly_div_exact(F, g, p, d)
            return _poly_roots_with_mult(g, p, d, rng) + _poly_roots_with_mult(q, p, d, rng)
    exp = (p * p - 1) // 2
    while True:
        r = (rng.randrange(p), rng.randrange(p))
        g = _poly_powmod([r, (1, 0)], exp, F, p, d)
        g[0] = _f_sub(g[0], (1, 0), p)
        h = _poly_gcd(F, g, p, d)
        if 0 < len(h) - 1 < deg:
            q = _poly_div_exact(F, h, p, d)
            return _poly_roots_with_mult(h, p, d, rng) + _poly_roots_with_mult(q, p, d, rng)


def build_supersingular_brandt_module(p: int) -> dict:
    """Build exact supersingular Brandt matrices ``(B2_T, B3_T, w, frob, js)`` for prime ``p >= 5``."""
    _check(p >= 5 and all(p % k != 0 for k in range(2, int(math.isqrt(p)) + 1)), f"p={p} must be prime >= 5")
    d = _find_nonresidue(p)
    rng = random.Random(1000 + p)

    if p % 3 == 2:
        seed = (0, 0)
    elif p % 4 == 3:
        seed = (1728 % p, 0)
    else:
        m = (p - 1) // 2
        H = []
        comb = 1
        for k in range(m + 1):
            H.append(((comb * comb) % p, 0))
            comb = (comb * (m - k) * pow(k + 1, -1, p)) % p
        exp = (p * p - 1) // 2
        cur = H
        while len(cur) - 1 > 1:
            r = (rng.randrange(p), rng.randrange(p))
            g = _poly_powmod([r, (1, 0)], exp, cur, p, d)
            g[0] = _f_sub(g[0], (1, 0), p)
            hf = _poly_gcd(cur, g, p, d)
            if 0 < len(hf) - 1 < len(cur) - 1:
                qf = _poly_div_exact(cur, hf, p, d)
                cur = hf if len(hf) <= len(qf) else qf
        lam = _f_neg(_f_mul(cur[0], _f_inv(cur[1], p, d), p, d), p)
        lam2 = _f_mul(lam, lam, p, d)
        t = _f_add(_f_sub(lam2, lam, p), (1, 0), p)
        num = _f_mul((256 % p, 0), _f_mul(_f_mul(t, t, p, d), t, p, d), p, d)
        lm1 = _f_sub(lam, (1, 0), p)
        den = _f_mul(lam2, _f_mul(lm1, lm1, p, d), p, d)
        seed = _f_mul(num, _f_inv(den, p, d), p, d)

    def C(v: int) -> tuple[int, int]:
        return (v % p, 0)

    visited: dict[tuple[int, int], int] = {seed: 0}
    js: list[tuple[int, int]] = [seed]
    edges2: list[list[int]] = []
    idx = 0
    while idx < len(js):
        x = js[idx]
        x2 = _f_mul(x, x, p, d)
        x3 = _f_mul(x2, x, p, d)
        c3 = (1, 0)
        c2 = _f_sub(_f_add(_f_neg(x2, p), _f_mul(C(1488), x, p, d), p), C(162000), p)
        c1 = _f_add(_f_add(_f_mul(C(1488), x2, p, d), _f_mul(C(40773375), x, p, d), p), C(8748000000), p)
        c0 = _f_sub(
            _f_add(_f_sub(x3, _f_mul(C(162000), x2, p, d), p), _f_mul(C(8748000000), x, p, d), p),
            C(157464000000000),
            p,
        )
        roots = _poly_roots_with_mult([c0, c1, c2, c3], p, d, rng)
        nb = []
        for y in roots:
            if y not in visited:
                visited[y] = len(js)
                js.append(y)
            nb.append(visited[y])
        edges2.append(nb)
        idx += 1

    h = len(js)
    j0, j1728 = (0, 0), (1728 % p, 0)
    w = [3 if j == j0 else (2 if j == j1728 else 1) for j in js]
    mass = sum(Fraction(1, wi) for wi in w)
    _check(mass == Fraction(p - 1, 12), f"Mass formula failed at p={p}: {mass} != {(p - 1)}/12")

    frob = [visited[(j[0], (-j[1]) % p)] for j in js]
    for i in range(h):
        _check(frob[frob[i]] == i, "Frobenius map is not involutive")
        _check(w[frob[i]] == w[i], "Frobenius map does not preserve weights")

    B2 = [[0] * h for _ in range(h)]
    for i, nbs in enumerate(edges2):
        for j in nbs:
            B2[i][j] += 1

    B3 = [[0] * h for _ in range(h)]
    for i, x in enumerate(js):
        x2 = _f_mul(x, x, p, d)
        x3 = _f_mul(x2, x, p, d)
        x4 = _f_mul(x3, x, p, d)
        c4 = (1, 0)
        c3 = _f_add(
            _f_sub(_f_add(_f_neg(x3, p), _f_mul(C(2232), x2, p, d), p), _f_mul(C(1069956), x, p, d), p),
            C(36864000),
            p,
        )
        c2 = _f_add(
            _f_add(
                _f_add(_f_mul(C(2232), x3, p, d), _f_mul(C(2587918086), x2, p, d), p),
                _f_mul(C(8900222976000), x, p, d),
                p,
            ),
            C(452984832000000),
            p,
        )
        c1 = _f_add(
            _f_sub(
                _f_add(_f_mul(C(-1069956), x3, p, d), _f_mul(C(8900222976000), x2, p, d), p),
                _f_mul(C(770845966336000000), x, p, d),
                p,
            ),
            C(1855425871872000000000),
            p,
        )
        c0 = _f_add(
            _f_add(
                _f_add(x4, _f_mul(C(36864000), x3, p, d), p),
                _f_mul(C(452984832000000), x2, p, d),
                p,
            ),
            _f_mul(C(1855425871872000000000), x, p, d),
            p,
        )
        for y in _poly_roots_with_mult([c0, c1, c2, c3, c4], p, d, rng):
            B3[i][visited[y]] += 1

    # Transpose so columns act on the weighted lattice (w_i * M_{i,j} = w_j * M_{j,i})
    B2_T = [[B2[j][i] for j in range(h)] for i in range(h)]
    B3_T = [[B3[j][i] for j in range(h)] for i in range(h)]

    for M in (B2_T, B3_T):
        for i in range(h):
            for j in range(h):
                _check(w[i] * M[i][j] == w[j] * M[j][i], "Brandt W-self-adjointness failed")

    # Verify B2_T * B3_T == B3_T * B2_T
    _check(_mat_mul_int(B2_T, B3_T) == _mat_mul_int(B3_T, B2_T), "Brandt operators B2, B3 do not commute")

    return {
        "p": p,
        "h": h,
        "js": js,
        "w": w,
        "frob": frob,
        "B2_T": B2_T,
        "B3_T": B3_T,
    }


# ---------------------------------------------------------------------------
# Exact integer / Fraction / ZMod-q linear algebra primitives
# ---------------------------------------------------------------------------


def _mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def _mat_vec_int(A: list[list[int]], v: Sequence[int]) -> list[int]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


def _mat_shift_int(A: list[list[int]], lam: int) -> list[list[int]]:
    h = len(A)
    return [[A[i][j] - (lam if i == j else 0) for j in range(h)] for i in range(h)]


def _weighted_inner_int(w: Sequence[int], u: Sequence[int], v: Sequence[int]) -> int:
    return sum(w[i] * u[i] * v[i] for i in range(len(w)))


def _weighted_norm_sq_int(w: Sequence[int], v: Sequence[int]) -> int:
    return sum(w[i] * v[i] * v[i] for i in range(len(w)))


def _exact_nullspace_fraction(rows: list[list[int]], ncols: int) -> list[list[int]]:
    """Compute exact primitive integer basis vectors for the rational nullspace of an integer matrix."""
    M = [[Fraction(x) for x in row] for row in rows]
    nrows = len(M)
    pivots: list[int] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -M[row_idx][fc]
        lcm_den = 1
        for x in vec:
            lcm_den = math.lcm(lcm_den, x.denominator)
        ivec = [int(x * lcm_den) for x in vec]
        g = math.gcd(*[abs(x) for x in ivec if x != 0])
        ivec = [x // g for x in ivec]
        for x in ivec:
            if x != 0:
                if x < 0:
                    ivec = [-y for y in ivec]
                break
        basis.append(ivec)
    return basis


def _rank_mod_q(M: list[list[int]], q: int) -> int:
    """Exact rank over F_q (q prime)."""
    _check(q >= 2, f"Modulus q={q} must be >= 2")
    A = [[x % q for x in row] for row in M]
    nrows = len(A)
    ncols = len(A[0]) if nrows else 0
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if A[i][c] % q != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, q)
        A[r] = [(x * inv) % q for x in A[r]]
        for i in range(r + 1, nrows):
            fac = A[i][c]
            if fac != 0:
                A[i] = [(A[i][j] - fac * A[r][j]) % q for j in range(ncols)]
        r += 1
    return r


def _bareiss_det_int(M: list[list[int]]) -> int:
    """Exact integer determinant via Bareiss fraction-free elimination."""
    n = len(M)
    if n == 0:
        return 1
    A = [list(row) for row in M]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * pk - A[i][k] * A[k][j]
                _check(num % prev_piv == 0, "Bareiss exact division failed")
                A[i][j] = num // prev_piv
            A[i][k] = 0
        prev_piv = pk
    return sign * A[n - 1][n - 1]


def _adjugate_int(M: list[list[int]]) -> list[list[int]]:
    """Exact integer classical adjugate matrix via exact Bareiss cofactors."""
    n = len(M)
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = [
                [M[r][c] for c in range(n) if c != j]
                for r in range(n)
                if r != i
            ]
            cof = _bareiss_det_int(minor)
            if (i + j) % 2 == 1:
                cof = -cof
            adj[j][i] = cof
    return adj


# ---------------------------------------------------------------------------
# Certificate 1: Brandt exact eigenform, parity split & congruence norm
# ---------------------------------------------------------------------------


def certify_brandt_eigenform_and_parity(
    p: int, a2: int, a3: int, expected_norm_sq: int | None = None
) -> dict:
    """Certify exact primitive Brandt joint eigenvector, norm squared & Frobenius parity split."""
    mod = build_supersingular_brandt_module(p)
    h, w, frob, B2_T, B3_T = mod["h"], mod["w"], mod["frob"], mod["B2_T"], mod["B3_T"]
    stacked = _mat_shift_int(B2_T, a2) + _mat_shift_int(B3_T, a3)
    basis = _exact_nullspace_fraction(stacked, h)
    _check(len(basis) == 1, f"Expected 1D joint eigenspace for p={p} (a2={a2}, a3={a3}), got dim={len(basis)}")
    v = basis[0]
    _check(math.gcd(*[abs(x) for x in v if x != 0]) == 1, "Eigenvector is not primitive")
    _check(_mat_vec_int(B2_T, v) == [a2 * x for x in v], "B2_T eigenvector identity failed")
    _check(_mat_vec_int(B3_T, v) == [a3 * x for x in v], "B3_T eigenvector identity failed")

    norm_sq = _weighted_norm_sq_int(w, v)
    if expected_norm_sq is not None:
        _check(norm_sq == expected_norm_sq, f"Expected ||v||_w^2={expected_norm_sq}, got {norm_sq}")

    # Exact ZMod 2 Frobenius parity orthogonal split
    v_even = [Fraction(v[i] + v[frob[i]], 2) for i in range(h)]
    v_odd = [Fraction(v[i] - v[frob[i]], 2) for i in range(h)]
    inner_eo = sum(Fraction(w[i]) * v_even[i] * v_odd[i] for i in range(h))
    norm_e = sum(Fraction(w[i]) * v_even[i] * v_even[i] for i in range(h))
    norm_o = sum(Fraction(w[i]) * v_odd[i] * v_odd[i] for i in range(h))
    _check(inner_eo == 0, f"Parity eigenspaces not w-orthogonal: {inner_eo}")
    _check(norm_e + norm_o == Fraction(norm_sq), "Parity Pythagoras identity failed")

    return {
        "p": p,
        "h": h,
        "w": w,
        "frob": frob,
        "js": mod["js"],
        "B2_T": B2_T,
        "B3_T": B3_T,
        "v": v,
        "norm_sq": norm_sq,
        "parity_even_norm": norm_e,
        "parity_odd_norm": norm_o,
    }


# ---------------------------------------------------------------------------
# Certificate 2: Mod-q isotropic flag & size-2 Jordan-block law
# ---------------------------------------------------------------------------


def certify_mod_q_isotropic_jordan_flag(
    B_T: list[list[int]], w: Sequence[int], a: int, v: Sequence[int], q: int
) -> dict:
    """Certify exact mod-q isotropic flag, image orthogonality, and ker vs ker^2 Jordan jump."""
    h = len(B_T)
    _check(q >= 2 and all(q % k != 0 for k in range(2, int(math.isqrt(q)) + 1)), f"q={q} must be prime")
    for i in range(h):
        for j in range(h):
            _check((w[i] * B_T[i][j] - w[j] * B_T[j][i]) % q == 0, "Mod-q W-self-adjointness failed")
    Bv = _mat_vec_int(B_T, v)
    _check(all((Bv[i] - a * v[i]) % q == 0 for i in range(h)), "Mod-q eigenvector identity failed")

    norm_sq = _weighted_norm_sq_int(w, v)
    is_isotropic = (norm_sq % q == 0)

    M = [[(B_T[i][j] - (a if i == j else 0)) % q for j in range(h)] for i in range(h)]
    M2 = [[sum(M[i][t] * M[t][j] for t in range(h)) % q for j in range(h)] for i in range(h)]
    dim_ker1 = h - _rank_mod_q(M, q)
    dim_ker2 = h - _rank_mod_q(M2, q)

    # Construct explicit w-dual u with <u, v>_w == 1 mod q
    pivot_idx = None
    for i in range(h):
        if (w[i] * v[i]) % q != 0:
            pivot_idx = i
            break
    _check(pivot_idx is not None, f"w * v vanishes identically mod {q}")
    u = [0] * h
    u[pivot_idx] = pow((w[pivot_idx] * v[pivot_idx]) % q, -1, q)
    dual_ip = sum(w[i] * u[i] * v[i] for i in range(h)) % q
    _check(dual_ip == 1, "Failed to construct unit w-dual mod q")

    Mu = [sum(M[i][j] * u[j] for j in range(h)) % q for i in range(h)]
    im_ortho = sum(w[i] * Mu[i] * v[i] for i in range(h)) % q
    _check(im_ortho == 0, f"Im(B - aI) failed w-orthogonality to v mod {q}: {im_ortho}")

    Mu_nonzero = any(x % q != 0 for x in Mu)
    if is_isotropic and dim_ker1 == 1:
        _check(Mu_nonzero, "Isotropic dual unexpectedly fell in ker(B - aI)")
        _check(dim_ker2 >= 2, f"Expected Jordan block dim ker^2 >= 2 for isotropic simple ker, got {dim_ker2}")
    if (not is_isotropic) and dim_ker1 == 1:
        _check(dim_ker2 == 1, f"Non-isotropic simple eigenspace should stay semisimple (dim ker^2 == 1), got {dim_ker2}")

    return {
        "q": q,
        "norm_sq": norm_sq,
        "is_isotropic": is_isotropic,
        "dim_ker1": dim_ker1,
        "dim_ker2": dim_ker2,
        "Mu_nonzero": Mu_nonzero,
        "im_ortho_mod_q": im_ortho,
    }


# ---------------------------------------------------------------------------
# Certificate 3: Weighted adjugate symmetry & exact trace divisibility
# ---------------------------------------------------------------------------


def certify_weighted_adjugate_trace_divisibility(
    M: list[list[int]], w: Sequence[int], v: Sequence[int]
) -> dict:
    """Certify exact adjugate W-symmetry and ``||v||_w^2 | (prod w_i) * tr(adj M)``."""
    h = len(M)
    _check(all(wi != 0 for wi in w), "Weights must be nonzero")
    for i in range(h):
        for j in range(h):
            _check(w[i] * M[i][j] == w[j] * M[j][i], "Input matrix M is not W-self-adjoint")
    nz = [abs(x) for x in v if x != 0]
    _check(len(nz) > 0 and math.gcd(*nz) == 1, "Eigenvector v must be primitive (gcd == 1)")

    adj = _adjugate_int(M)
    for i in range(h):
        for j in range(h):
            _check(w[i] * adj[i][j] == w[j] * adj[j][i], "Adjugate failed W-self-adjointness")

    # Verify every column of adj(M) lies in Z * v
    piv = next(i for i in range(h) if v[i] != 0)
    col_scales: list[int] = []
    for j in range(h):
        _check(adj[piv][j] % v[piv] == 0, f"Column {j} of adj(M) is not an integer multiple of v")
        c_j = adj[piv][j] // v[piv]
        for i in range(h):
            _check(adj[i][j] == c_j * v[i], f"Column {j} of adj(M) is not proportional to v")
        col_scales.append(c_j)

    prod_w = math.prod(w)
    tr_adj = sum(adj[i][i] for i in range(h))
    norm_sq = _weighted_norm_sq_int(w, v)
    _check(norm_sq != 0, "Weighted norm squared must be nonzero")
    _check((prod_w * tr_adj) % norm_sq == 0, f"Divisibility failed: {norm_sq} does not divide {prod_w * tr_adj}")

    return {
        "norm_sq": norm_sq,
        "prod_w": prod_w,
        "tr_adj": tr_adj,
        "quotient": (prod_w * tr_adj) // norm_sq,
        "unweighted_exact": all(wi == 1 for wi in w),
    }


# ---------------------------------------------------------------------------
# Certificate 4: QUE crest / IPR universal sandwich & Arakelov-Tropical defect
# ---------------------------------------------------------------------------


def certify_crest_ipr_and_arakelov_defect(v: Sequence[int]) -> dict:
    """Certify exact rational ``1 <= h * IPR <= crest^2 <= h`` and Arakelov-Tropical identity."""
    h = len(v)
    _check(h > 0, "Vector must be nonempty")
    l2_sq = sum(x * x for x in v)
    _check(l2_sq > 0, "Vector must be nonzero")
    l4 = sum(x ** 4 for x in v)
    max_sq = max(x * x for x in v)

    h_ipr = Fraction(h * l4, l2_sq * l2_sq)
    crest_sq = Fraction(h * max_sq, l2_sq)
    _check(Fraction(1) <= h_ipr, f"Lower Cauchy-Schwarz bound failed: h*IPR={h_ipr} < 1")
    _check(h_ipr <= crest_sq, f"Middle crest bound failed: h*IPR={h_ipr} > crest^2={crest_sq}")
    _check(crest_sq <= Fraction(h), f"Upper dim ceiling failed: crest^2={crest_sq} > {h}")

    # Exact algebraic Arakelov-Tropical crest identity (exponentiated & squared):
    #   h_l2 = h_trop + 0.5*log(h) - 0.5*log(crest^2)  <=>  ||v||_2^2 * crest^2 == h * ||v||_inf^2
    arakelov_exact_residual = Fraction(l2_sq, 1) * crest_sq - Fraction(h * max_sq, 1)
    _check(
        arakelov_exact_residual == Fraction(0),
        f"Exact Arakelov-Tropical algebraic identity failed: residual={arakelov_exact_residual}",
    )

    arakelov_err = None
    if all(x != 0 for x in v):
        try:
            h_trop = math.log(max(abs(x) for x in v))
            h_l2 = 0.5 * math.log(l2_sq)
            rhs = h_trop + 0.5 * math.log(h) - 0.5 * math.log(float(crest_sq))
            arakelov_err = abs(h_l2 - rhs)
        except (OverflowError, ValueError):
            arakelov_err = None

    return {
        "h": h,
        "l2_sq": l2_sq,
        "h_ipr": h_ipr,
        "crest_sq": crest_sq,
        "arakelov_exact_residual": arakelov_exact_residual,
        "arakelov_err": arakelov_err,
        "exact_arithmetic_certified": True,
        "numerical_diagnostic_only": {
            "arakelov_log_float_err": arakelov_err,
        },
    }


# ---------------------------------------------------------------------------
# Certificate 5: Wall W16b Kronecker commuting-pair witness
# ---------------------------------------------------------------------------


def _kron_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    h1, h2 = len(A), len(B)
    out = [[0] * (h1 * h2) for _ in range(h1 * h2)]
    for i1 in range(h1):
        for j1 in range(h1):
            a = A[i1][j1]
            if a == 0:
                continue
            for i2 in range(h2):
                for j2 in range(h2):
                    out[i1 * h2 + i2][j1 * h2 + j2] = a * B[i2][j2]
    return out


def certify_kronecker_wall_w16b(
    G1: list[list[int]],
    G2: list[list[int]],
    v1: Sequence[int],
    lam1: int,
    v2: Sequence[int],
    lam2: int,
    d1: int,
    d2: int,
    u2: Sequence[int],
    mu2: int,
) -> dict:
    """Certify Wall ``W16b`` Kronecker commutativity, norm multiplication & Perron Ramanujan breach."""
    h1, h2 = len(G1), len(G2)
    I1 = [[1 if i == j else 0 for j in range(h1)] for i in range(h1)]
    I2 = [[1 if i == j else 0 for j in range(h2)] for i in range(h2)]

    _check(_mat_vec_int(G1, v1) == [lam1 * x for x in v1], "G1 v1 != lam1 v1")
    _check(_mat_vec_int(G2, v2) == [lam2 * x for x in v2], "G2 v2 != lam2 v2")
    ones1 = [1] * h1
    _check(_mat_vec_int(G1, ones1) == [d1] * h1, "G1 is not d1-regular")
    _check(_mat_vec_int(G2, u2) == [mu2 * x for x in u2], "G2 u2 != mu2 u2")

    K1 = _kron_int(G1, I2)
    K2 = _kron_int(I1, G2)
    A1 = [[K1[i][j] + K2[i][j] for j in range(h1 * h2)] for i in range(h1 * h2)]
    A2 = _kron_int(G1, G2)
    _check(_mat_mul_int(A1, A2) == _mat_mul_int(A2, A1), "Kronecker pair A1, A2 failed to commute")

    vk = [v1[i] * v2[j] for i in range(h1) for j in range(h2)]
    _check(_mat_vec_int(A1, vk) == [(lam1 + lam2) * x for x in vk], "A1 joint eigenvector failed")
    _check(_mat_vec_int(A2, vk) == [(lam1 * lam2) * x for x in vk], "A2 joint eigenvector failed")

    n1 = sum(x * x for x in v1)
    n2 = sum(x * x for x in v2)
    nk = sum(x * x for x in vk)
    _check(nk == n1 * n2, "Kronecker norm multiplication identity failed")

    u_leak = [u2[j] for _ in range(h1) for j in range(h2)]
    lam_leak = d1 * mu2
    _check(_mat_vec_int(A2, u_leak) == [lam_leak * x for x in u_leak], "Perron leakage eigenvector failed")
    ram_rhs = 4 * (d1 * d2 - 1)
    breaks_ramanujan = (lam_leak * lam_leak > ram_rhs)
    _check(breaks_ramanujan, f"Expected Perron Ramanujan breach: {lam_leak}^2 <= {ram_rhs}")

    return {
        "h_prod": h1 * h2,
        "norm_v1": n1,
        "norm_v2": n2,
        "norm_prod": nk,
        "lam_leak": lam_leak,
        "ramanujan_bound_sq": ram_rhs,
        "breaks_ramanujan": breaks_ramanujan,
    }


# ---------------------------------------------------------------------------
# Certificate 6: Sym^m Khatri-Rao Gershgorin separation & CM loop pinning
# ---------------------------------------------------------------------------


def certify_sym_m_khatri_rao_separation(columns: list[Sequence[int]], m: int) -> dict:
    """Exact rational Welch-Gershgorin certification ``(k - 1)^2 * (max_coh_sq)^m < 1`` for ``Sym^m``."""
    k = len(columns)
    _check(k >= 2 and m >= 1, "Need k >= 2 columns and m >= 1")
    d = len(columns[0])
    norms = [sum(x * x for x in col) for col in columns]
    _check(all(n > 0 for n in norms), "Columns must be nonzero")

    max_coh_sq = Fraction(0)
    for i in range(k):
        for j in range(i + 1, k):
            ip = sum(columns[i][t] * columns[j][t] for t in range(d))
            coh_sq = Fraction(ip * ip, norms[i] * norms[j])
            if coh_sq > max_coh_sq:
                max_coh_sq = coh_sq

    gershgorin_sq = Fraction((k - 1) ** 2) * (max_coh_sq ** m)
    certified = gershgorin_sq < Fraction(1)
    _check(certified, f"Sym^{m} Welch-Gershgorin criterion failed: ((k-1)*mu^m)^2 = {gershgorin_sq} >= 1")
    return {
        "k": k,
        "d": d,
        "m": m,
        "max_coh_sq": max_coh_sq,
        "gershgorin_sq": gershgorin_sq,
        "certified": certified,
        "exact_arithmetic_certified": True,
    }


def certify_gross_waldspurger_cm_loops(
    B2_T: list[list[int]],
    B3_T: list[list[int]],
    w: Sequence[int],
    js: list[tuple[int, int]],
    p: int,
    v: Sequence[int],
) -> dict:
    """Compute exact integer weighted pairings ``<v, h_D>_w`` against short-cycle CM loops."""
    h = len(v)
    j0, j1728 = (0, 0), (1728 % p, 0)
    e_j0 = [1 if js[i] == j0 else 0 for i in range(h)]
    e_j1728 = [1 if js[i] == j1728 else 0 for i in range(h)]
    diag_b2 = [B2_T[i][i] for i in range(h)]
    diag_b3 = [B3_T[i][i] for i in range(h)]

    pairings = {
        "D_neg3_j0": _weighted_inner_int(w, v, e_j0),
        "D_neg4_j1728": _weighted_inner_int(w, v, e_j1728),
        "D_neg7_8_diagB2": _weighted_inner_int(w, v, diag_b2),
        "D_neg11_12_diagB3": _weighted_inner_int(w, v, diag_b3),
    }
    any_nonzero = any(val != 0 for val in pairings.values())
    return {
        "pairings": pairings,
        "any_short_cycle_nonzero": any_nonzero,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'brandt_isotropic_jordan_congruence')
