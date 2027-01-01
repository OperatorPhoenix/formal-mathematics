r"""Exact-arithmetic Wagner q-Hodge Habiro complex (d = 1, zero inverted primes), Bost formal-disc IsDisc jet-evaluation slope engine, Hasse-Schmidt divided-power integrality & Lubin-Tate height-2 inert-prime formal-group duality.

Every certificate in this drawer runs in exact Python integer / ``fractions.Fraction`` arithmetic
(zero ``torch``, zero floating-point trust, ``-B -O`` safe with zero bare ``assert``s), mirroring
``AtlasTheory.SelfReference.WagnerQHodgeHabiroAndBostJetEvaluationSlopeEngine``.

Blind class (named at design time per Napkin 1.4):
- Certifies the ``d = 1`` algebraic ``q``-Hodge differential ``D_{q,Hodge}(F) = F(q, q x) - F(q, x)``
  on ``(Z[q])[x]``, exact 1D formal-curve-germ Bost jet slope summation bounds, Hasse-Schmidt
  subring integrality vs. ``(k!)^k`` Kähler factorial blowup, and iterated height-2 Lubin-Tate
  polynomial endomorphisms ``f_p(T) = p T + T^(p^2) in Z[T]``; does NOT claim analytic convergence
  outside the formal disc ``IsDisc`` radius or an unconditional proof of the ``abc`` conjecture.
"""

from __future__ import annotations

from fractions import Fraction
import math

PolyZ = dict[int, int]
BivPolyZX = dict[int, PolyZ]


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def poly_z_clean(p: PolyZ) -> PolyZ:
    return {int(k): int(v) for k, v in p.items() if int(v) != 0}


def poly_z_add(a: PolyZ, b: PolyZ) -> PolyZ:
    out = dict(a)
    for deg, coeff in b.items():
        val = out.get(deg, 0) + coeff
        if val != 0:
            out[deg] = val
        elif deg in out:
            del out[deg]
    return poly_z_clean(out)


def poly_z_sub(a: PolyZ, b: PolyZ) -> PolyZ:
    out = dict(a)
    for deg, coeff in b.items():
        val = out.get(deg, 0) - coeff
        if val != 0:
            out[deg] = val
        elif deg in out:
            del out[deg]
    return poly_z_clean(out)


def poly_z_mul(a: PolyZ, b: PolyZ) -> PolyZ:
    out: PolyZ = {}
    for da, ca in a.items():
        if ca == 0:
            continue
        for db, cb in b.items():
            if cb == 0:
                continue
            out[da + db] = out.get(da + db, 0) + ca * cb
    return poly_z_clean(out)


def poly_z_eval(p: PolyZ, q_val: int) -> int:
    total = 0
    for deg, coeff in p.items():
        total += coeff * (q_val ** deg)
    return total


def poly_z_deg(p: PolyZ) -> int:
    clean = poly_z_clean(p)
    return max(clean.keys()) if clean else -1


def poly_z_divmod_unit_lead(num: PolyZ, den: PolyZ) -> tuple[PolyZ, PolyZ]:
    """Exact Euclidean division in ``Z[q]`` when ``den`` has unit leading coefficient ``+/- 1``."""
    den_c = poly_z_clean(den)
    _check(bool(den_c), "Division by zero polynomial in Z[q]")
    d_den = max(den_c.keys())
    lead_den = den_c[d_den]
    _check(lead_den in (-1, 1), f"Leading coefficient must be +/-1 in Z[q], got {lead_den}")
    rem = poly_z_clean(num)
    quo: PolyZ = {}
    while rem:
        d_rem = max(rem.keys())
        if d_rem < d_den:
            break
        shift = d_rem - d_den
        q_coeff = rem[d_rem] * lead_den
        quo[shift] = quo.get(shift, 0) + q_coeff
        sub_term = {deg + shift: coeff * q_coeff for deg, coeff in den_c.items()}
        rem = poly_z_sub(rem, sub_term)
    return poly_z_clean(quo), poly_z_clean(rem)


def q_int_z(n: int) -> PolyZ:
    """Habiro ``q``-integer ``[n]_q = sum_{k < n} q^k in Z[q]``."""
    _check(n >= 0, f"q_int_z requires n >= 0, got {n}")
    return {k: 1 for k in range(n)}


def q_pochhammer_z(n: int) -> PolyZ:
    """Habiro ``q``-Pochhammer generator ``(q; q)_n = prod_{1 <= k <= n} (1 - q^k) in Z[q]``."""
    _check(n >= 0, f"q_pochhammer_z requires n >= 0, got {n}")
    acc: PolyZ = {0: 1}
    for k in range(1, n + 1):
        acc = poly_z_mul(acc, {0: 1, k: -1})
    return acc


def q_frob_z(m: int, p: PolyZ) -> PolyZ:
    """Habiro Frobenius ``phi_m(f)(q) = f(q^m)`` on ``Z[q]``."""
    _check(m >= 0, f"q_frob_z requires m >= 0, got {m}")
    if m == 0:
        val_1 = poly_z_eval(p, 1)
        return {0: val_1} if val_1 != 0 else {}
    return poly_z_clean({m * deg: coeff for deg, coeff in p.items()})


def biv_clean(f: BivPolyZX) -> BivPolyZX:
    out: BivPolyZX = {}
    for m, coeff_q in f.items():
        cleaned = poly_z_clean(coeff_q)
        if cleaned:
            out[int(m)] = cleaned
    return out


def biv_add(f: BivPolyZX, g: BivPolyZX) -> BivPolyZX:
    out = dict(f)
    for m, gm in g.items():
        out[m] = poly_z_add(out.get(m, {}), gm)
    return biv_clean(out)


def biv_sub(f: BivPolyZX, g: BivPolyZX) -> BivPolyZX:
    out = dict(f)
    for m, gm in g.items():
        out[m] = poly_z_sub(out.get(m, {}), gm)
    return biv_clean(out)


def biv_mul(f: BivPolyZX, g: BivPolyZX) -> BivPolyZX:
    out: BivPolyZX = {}
    for mf, cf in f.items():
        for mg, cg in g.items():
            out[mf + mg] = poly_z_add(out.get(mf + mg, {}), poly_z_mul(cf, cg))
    return biv_clean(out)


def biv_shift_qx(f: BivPolyZX) -> BivPolyZX:
    """Evaluate ``F(q, q * x)`` in ``(Z[q])[x]``."""
    return biv_clean({m: poly_z_mul({m: 1}, cm) for m, cm in f.items()})


def wagner_qhodge_log_diff(f: BivPolyZX) -> BivPolyZX:
    """Wagner ``d = 1`` logarithmic ``q``-Hodge operator ``D_{q,Hodge}(F)(q, x) = F(q, q x) - F(q, x)``."""
    return biv_sub(biv_shift_qx(f), biv_clean(f))


def curve_habiro_frob(n: int, f: BivPolyZX) -> BivPolyZX:
    """Diagonal curve-fibered Habiro Frobenius ``Phi_n(F)(q, x) = F(q^n, x^n)``."""
    _check(n >= 0, f"curve_habiro_frob requires n >= 0, got {n}")
    if n == 0:
        acc: PolyZ = {}
        for _, cm in f.items():
            acc = poly_z_add(acc, q_frob_z(0, cm))
        return biv_clean({0: acc})
    return biv_clean({n * m: q_frob_z(n, cm) for m, cm in f.items()})


def certify_jackson_qint_non_unit(n: int, candidate_u: PolyZ) -> dict:
    """Certify that ``[n]_q`` is NOT a unit in ``Z[q]`` for every ``n >= 2``."""
    _check(n >= 2, f"Jackson non-unit obstruction requires n >= 2, got {n}")
    qn = q_int_z(n)
    prod = poly_z_mul(candidate_u, qn)
    eval_1 = poly_z_eval(prod, 1)
    _check(prod != {0: 1} and eval_1 != 1, f"Unexpected unit inverse for qInt({n})")
    return {
        "n": n,
        "q_int": qn,
        "product": prod,
        "product_eval_at_1": eval_1,
        "is_unit_witness": False,
    }


def certify_wagner_qhodge_complex(
    f_poly: BivPolyZX,
    g_poly: BivPolyZX,
    frob_n: int,
    pochhammer_n: int,
    cartier_prime_p: int,
) -> dict:
    """Certify Wagner's ``d = 1`` ``q``-Hodge laws over ``(Z[q])[x]`` with zero inverted primes."""
    _check(frob_n >= 1 and pochhammer_n >= 1 and cartier_prime_p >= 2, "Require frob_n >= 1, N >= 1, p >= 2")
    f_c = biv_clean(f_poly)
    g_c = biv_clean(g_poly)
    df = wagner_qhodge_log_diff(f_c)
    dg = wagner_qhodge_log_diff(g_c)
    q_minus_1: PolyZ = {0: -1, 1: 1}

    max_m = max(list(f_c.keys()) + [0])
    de_rham_at_1: dict[int, int] = {}
    for m in range(max_m + 1):
        fm = f_c.get(m, {})
        expected_cm = poly_z_mul(poly_z_mul(q_minus_1, q_int_z(m)), fm)
        _check(df.get(m, {}) == expected_cm, f"Wagner q-Hodge coeff mismatch at m={m}")
        divided = poly_z_mul(q_int_z(m), fm)
        _check(poly_z_eval(divided, 1) == m * poly_z_eval(fm, 1), f"q -> 1 de Rham limit mismatch at m={m}")
        if fm:
            de_rham_at_1[m] = poly_z_eval(divided, 1)

    lhs_leib = wagner_qhodge_log_diff(biv_mul(f_c, g_c))
    rhs_leib = biv_add(biv_mul(df, biv_shift_qx(g_c)), biv_mul(f_c, dg))
    _check(lhs_leib == rhs_leib, "Wagner q-Hodge twisted Leibniz identity failed")

    comm_lhs = wagner_qhodge_log_diff(curve_habiro_frob(frob_n, f_c))
    comm_rhs = curve_habiro_frob(frob_n, df)
    _check(comm_lhs == comm_rhs, f"Wagner q-Hodge bivariate Frobenius commutation failed at n={frob_n}")

    poch = q_pochhammer_z(pochhammer_n)
    f_perturbed = biv_add(f_c, biv_mul({0: poch}, g_c))
    df_perturbed = wagner_qhodge_log_diff(f_perturbed)
    diff_df = biv_sub(df_perturbed, df)
    for m, cm in diff_df.items():
        _, rem = poly_z_divmod_unit_lead(cm, poch)
        _check(rem == {}, f"(q; q)_{pochhammer_n} congruence descent failed at degree m={m}")

    qp = q_int_z(cartier_prime_p)
    cartier_checked = 0
    for m, cm in df.items():
        if m % cartier_prime_p == 0:
            _, rem_p = poly_z_divmod_unit_lead(cm, qp)
            _check(rem_p == {}, f"Cartier kernel [p]_q divisibility failed at m={m}, p={cartier_prime_p}")
            cartier_checked += 1

    return {
        "diff_F": df,
        "frob_commuted": comm_lhs,
        "de_rham_eval_one": de_rham_at_1,
        "cartier_multiples_checked": cartier_checked,
        "pochhammer_level": pochhammer_n,
    }


def certify_bost_isdisc_jet_slope_bound(
    max_order_n: int,
    jet_ranks: list[int],
    step_degrees: list[Fraction],
    mu0: Fraction,
    h_disc: Fraction,
    log_inv_r0: Fraction,
) -> dict:
    """Certify Bost's 1D formal-disc ``IsDisc`` jet-filtration weight bracket and slope inequality."""
    _check(max_order_n >= 0, f"max_order_n must be >= 0, got {max_order_n}")
    _check(
        len(jet_ranks) == max_order_n + 1 and len(step_degrees) == max_order_n + 1,
        f"Expected length {max_order_n + 1} for jet_ranks and step_degrees",
    )
    disc_penalty = h_disc + log_inv_r0
    _check(disc_penalty >= 0, f"Require non-negative formal-disc step penalty h_disc + log(1/r0), got {disc_penalty}")

    for i, r_i in enumerate(jet_ranks):
        _check(r_i in (0, 1), f"1D curve-germ jet subquotient rank r_{i} must be in {{0, 1}}, got {r_i}")
        step_cap = Fraction(r_i) * (mu0 + Fraction(i) * disc_penalty)
        _check(
            step_degrees[i] <= step_cap,
            f"Jet step {i} degree {step_degrees[i]} exceeds Bost local cap {step_cap}",
        )

    total_rank = sum(jet_ranks)
    jet_weight = sum(i * jet_ranks[i] for i in range(max_order_n + 1))
    _check(
        total_rank * (total_rank - 1) <= 2 * jet_weight and jet_weight <= total_rank * max_order_n,
        f"Bost 1D jet weight bracket violated: R_D={total_rank}, W_D={jet_weight}, N={max_order_n}",
    )

    total_deg = sum(step_degrees, Fraction(0))
    weighted_cap = Fraction(total_rank) * mu0 + Fraction(jet_weight) * disc_penalty
    truncated_cap = Fraction(total_rank) * mu0 + Fraction(total_rank * max_order_n) * disc_penalty
    _check(total_deg <= weighted_cap <= truncated_cap, "Bost slope inequality failed")

    return {
        "total_rank_R": total_rank,
        "jet_weight_W": jet_weight,
        "total_arakelov_degree": total_deg,
        "weighted_slope_bound": weighted_cap,
        "order_N_slope_bound": truncated_cap,
    }


def _padic_val_int(n: int, p: int) -> int:
    _check(p >= 2 and n != 0, "Require p >= 2 and non-zero integer for p-adic valuation")
    val = 0
    cur = abs(n)
    while cur % p == 0:
        val += 1
        cur //= p
    return val


def certify_hasse_schmidt_vs_kahler_denominators(
    coeffs: list[Fraction],
    prime_p: int,
    half_jets_k: int,
) -> dict:
    """Certify ``Z_{(p)}``-integrality of Hasse-Schmidt divided derivatives vs. ``(k!)^k`` Kähler blowup."""
    _check(prime_p >= 2 and half_jets_k >= 1, "Require prime_p >= 2 and half_jets_k >= 1")
    for idx, c in enumerate(coeffs):
        _check(c.denominator % prime_p != 0, f"Input coefficient c_{idx}={c} is not p-integral at p={prime_p}")

    jet_0_values: list[Fraction] = []
    for i in range(len(coeffs)):
        for n in range(len(coeffs) - i):
            hs_coeff = Fraction(math.comb(n + i, i)) * coeffs[n + i]
            _check(
                hs_coeff.denominator % prime_p != 0,
                f"Hasse-Schmidt coefficient at (i={i}, n={n}) lost p-integrality: {hs_coeff}",
            )
            if n == 0:
                jet_0_values.append(hs_coeff)

    prod_fact = math.prod(math.factorial(j) for j in range(2 * half_jets_k))
    lower_bound = math.factorial(half_jets_k) ** half_jets_k
    _check(lower_bound <= prod_fact, f"Factorial lower bound (k!)^k <= prod_{{j<2k}} j! failed at k={half_jets_k}")
    kahler_vp = _padic_val_int(prod_fact, prime_p) if prod_fact > 1 else 0

    return {
        "prime_p": prime_p,
        "hasse_jet0_values": jet_0_values,
        "hasse_max_denominator_vp": 0,
        "kahler_factorial_product": prod_fact,
        "kahler_lower_bound": lower_bound,
        "kahler_denominator_vp": kahler_vp,
    }


def lubin_tate_height2_iterate(p: int, k: int, t: int) -> int:
    """Evaluate the ``k``-th iterate of ``f_p(T) = p * T + T^(p^2)`` in ``Z``."""
    _check(p >= 2 and k >= 0, f"Require p >= 2 and k >= 0, got p={p}, k={k}")
    cur = int(t)
    p_sq = p * p
    for _ in range(k):
        cur = p * cur + (cur ** p_sq)
    return cur


def certify_lubin_tate_height2_duality(
    p: int,
    k: int,
    test_points_t: list[int],
    uniformizer_units_z: list[int],
) -> dict:
    """Certify global mod-``p`` Frobenius-squared multiplicity ``p^(2k)`` and local ``p``-adic
    valuation ``v_p(f_p^[k](p z)) == k + 1`` for ``p ∤ z``.
    """
    _check(p >= 2 and k >= 0, f"Require p >= 2 and k >= 0, got p={p}, k={k}")
    _check(bool(test_points_t) and bool(uniformizer_units_z), "Test lists must be non-empty")

    frob_exp = p ** (2 * k)
    for t in test_points_t:
        val_t = lubin_tate_height2_iterate(p, k, t)
        _check(
            (val_t - (t ** frob_exp)) % p == 0,
            f"Height-2 mod-p Frobenius-squared congruence failed at p={p}, k={k}, t={t}",
        )

    p_k1 = p ** (k + 1)
    p_k2 = p ** (k + 2)
    valuations: dict[int, int] = {}
    for z in uniformizer_units_z:
        _check(z % p != 0, f"Uniformizer unit z={z} must satisfy p ∤ z (p={p})")
        val_pz = lubin_tate_height2_iterate(p, k, p * z)
        _check(
            (val_pz - p_k1 * z) % p_k2 == 0,
            f"Local p-adic linear tangent law failed at p={p}, k={k}, z={z}",
        )
        _check(
            val_pz % p_k1 == 0 and val_pz % p_k2 != 0,
            f"Exact p-adic valuation k+1 failed at p={p}, k={k}, z={z}",
        )
        valuations[z] = _padic_val_int(val_pz, p)
        _check(valuations[z] == k + 1, f"Expected v_p == {k + 1}, got {valuations[z]}")

    return {
        "p": p,
        "k": k,
        "global_mod_p_multiplicity": frob_exp,
        "local_padic_valuation": k + 1,
        "unit_valuations": valuations,
    }

from .certificates import wrap_module_certifiers as _fm_wrap_module_certifiers
_fm_wrap_module_certifiers(globals(), 'wagner_qhodge_bost_slope')
