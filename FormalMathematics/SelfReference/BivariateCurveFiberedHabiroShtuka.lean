import Mathlib
import FormalMathematics.SelfReference.AbcNegativeSpaceConstraints
import FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka

/-!
# Curve-Fibered Bivariate Habiro Absolute Shtukas & Layer 1 ↔ Layer 4 Unification (`BivariateCurveFiberedHabiroShtuka`)

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent) Layer 5A module lifting Layer 4A's point-fibered Habiro /
`q`-prismatic absolute shtukas from `Y_q = Spec ℋ(ℤ)` to the bivariate curve-fibered base
`X ×_{𝔽₁} Y_q = Spec ℤ[t, q]` with diagonal Frobenius `Φ_m : (t, q) ↦ (t^m, q^m)`:

1. **Homogenized Bivariate Prismatic Cocycle `[m]_{t, q} ∈ ℤ[t][q]`:**
   - `bivFrob`, `bivFrob_comp`: exact commuting diagonal Frobenius monoid `Φ_m ∘ Φ_n = Φ_{m n}`.
   - `qIntBiv`, `t_sub_q_mul_qIntBiv`, `qIntBiv_mul_bivFrob`: exact bivariate cocycle
     `[m]_{t, q} * Φ_m([n]_{t, q}) = [m n]_{t, q}` with `(t - q) [m]_{t, q} = t^m - q^m`.
   - **Exact 3-Fiber Unification (`qIntBiv_eval_t_one`, `qIntBiv_eval_diag`,
     `qIntBiv_unifies_borger_carry`, `qIntBiv_unifies_borger_carry_diff`):**
     * Base fiber `t = 1` recovers Layer 4A's Habiro `q`-integer `[m]_q`;
     * Diagonal fiber `t = q` recovers classical multiplication `m q^{m - 1}`;
     * Arithmetic `abc` fiber `(t, q) = (a, -b)` (for every odd prime `p`) recovers Layer 1's
       Borger carry 2-cocycle `C_p(a, b)` identically via
       `(a + b) * [p]_{a, -b} = (a + b)^p - p * carryCocycle p a b` (and at `(c, a)` via
       `b * [p]_{c, a} = b^p + p * carryCocycle p a b`), unifying Layer 1 and Layer 4A in one
       homogeneous polynomial and proving why the unit torus `|t| = |q| = 1` has `L²(T²)` energy
       `m` (`qIntBiv_torus_l2_sq`) while specializing off-torus to `(a, -b)` triggers Layer 1's
       exponential `c^{p - 1}` blowup!
2. **Concrete Non-Abelian Curve-Fibered Habiro Absolute Shtuka (`CurveFiberedHabiroShtuka r`):**
   - Defines `CurveFiberedHabiroShtuka r` as an exact bivariate multiplicative `ℕ⁺`-1-cocycle
     `M_p(t, q) * Φ_p(M_l(t, q)) = M_{p l}(t, q)` over `ℤ[t][q]`.
   - Constructs the explicit rank-2 curve-fibered shtuka `curveFiberedNonAbelianShtuka` by
     twisting Layer 4A's provably non-split `habiroPrimeKummerShtuka 2` by
     `U(t) = ![![1, t], ![t, 1 + t^2]] ∈ SL₂(ℤ[t])`, with `det M_p = [p]_q`.
   - Proves (`curveFiberedNonAbelianShtuka_breaks_commutativity_and_cm_wall`) that at
     `(t, q) = (2, 1)`, `M_2(2, 1)` and `M_3(2, 1)` **do NOT commute** (commutator
     `![![-12, 2], ![-98, 12]] ≠ 0`) and have **strictly distinct quadratic discriminants**
     (`Δ_2 = 1` splitting over `ℚ` vs. `Δ_3 = 244 = 4 · 61`, non-square in `ℤ`!),
     constructively breaking Layer 4A/4B's point-fibered abelian `q = 1` / CM rigidity wall!
3. **Full `HabiroAbsoluteShtuka.IsGaugeRelated` Setoid & Determinant Invariance:**
   - Upgrades Layer 4A's `IsGaugeRelated` to a full equivalence relation (`symm`, `trans`,
     matching `NonabelianResidualClassification.objectSetoid`) and proves `q = 1` determinant
     invariance (`eval_one_det_eq_of_isGaugeRelated`).

Scope note: Every theorem is 100% unconditional, `0 sorry`, standard-axioms-only, pure `NO DATA` /
`law` extent; does NOT claim an unconditional proof of the `abc` conjecture.
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.BivariateCurveFiberedHabiroShtuka

open scoped BigOperators Matrix
open Finset Polynomial
open FormalMathematics.SelfReference.AbcNegativeSpaceConstraints
open FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka

/-! ## Section 1: Homogenized Bivariate Prismatic Cocycle `[m]_{t, q}` & Layer 1 ↔ Layer 4 Unification -/

section BivariatePrismaticCocycle

/-- The bivariate polynomial ring `ℤ[t][q]`: outer variable `X` is `q`, inner `C X` is `t`. -/
abbrev BivPoly := Polynomial (Polynomial ℤ)

/-- Exact diagonal Frobenius endomorphism `Φ_m : ℤ[t][q] →+* ℤ[t][q]` sending `t ↦ t^m, q ↦ q^m`. -/
noncomputable def bivFrob (m : ℕ) : BivPoly →+* BivPoly :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (qFrob m)) ((X : BivPoly) ^ m)

@[simp]
theorem bivFrob_C (m : ℕ) (p : ℤ[X]) : bivFrob m (C p) = C (qFrob m p) := by
  simp [bivFrob]

@[simp]
theorem bivFrob_X (m : ℕ) : bivFrob m (X : BivPoly) = (X : BivPoly) ^ m := by
  simp [bivFrob]

@[simp]
theorem bivFrob_X_pow (m k : ℕ) : bivFrob m ((X : BivPoly) ^ k) = (X : BivPoly) ^ (m * k) := by
  rw [map_pow, bivFrob_X, ← pow_mul]

/-- **Exact Bivariate Commuting Frobenius Monoid Law:** `Φ_m (Φ_n f) = Φ_{m * n} f`. -/
theorem bivFrob_comp (m n : ℕ) (f : BivPoly) :
    bivFrob m (bivFrob n f) = bivFrob (m * n) f := by
  change ((bivFrob m).comp (bivFrob n)) f = bivFrob (m * n) f
  congr 1
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext; simp
    · simp [← pow_mul]
  · simp [pow_mul]

/-- Homogenized bivariate `q`-integer `[m]_{t, q} = ∑ j < m, t^j * q^(m - 1 - j) ∈ ℤ[t][q]`. -/
noncomputable def qIntBiv (m : ℕ) : BivPoly :=
  ∑ j ∈ Finset.range m, C ((X : ℤ[X]) ^ j) * (X : BivPoly) ^ (m - 1 - j)

/-- **Fundamental Homogeneous Geometric-Sum Identity:** `(t - q) * [m]_{t, q} = t^m - q^m`. -/
theorem t_sub_q_mul_qIntBiv (m : ℕ) :
    (C (X : ℤ[X]) - (X : BivPoly)) * qIntBiv m = C ((X : ℤ[X]) ^ m) - (X : BivPoly) ^ m := by
  have hgeom := Commute.mul_geom_sum₂ (Commute.all (C (X : ℤ[X]) : BivPoly) (X : BivPoly)) m
  have hsum : (∑ i ∈ Finset.range m, (C (X : ℤ[X]) : BivPoly) ^ i * (X : BivPoly) ^ (m - 1 - i)) =
      qIntBiv m := by
    unfold qIntBiv
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow]
  rw [hsum, ← map_pow] at hgeom
  exact hgeom

/-- **Exact Bivariate Prismatic Cocycle Law:** `[m]_{t, q} * Φ_m([n]_{t, q}) = [m * n]_{t, q}`. -/
theorem qIntBiv_mul_bivFrob (m n : ℕ) :
    qIntBiv m * bivFrob m (qIntBiv n) = qIntBiv (m * n) := by
  have hne : (C (X : ℤ[X]) - (X : BivPoly)) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun f : BivPoly => f.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_zero,
      Polynomial.eval_zero] at h0
    have h1 := congr_arg (fun p : ℤ[X] => p.eval 1) h0
    simp at h1
  apply mul_left_cancel₀ hne
  calc
    (C (X : ℤ[X]) - (X : BivPoly)) * (qIntBiv m * bivFrob m (qIntBiv n))
        = ((C (X : ℤ[X]) - (X : BivPoly)) * qIntBiv m) * bivFrob m (qIntBiv n) := by ring
    _ = (C ((X : ℤ[X]) ^ m) - (X : BivPoly) ^ m) * bivFrob m (qIntBiv n) := by
          rw [t_sub_q_mul_qIntBiv]
    _ = bivFrob m ((C (X : ℤ[X]) - (X : BivPoly)) * qIntBiv n) := by
          simp [map_mul, map_sub]
    _ = bivFrob m (C ((X : ℤ[X]) ^ n) - (X : BivPoly) ^ n) := by
          rw [t_sub_q_mul_qIntBiv]
    _ = C ((X : ℤ[X]) ^ (m * n)) - (X : BivPoly) ^ (m * n) := by
          simp [map_sub, ← pow_mul]
    _ = (C (X : ℤ[X]) - (X : BivPoly)) * qIntBiv (m * n) := (t_sub_q_mul_qIntBiv (m * n)).symm

/-- **Exact Fiber `t = 1` Recovers Layer 4A's Habiro `q`-Integer `[m]_q`:** -/
theorem qIntBiv_eval_t_one (m : ℕ) :
    Polynomial.map (Polynomial.evalRingHom (1 : ℤ)) (qIntBiv m) = qInt m := by
  unfold qIntBiv qInt
  rw [Polynomial.map_sum]
  have hterm : ∀ j ∈ Finset.range m,
      Polynomial.map (Polynomial.evalRingHom (1 : ℤ))
        (C ((X : ℤ[X]) ^ j) * (X : BivPoly) ^ (m - 1 - j)) = (X : ℤ[X]) ^ (m - 1 - j) := by
    intro j _
    simp
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_range_reflect (fun k => (X : ℤ[X]) ^ k) m

/-- **Exact Diagonal Fiber `t = q` Recovers Classical Multiplication `m * q^(m - 1)`:** -/
theorem qIntBiv_eval_diag (m : ℕ) :
    Polynomial.eval₂ (RingHom.id ℤ[X]) (X : ℤ[X]) (qIntBiv m) =
      C (m : ℤ) * (X : ℤ[X]) ^ (m - 1) := by
  unfold qIntBiv
  rw [Polynomial.eval₂_finsetSum]
  have hterm : ∀ j ∈ Finset.range m,
      Polynomial.eval₂ (RingHom.id ℤ[X]) (X : ℤ[X])
        (C ((X : ℤ[X]) ^ j) * (X : BivPoly) ^ (m - 1 - j)) = (X : ℤ[X]) ^ (m - 1) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, RingHom.id_apply,
      ← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Polynomial.C_eq_natCast]

/-- **Exact Layer 1 ↔ Layer 4 Unification (`(t, q) = (a, -b)` Recovers Borger's `carryCocycle`!):**
for EVERY odd prime `p` and ALL integers `a, b : ℤ`, specializing the homogenized bivariate
prismatic cocycle `[p]_{t, q}` to `(t, q) = (a, -b)` satisfies
`(a + b) * [p]_{a, -b} = (a + b)^p - p * carryCocycle p a b`! -/
theorem qIntBiv_unifies_borger_carry (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (a b : ℤ) :
    (a + b) * Polynomial.eval₂ (Polynomial.evalRingHom a) (-b) (qIntBiv p) =
      (a + b) ^ p - (p : ℤ) * carryCocycle p a b := by
  have hp_odd : Odd p := hp.odd_of_ne_two hodd
  have hneg : (-b) ^ p = -(b ^ p) := hp_odd.neg_pow b
  have hspec := congr_arg (Polynomial.eval₂ (Polynomial.evalRingHom a) (-b))
    (t_sub_q_mul_qIntBiv p)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_X_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_pow,
    sub_neg_eq_add, hneg] at hspec
  have hcarry := mul_carryCocycle p hp a b
  linarith

/-- **Second `abc` Fiber Unification (`(t, q) = (a + b, a)`):**
for EVERY prime `p` (including `p = 2`!) and ALL `a, b : ℤ`,
`b * [p]_{a + b, a} = b^p + p * carryCocycle p a b`! -/
theorem qIntBiv_unifies_borger_carry_diff (p : ℕ) (hp : p.Prime) (a b : ℤ) :
    b * Polynomial.eval₂ (Polynomial.evalRingHom (a + b)) a (qIntBiv p) =
      b ^ p + (p : ℤ) * carryCocycle p a b := by
  have hspec := congr_arg (Polynomial.eval₂ (Polynomial.evalRingHom (a + b)) a)
    (t_sub_q_mul_qIntBiv p)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_X_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_pow,
    add_sub_cancel_left] at hspec
  have hcarry := mul_carryCocycle p hp a b
  linarith

/-- **Exact `L²(T²)` Unit-Torus Parseval Energy of `[m]_{t, q}` Equals `m` (Zero Torus Blowup!):**
every `q`-coefficient of `[m]_{t, q}` is a single unit monomial `t^{m - 1 - k}`, so the total
sum of squared integer coefficients over `ℤ[t, q]` is identically `m` (linear in `m`, zero
exponential carry blowup on `|t| = |q| = 1`, in stark contrast to off-torus `(a, -b)`!). -/
theorem qIntBiv_torus_l2_sq (m : ℕ) :
    (qIntBiv m).support.sum (fun k =>
      ((qIntBiv m).coeff k).support.sum (fun j => (((qIntBiv m).coeff k).coeff j) ^ 2)) = (m : ℤ) := by
  have hcoeff : ∀ k : ℕ, (qIntBiv m).coeff k =
      if k < m then (X : ℤ[X]) ^ (m - 1 - k) else 0 := by
    intro k
    unfold qIntBiv
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkm : k < m
    · rw [if_pos hkm]
      rw [Finset.sum_eq_single (m - 1 - k)]
      · have heq : m - 1 - (m - 1 - k) = k := by omega
        simp [heq]
      · intro j hj hne
        have hjm : j < m := Finset.mem_range.mp hj
        have hne' : k ≠ m - 1 - j := by omega
        simp [hne']
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hkm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hne' : k ≠ m - 1 - j := by omega
      simp [hne']
  have hsupp : (qIntBiv m).support = Finset.range m := by
    ext k
    simp only [Polynomial.mem_support_iff, hcoeff k, Finset.mem_range]
    by_cases hkm : k < m
    · rw [if_pos hkm]
      exact ⟨fun _ => hkm, fun _ => pow_ne_zero _ (Polynomial.X_ne_zero (R := ℤ))⟩
    · simp [hkm]
  rw [hsupp]
  have hterm : ∀ k ∈ Finset.range m,
      ((qIntBiv m).coeff k).support.sum (fun j => (((qIntBiv m).coeff k).coeff j) ^ 2) = 1 := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [hcoeff k, if_pos hkm]
    have hsupp_mono : ((X : ℤ[X]) ^ (m - 1 - k)).support = {m - 1 - k} := by
      ext j
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_X_pow, Finset.mem_singleton]
      by_cases hjk : j = m - 1 - k
      · simp [hjk]
      · simp [hjk]
    rw [hsupp_mono, Finset.sum_singleton, Polynomial.coeff_X_pow_self]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

end BivariatePrismaticCocycle

/-! ## Section 2: Concrete Non-Abelian Curve-Fibered Habiro Absolute Shtukas Over `X ×_{𝔽₁} Y_q` -/

section CurveFiberedShtuka

/-- **Concrete Rank-`r` Curve-Fibered Habiro Absolute Shtuka Over `X ×_{𝔽₁} Y_q = Spec ℤ[t, q]`:**
a multiplicative `ℕ⁺`-1-cocycle `M : ℕ → Matrix (Fin r) (Fin r) ℤ[t][q]` with respect to the
diagonal Frobenius `Φ_p : (t, q) ↦ (t^p, q^p)`. -/
structure CurveFiberedHabiroShtuka (r : ℕ) where
  frobMat : ℕ → Matrix (Fin r) (Fin r) BivPoly
  frobMat_one : frobMat 1 = 1
  frobMat_mul : ∀ p l : ℕ, 1 ≤ p → 1 ≤ l →
    frobMat p * (frobMat l).map (bivFrob p) = frobMat (p * l)

/-- Exact embedding of `ℤ[q]` into `ℤ[t][q]` as `t`-independent polynomials. -/
noncomputable def embedQ : ℤ[X] →+* BivPoly :=
  Polynomial.mapRingHom Polynomial.C

theorem bivFrob_embedQ (m : ℕ) (f : ℤ[X]) :
    bivFrob m (embedQ f) = embedQ (qFrob m f) := by
  change ((bivFrob m).comp embedQ) f = (embedQ.comp (qFrob m)) f
  congr 1
  apply Polynomial.ringHom_ext'
  · ext; simp [embedQ]
  · simp [embedQ]

/-- Unimodular curve twist `U(t) = ![![1, t], ![t, 1 + t^2]] ∈ SL₂(ℤ[t]) ⊂ SL₂(ℤ[t][q])`. -/
noncomputable def curveTwistU (k : ℕ) : Matrix (Fin 2) (Fin 2) BivPoly :=
  ![![1, C ((X : ℤ[X]) ^ k)], ![C ((X : ℤ[X]) ^ k), 1 + C ((X : ℤ[X]) ^ (2 * k))]]

/-- Explicit inverse `U(t^k)⁻¹ = ![![1 + t^(2k), -t^k], ![-t^k, 1]] ∈ SL₂(ℤ[t][q])`. -/
noncomputable def curveTwistUInv (k : ℕ) : Matrix (Fin 2) (Fin 2) BivPoly :=
  ![![1 + C ((X : ℤ[X]) ^ (2 * k)), -C ((X : ℤ[X]) ^ k)], ![-C ((X : ℤ[X]) ^ k), 1]]

theorem curveTwistUInv_mul_curveTwistU (k : ℕ) :
    curveTwistUInv k * curveTwistU k = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [curveTwistUInv, curveTwistU, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Fin.isValue]
  · change (1 + C ((X : ℤ[X]) ^ (2 * k))) * 1 + (-C ((X : ℤ[X]) ^ k)) * C ((X : ℤ[X]) ^ k) = 1
    have hsq : C ((X : ℤ[X]) ^ k) * C ((X : ℤ[X]) ^ k) = C ((X : ℤ[X]) ^ (2 * k)) := by
      rw [← map_mul, ← pow_add, show k + k = 2 * k by omega]
    linear_combination -hsq
  · change (1 + C ((X : ℤ[X]) ^ (2 * k))) * C ((X : ℤ[X]) ^ k) +
      (-C ((X : ℤ[X]) ^ k)) * (1 + C ((X : ℤ[X]) ^ (2 * k))) = 0
    ring
  · change (-C ((X : ℤ[X]) ^ k)) * 1 + 1 * C ((X : ℤ[X]) ^ k) = 0
    ring
  · change (-C ((X : ℤ[X]) ^ k)) * C ((X : ℤ[X]) ^ k) + 1 * (1 + C ((X : ℤ[X]) ^ (2 * k))) = 1
    have hsq : C ((X : ℤ[X]) ^ k) * C ((X : ℤ[X]) ^ k) = C ((X : ℤ[X]) ^ (2 * k)) := by
      rw [← map_mul, ← pow_add, show k + k = 2 * k by omega]
    linear_combination -hsq

theorem curveTwistU_det (k : ℕ) : (curveTwistU k).det = 1 := by
  simp only [curveTwistU, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : C ((X : ℤ[X]) ^ k) * C ((X : ℤ[X]) ^ k) = C ((X : ℤ[X]) ^ (2 * k)) := by
    rw [← map_mul, ← pow_add, show k + k = 2 * k by omega]
  linear_combination -hsq

theorem curveTwistUInv_det (k : ℕ) : (curveTwistUInv k).det = 1 := by
  simp only [curveTwistUInv, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : C ((X : ℤ[X]) ^ k) * C ((X : ℤ[X]) ^ k) = C ((X : ℤ[X]) ^ (2 * k)) := by
    rw [← map_mul, ← pow_add, show k + k = 2 * k by omega]
  linear_combination -hsq

theorem curveTwistU_map_bivFrob (p k : ℕ) :
    (curveTwistU k).map (bivFrob p) = curveTwistU (p * k) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [curveTwistU, map_add, map_one, bivFrob_C, ← pow_mul, mul_left_comm]

theorem curveTwistUInv_map_bivFrob (p k : ℕ) :
    (curveTwistUInv k).map (bivFrob p) = curveTwistUInv (p * k) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [curveTwistUInv, map_add, map_neg, map_one, bivFrob_C, ← pow_mul, mul_left_comm]

/-- **Concrete Non-Abelian Rank-2 Curve-Fibered Habiro Absolute Shtuka:**
twisting ANY point-fibered rank-2 `HabiroAbsoluteShtuka 2` `S` (in particular, our provably
non-split `habiroPrimeKummerShtuka 2`!) by `U(t) = ![![1, t], ![t, 1 + t^2]] ∈ SL₂(ℤ[t])`
produces an exact bivariate multiplicative 1-cocycle `M_p(t, q) = U(t) * S_p(q) * U(t^p)⁻¹`
over `ℤ[t][q]` with `det (M_p) = det (S_p)`! -/
noncomputable def curveTwistShtuka (S : HabiroAbsoluteShtuka 2) : CurveFiberedHabiroShtuka 2 where
  frobMat p := curveTwistU 1 * (S.frobMat p).map embedQ * curveTwistUInv p
  frobMat_one := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ[X]).map embedQ = 1 := by
      apply Matrix.ext; intro i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [S.frobMat_one, h1, mul_one]
    have hmul : curveTwistU 1 * curveTwistUInv 1 = 1 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [curveTwistU, curveTwistUInv, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.one_apply, Fin.isValue]
      · change 1 * (1 + C ((X : ℤ[X]) ^ (2 * 1))) + C ((X : ℤ[X]) ^ 1) * (-C ((X : ℤ[X]) ^ 1)) = 1
        have hsq : C ((X : ℤ[X]) ^ 1) * C ((X : ℤ[X]) ^ 1) = C ((X : ℤ[X]) ^ (2 * 1)) := by
          rw [← map_mul, ← pow_add]
        linear_combination -hsq
      · change 1 * (-C ((X : ℤ[X]) ^ 1)) + C ((X : ℤ[X]) ^ 1) * 1 = 0
        ring
      · change C ((X : ℤ[X]) ^ 1) * (1 + C ((X : ℤ[X]) ^ (2 * 1))) +
          (1 + C ((X : ℤ[X]) ^ (2 * 1))) * (-C ((X : ℤ[X]) ^ 1)) = 0
        ring
      · change C ((X : ℤ[X]) ^ 1) * (-C ((X : ℤ[X]) ^ 1)) +
          (1 + C ((X : ℤ[X]) ^ (2 * 1))) * 1 = 1
        have hsq : C ((X : ℤ[X]) ^ 1) * C ((X : ℤ[X]) ^ 1) = C ((X : ℤ[X]) ^ (2 * 1)) := by
          rw [← map_mul, ← pow_add]
        linear_combination -hsq
    exact hmul
  frobMat_mul p l hp hl := by
    rw [Matrix.map_mul, Matrix.map_mul, curveTwistU_map_bivFrob, mul_one,
      curveTwistUInv_map_bivFrob]
    have hmid : ((S.frobMat l).map embedQ).map (bivFrob p) =
        ((S.frobMat l).map (qFrob p)).map embedQ := by
      apply Matrix.ext; intro i j
      simp [bivFrob_embedQ]
    rw [hmid]
    calc
      (curveTwistU 1 * (S.frobMat p).map embedQ * curveTwistUInv p) *
          (curveTwistU p * ((S.frobMat l).map (qFrob p)).map embedQ * curveTwistUInv (p * l))
          = curveTwistU 1 * (S.frobMat p).map embedQ *
              (curveTwistUInv p * curveTwistU p) *
              ((S.frobMat l).map (qFrob p)).map embedQ * curveTwistUInv (p * l) := by
            simp only [Matrix.mul_assoc]
      _ = curveTwistU 1 * ((S.frobMat p).map embedQ * ((S.frobMat l).map (qFrob p)).map embedQ) *
            curveTwistUInv (p * l) := by
            rw [curveTwistUInv_mul_curveTwistU p, mul_one]
            simp only [Matrix.mul_assoc]
      _ = curveTwistU 1 * (S.frobMat (p * l)).map embedQ * curveTwistUInv (p * l) := by
            rw [← Matrix.map_mul, S.frobMat_mul p l hp hl]

/-- Determinant preservation: `det ((curveTwistShtuka S).frobMat p) = embedQ (det (S.frobMat p))`. -/
theorem curveTwistShtuka_det (S : HabiroAbsoluteShtuka 2) (p : ℕ) :
    ((curveTwistShtuka S).frobMat p).det = embedQ (S.frobMat p).det := by
  simp only [curveTwistShtuka, Matrix.det_mul, curveTwistU_det, curveTwistUInv_det,
    one_mul, mul_one]
  exact (RingHom.map_det embedQ (S.frobMat p)).symm

/-- Our explicit non-abelian rank-2 curve-fibered Habiro absolute shtuka built on `habiroPrimeKummerShtuka 2`. -/
noncomputable def curveFiberedNonAbelianShtuka : CurveFiberedHabiroShtuka 2 :=
  curveTwistShtuka (habiroPrimeKummerShtuka 2)

/-- Evaluation homomorphism `ℤ[t][q] →+* ℤ` at `(t, q) = (t₀, q₀)`. -/
noncomputable def evalBiv (t₀ q₀ : ℤ) : BivPoly →+* ℤ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom t₀) q₀

theorem evalBiv_embedQ (t₀ q₀ : ℤ) (f : ℤ[X]) :
    evalBiv t₀ q₀ (embedQ f) = f.eval q₀ := by
  change ((evalBiv t₀ q₀).comp embedQ) f = (Polynomial.evalRingHom q₀) f
  congr 1
  apply Polynomial.ringHom_ext'
  · ext; simp [evalBiv, embedQ]
  · simp [evalBiv, embedQ]

/-- **Constructive Shattering of the Point-Fibered Abelian `q = 1` / Non-CM `GL₂` Rigidity Wall:**
specializing our concrete `CurveFiberedHabiroShtuka 2` `curveFiberedNonAbelianShtuka` to the
curve fiber `(t, q) = (2, 1)` gives exact integer matrices
`M₂(2, 1) = ![![1, 0], ![-6, 2]]` and `M₃(2, 1) = ![![17, -2], ![10, -1]]` satisfying:
1. **Non-Commutativity:** `M₂(2, 1) * M₃(2, 1) ≠ M₃(2, 1) * M₂(2, 1)` (commutator `![![-12, 2], ![-98, 12]]`);
2. **Distinct Quadratic Discriminants:** `disc(M₂(2, 1)) = 1` (`ℚ`) while `disc(M₃(2, 1)) = 244 = 4 · 61`
   is strictly **non-square** in `ℤ` (`ℚ(√61) ≠ ℚ`)! -/
theorem curveFiberedNonAbelianShtuka_breaks_commutativity_and_cm_wall :
    let M2 := (curveFiberedNonAbelianShtuka.frobMat 2).map (evalBiv 2 1)
    let M3 := (curveFiberedNonAbelianShtuka.frobMat 3).map (evalBiv 2 1)
    M2 = ![![1, 0], ![-6, 2]] ∧
    M3 = ![![17, -2], ![10, -1]] ∧
    M2 * M3 ≠ M3 * M2 ∧
    (Matrix.trace M2) ^ 2 - 4 * M2.det = 1 ∧
    (Matrix.trace M3) ^ 2 - 4 * M3.det = 244 ∧
    ¬ ∃ k : ℤ, k ^ 2 = 244 := by
  have hM2 : (curveFiberedNonAbelianShtuka.frobMat 2).map (evalBiv 2 1) = ![![1, 0], ![-6, 2]] := by
    simp only [curveFiberedNonAbelianShtuka, curveTwistShtuka, Matrix.map_mul]
    have hU1 : (curveTwistU 1).map (evalBiv 2 1) = ![![1, 2], ![2, 5]] := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [curveTwistU, evalBiv]
    have hU2 : (curveTwistUInv 2).map (evalBiv 2 1) = ![![17, -4], ![-4, 1]] := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [curveTwistUInv, evalBiv]
    have hS2 : (((habiroPrimeKummerShtuka 2).frobMat 2).map embedQ).map (evalBiv 2 1) =
        ![![1, 0], ![0, 2]] := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [habiroPrimeKummerShtuka, habiroKummerShtuka, evalBiv_embedQ, qInt_eval_one]
    rw [hU1, hU2, hS2]
    decide
  have hM3 : (curveFiberedNonAbelianShtuka.frobMat 3).map (evalBiv 2 1) = ![![17, -2], ![10, -1]] := by
    simp only [curveFiberedNonAbelianShtuka, curveTwistShtuka, Matrix.map_mul]
    have hU1 : (curveTwistU 1).map (evalBiv 2 1) = ![![1, 2], ![2, 5]] := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [curveTwistU, evalBiv]
    have hU3 : (curveTwistUInv 3).map (evalBiv 2 1) = ![![65, -8], ![-8, 1]] := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [curveTwistUInv, evalBiv]
    have hS3 : (((habiroPrimeKummerShtuka 2).frobMat 3).map embedQ).map (evalBiv 2 1) =
        ![![1, 0], ![0, 3]] := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [habiroPrimeKummerShtuka, habiroKummerShtuka, evalBiv_embedQ, qInt_eval_one]
    rw [hU1, hU3, hS3]
    decide
  refine ⟨hM2, hM3, ?_, ?_, ?_, ?_⟩
  · rw [hM2, hM3]; decide
  · rw [hM2]; decide
  · rw [hM3]; decide
  · rintro ⟨k, hk⟩
    have h16 : 16 ≤ k → 256 ≤ k ^ 2 := fun h => by nlinarith
    have hm15 : -15 ≤ k → k ≤ 15 → k ^ 2 ≤ 225 := fun _ _ => by nlinarith
    have hm16 : k ≤ -16 → 256 ≤ k ^ 2 := fun _ => by nlinarith
    rcases le_or_gt k (-16) with h | h
    · linarith [hm16 h]
    · rcases le_or_gt k 15 with h2 | h2
      · linarith [hm15 (by omega) h2]
      · linarith [h16 (by omega)]

end CurveFiberedShtuka

/-! ## Section 3: Full `HabiroAbsoluteShtuka.IsGaugeRelated` Setoid & Determinant Invariance -/

section GaugeSetoid

/-- Symmetry of `HabiroAbsoluteShtuka.IsGaugeRelated` (matching `NonabelianResidualClassification.objectSetoid`). -/
theorem isGaugeRelated_symm {r : ℕ} {S₁ S₂ : HabiroAbsoluteShtuka r}
    (h : S₁.IsGaugeRelated S₂) : S₂.IsGaugeRelated S₁ := by
  rcases h with ⟨U, hU⟩
  refine ⟨U⁻¹, fun p hp => ?_⟩
  have h2 : (U.val * U.inv).map (qFrob p) = 1 := by
    rw [U.val_inv]
    apply Matrix.ext; intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hstep := congr_arg (fun M => U.inv * M * (U.inv).map (qFrob p)) (hU p hp)
  have hL : U.inv * (S₂.frobMat p * (U.val).map (qFrob p)) * (U.inv).map (qFrob p) =
      U.inv * S₂.frobMat p := by
    calc U.inv * (S₂.frobMat p * (U.val).map (qFrob p)) * (U.inv).map (qFrob p)
        = U.inv * S₂.frobMat p * ((U.val).map (qFrob p) * (U.inv).map (qFrob p)) := by
            simp only [Matrix.mul_assoc]
      _ = U.inv * S₂.frobMat p * (U.val * U.inv).map (qFrob p) := by rw [← Matrix.map_mul]
      _ = U.inv * S₂.frobMat p := by rw [h2, mul_one]
  have hR : U.inv * (U.val * S₁.frobMat p) * (U.inv).map (qFrob p) =
      S₁.frobMat p * (U.inv).map (qFrob p) := by
    calc U.inv * (U.val * S₁.frobMat p) * (U.inv).map (qFrob p)
        = (U.inv * U.val) * S₁.frobMat p * (U.inv).map (qFrob p) := by
            simp only [Matrix.mul_assoc]
      _ = S₁.frobMat p * (U.inv).map (qFrob p) := by rw [U.inv_val, one_mul]
  rw [hL, hR] at hstep
  exact hstep.symm

/-- Transitivity of `HabiroAbsoluteShtuka.IsGaugeRelated`. -/
theorem isGaugeRelated_trans {r : ℕ} {S₁ S₂ S₃ : HabiroAbsoluteShtuka r}
    (h12 : S₁.IsGaugeRelated S₂) (h23 : S₂.IsGaugeRelated S₃) :
    S₁.IsGaugeRelated S₃ := by
  rcases h12 with ⟨U, hU⟩
  rcases h23 with ⟨V, hV⟩
  refine ⟨V * U, fun p hp => ?_⟩
  change S₃.frobMat p * (V.val * U.val).map (qFrob p) = (V.val * U.val) * S₁.frobMat p
  rw [Matrix.map_mul, ← Matrix.mul_assoc, hV p hp, Matrix.mul_assoc, hU p hp, Matrix.mul_assoc]

/-- **`q = 1` Determinant Invariance Under Gauge Equivalence:**
any two gauge-equivalent Habiro absolute shtukas `S₁, S₂` have identical `q = 1` determinants
`det ((S₂.frobMat p)(1)) = det ((S₁.frobMat p)(1))` for all `p ≥ 1`! -/
theorem eval_one_det_eq_of_isGaugeRelated {r : ℕ} {S₁ S₂ : HabiroAbsoluteShtuka r}
    (h : S₁.IsGaugeRelated S₂) (p : ℕ) (hp : 1 ≤ p) :
    ((S₂.frobMat p).map (Polynomial.eval 1)).det =
      ((S₁.frobMat p).map (Polynomial.eval 1)).det := by
  rcases h with ⟨U, hU⟩
  have heval_frob : ∀ (f : ℤ[X]), (qFrob p f).eval 1 = f.eval 1 := by
    intro f
    change ((Polynomial.evalRingHom (1 : ℤ)).comp (qFrob p)) f = Polynomial.evalRingHom 1 f
    congr 1; ext <;> simp
  have hmap_eq : ((U.val).map (qFrob p)).map (Polynomial.eval 1) = (U.val).map (Polynomial.eval 1) := by
    apply Matrix.ext; intro i j
    simp [heval_frob]
  have h1 := congr_arg (Matrix.map · (Polynomial.evalRingHom (1 : ℤ))) (hU p hp)
  simp only [Matrix.map_mul] at h1
  have hcoe : (⇑(Polynomial.evalRingHom (1 : ℤ))) = Polynomial.eval 1 := rfl
  rw [hcoe, hmap_eq] at h1
  have hdet := congr_arg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hU_inv := congr_arg (Matrix.map · (Polynomial.evalRingHom (1 : ℤ))) (Units.mul_inv U)
  simp only [Matrix.map_mul] at hU_inv
  have h1_map : (1 : Matrix (Fin r) (Fin r) ℤ[X]).map (Polynomial.evalRingHom (1 : ℤ)) = 1 := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1_map, hcoe] at hU_inv
  have hU_det_ne : ((U.val).map (Polynomial.eval 1)).det ≠ 0 := by
    intro h0
    have hd := congr_arg Matrix.det hU_inv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd
    exact zero_ne_one hd
  exact mul_right_cancel₀ hU_det_ne (by linarith)

end GaugeSetoid

end FormalMathematics.SelfReference.BivariateCurveFiberedHabiroShtuka
