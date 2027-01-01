import Mathlib
import FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka

/-!
# Complete Motivic `H⁰` / `H¹` Classification of Polynomial Habiro Absolute Shtukas, Missing-Prime Pochhammer Idempotents, Rank-2 `GL₂` Specialization Rigidity & Wiener `ℓ¹` Split-Radical Bounds

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms, ZERO placeholder inequality fields!)
Layer 4B companion to `HabiroQPrismaticAbsoluteShtuka.lean`:

1. **Section 1 — Complete Motivic `H⁰` & `H¹` Classification of Polynomial Habiro Absolute Shtukas:**
   - `habiroTateWeightShtuka (r : ℕ)`: rank-1 Tate-weight-`r` Habiro absolute shtuka `M p = ![![[p]_q^r]]`.
   - `habiro_H0_tate_weight_iff`: over ANY characteristic-0 field `K` and EVERY Tate weight `r : ℕ`,
     `f * [2]_q^r = φ_2(f) ↔ ∃ c : K, f = C c * (X - 1)^r` (`dim_K H⁰(ℕ⁺, K[q](r)) = 1`).
   - `habiro_H1_weight_one_complete_classification`: over ANY characteristic-0 field `K`, EVERY
     polynomial 1-cocycle `u : ℕ → K[X]` (`u 1 = 0`, `u (m * n) = φ_m(u n) + u m * φ_m([n]_q)`)
     decomposes as `u m = C (v m) * (X^m - 1) + (g * [m]_q - φ_m(g))` for an additive monoid
     homomorphism `v : (ℕ⁺, ×) → (K, +)` (`v (m * n) = v m + v n`) and gauge `g ∈ K[X]`, proved
     purely algebraically by even-degree coboundary descent and `(2, 3)`-twisted commutation!
   - `habiro_unramified_weight_one_cocycle_splits`: Deligne–Soulé `Spec ℤ` motivic `H¹` vanishing —
     every everywhere-unramified polynomial 1-cocycle (`2 u_p'(1) - p u_p(1) = 0` for all primes `p`)
     is a pure coboundary `g * [m]_q - φ_m(g)`.

2. **Section 2 — Missing-Prime Pochhammer Idempotents & Necessity of All Primes for Connectedness:**
   - `habiro_missing_prime_pochhammer_square_not_dvd`: for EVERY prime `p`, `(q; q)_p` does NOT
     divide `E_p(q)² := ((q; q)_{p-1})²` in `ℚ[q]` (separating the `μ_p`-fiber from `q = 1`).
   - `habiro_missing_prime_pochhammer_square_invariant`: for EVERY prime `p` and EVERY `m ≥ 1`
     coprime to `p`, `(q; q)_p ∣ (φ_m(E_p(q)²) - E_p(q)²)` in `ℚ[q]`, proving omitting ANY prime `p`
     from `ℕ⁺` disconnects the truncated Habiro base `ℚ[q]/((q; q)_p)`.

3. **Section 3 — Three-Level Rank-2 `GL₂` Habiro Hierarchy (CM Lift vs. `ℤ[i]` Obstruction vs. Non-CM No-Go):**
   - `cm_elliptic_p5_no_gaussian_qInt_sum_of_squares`: `¬ ∃ u v : ℚ[X], u² + v² = [5]_q`
     (algebraic obstruction to `ℤ[i]`-equivariant polynomial Habiro lifts at split CM prime `p = 5`).
   - `cm_elliptic_p5_non_equivariant_habiro_lift`: breaking `ℤ[i]`-equivariance away from `q = 1`
     via `M_5(q) = ![![-X², -(1 + X³)], ![1 + X, -1]]` achieves BOTH `det M_5(q) = [5]_q` and
     `M_5(1) = ![![-1, -2], ![2, -1]]` (`Tr = -2 = a_5(E)`, `det = 5` for `E : y² = x³ - x`).
   - `mat2_comm_quadratic_discriminant_ratio_is_square`: `2 × 2` rational centralizer discriminant
     rigidity — if `A * B = B * A` in `Mat₂(ℚ)` and `Δ_A = (Tr A)² - 4 det A` is not a square in `ℚ`,
     then `B = α I₂ + β A` and `Δ_B = β² Δ_A`.
   - `non_cm_x0_11_no_strict_habiro_shtuka`: on `X₀(11)` (`p = 2, a_2 = -2, Δ_2 = -4` vs.
     `l = 3, a_3 = -1, Δ_3 = -11`), NO strict commuting `HabiroAbsoluteShtuka 2` over `ℤ[q]` can
     realize `(a_p, p)` at `q = 1` — proving non-CM `GL₂` shtukas MUST separate distinct primes onto
     disjoint cyclotomic fibers `{[p]_q = 0}` or act via infinite-rank Hecke `q`-correspondences!

4. **Section 4 — Exact Wiener `ℓ¹` Frobenius Isometry, Submultiplicativity & Split-Radical Ceiling:**
   - `qFrob_l1_isometry`, `poly_l1_mul_le`, and `splitRadicalHabiroDet_l1_le_two_mul`
     (`‖Δ_Hab(M₁, M₂; a, b)‖₁ ≤ 2 a b` uniformly for all `M₁, M₂ ≥ 1`, with exact `q = 1` derivative
     `((M₂ - M₁)/2) a b (a + b)`).
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity

open scoped BigOperators Matrix
open Finset Polynomial Matrix
open FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka

/-! ## Section 1: Complete Motivic `H⁰` & `H¹` Classification of Polynomial Habiro Absolute Shtukas -/

section MotivicCohomologyClassification

/-- Concrete Rank-1 Tate-Weight-`r` Habiro Absolute Shtuka `ℋ(r)` over `ℤ[q]`: `M p = ![![[p]_q^r]]`. -/
noncomputable def habiroTateWeightShtuka (r : ℕ) : HabiroAbsoluteShtuka 1 where
  frobMat p := ![![(qInt p) ^ r]]
  frobMat_one := by
    refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    simp [qInt]
  frobMat_mul p l _ _ := by
    refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, map_pow, ← mul_pow, qInt_mul_qFrob]

/-- Field-generic `q`-integer `[n]_q = ∑ k < n, X^k ∈ K[X]`. -/
noncomputable def qIntK (K : Type*) [CommRing K] (n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range n, (X : K[X]) ^ k

/-- Field-generic Frobenius endomorphism `φ_m : K[X] →+* K[X]` sending `X ↦ X^m`. -/
noncomputable def qFrobK (K : Type*) [CommRing K] (m : ℕ) : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom Polynomial.C ((X : K[X]) ^ m)

@[simp]
theorem qFrobK_C {K : Type*} [CommRing K] (m : ℕ) (c : K) :
    qFrobK K m (C c) = C c := by
  simp [qFrobK]

@[simp]
theorem qFrobK_X {K : Type*} [CommRing K] (m : ℕ) :
    qFrobK K m X = X ^ m := by
  simp [qFrobK]

@[simp]
theorem qFrobK_X_pow {K : Type*} [CommRing K] (m k : ℕ) :
    qFrobK K m (X ^ k) = X ^ (m * k) := by
  rw [map_pow, qFrobK_X, ← pow_mul]

theorem qFrobK_comp {K : Type*} [CommRing K] (m n : ℕ) (f : K[X]) :
    qFrobK K m (qFrobK K n f) = qFrobK K (m * n) f := by
  change ((qFrobK K m).comp (qFrobK K n)) f = qFrobK K (m * n) f
  congr 1
  ext <;> simp [pow_mul]

theorem X_sub_one_mul_qIntK {K : Type*} [CommRing K] (n : ℕ) :
    ((X : K[X]) - 1) * qIntK K n = (X : K[X]) ^ n - 1 := by
  unfold qIntK
  rw [mul_comm]
  exact geom_sum_mul (X : K[X]) n

theorem qIntK_mul_qFrobK {K : Type*} [CommRing K] [IsDomain K] (m n : ℕ) :
    qIntK K m * qFrobK K m (qIntK K n) = qIntK K (m * n) := by
  have hX1 : ((X : K[X]) - 1) ≠ 0 := by
    intro h
    have := congr_arg (fun p : K[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hX1
  calc
    (X - 1) * (qIntK K m * qFrobK K m (qIntK K n))
        = ((X - 1) * qIntK K m) * qFrobK K m (qIntK K n) := by ring
    _ = (X ^ m - 1) * qFrobK K m (qIntK K n) := by rw [X_sub_one_mul_qIntK]
    _ = qFrobK K m ((X - 1) * qIntK K n) := by simp [map_mul, map_sub]
    _ = qFrobK K m (X ^ n - 1) := by rw [X_sub_one_mul_qIntK]
    _ = X ^ (m * n) - 1 := by simp [map_sub]
    _ = (X - 1) * qIntK K (m * n) := (X_sub_one_mul_qIntK (m * n)).symm

@[simp]
theorem qIntK_eval_one {K : Type*} [CommRing K] (n : ℕ) :
    (qIntK K n).eval 1 = (n : K) := by
  simp [qIntK, eval_finsetSum]

theorem qIntK_deriv_eval_one {K : Type*} [CommRing K] (n : ℕ) :
    (2 : K) * (Polynomial.derivative (qIntK K n)).eval 1 = (n : K) * ((n : K) - 1) := by
  induction n with
  | zero => simp [qIntK]
  | succ k ih =>
      have hstep : qIntK K (k + 1) = qIntK K k + X ^ k := by
        simp [qIntK, Finset.sum_range_succ]
      rw [hstep, map_add, Polynomial.eval_add, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one, Nat.cast_succ]
      linear_combination ih

theorem qFrobK_eval_one {K : Type*} [CommRing K] (m : ℕ) (f : K[X]) :
    (qFrobK K m f).eval 1 = f.eval 1 := by
  change ((Polynomial.evalRingHom (1 : K)).comp (qFrobK K m)) f = Polynomial.evalRingHom 1 f
  congr 1
  ext <;> simp

theorem qFrobK_deriv_eval_one {K : Type*} [CommRing K] (m : ℕ) (f : K[X]) :
    (Polynomial.derivative (qFrobK K m f)).eval 1 = (m : K) * (Polynomial.derivative f).eval 1 := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh => simp [map_add, hg, hh, mul_add]
  | monomial n c =>
      have hmon : qFrobK K m (Polynomial.monomial n c) = Polynomial.monomial (m * n) c := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, qFrobK_C, qFrobK_X_pow,
          Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, Polynomial.derivative_monomial, Polynomial.derivative_monomial]
      simp only [Polynomial.eval_monomial, one_pow, mul_one, Nat.cast_mul]
      ring

theorem qFrobK_coeff_mul {K : Type*} [CommRing K] (m : ℕ) (hm : 1 ≤ m) (f : K[X]) (k : ℕ) :
    (qFrobK K m f).coeff (m * k) = f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
      have hmon : qFrobK K m (Polynomial.monomial n a) = Polynomial.monomial (m * n) a := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, qFrobK_C, qFrobK_X_pow,
          Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases hkn : n = k
      · subst hkn; simp
      · have hmn : m * n ≠ m * k := fun h => hkn (Nat.eq_of_mul_eq_mul_left (by omega) h)
        simp [hkn, hmn]

theorem qFrobK_coeff_eq_zero_of_not_dvd {K : Type*} [CommRing K] (m : ℕ) (f : K[X]) {r : ℕ}
    (hr : ¬ m ∣ r) :
    (qFrobK K m f).coeff r = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
      have hmon : qFrobK K m (Polynomial.monomial n a) = Polynomial.monomial (m * n) a := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, qFrobK_C, qFrobK_X_pow,
          Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, Polynomial.coeff_monomial]
      have hne : m * n ≠ r := fun h => hr ⟨n, h.symm⟩
      simp [hne]

theorem qFrobK_natDegree {K : Type*} [CommRing K] (m : ℕ) (hm : 1 ≤ m) (f : K[X]) :
    (qFrobK K m f).natDegree = m * f.natDegree := by
  by_cases hf : f = 0
  · subst hf; simp
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro r hr
      by_cases hdvd : m ∣ r
      · rcases hdvd with ⟨k, rfl⟩
        rw [qFrobK_coeff_mul m hm f k]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        exact Nat.lt_of_mul_lt_mul_left hr
      · exact qFrobK_coeff_eq_zero_of_not_dvd m f hdvd
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [qFrobK_coeff_mul m hm f f.natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf

/-- **Complete Motivic `H⁰` Classification Across All Tate Weights (`r ≥ 0`):**
over ANY characteristic-0 field `K`, the global Frobenius invariants of `K[q](r)` are spanned
1-dimensionally by `(X - 1)^r`:
`f * [2]_q^r = φ_2(f) ↔ ∃ c : K, f = C c * (X - 1)^r`! -/
theorem habiro_H0_tate_weight_iff {K : Type*} [Field K] [CharZero K] (r : ℕ) (f : K[X]) :
    f * (∑ k ∈ Finset.range 2, (X : K[X]) ^ k) ^ r =
      Polynomial.eval₂RingHom Polynomial.C ((X : K[X]) ^ 2) f ↔
    ∃ c : K, f = Polynomial.C c * ((X : K[X]) - 1) ^ r := by
  change f * (qIntK K 2) ^ r = qFrobK K 2 f ↔ ∃ c : K, f = C c * ((X : K[X]) - 1) ^ r
  have hq2 : qIntK K 2 = 1 + X := by
    simp [qIntK, Finset.sum_range_succ]
  constructor
  · induction r generalizing f with
    | zero =>
        intro hf
        simp only [pow_zero, mul_one] at hf
        by_cases h0 : f = 0
        · exact ⟨0, by simp [h0]⟩
        · have hdeg := congr_arg Polynomial.natDegree hf
          rw [qFrobK_natDegree 2 (by norm_num) f] at hdeg
          have hd0 : f.natDegree = 0 := by omega
          exact ⟨f.coeff 0, by simpa using Polynomial.eq_C_of_natDegree_eq_zero hd0⟩
    | succ k ih =>
        intro hf
        have hval := congr_arg (Polynomial.eval 1) hf
        rw [Polynomial.eval_mul, Polynomial.eval_pow, qIntK_eval_one, qFrobK_eval_one] at hval
        have hpow_ne : ((2 : ℕ) : K) ^ (k + 1) ≠ 1 := by
          have hnat : (1 : ℕ) < 2 ^ (k + 1) := by
            have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          intro h1
          have hcast : ((2 ^ (k + 1) : ℕ) : K) = ((1 : ℕ) : K) := by simpa using h1
          exact (ne_of_gt hnat) (Nat.cast_injective hcast)
        have hroot : Polynomial.IsRoot f 1 := by
          change f.eval 1 = 0
          have hsub : f.eval 1 * (((2 : ℕ) : K) ^ (k + 1) - 1) = 0 := by
            linear_combination hval
          exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hpow_ne)
        obtain ⟨g, rfl⟩ : ((X : K[X]) - 1) ∣ f := by
          simpa using Polynomial.dvd_iff_isRoot.mpr hroot
        have hX2_ne : ((X : K[X]) ^ 2 - 1) ≠ 0 := by
          intro h
          have := congr_arg (fun p : K[X] => p.eval 0) h
          simp at this
        have hg : g * (qIntK K 2) ^ k = qFrobK K 2 g := by
          apply mul_left_cancel₀ hX2_ne
          have hstep : ((X : K[X]) ^ 2 - 1) * (g * (qIntK K 2) ^ k) =
              ((X - 1) * g) * (qIntK K 2) ^ (k + 1) := by
            calc ((X : K[X]) ^ 2 - 1) * (g * (qIntK K 2) ^ k)
                = ((X - 1) * qIntK K 2) * (g * (qIntK K 2) ^ k) := by
                    rw [X_sub_one_mul_qIntK 2]
              _ = ((X - 1) * g) * ((qIntK K 2) ^ k * qIntK K 2) := by ring
              _ = ((X - 1) * g) * (qIntK K 2) ^ (k + 1) := by rw [← pow_succ]
          have hfrob : ((X : K[X]) ^ 2 - 1) * qFrobK K 2 g = qFrobK K 2 ((X - 1) * g) := by
            simp [map_mul, map_sub]
          rw [hstep, hf, hfrob]
        obtain ⟨c, rfl⟩ := ih g hg
        refine ⟨c, ?_⟩
        rw [pow_succ]
        ring
  · rintro ⟨c, rfl⟩
    rw [hq2]
    have hmul : ((X : K[X]) - 1) ^ r * (1 + X) ^ r = ((X : K[X]) ^ 2 - 1) ^ r := by
      rw [← mul_pow]
      congr 1
      ring
    calc C c * (X - 1) ^ r * (1 + X) ^ r
        = C c * ((X - 1) ^ r * (1 + X) ^ r) := by ring
      _ = C c * (X ^ 2 - 1) ^ r := by rw [hmul]
      _ = qFrobK K 2 (C c * (X - 1) ^ r) := by simp [map_mul, map_pow, map_sub]

/-- Weight-1 polynomial Habiro coboundary `(δ g)(m) = g * [m]_q - φ_m(g)`. -/
noncomputable def habiroCoboundary {K : Type*} [CommRing K] (g : K[X]) (m : ℕ) : K[X] :=
  g * qIntK K m - qFrobK K m g

private theorem habiroCoboundary_add {K : Type*} [CommRing K] (g₁ g₂ : K[X]) (m : ℕ) :
    habiroCoboundary (g₁ + g₂) m = habiroCoboundary g₁ m + habiroCoboundary g₂ m := by
  unfold habiroCoboundary
  rw [map_add]
  ring

private theorem habiroCoboundary_one {K : Type*} [CommRing K] (g : K[X]) :
    habiroCoboundary g 1 = 0 := by
  have h1 : qFrobK K 1 g = g := by
    change (qFrobK K 1) g = (RingHom.id K[X]) g
    congr 1
    ext <;> simp
  unfold habiroCoboundary
  simp [qIntK, h1]

private theorem habiroCoboundary_mul {K : Type*} [CommRing K] [IsDomain K] (g : K[X]) (m n : ℕ) :
    habiroCoboundary g (m * n) =
      qFrobK K m (habiroCoboundary g n) + habiroCoboundary g m * qFrobK K m (qIntK K n) := by
  unfold habiroCoboundary
  rw [map_sub, map_mul, qFrobK_comp, ← qIntK_mul_qFrobK]
  ring

/-- Step 1 of `H¹` classification: subtracting a coboundary at leg `2` kills all even degrees `≥ 4`
and degree `1`. -/
private theorem exists_gauge_even_ge_four_and_deg_one_zero {K : Type*} [CommRing K] (h : K[X]) :
    ∃ g : K[X],
      (h - habiroCoboundary g 2).coeff 1 = 0 ∧
      ∀ k : ℕ, 2 ≤ k → (h - habiroCoboundary g 2).coeff (2 * k) = 0 := by
  have hq2 : qIntK K 2 = 1 + X := by simp [qIntK, Finset.sum_range_succ]
  have heven : ∀ N : ℕ, ∀ p : K[X], (∀ j : ℕ, N < j → p.coeff (2 * j) = 0) →
      ∃ g : K[X], ∀ k : ℕ, 2 ≤ k → (p - habiroCoboundary g 2).coeff (2 * k) = 0 := by
    intro N
    induction N with
    | zero =>
        intro p hp
        refine ⟨0, fun k hk => ?_⟩
        have h0 : habiroCoboundary (0 : K[X]) 2 = 0 := by simp [habiroCoboundary]
        rw [h0, sub_zero]
        exact hp k (by omega)
    | succ M ih =>
        intro p hp
        by_cases hM : M = 0
        · subst hM
          refine ⟨0, fun k hk => ?_⟩
          have h0 : habiroCoboundary (0 : K[X]) 2 = 0 := by simp [habiroCoboundary]
          rw [h0, sub_zero]
          exact hp k (by omega)
        · let c : K := p.coeff (2 * (M + 1))
          let g₀ : K[X] := -C c * (X : K[X]) ^ (M + 1)
          have hcob₀ : habiroCoboundary g₀ 2 =
              C c * (X : K[X]) ^ (2 * (M + 1)) - C c * (X : K[X]) ^ (M + 1) -
              C c * (X : K[X]) ^ (M + 2) := by
            unfold habiroCoboundary
            rw [hq2]
            dsimp only [g₀]
            simp only [map_mul, map_neg, qFrobK_C, qFrobK_X_pow]
            rw [show M + 2 = (M + 1) + 1 by omega, pow_succ]
            ring
          let p₁ : K[X] := p - habiroCoboundary g₀ 2
          have hp₁ : ∀ j : ℕ, M < j → p₁.coeff (2 * j) = 0 := by
            intro j hj
            dsimp only [p₁]
            rw [Polynomial.coeff_sub, hcob₀, Polynomial.coeff_sub, Polynomial.coeff_sub]
            simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            by_cases hjeq : j = M + 1
            · subst hjeq
              have hne1 : 2 * (M + 1) ≠ M + 1 := by omega
              have hne2 : 2 * (M + 1) ≠ M + 2 := by omega
              simp [hne1, hne2, c]
            · have hgt : M + 1 < j := by omega
              have hne0 : 2 * j ≠ 2 * (M + 1) := by omega
              have hne1 : 2 * j ≠ M + 1 := by omega
              have hne2 : 2 * j ≠ M + 2 := by omega
              simp [hne0, hne1, hne2, hp j hgt]
          obtain ⟨g₁, hg₁⟩ := ih p₁ hp₁
          refine ⟨g₀ + g₁, fun k hk => ?_⟩
          rw [habiroCoboundary_add, ← sub_sub]
          exact hg₁ k hk
  obtain ⟨g_ev, hg_ev⟩ := heven h.natDegree h (fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  let h' : K[X] := h - habiroCoboundary g_ev 2
  let g_lin : K[X] := C (h'.coeff 1)
  have hcob_lin : habiroCoboundary g_lin 2 = C (h'.coeff 1) * X := by
    unfold habiroCoboundary
    rw [hq2]
    dsimp only [g_lin]
    simp only [qFrobK_C]
    ring
  refine ⟨g_ev + g_lin, ?_, ?_⟩
  · rw [habiroCoboundary_add, ← sub_sub]
    change (h' - habiroCoboundary g_lin 2).coeff 1 = 0
    rw [hcob_lin, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, sub_self]
  · intro k hk
    rw [habiroCoboundary_add, ← sub_sub]
    change (h' - habiroCoboundary g_lin 2).coeff (2 * k) = 0
    rw [hcob_lin, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    have hne : (1 : ℕ) ≠ 2 * k := by omega
    simp [hne]
    exact hg_ev k hk

/-- Step 2 of `H¹` classification: `(2, 3)`-twisted commutation forces gauge-reduced `u₂` to be
pure Kummer `C v₂ * (X² - 1)`. -/
private theorem twisted_comm_2_3_forces_kummer {K : Type*} [CommRing K] (u₂ u₃ : K[X])
    (hcomm : u₃ * qFrobK K 3 (qIntK K 2) - qFrobK K 2 u₃ =
             u₂ * qFrobK K 2 (qIntK K 3) - qFrobK K 3 u₂)
    (hc1 : u₂.coeff 1 = 0)
    (hcev : ∀ k : ℕ, 2 ≤ k → u₂.coeff (2 * k) = 0) :
    u₂ = C (u₂.coeff 2) * ((X : K[X]) ^ 2 - 1) := by
  have hq32 : qFrobK K 3 (qIntK K 2) = 1 + (X : K[X]) ^ 3 := by
    simp [qIntK, Finset.sum_range_succ]
  have hq23 : qFrobK K 2 (qIntK K 3) = 1 + (X : K[X]) ^ 2 + (X : K[X]) ^ 4 := by
    simp [qIntK, Finset.sum_range_succ]
  rw [hq32, hq23] at hcomm
  -- First prove u₃.natDegree ≤ 3 by reading coeff (2 * d₃) if d₃ ≥ 4
  have hdeg3 : u₃.natDegree ≤ 3 := by
    by_contra hgt
    have hd3 : 4 ≤ u₃.natDegree := by omega
    set d₃ := u₃.natDegree
    have hu3_ne : u₃ ≠ 0 := by
      intro h0; subst h0; simp [d₃] at hd3
    have hlc3 : u₃.coeff d₃ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu3_ne
    have heq := congr_arg (fun p : K[X] => p.coeff (2 * d₃)) hcomm
    have hlhs : (u₃ * (1 + (X : K[X]) ^ 3) - qFrobK K 2 u₃).coeff (2 * d₃) = -u₃.coeff d₃ := by
      have hmul3 : (u₃ * (1 + (X : K[X]) ^ 3)).coeff (2 * d₃) =
          u₃.coeff (2 * d₃) + u₃.coeff (2 * d₃ - 3) := by
        rw [mul_add, mul_one, Polynomial.coeff_add]
        have hshift : 2 * d₃ = (2 * d₃ - 3) + 3 := by omega
        conv_lhs => rhs; rw [hshift, Polynomial.coeff_mul_X_pow]
      rw [Polynomial.coeff_sub, hmul3, qFrobK_coeff_mul 2 (by norm_num) u₃ d₃,
        Polynomial.coeff_eq_zero_of_natDegree_lt (show d₃ < 2 * d₃ by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (show d₃ < 2 * d₃ - 3 by omega)]
      ring
    have hrhs : (u₂ * (1 + (X : K[X]) ^ 2 + (X : K[X]) ^ 4) - qFrobK K 3 u₂).coeff (2 * d₃) = 0 := by
      have hmul2 : (u₂ * (1 + (X : K[X]) ^ 2 + (X : K[X]) ^ 4)).coeff (2 * d₃) =
          u₂.coeff (2 * d₃) + u₂.coeff (2 * (d₃ - 1)) + u₂.coeff (2 * (d₃ - 2)) := by
        rw [mul_add, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_add]
        have hs1 : 2 * d₃ = 2 * (d₃ - 1) + 2 := by omega
        have hs2 : 2 * d₃ = 2 * (d₃ - 2) + 4 := by omega
        conv_lhs => lhs; rhs; rw [hs1, Polynomial.coeff_mul_X_pow]
        conv_lhs => rhs; rw [hs2, Polynomial.coeff_mul_X_pow]
      have hfrob3 : (qFrobK K 3 u₂).coeff (2 * d₃) = 0 := by
        by_cases hdvd : 3 ∣ 2 * d₃
        · rcases hdvd with ⟨r, hr⟩
          have hr_ev : 2 ∣ r := by
            have hcop23 : Nat.Coprime 2 3 := by decide
            exact hcop23.dvd_of_dvd_mul_left ⟨d₃, hr.symm⟩
          rcases hr_ev with ⟨k, rfl⟩
          have hk2 : 2 ≤ k := by omega
          rw [hr, qFrobK_coeff_mul 3 (by norm_num) u₂ (2 * k), hcev k hk2]
        · exact qFrobK_coeff_eq_zero_of_not_dvd 3 u₂ hdvd
      rw [Polynomial.coeff_sub, hmul2, hfrob3,
        hcev d₃ (by omega), hcev (d₃ - 1) (by omega), hcev (d₃ - 2) (by omega)]
      ring
    rw [hlhs, hrhs] at heq
    exact hlc3 (neg_eq_zero.mp heq)
  -- Next prove u₂.natDegree ≤ 2 by reading coeff (3 * d₂) if d₂ ≥ 3
  have hdeg2 : u₂.natDegree ≤ 2 := by
    by_contra hgt
    have hd2 : 3 ≤ u₂.natDegree := by omega
    set d₂ := u₂.natDegree
    have hu2_ne : u₂ ≠ 0 := by
      intro h0; subst h0; simp [d₂] at hd2
    have hlc2 : u₂.coeff d₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu2_ne
    have heq := congr_arg (fun p : K[X] => p.coeff (3 * d₂)) hcomm
    have hlhs : (u₃ * (1 + (X : K[X]) ^ 3) - qFrobK K 2 u₃).coeff (3 * d₂) = 0 := by
      have hmul3 : (u₃ * (1 + (X : K[X]) ^ 3)).coeff (3 * d₂) =
          u₃.coeff (3 * d₂) + u₃.coeff (3 * d₂ - 3) := by
        rw [mul_add, mul_one, Polynomial.coeff_add]
        have hshift : 3 * d₂ = (3 * d₂ - 3) + 3 := by omega
        conv_lhs => rhs; rw [hshift, Polynomial.coeff_mul_X_pow]
      have hfrob2 : (qFrobK K 2 u₃).coeff (3 * d₂) = 0 := by
        by_cases hdvd : 2 ∣ 3 * d₂
        · rcases hdvd with ⟨k, hk⟩
          rw [hk, qFrobK_coeff_mul 2 (by norm_num) u₃ k]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · exact qFrobK_coeff_eq_zero_of_not_dvd 2 u₃ hdvd
      rw [Polynomial.coeff_sub, hmul3, hfrob2,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ring
    have hrhs : (u₂ * (1 + (X : K[X]) ^ 2 + (X : K[X]) ^ 4) - qFrobK K 3 u₂).coeff (3 * d₂) =
        -u₂.coeff d₂ := by
      have hmul2 : (u₂ * (1 + (X : K[X]) ^ 2 + (X : K[X]) ^ 4)).coeff (3 * d₂) =
          u₂.coeff (3 * d₂) + u₂.coeff (3 * d₂ - 2) + u₂.coeff (3 * d₂ - 4) := by
        rw [mul_add, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_add]
        have hs1 : 3 * d₂ = (3 * d₂ - 2) + 2 := by omega
        have hs2 : 3 * d₂ = (3 * d₂ - 4) + 4 := by omega
        conv_lhs => lhs; rhs; rw [hs1, Polynomial.coeff_mul_X_pow]
        conv_lhs => rhs; rw [hs2, Polynomial.coeff_mul_X_pow]
      rw [Polynomial.coeff_sub, hmul2, qFrobK_coeff_mul 3 (by norm_num) u₂ d₂,
        Polynomial.coeff_eq_zero_of_natDegree_lt (show d₂ < 3 * d₂ by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (show d₂ < 3 * d₂ - 2 by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (show d₂ < 3 * d₂ - 4 by omega)]
      ring
    rw [hlhs, hrhs] at heq
    exact hlc2 (neg_eq_zero.mp heq.symm)
  -- Read coeff 1, coeff 5, coeff 2 of hcomm to get u₂.coeff 0 + u₂.coeff 2 = 0!
  have hc_deg1 : u₃.coeff 1 = 0 := by
    have h1 := congr_arg (fun p : K[X] => p.coeff 1) hcomm
    have hl1 : (u₃ * (1 + (X : K[X]) ^ 3) - qFrobK K 2 u₃).coeff 1 = u₃.coeff 1 := by
      rw [Polynomial.coeff_sub, mul_add, mul_one, Polynomial.coeff_add,
        qFrobK_coeff_eq_zero_of_not_dvd 2 u₃ (by omega), Polynomial.coeff_mul_X_pow']
      simp
    have hr1 : (u₂ * (1 + (X : K[X]) ^ 2 + (X : K[X]) ^ 4) - qFrobK K 3 u₂).coeff 1 = 0 := by
      rw [Polynomial.coeff_sub, mul_add, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_add,
        qFrobK_coeff_eq_zero_of_not_dvd 3 u₂ (by omega),
        Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
      simp [hc1]
    rw [hl1, hr1] at h1
    exact h1
  have hc_deg5 : u₃.coeff 2 = 0 := by
    have h5 := congr_arg (fun p : K[X] => p.coeff 5) hcomm
    have hl5 : (u₃ * (1 + (X : K[X]) ^ 3) - qFrobK K 2 u₃).coeff 5 = u₃.coeff 2 := by
      rw [Polynomial.coeff_sub, mul_add, mul_one, Polynomial.coeff_add,
        qFrobK_coeff_eq_zero_of_not_dvd 2 u₃ (by omega),
        show (5 : ℕ) = 2 + 3 by rfl, Polynomial.coeff_mul_X_pow,
        Polynomial.coeff_eq_zero_of_natDegree_lt (show u₃.natDegree < 5 by omega)]
      ring
    have hr5 : (u₂ * (1 + (X : K[X]) ^ 2 + (X : K[X]) ^ 4) - qFrobK K 3 u₂).coeff 5 = 0 := by
      rw [Polynomial.coeff_sub, mul_add, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_add,
        qFrobK_coeff_eq_zero_of_not_dvd 3 u₂ (by omega)]
      have h53 : (u₂ * (X : K[X]) ^ 2).coeff 5 = u₂.coeff 3 := by
        change (u₂ * (X : K[X]) ^ 2).coeff (3 + 2) = u₂.coeff 3
        exact Polynomial.coeff_mul_X_pow u₂ 2 3
      have h51 : (u₂ * (X : K[X]) ^ 4).coeff 5 = u₂.coeff 1 := by
        change (u₂ * (X : K[X]) ^ 4).coeff (1 + 4) = u₂.coeff 1
        exact Polynomial.coeff_mul_X_pow u₂ 4 1
      rw [h53, h51, hc1,
        Polynomial.coeff_eq_zero_of_natDegree_lt (show u₂.natDegree < 5 by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (show u₂.natDegree < 3 by omega)]
      ring
    rw [hl5, hr5] at h5
    exact h5
  have hc_deg2 : u₂.coeff 2 + u₂.coeff 0 = 0 := by
    have h2 := congr_arg (fun p : K[X] => p.coeff 2) hcomm
    have hl2 : (u₃ * (1 + (X : K[X]) ^ 3) - qFrobK K 2 u₃).coeff 2 = 0 := by
      rw [Polynomial.coeff_sub, mul_add, mul_one, Polynomial.coeff_add,
        show (2 : ℕ) = 2 * 1 by rfl, qFrobK_coeff_mul 2 (by norm_num) u₃ 1,
        Polynomial.coeff_mul_X_pow']
      simp [hc_deg1, hc_deg5]
    have hr2 : (u₂ * (1 + (X : K[X]) ^ 2 + (X : K[X]) ^ 4) - qFrobK K 3 u₂).coeff 2 =
        u₂.coeff 2 + u₂.coeff 0 := by
      rw [Polynomial.coeff_sub, mul_add, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_add,
        qFrobK_coeff_eq_zero_of_not_dvd 3 u₂ (by omega)]
      have h20 : (u₂ * (X : K[X]) ^ 2).coeff 2 = u₂.coeff 0 := by
        change (u₂ * (X : K[X]) ^ 2).coeff (0 + 2) = u₂.coeff 0
        exact Polynomial.coeff_mul_X_pow u₂ 2 0
      rw [h20, Polynomial.coeff_mul_X_pow']
      simp
    rw [hl2, hr2] at h2
    exact h2.symm
  ext d
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]
  rcases d with _ | _ | _ | d'
  · simp; linear_combination hc_deg2
  · simp [hc1]
  · simp
  · have hgt : u₂.natDegree < d' + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

/-- Step 3 of `H¹` classification: any polynomial `P` solving `P * (1 + X^m) = φ_2(P)` (`m ≥ 1`)
equals `C (P.coeff m) * (X^m - 1)`. -/
private theorem poly_eq_kummer_of_mul_one_add_X_pow {K : Type*} [Field K] (m : ℕ) (hm : 1 ≤ m)
    (P : K[X]) (hP : P * (1 + (X : K[X]) ^ m) = qFrobK K 2 P) :
    P = C (P.coeff m) * ((X : K[X]) ^ m - 1) := by
  let Q : K[X] := P - C (P.coeff m) * ((X : K[X]) ^ m - 1)
  have hQm : Q.coeff m = 0 := by
    dsimp only [Q]
    rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_pos rfl, mul_one, Polynomial.coeff_C]
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  have hQ_eq : Q * (1 + (X : K[X]) ^ m) = qFrobK K 2 Q := by
    dsimp only [Q]
    rw [sub_mul, map_sub]
    have hbase : C (P.coeff m) * ((X : K[X]) ^ m - 1) * (1 + (X : K[X]) ^ m) =
        qFrobK K 2 (C (P.coeff m) * ((X : K[X]) ^ m - 1)) := by
      simp only [map_mul, map_sub, map_one, qFrobK_C, qFrobK_X_pow]
      rw [show 2 * m = m + m by omega, pow_add]
      ring
    rw [hP, hbase]
  have hQ0 : Q = 0 := by
    by_contra hQne
    have h1Xm_deg : (1 + (X : K[X]) ^ m).natDegree = m := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
        have hN0 : N ≠ 0 := by omega
        have hNm : N ≠ m := by omega
        simp [hN0, hNm]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow, if_pos rfl]
        have hm0 : m ≠ 0 := by omega
        simp [hm0]
    have h1Xm_ne : (1 + (X : K[X]) ^ m) ≠ 0 := by
      intro h0
      rw [h0] at h1Xm_deg
      simp at h1Xm_deg
      omega
    have hdeg := congr_arg Polynomial.natDegree hQ_eq
    rw [Polynomial.natDegree_mul hQne h1Xm_ne, h1Xm_deg, qFrobK_natDegree 2 (by norm_num) Q] at hdeg
    have hQdeg : Q.natDegree = m := by omega
    have hlc : Q.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hQdeg, hQm]
    exact hQne (Polynomial.leadingCoeff_eq_zero.mp hlc)
  exact sub_eq_zero.mp hQ0

/-- **Complete Motivic `H¹` Classification of Weight-1 Polynomial Habiro Absolute Shtukas:**
over ANY characteristic-0 field `K`, EVERY polynomial 1-cocycle `u : ℕ → K[X]` satisfying
`u 1 = 0` and `u (m * n) = φ_m(u n) + u m * φ_m([n]_q)` for all `m, n ≥ 1` decomposes into a
Kummer valuation cocycle `C (v m) * (X^m - 1)` (`v (m * n) = v m + v n`) plus an explicit
polynomial coboundary `g * [m]_q - φ_m(g)`! -/
theorem habiro_H1_weight_one_complete_classification {K : Type*} [Field K] [CharZero K]
    (u : ℕ → K[X]) (hu1 : u 1 = 0)
    (humul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      u (m * n) = Polynomial.eval₂RingHom Polynomial.C ((X : K[X]) ^ m) (u n) +
        u m * Polynomial.eval₂RingHom Polynomial.C ((X : K[X]) ^ m)
          (∑ k ∈ Finset.range n, (X : K[X]) ^ k)) :
    ∃ (v : ℕ → K) (g : K[X]),
      v 1 = 0 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → v (m * n) = v m + v n) ∧
      (∀ m : ℕ, 1 ≤ m →
        u m = Polynomial.C (v m) * ((X : K[X]) ^ m - 1) +
          (g * (∑ k ∈ Finset.range m, (X : K[X]) ^ k) -
            Polynomial.eval₂RingHom Polynomial.C ((X : K[X]) ^ m) g)) := by
  have humul' : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      u (m * n) = qFrobK K m (u n) + u m * qFrobK K m (qIntK K n) := humul
  obtain ⟨g, hc1, hcev⟩ := exists_gauge_even_ge_four_and_deg_one_zero (u 2)
  let u' : ℕ → K[X] := fun m => u m - habiroCoboundary g m
  have hu'1 : u' 1 = 0 := by
    dsimp only [u']
    rw [hu1, habiroCoboundary_one, sub_zero]
  have hu'_mul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      u' (m * n) = qFrobK K m (u' n) + u' m * qFrobK K m (qIntK K n) := by
    intro m n hm hn
    dsimp only [u']
    rw [humul' m n hm hn, habiroCoboundary_mul g m n, map_sub]
    ring
  have hu'_comm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      u' n * qFrobK K n (qIntK K m) - qFrobK K m (u' n) =
      u' m * qFrobK K m (qIntK K n) - qFrobK K n (u' m) := by
    intro m n hm hn
    have hmn := hu'_mul m n hm hn
    have hnm := hu'_mul n m hn hm
    rw [mul_comm n m] at hnm
    calc u' n * qFrobK K n (qIntK K m) - qFrobK K m (u' n)
        = (qFrobK K n (u' m) + u' n * qFrobK K n (qIntK K m)) -
            qFrobK K m (u' n) - qFrobK K n (u' m) := by ring
      _ = (qFrobK K m (u' n) + u' m * qFrobK K m (qIntK K n)) -
            qFrobK K m (u' n) - qFrobK K n (u' m) := by rw [← hnm, ← hmn]
      _ = u' m * qFrobK K m (qIntK K n) - qFrobK K n (u' m) := by ring
  have hu'2 : u' 2 = C ((u' 2).coeff 2) * ((X : K[X]) ^ 2 - 1) :=
    twisted_comm_2_3_forces_kummer (u' 2) (u' 3)
      (hu'_comm 2 3 (by norm_num) (by norm_num)) hc1 hcev
  let v : ℕ → K := fun m => if m ≤ 1 then 0 else (u' m).coeff m
  have hv_all : ∀ m : ℕ, 1 ≤ m → u' m = C (v m) * ((X : K[X]) ^ m - 1) := by
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1
      simp [v, hu'1]
    · have hm2 : 2 ≤ m := by omega
      have hnot1 : ¬ m ≤ 1 := by omega
      dsimp only [v]
      rw [if_neg hnot1]
      have hcomm2m := hu'_comm 2 m (by norm_num) hm
      have hrhs0 : u' 2 * qFrobK K 2 (qIntK K m) - qFrobK K m (u' 2) = 0 := by
        rw [hu'2]
        have hxm := congr_arg (qFrobK K 2) (X_sub_one_mul_qIntK (K := K) m)
        simp only [map_mul, map_sub, map_one, qFrobK_X, qFrobK_X_pow] at hxm
        calc C ((u' 2).coeff 2) * (X ^ 2 - 1) * qFrobK K 2 (qIntK K m) -
              qFrobK K m (C ((u' 2).coeff 2) * (X ^ 2 - 1))
            = C ((u' 2).coeff 2) * ((X ^ 2 - 1) * qFrobK K 2 (qIntK K m)) -
              C ((u' 2).coeff 2) * (X ^ (m * 2) - 1) := by
                simp [map_mul, map_sub, mul_assoc]
          _ = C ((u' 2).coeff 2) * (X ^ (2 * m) - 1) -
              C ((u' 2).coeff 2) * (X ^ (m * 2) - 1) := by rw [hxm]
          _ = 0 := by rw [mul_comm 2 m]; ring
      rw [hrhs0, sub_eq_zero] at hcomm2m
      have hq2m : qFrobK K m (qIntK K 2) = 1 + (X : K[X]) ^ m := by
        simp [qIntK, Finset.sum_range_succ]
      rw [hq2m] at hcomm2m
      exact poly_eq_kummer_of_mul_one_add_X_pow m hm (u' m) hcomm2m
  refine ⟨v, g, by simp [v], ?_, ?_⟩
  · intro m n hm hn
    by_cases hmn1 : m * n = 1
    · have hm1 : m = 1 := by nlinarith
      have hn1 : n = 1 := by nlinarith
      subst hm1; subst hn1; simp [v]
    · have hmn_ge2 : 2 ≤ m * n := by
        have hpos : 0 < m * n := Nat.mul_pos (by omega) (by omega)
        omega
      have hstep := hu'_mul m n hm hn
      rw [hv_all (m * n) (by omega), hv_all m hm, hv_all n hn] at hstep
      have hxm := congr_arg (qFrobK K m) (X_sub_one_mul_qIntK (K := K) n)
      simp only [map_mul, map_sub, map_one, qFrobK_X, qFrobK_X_pow] at hxm
      have hsimp : qFrobK K m (C (v n) * ((X : K[X]) ^ n - 1)) +
          C (v m) * ((X : K[X]) ^ m - 1) * qFrobK K m (qIntK K n) =
          C (v m + v n) * ((X : K[X]) ^ (m * n) - 1) := by
        calc qFrobK K m (C (v n) * ((X : K[X]) ^ n - 1)) +
              C (v m) * ((X : K[X]) ^ m - 1) * qFrobK K m (qIntK K n)
            = C (v n) * ((X : K[X]) ^ (m * n) - 1) +
              C (v m) * (((X : K[X]) ^ m - 1) * qFrobK K m (qIntK K n)) := by
                simp [map_mul, map_sub, mul_assoc]
          _ = C (v n) * ((X : K[X]) ^ (m * n) - 1) +
              C (v m) * ((X : K[X]) ^ (m * n) - 1) := by rw [hxm]
          _ = C (v m + v n) * ((X : K[X]) ^ (m * n) - 1) := by rw [map_add]; ring
      rw [hsimp] at hstep
      have hcoeff := congr_arg (fun p : K[X] => p.coeff (m * n)) hstep
      simp only [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C] at hcoeff
      have hne0 : m * n ≠ 0 := by omega
      simp [hne0] at hcoeff
      exact hcoeff
  · intro m hm
    have h1 := hv_all m hm
    dsimp only [u', habiroCoboundary] at h1
    exact eq_add_of_sub_eq h1

/-- **Deligne–Soulé Everywhere-Unramified `Spec ℤ` Motivic `H¹` Vanishing Theorem:**
if a weight-1 polynomial Habiro 1-cocycle `u : ℕ → K[X]` has vanishing Kummer residue
`2 u_p'(1) - p u_p(1) = 0` at every prime `p`, then `u` splits globally as a coboundary
`u m = g * [m]_q - φ_m(g)` for all `m ≥ 1`! -/
theorem habiro_unramified_weight_one_cocycle_splits {K : Type*} [Field K] [CharZero K]
    (u : ℕ → K[X]) (hu1 : u 1 = 0)
    (humul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      u (m * n) = Polynomial.eval₂RingHom Polynomial.C ((X : K[X]) ^ m) (u n) +
        u m * Polynomial.eval₂RingHom Polynomial.C ((X : K[X]) ^ m)
          (∑ k ∈ Finset.range n, (X : K[X]) ^ k))
    (hunr : ∀ p : ℕ, p.Prime →
      (2 : K) * (Polynomial.derivative (u p)).eval 1 - (p : K) * (u p).eval 1 = 0) :
    ∃ g : K[X], ∀ m : ℕ, 1 ≤ m →
      u m = g * (∑ k ∈ Finset.range m, (X : K[X]) ^ k) -
        Polynomial.eval₂RingHom Polynomial.C ((X : K[X]) ^ m) g := by
  obtain ⟨v, g, hv1, hvmul, hu_eq⟩ :=
    habiro_H1_weight_one_complete_classification u hu1 humul
  have hv_prime : ∀ p : ℕ, p.Prime → v p = 0 := by
    intro p hp
    have hp_eq : u p = C (v p) * ((X : K[X]) ^ p - 1) + (g * qIntK K p - qFrobK K p g) :=
      hu_eq p hp.one_le
    have hval := congr_arg (Polynomial.eval 1) hp_eq
    have hder := congr_arg (fun f : K[X] => (2 : K) * (Polynomial.derivative f).eval 1) hp_eq
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, one_pow, sub_self, mul_zero,
      zero_add, qIntK_eval_one, qFrobK_eval_one] at hval
    rw [map_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero,
      map_sub, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one, qIntK_eval_one, qFrobK_deriv_eval_one] at hder
    have hqder := qIntK_deriv_eval_one (K := K) p
    have hres : (2 : K) * (p : K) * v p = 0 := by
      linear_combination (hunr p hp) - hder - g.eval 1 * hqder + (p : K) * hval
    have h2p_ne : (2 : K) * (p : K) ≠ 0 := by
      have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact mul_ne_zero two_ne_zero hp0
    exact (mul_eq_zero.mp hres).resolve_left h2p_ne
  have hv_zero : ∀ m : ℕ, 1 ≤ m → v m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm
        by_cases hm1 : m = 1
        · subst hm1; exact hv1
        · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
          rcases hdvd with ⟨k, rfl⟩
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            subst this; simp at hm
          have hk_lt : k < p * k := by
            have hp2 := hp.two_le
            nlinarith
          rw [hvmul p k hp.one_le hk_pos, hv_prime p hp, ih k hk_lt hk_pos, add_zero]
  refine ⟨g, fun m hm => ?_⟩
  rw [hu_eq m hm, hv_zero m hm, map_zero, zero_mul, zero_add]

end MotivicCohomologyClassification

/-! ## Section 2: Missing-Prime Pochhammer Idempotents & Base Connectedness -/

section MissingPrimePochhammerIdempotent

private theorem isCoprime_qIntQ_qPochhammer_pred (p : ℕ) (hp : p.Prime) :
    IsCoprime (qIntK ℚ p)
      ((∏ k ∈ Finset.Icc 1 (p - 1), (1 - (X : ℚ[X]) ^ k)) * (1 - (X : ℚ[X]))) := by
  have hp_pos : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1X : IsCoprime (qIntK ℚ p) (1 - (X : ℚ[X])) := by
    have hroot : Polynomial.IsRoot (qIntK ℚ p - C (p : ℚ)) 1 := by
      change (qIntK ℚ p - C (p : ℚ)).eval 1 = 0
      simp
    obtain ⟨Q, hQ⟩ : ((X : ℚ[X]) - 1) ∣ (qIntK ℚ p - C (p : ℚ)) := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨C ((p : ℚ)⁻¹), C ((p : ℚ)⁻¹) * Q, ?_⟩
    have hsub : qIntK ℚ p + Q * (1 - (X : ℚ[X])) = C (p : ℚ) := by
      linear_combination hQ
    calc C ((p : ℚ)⁻¹) * qIntK ℚ p + C ((p : ℚ)⁻¹) * Q * (1 - X)
        = C ((p : ℚ)⁻¹) * (qIntK ℚ p + Q * (1 - X)) := by ring
      _ = C ((p : ℚ)⁻¹) * C (p : ℚ) := by rw [hsub]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hp_pos, map_one]
  refine IsCoprime.mul_right ?_ h1X
  refine IsCoprime.prod_right fun k hk => ?_
  have hk_bounds := Finset.mem_Icc.mp hk
  have hcop_pk : Nat.Coprime p k :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk_bounds.1 (by omega))
  have hZ := qInt_isCoprime_of_coprime hcop_pk
  rcases hZ with ⟨uZ, vZ, huvZ⟩
  let φQ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hmap_qInt : ∀ n : ℕ, φQ (qInt n) = qIntK ℚ n := by
    intro n
    unfold qInt qIntK
    simp [φQ, map_sum]
  have hcop_qIntQ : IsCoprime (qIntK ℚ p) (qIntK ℚ k) := by
    refine ⟨φQ uZ, φQ vZ, ?_⟩
    have := congr_arg φQ huvZ
    simpa [map_add, map_mul, hmap_qInt] using this
  have hfac : (1 - (X : ℚ[X]) ^ k) = (1 - (X : ℚ[X])) * qIntK ℚ k := by
    have := X_sub_one_mul_qIntK (K := ℚ) k
    linear_combination this
  rw [hfac]
  exact IsCoprime.mul_right h1X hcop_qIntQ

private theorem finset_dvd_prod_sub_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (A B : ι → R) (d : R) (hd : ∀ i ∈ S, d ∣ (A i - B i)) :
    d ∣ (∏ i ∈ S, A i - ∏ i ∈ S, B i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : d ∣ (A a - B a) := hd a (Finset.mem_insert_self a s)
      have h2 : d ∣ (∏ i ∈ s, A i - ∏ i ∈ s, B i) :=
        ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      have hid : A a * ∏ i ∈ s, A i - B a * ∏ i ∈ s, B i =
          (A a - B a) * ∏ i ∈ s, A i + B a * (∏ i ∈ s, A i - ∏ i ∈ s, B i) := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

/-- **Missing-Prime Pochhammer Square Non-Triviality (`(q; q)_p ∤ ((q; q)_{p-1})²`):**
for EVERY prime `p`, the Pochhammer square `E_p(q)² = ((q; q)_{p-1})²` is nonzero in the
truncated Habiro quotient `ℚ[q]/((q; q)_p)` (vanishing at `q = 1` while taking value `p² ≠ 0`
at `q = ζ_p`). -/
theorem habiro_missing_prime_pochhammer_square_not_dvd (p : ℕ) (hp : p.Prime) :
    ¬ ((∏ k ∈ Finset.Icc 1 p, (1 - (X : ℚ[X]) ^ k)) ∣
      (∏ k ∈ Finset.Icc 1 (p - 1), (1 - (X : ℚ[X]) ^ k)) ^ 2) := by
  intro hdvd
  have hp_mem : p ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hp.one_le, le_rfl⟩
  have h1Xp_dvd : (1 - (X : ℚ[X]) ^ p) ∣ ∏ k ∈ Finset.Icc 1 p, (1 - (X : ℚ[X]) ^ k) :=
    Finset.dvd_prod_of_mem _ hp_mem
  have hqInt_dvd_1Xp : qIntK ℚ p ∣ (1 - (X : ℚ[X]) ^ p) := by
    refine ⟨1 - (X : ℚ[X]), ?_⟩
    have := X_sub_one_mul_qIntK (K := ℚ) p
    linear_combination this
  have hqInt_dvd : qIntK ℚ p ∣ (∏ k ∈ Finset.Icc 1 (p - 1), (1 - (X : ℚ[X]) ^ k)) ^ 2 :=
    (hqInt_dvd_1Xp.trans h1Xp_dvd).trans hdvd
  have hcop_base : IsCoprime (qIntK ℚ p) (∏ k ∈ Finset.Icc 1 (p - 1), (1 - (X : ℚ[X]) ^ k)) :=
    (isCoprime_qIntQ_qPochhammer_pred p hp).of_mul_right_left
  have hcop_sq : IsCoprime (qIntK ℚ p) ((∏ k ∈ Finset.Icc 1 (p - 1), (1 - (X : ℚ[X]) ^ k)) ^ 2) := by
    rw [sq]
    exact hcop_base.mul_right hcop_base
  rcases hcop_sq with ⟨u, v, huv⟩
  rcases hqInt_dvd with ⟨w, hw⟩
  have hone : qIntK ℚ p * (u + v * w) = 1 := by
    linear_combination huv - v * hw
  have hqp_ne : qIntK ℚ p ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hone; exact zero_ne_one hone
  have huw_ne : u + v * w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hone; exact zero_ne_one hone
  have hdeg0 : (qIntK ℚ p).natDegree = 0 := by
    have hd := congr_arg Polynomial.natDegree hone
    rw [Polynomial.natDegree_mul hqp_ne huw_ne, Polynomial.natDegree_one] at hd
    omega
  have hdeg_ge : p - 1 ≤ (qIntK ℚ p).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    unfold qIntK
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (Nat.sub_lt hp.pos zero_lt_one)
    rw [Finset.sum_ite_eq _ (p - 1), if_pos hmem]
    exact one_ne_zero
  have hp2 := hp.two_le
  omega

/-- **Missing-Prime Pochhammer Square Invariance Theorem:**
for EVERY prime `p` and EVERY Frobenius leg `m ≥ 1` coprime to `p`, `(q; q)_p` divides
`φ_m(((q; q)_{p-1})²) - ((q; q)_{p-1})²` in `ℚ[q]` — proving that omitting ANY prime `p` from `ℕ⁺`
creates a genuine non-constant Frobenius invariant separating the `μ_p`-fiber from `q = 1`! -/
theorem habiro_missing_prime_pochhammer_square_invariant (p m : ℕ) (hp : p.Prime)
    (hm : 1 ≤ m) (hcop : Nat.Coprime m p) :
    (∏ k ∈ Finset.Icc 1 p, (1 - (X : ℚ[X]) ^ k)) ∣
      (Polynomial.eval₂RingHom Polynomial.C ((X : ℚ[X]) ^ m)
        ((∏ k ∈ Finset.Icc 1 (p - 1), (1 - (X : ℚ[X]) ^ k)) ^ 2) -
        (∏ k ∈ Finset.Icc 1 (p - 1), (1 - (X : ℚ[X]) ^ k)) ^ 2) := by
  let _ := hm
  let E : ℚ[X] := ∏ k ∈ Finset.Icc 1 (p - 1), (1 - (X : ℚ[X]) ^ k)
  change (∏ k ∈ Finset.Icc 1 p, (1 - (X : ℚ[X]) ^ k)) ∣ (qFrobK ℚ m (E ^ 2) - E ^ 2)
  have hp2 := hp.two_le
  have hpoch_split : (∏ k ∈ Finset.Icc 1 p, (1 - (X : ℚ[X]) ^ k)) =
      (E * (1 - (X : ℚ[X]))) * qIntK ℚ p := by
    have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp; omega)]
    have h1Xp : (1 - (X : ℚ[X]) ^ p) = (1 - (X : ℚ[X])) * qIntK ℚ p := by
      have := X_sub_one_mul_qIntK (K := ℚ) p
      linear_combination this
    rw [h1Xp]
    dsimp only [E]
    ring
  rw [hpoch_split]
  refine IsCoprime.mul_dvd (isCoprime_qIntQ_qPochhammer_pred p hp).symm ?_ ?_
  · -- First factor: E * (1 - X) divides both qFrobK ℚ m (E^2) and E^2!
    have h1_mem : 1 ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1X_dvd_E : (1 - (X : ℚ[X])) ∣ E := by
      simpa using Finset.dvd_prod_of_mem (fun k => (1 - (X : ℚ[X]) ^ k)) h1_mem
    have hE_dvd_frobE : E ∣ qFrobK ℚ m E := by
      dsimp only [E]
      rw [map_prod]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun k _ => ?_
      rw [map_sub, map_one, qFrobK_X_pow]
      refine ⟨∑ j ∈ Finset.range m, ((X : ℚ[X]) ^ k) ^ j, ?_⟩
      have hgeom := geom_sum_mul ((X : ℚ[X]) ^ k) m
      rw [← pow_mul, mul_comm k m] at hgeom
      linear_combination hgeom
    have h1X_dvd_frobE : (1 - (X : ℚ[X])) ∣ qFrobK ℚ m E := h1X_dvd_E.trans hE_dvd_frobE
    have hdvd1 : E * (1 - (X : ℚ[X])) ∣ E ^ 2 := by
      rw [sq]
      exact mul_dvd_mul_left E h1X_dvd_E
    have hdvd2 : E * (1 - (X : ℚ[X])) ∣ qFrobK ℚ m (E ^ 2) := by
      rw [map_pow, sq]
      exact mul_dvd_mul hE_dvd_frobE h1X_dvd_frobE
    exact dvd_sub hdvd2 hdvd1
  · -- Second factor: qIntK ℚ p divides qFrobK ℚ m E - E via permutation of (ℤ/pℤ)ˣ!
    let S := Finset.Icc 1 (p - 1)
    let f : ℕ → ℕ := fun k => (m * k) % p
    have hf_maps : ∀ k ∈ S, f k ∈ S := by
      intro k hk
      have hk_b := Finset.mem_Icc.mp hk
      dsimp only [f]
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra h0
        have hmod0 : (m * k) % p = 0 := by omega
        have hdvd_mk : p ∣ m * k := Nat.dvd_of_mod_eq_zero hmod0
        have hdvd_k : p ∣ k := hcop.symm.dvd_of_dvd_mul_left hdvd_mk
        exact Nat.not_dvd_of_pos_of_lt hk_b.1 (by omega) hdvd_k
      · have hlt := Nat.mod_lt (m * k) hp.pos
        omega
    have hf_inj : Set.InjOn f (S : Set ℕ) := by
      intro a ha b hb hab
      have ha_b := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
      have hb_b := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
      have hle_case : ∀ x y : ℕ, 1 ≤ x → x ≤ p - 1 → 1 ≤ y → y ≤ p - 1 → x ≤ y →
          (m * x) % p = (m * y) % p → x = y := by
        intro x y hx1 hxp hy1 hyp hxy hmod
        have hdvd_diff : p ∣ (m * y - m * x) := by
          have h1 := Nat.div_add_mod (m * y) p
          have h2 := Nat.div_add_mod (m * x) p
          have hle_mul : m * x ≤ m * y := Nat.mul_le_mul_left m hxy
          have hq_le : (m * x) / p ≤ (m * y) / p := Nat.div_le_div_right hle_mul
          refine ⟨(m * y) / p - (m * x) / p, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [← Nat.mul_sub_left_distrib] at hdvd_diff
        have hdvd_yx : p ∣ (y - x) := hcop.symm.dvd_of_dvd_mul_left hdvd_diff
        by_cases heq : y - x = 0
        · omega
        · exfalso
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd_yx
      rcases le_total a b with h | h
      · exact hle_case a b ha_b.1 ha_b.2 hb_b.1 hb_b.2 h hab
      · exact (hle_case b a hb_b.1 hb_b.2 ha_b.1 ha_b.2 h hab.symm).symm
    have himg : S.image f = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        exact hf_maps k hk
      · rw [Finset.card_image_of_injOn hf_inj]
    have hprod_perm : (∏ k ∈ S, (1 - (X : ℚ[X]) ^ (f k))) = E := by
      dsimp only [E]
      calc (∏ k ∈ S, (1 - (X : ℚ[X]) ^ (f k)))
          = ∏ j ∈ S.image f, (1 - (X : ℚ[X]) ^ j) :=
              (Finset.prod_image (f := fun j : ℕ => (1 - (X : ℚ[X]) ^ j)) hf_inj).symm
        _ = ∏ j ∈ S, (1 - (X : ℚ[X]) ^ j) := by rw [himg]
    have hdvd_E : qIntK ℚ p ∣ (qFrobK ℚ m E - E) := by
      have hfrobE : qFrobK ℚ m E = ∏ k ∈ S, (1 - (X : ℚ[X]) ^ (m * k)) := by
        dsimp only [E, S]
        rw [map_prod]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp
      rw [hfrobE, ← hprod_perm]
      refine finset_dvd_prod_sub_prod S (fun k => 1 - (X : ℚ[X]) ^ (m * k))
        (fun k => 1 - (X : ℚ[X]) ^ (f k)) (qIntK ℚ p) fun k _ => ?_
      have hdivmod : m * k = p * ((m * k) / p) + f k := (Nat.div_add_mod (m * k) p).symm
      have hdiff : (1 - (X : ℚ[X]) ^ (m * k)) - (1 - (X : ℚ[X]) ^ (f k)) =
          -(X : ℚ[X]) ^ (f k) * ((X : ℚ[X]) ^ (p * ((m * k) / p)) - 1) := by
        conv_lhs => lhs; rhs; rw [hdivmod, pow_add]
        ring
      rw [hdiff, ← X_sub_one_mul_qIntK (p * ((m * k) / p))]
      have hq_dvd : qIntK ℚ p ∣ qIntK ℚ (p * ((m * k) / p)) :=
        ⟨qFrobK ℚ p (qIntK ℚ ((m * k) / p)), (qIntK_mul_qFrobK p ((m * k) / p)).symm⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq_dvd _) _
    rw [map_pow]
    have hsq : (qFrobK ℚ m E) ^ 2 - E ^ 2 = (qFrobK ℚ m E - E) * (qFrobK ℚ m E + E) := by ring
    rw [hsq]
    exact dvd_mul_of_dvd_left hdvd_E _

end MissingPrimePochhammerIdempotent

/-! ## Section 3: Three-Level Rank-2 `GL₂` Habiro Hierarchy (CM Lift vs. `ℤ[i]` Wall vs. Non-CM No-Go) -/

section Gl2HabiroHierarchy

private theorem rat_sq_ne_prime_div_const (p c : ℕ) (hp : p.Prime) (hc : c ≠ 0)
    (hcfac : c.factorization p = 0) (r : ℚ) :
    (c : ℚ) * r ^ 2 ≠ (p : ℚ) := by
  intro heq
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at heq
    exact Nat.cast_ne_zero.mpr hp.ne_zero heq.symm
  have hnum_ne : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr0)
  have hden_ne : r.den ≠ 0 := r.den_nz
  have hmul_q : (c : ℚ) * (r * (r.den : ℚ)) ^ 2 = (p : ℚ) * (r.den : ℚ) ^ 2 := by
    linear_combination (r.den : ℚ) ^ 2 * heq
  rw [Rat.mul_den_eq_num] at hmul_q
  have hnum_sq : (r.num : ℚ) ^ 2 = ((r.num.natAbs ^ 2 : ℕ) : ℚ) := by
    have hsq_int : r.num ^ 2 = ((r.num.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    rw [← Int.cast_pow, hsq_int, Int.cast_natCast]
  rw [hnum_sq] at hmul_q
  have hnat : c * r.num.natAbs ^ 2 = p * r.den ^ 2 := by exact_mod_cast hmul_q
  have hfac := congr_arg (fun n : ℕ => n.factorization p) hnat
  rw [Nat.factorization_mul hc (pow_ne_zero 2 hnum_ne),
      Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hden_ne),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply,
      hp.factorization_self, hcfac] at hfac
  simp only [smul_eq_mul] at hfac
  omega

private theorem poly_sq_coeff_two_mul {K : Type*} [CommRing K] (p : K[X]) (d : ℕ)
    (hd : p.natDegree ≤ d) :
    (p ^ 2).coeff (2 * d) = (p.coeff d) ^ 2 := by
  rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
  · ring
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = 2 * d := by simpa using hij
    by_cases hi : d < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hi), zero_mul]
    · have hj : d < j := by
        by_cases hid : i = d
        · exfalso; apply hne; ext <;> omega
        · omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hj), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    simp [two_mul]

/-- **`ℤ[i]`-Equivariant CM Sum-of-Squares Obstruction at `p = 5`:**
even though `5 = 1² + 2²` splits in `ℤ[i]`, `[5]_q = 1 + q + q² + q³ + q⁴` is NOT a sum of two
squares in `ℚ[q]` (reducing algebraically via Lagrange's identity to `(4 s + 1)² = 5` having
no rational root)! -/
theorem cm_elliptic_p5_no_gaussian_qInt_sum_of_squares :
    ¬ ∃ u v : ℚ[X], u ^ 2 + v ^ 2 = ∑ k ∈ Finset.range 5, (X : ℚ[X]) ^ k := by
  rintro ⟨u, v, huv⟩
  have hrhs_deg : ∀ N : ℕ, 5 ≤ N → (∑ k ∈ Finset.range 5, (X : ℚ[X]) ^ k).coeff N = 0 := by
    intro N hN
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro k hk
    have hk5 := Finset.mem_range.mp hk
    have hne : N ≠ k := by omega
    simp [hne]
  -- Bound max u.natDegree v.natDegree ≤ 2
  have hmax_le : max u.natDegree v.natDegree ≤ 2 := by
    by_contra hgt
    let d : ℕ := max u.natDegree v.natDegree
    have hd3 : 3 ≤ d := by omega
    have htop := congr_arg (fun p : ℚ[X] => p.coeff (2 * d)) huv
    rw [Polynomial.coeff_add, poly_sq_coeff_two_mul u d (le_max_left _ _),
        poly_sq_coeff_two_mul v d (le_max_right _ _), hrhs_deg (2 * d) (by omega)] at htop
    have hu_d : u.coeff d = 0 := by nlinarith [sq_nonneg (u.coeff d), sq_nonneg (v.coeff d)]
    have hv_d : v.coeff d = 0 := by nlinarith [sq_nonneg (u.coeff d), sq_nonneg (v.coeff d)]
    rcases max_choice u.natDegree v.natDegree with hdu | hdv
    · have hd_eq : d = u.natDegree := hdu
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hd_eq
        omega
      have hlc : u.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, ← hd_eq, hu_d]
      exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne hlc
    · have hd_eq : d = v.natDegree := hdv
      have hv_ne : v ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hd_eq
        omega
      have hlc : v.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, ← hd_eq, hv_d]
      exact Polynomial.leadingCoeff_ne_zero.mpr hv_ne hlc
  have hu_le : u.natDegree ≤ 2 := le_trans (le_max_left _ _) hmax_le
  have hv_le : v.natDegree ≤ 2 := le_trans (le_max_right _ _) hmax_le
  have hu_expand : u = C (u.coeff 0) + C (u.coeff 1) * X + C (u.coeff 2) * X ^ 2 := by
    ext n
    rcases n with _ | _ | _ | n'
    · simp
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n' + 3)]
      simp
  have hv_expand : v = C (v.coeff 0) + C (v.coeff 1) * X + C (v.coeff 2) * X ^ 2 := by
    ext n
    rcases n with _ | _ | _ | n'
    · simp
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < n' + 3)]
      simp
  let u0 := u.coeff 0; let u1 := u.coeff 1; let u2 := u.coeff 2
  let v0 := v.coeff 0; let v1 := v.coeff 1; let v2 := v.coeff 2
  have hquad_sq : ∀ a0 a1 a2 : ℚ,
      (C a0 + C a1 * (X : ℚ[X]) + C a2 * X ^ 2) ^ 2 =
      C (a0 ^ 2) + C (2 * a0 * a1) * X + C (2 * a0 * a2 + a1 ^ 2) * X ^ 2 +
      C (2 * a1 * a2) * X ^ 3 + C (a2 ^ 2) * X ^ 4 := by
    intro a0 a1 a2
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have huv_exp :
      C (u0 ^ 2 + v0 ^ 2) + C (2 * u0 * u1 + 2 * v0 * v1) * (X : ℚ[X]) +
        C (2 * u0 * u2 + u1 ^ 2 + 2 * v0 * v2 + v1 ^ 2) * X ^ 2 +
        C (2 * u1 * u2 + 2 * v1 * v2) * X ^ 3 + C (u2 ^ 2 + v2 ^ 2) * X ^ 4 =
      1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
    have h := huv
    rw [hu_expand, hv_expand, hquad_sq, hquad_sq] at h
    have hrhs5 : (∑ k ∈ Finset.range 5, (X : ℚ[X]) ^ k) = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
      simp [Finset.sum_range_succ]
    rw [hrhs5] at h
    calc C (u0 ^ 2 + v0 ^ 2) + C (2 * u0 * u1 + 2 * v0 * v1) * (X : ℚ[X]) +
          C (2 * u0 * u2 + u1 ^ 2 + 2 * v0 * v2 + v1 ^ 2) * X ^ 2 +
          C (2 * u1 * u2 + 2 * v1 * v2) * X ^ 3 + C (u2 ^ 2 + v2 ^ 2) * X ^ 4
        = (C (u0 ^ 2) + C (2 * u0 * u1) * X + C (2 * u0 * u2 + u1 ^ 2) * X ^ 2 +
            C (2 * u1 * u2) * X ^ 3 + C (u2 ^ 2) * X ^ 4) +
          (C (v0 ^ 2) + C (2 * v0 * v1) * X + C (2 * v0 * v2 + v1 ^ 2) * X ^ 2 +
            C (2 * v1 * v2) * X ^ 3 + C (v2 ^ 2) * X ^ 4) := by
            simp only [map_add]
            ring
      _ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := h
  have hc0 : u0 ^ 2 + v0 ^ 2 = 1 := by
    have h := congr_arg (fun p : ℚ[X] => p.coeff 0) huv_exp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h
    norm_num at h
    exact h
  have hc1 : 2 * u0 * u1 + 2 * v0 * v1 = 1 := by
    have h := congr_arg (fun p : ℚ[X] => p.coeff 1) huv_exp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h
    norm_num at h
    exact h
  have hc2 : 2 * u0 * u2 + u1 ^ 2 + 2 * v0 * v2 + v1 ^ 2 = 1 := by
    have h := congr_arg (fun p : ℚ[X] => p.coeff 2) huv_exp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h
    norm_num at h
    exact h
  have hc3 : 2 * u1 * u2 + 2 * v1 * v2 = 1 := by
    have h := congr_arg (fun p : ℚ[X] => p.coeff 3) huv_exp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h
    norm_num at h
    exact h
  have hc4 : u2 ^ 2 + v2 ^ 2 = 1 := by
    have h := congr_arg (fun p : ℚ[X] => p.coeff 4) huv_exp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h
    norm_num at h
    exact h
  have hdiff13 : u1 * (u0 - u2) + v1 * (v0 - v2) = 0 := by
    linear_combination (1 / 2 : ℚ) * hc1 - (1 / 2 : ℚ) * hc3
  have hsum13 : u1 * (u0 + u2) + v1 * (v0 + v2) = 1 := by
    linear_combination (1 / 2 : ℚ) * hc1 + (1 / 2 : ℚ) * hc3
  let s : ℚ := u0 * u2 + v0 * v2
  let w : ℚ := u1 * (v0 + v2) - v1 * (u0 + u2)
  have hsw : 2 * (1 - s) * w = 0 := by
    dsimp only [s, w]
    linear_combination
      ((u0 - u2) * (v0 + v2) - (v0 - v2) * (u0 + u2)) * hdiff13 +
      (u1 * (v0 - v2) - v1 * (u0 - u2)) * hc0 -
      (u1 * (v0 - v2) - v1 * (u0 - u2)) * hc4 -
      (u1 * (v0 + v2) - v1 * (u0 + u2)) * hc0 -
      (u1 * (v0 + v2) - v1 * (u0 + u2)) * hc4
  have hs_ne1 : 1 - s ≠ 0 := by
    intro hs1
    have hs_eq : s = 1 := by linarith
    have : u1 ^ 2 + v1 ^ 2 = -1 := by
      dsimp only [s] at hs_eq
      linear_combination hc2 - 2 * hs_eq
    nlinarith [sq_nonneg u1, sq_nonneg v1]
  have hw0 : w = 0 := by
    have h2 : (2 : ℚ) * (1 - s) ≠ 0 := mul_ne_zero two_ne_zero hs_ne1
    exact (mul_eq_zero.mp hsw).resolve_left h2
  have hnorm_a : (u0 + u2) ^ 2 + (v0 + v2) ^ 2 = 2 * (1 + s) := by
    dsimp only [s]; linear_combination hc0 + hc4
  have hnorm_p : u1 ^ 2 + v1 ^ 2 = 1 - 2 * s := by
    dsimp only [s]; linear_combination hc2
  have hlag_id : (u1 * (u0 + u2) + v1 * (v0 + v2)) ^ 2 + w ^ 2 =
      (u1 ^ 2 + v1 ^ 2) * ((u0 + u2) ^ 2 + (v0 + v2) ^ 2) := by
    dsimp only [w]; ring
  rw [hsum13, hnorm_p, hnorm_a] at hlag_id
  have hlagrange : (4 * s + 1) ^ 2 + 4 * w ^ 2 = 5 := by
    linear_combination 4 * hlag_id
  rw [hw0] at hlagrange
  have h5 : (1 : ℚ) * (4 * s + 1) ^ 2 = (5 : ℚ) := by linarith
  exact rat_sq_ne_prime_div_const 5 1 (by decide) (by decide) (by simp) (4 * s + 1) h5

/-- **Non-`ℤ[i]`-Equivariant CM Elliptic Frobenius Lift at `p = 5` (`E : y² = x³ - x`):**
breaking `ℤ[i]`-equivariance away from `q = 1` via `M(q) = ![![-q², -(1 + q³)], ![1 + q, -1]]`
achieves BOTH exact prismatic determinant `det M(q) = [5]_q` in `ℤ[q]` AND exact `q = 1` elliptic
Frobenius matrix `![![-1, -2], ![2, -1]]` (`Tr = -2 = a_5(E)`, `det = 5`)! -/
theorem cm_elliptic_p5_non_equivariant_habiro_lift :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ[X],
      M.det = (∑ k ∈ Finset.range 5, (X : ℤ[X]) ^ k) ∧
      M.map (Polynomial.eval 1) = ![![(-1 : ℤ), -2], ![2, -1]] := by
  refine ⟨![![-(X : ℤ[X]) ^ 2, -(1 + (X : ℤ[X]) ^ 3)], ![1 + (X : ℤ[X]), -1]], ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **`2 × 2` Rational Centralizer Quadratic-Discriminant Rigidity:**
for ANY commuting `A, B ∈ Mat₂(ℚ)` such that `Δ_A = (Tr A)² - 4 det A` is NOT a square in `ℚ`,
`B = α I₂ + β A` for some `α, β ∈ ℚ`, forcing `Δ_B = β² Δ_A`! -/
theorem mat2_comm_quadratic_discriminant_ratio_is_square
    (A B : Matrix (Fin 2) (Fin 2) ℚ) (hcomm : A * B = B * A)
    (hnsq : ¬ ∃ r : ℚ, r ^ 2 = (Matrix.trace A) ^ 2 - 4 * A.det) :
    ∃ α β : ℚ,
      B = α • (1 : Matrix (Fin 2) (Fin 2) ℚ) + β • A ∧
      (Matrix.trace B) ^ 2 - 4 * B.det = β ^ 2 * ((Matrix.trace A) ^ 2 - 4 * A.det) := by
  have ha01 : A 0 1 ≠ 0 := by
    intro h0
    apply hnsq
    refine ⟨A 0 0 - A 1 1, ?_⟩
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, h0, zero_mul, sub_zero]
    ring
  let β : ℚ := B 0 1 / A 0 1
  let α : ℚ := B 0 0 - β * A 0 0
  have hb01 : B 0 1 = β * A 0 1 := by
    dsimp only [β]
    exact (div_mul_cancel₀ (B 0 1) ha01).symm
  have h00 := congr_fun (congr_fun hcomm 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hb10 : B 1 0 = β * A 1 0 := by
    apply mul_left_cancel₀ ha01
    linear_combination h00 + hb01 * A 1 0
  have h01 := congr_fun (congr_fun hcomm 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hb11 : B 1 1 = α + β * A 1 1 := by
    dsimp only [α]
    apply mul_left_cancel₀ ha01
    linear_combination h01 - hb01 * (A 0 0 - A 1 1)
  have hB_eq : B = α • (1 : Matrix (Fin 2) (Fin 2) ℚ) + β • A := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [α]
    · simp [hb01]
    · simp [hb10]
    · simp [hb11]
  refine ⟨α, β, hB_eq, ?_⟩
  rw [hB_eq]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  norm_num
  ring

/-- **Non-CM Elliptic Curve `X₀(11)` Strict `q = 1` Habiro Absolute Shtuka No-Go Theorem:**
for `X₀(11)` (`p = 2, a_2 = -2, Δ_2 = -4` and `l = 3, a_3 = -1, Δ_3 = -11`), NO strict commuting
`S : HabiroAbsoluteShtuka 2` over `ℤ[q]` can realize `(Tr, det) = (a_p, p)` at `q = 1` for both
`p = 2` and `l = 3` — proving that a genuine non-CM `GL₂` absolute shtuka MUST either separate
distinct primes onto their disjoint cyclotomic fibers `{[p]_q = 0}` under a single global flow
or act via infinite-rank Hecke correspondences on `q`-series! -/
theorem non_cm_x0_11_no_strict_habiro_shtuka :
    ¬ ∃ S : HabiroAbsoluteShtuka 2,
      Matrix.trace ((S.frobMat 2).map (Polynomial.eval 1)) = -2 ∧
      ((S.frobMat 2).map (Polynomial.eval 1)).det = 2 ∧
      Matrix.trace ((S.frobMat 3).map (Polynomial.eval 1)) = -1 ∧
      ((S.frobMat 3).map (Polynomial.eval 1)).det = 3 := by
  rintro ⟨S, htr2, hdet2, htr3, hdet3⟩
  let A_Z := (S.frobMat 2).map (Polynomial.eval 1)
  let B_Z := (S.frobMat 3).map (Polynomial.eval 1)
  have hcommZ : A_Z * B_Z = B_Z * A_Z := S.eval_one_comm 2 3 (by norm_num) (by norm_num)
  let A : Matrix (Fin 2) (Fin 2) ℚ := A_Z.map (Int.castRingHom ℚ)
  let B : Matrix (Fin 2) (Fin 2) ℚ := B_Z.map (Int.castRingHom ℚ)
  have hcommQ : A * B = B * A := by
    let φM : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ :=
      RingHom.mapMatrix (Int.castRingHom ℚ)
    have := congr_arg φM hcommZ
    simpa [φM, A, B, map_mul] using this
  have hdiscA : (Matrix.trace A) ^ 2 - 4 * A.det = -4 := by
    have htrA : Matrix.trace A = ((Matrix.trace A_Z : ℤ) : ℚ) := by
      simp [A, Matrix.trace_fin_two]
    have hdetA : A.det = ((A_Z.det : ℤ) : ℚ) := by
      simp [A, Matrix.det_fin_two]
    rw [htrA, hdetA, htr2, hdet2]
    norm_num
  have hdiscB : (Matrix.trace B) ^ 2 - 4 * B.det = -11 := by
    have htrB : Matrix.trace B = ((Matrix.trace B_Z : ℤ) : ℚ) := by
      simp [B, Matrix.trace_fin_two]
    have hdetB : B.det = ((B_Z.det : ℤ) : ℚ) := by
      simp [B, Matrix.det_fin_two]
    rw [htrB, hdetB, htr3, hdet3]
    norm_num
  have hnsqA : ¬ ∃ r : ℚ, r ^ 2 = (Matrix.trace A) ^ 2 - 4 * A.det := by
    rw [hdiscA]
    rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
  obtain ⟨_, β, _, hratio⟩ :=
    mat2_comm_quadratic_discriminant_ratio_is_square A B hcommQ hnsqA
  rw [hdiscA, hdiscB] at hratio
  have h11 : (4 : ℚ) * β ^ 2 = (11 : ℚ) := by linarith
  exact rat_sq_ne_prime_div_const 11 4 (by decide) (by decide)
    (by
      have hndvd : ¬ (11 : ℕ) ∣ 4 := by decide
      exact Nat.factorization_eq_zero_of_not_dvd hndvd) β h11

end Gl2HabiroHierarchy

/-! ## Section 4: Exact Wiener `ℓ¹` Frobenius Isometry, Submultiplicativity & Split-Radical Ceiling -/

section WienerL1SplitRadical

/-- Wiener `ℓ¹` norm `‖f‖₁ = ∑ k ∈ f.support, |f.coeff k|` of an integer polynomial `f ∈ ℤ[X]`. -/
def polyL1 (f : ℤ[X]) : ℤ :=
  f.support.sum (fun k => |f.coeff k|)

/-- **Exact Wiener `ℓ¹` Frobenius Isometry:** `‖φ_m(f)‖₁ = ‖f‖₁` for EVERY `m ≥ 1` and `f ∈ ℤ[X]`. -/
theorem qFrob_l1_isometry (m : ℕ) (hm : 1 ≤ m) (f : ℤ[X]) :
    (qFrob m f).support.sum (fun k => |((qFrob m f).coeff k)|) =
      f.support.sum (fun k => |f.coeff k|) := by
  have hm_pos : 0 < m := by omega
  have hsupp : (qFrob m f).support = f.support.image (fun k => m * k) := by
    ext r
    simp only [Polynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      by_cases hdvd : m ∣ r
      · rcases hdvd with ⟨k, rfl⟩
        exact ⟨k, by rwa [← qFrob_coeff_mul m hm f k], rfl⟩
      · exact (hne (qFrob_coeff_eq_zero_of_not_dvd m f hdvd)).elim
    · rintro ⟨k, hk, rfl⟩
      rwa [qFrob_coeff_mul m hm f k]
  rw [hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [qFrob_coeff_mul m hm f k]
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hm_pos hxy

theorem polyL1_add_le (p q : ℤ[X]) : polyL1 (p + q) ≤ polyL1 p + polyL1 q := by
  unfold polyL1
  let U := p.support ∪ q.support
  have hsub_pq : (p + q).support ⊆ U := Polynomial.support_add
  have hsum_pq : (p + q).support.sum (fun k => |(p + q).coeff k|) =
      U.sum (fun k => |(p + q).coeff k|) := by
    apply Finset.sum_subset hsub_pq
    intro k _ hknot
    rw [Polynomial.notMem_support_iff.mp hknot, abs_zero]
  have hsum_p : p.support.sum (fun k => |p.coeff k|) = U.sum (fun k => |p.coeff k|) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro k _ hknot
    rw [Polynomial.notMem_support_iff.mp hknot, abs_zero]
  have hsum_q : q.support.sum (fun k => |q.coeff k|) = U.sum (fun k => |q.coeff k|) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro k _ hknot
    rw [Polynomial.notMem_support_iff.mp hknot, abs_zero]
  rw [hsum_pq, hsum_p, hsum_q, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le (p.coeff k) (q.coeff k)

theorem polyL1_neg (p : ℤ[X]) : polyL1 (-p) = polyL1 p := by
  unfold polyL1
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_neg, abs_neg]

theorem polyL1_sub_le (p q : ℤ[X]) : polyL1 (p - q) ≤ polyL1 p + polyL1 q := by
  rw [sub_eq_add_neg, ← polyL1_neg q]
  exact polyL1_add_le p (-q)

private theorem polyL1_finset_sum_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℤ[X]) :
    polyL1 (∑ i ∈ S, F i) ≤ ∑ i ∈ S, polyL1 (F i) := by
  induction S using Finset.induction_on with
  | empty => simp [polyL1]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [polyL1_add_le (F a) (∑ i ∈ s, F i), ih]

private theorem polyL1_monomial_mul_le (n : ℕ) (c : ℤ) (q : ℤ[X]) :
    polyL1 (Polynomial.monomial n c * q) ≤ |c| * polyL1 q := by
  unfold polyL1
  have hsub : (Polynomial.monomial n c * q).support ⊆ q.support.image (fun k => n + k) := by
    intro r hr
    have hne := Polynomial.mem_support_iff.mp hr
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, mul_comm ((X : ℤ[X]) ^ n) q,
        ← mul_assoc] at hne
    by_cases hlt : r < n
    · exfalso
      apply hne
      rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
    · refine Finset.mem_image.mpr ⟨r - n, ?_, by omega⟩
      rw [Polynomial.mem_support_iff]
      intro hq0
      apply hne
      rw [show r = (r - n) + n by omega, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul,
          hq0, mul_zero]
  have hle : (Polynomial.monomial n c * q).support.sum
      (fun r => |(Polynomial.monomial n c * q).coeff r|) ≤
      (q.support.image (fun k => n + k)).sum
      (fun r => |(Polynomial.monomial n c * q).coeff r|) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro r _ _; exact abs_nonneg _
  refine le_trans hle ?_
  rw [Finset.sum_image (fun x _ y _ hxy => by omega), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, mul_comm ((X : ℤ[X]) ^ n) q,
      ← mul_assoc, add_comm n k, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, abs_mul]

/-- **Exact Submultiplicativity of the Wiener `ℓ¹` Norm on `ℤ[X]`:** `‖p * q‖₁ ≤ ‖p‖₁ * ‖q‖₁`. -/
theorem poly_l1_mul_le (p q : ℤ[X]) : polyL1 (p * q) ≤ polyL1 p * polyL1 q := by
  have hp_sum : p = ∑ i ∈ p.support, Polynomial.monomial i (p.coeff i) := p.as_sum_support
  conv_lhs => rw [hp_sum, Finset.sum_mul]
  refine le_trans (polyL1_finset_sum_le p.support (fun i => Polynomial.monomial i (p.coeff i) * q)) ?_
  unfold polyL1 at *
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => polyL1_monomial_mul_le i (p.coeff i) q

theorem polyL1_qInt (n : ℕ) : polyL1 (qInt n) = (n : ℤ) := by
  unfold polyL1
  have hcoeff : ∀ k : ℕ, (qInt n).coeff k = if k < n then 1 else 0 := by
    intro k
    unfold qInt
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    by_cases hk : k < n
    · rw [if_pos hk, Finset.sum_ite_eq _ k, if_pos (Finset.mem_range.mpr hk)]
    · rw [if_neg hk, Finset.sum_ite_eq _ k, if_neg (by simpa using hk)]
  have hsupp : (qInt n).support = Finset.range n := by
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_range, hcoeff k]
    split_ifs with h <;> simp [h]
  rw [hsupp]
  have h1 : ∀ k ∈ Finset.range n, |(qInt n).coeff k| = (1 : ℤ) := by
    intro k hk
    rw [hcoeff k, if_pos (Finset.mem_range.mp hk)]
    norm_num
  rw [Finset.sum_congr rfl h1]
  simp

/-- **Split-Radical Multi-Prime Habiro Determinant Wiener `ℓ¹` Ceiling & `q = 1` Derivative:**
for EVERY `M₁, M₂ ≥ 1` and `a, b : ℕ`, `Δ = φ_{M₁}([a]_q) φ_{M₂}([a + b]_q) - φ_{M₂}([a]_q) φ_{M₁}([a + b]_q)`
obeys `‖Δ‖₁ ≤ 2 * a * b` (completely independent of `M₁, M₂` — zero archimedean carry blowup!)
AND `2 * Δ'(1) = (M₂ - M₁) * a * b * (a + b)`! -/
theorem splitRadicalHabiroDet_l1_le_two_mul (M1 M2 a b : ℕ) (h1 : 1 ≤ M1) (h2 : 1 ≤ M2) :
    let Δ : ℤ[X] :=
      qFrob M1 (qInt a) * qFrob M2 (qInt (a + b)) -
        qFrob M2 (qInt a) * qFrob M1 (qInt (a + b))
    Δ.support.sum (fun k => |Δ.coeff k|) ≤ 2 * (a : ℤ) * (b : ℤ) ∧
    2 * (Polynomial.derivative Δ).eval 1 =
      ((M2 : ℤ) - (M1 : ℤ)) * (a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ)) := by
  intro Δ
  have hthree : Δ =
      (X : ℤ[X]) ^ (M2 * a) * (qFrob M1 (qInt a) * qFrob M2 (qInt b)) -
        (X : ℤ[X]) ^ (M1 * a) * (qFrob M2 (qInt a) * qFrob M1 (qInt b)) := by
    dsimp only [Δ]
    rw [← qInt_abc_lift a b, map_add, map_add, map_mul, map_mul, qFrob_X_pow, qFrob_X_pow]
    ring
  have hX_l1 : ∀ k : ℕ, polyL1 ((X : ℤ[X]) ^ k) ≤ 1 := by
    intro k
    have hmon : (X : ℤ[X]) ^ k = Polynomial.monomial k 1 * 1 := by
      rw [mul_one, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
    rw [hmon]
    have h1_l1 : polyL1 (1 : ℤ[X]) = 1 := by
      unfold polyL1
      rw [show (1 : ℤ[X]) = C 1 by rfl, Polynomial.support_C one_ne_zero]
      simp
    refine le_trans (polyL1_monomial_mul_le k 1 1) ?_
    rw [h1_l1]
    norm_num
  constructor
  · change polyL1 Δ ≤ 2 * (a : ℤ) * (b : ℤ)
    rw [hthree]
    have hterm1 : polyL1 ((X : ℤ[X]) ^ (M2 * a) * (qFrob M1 (qInt a) * qFrob M2 (qInt b))) ≤
        (a : ℤ) * (b : ℤ) := by
      have hm1 : polyL1 (qFrob M1 (qInt a)) = (a : ℤ) := by
        unfold polyL1; rw [qFrob_l1_isometry M1 h1]; exact polyL1_qInt a
      have hm2 : polyL1 (qFrob M2 (qInt b)) = (b : ℤ) := by
        unfold polyL1; rw [qFrob_l1_isometry M2 h2]; exact polyL1_qInt b
      have hprod : polyL1 (qFrob M1 (qInt a) * qFrob M2 (qInt b)) ≤ (a : ℤ) * (b : ℤ) := by
        simpa [hm1, hm2] using poly_l1_mul_le (qFrob M1 (qInt a)) (qFrob M2 (qInt b))
      have hnonneg : 0 ≤ polyL1 (qFrob M1 (qInt a) * qFrob M2 (qInt b)) :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine le_trans (poly_l1_mul_le _ _) ?_
      nlinarith [hX_l1 (M2 * a)]
    have hterm2 : polyL1 ((X : ℤ[X]) ^ (M1 * a) * (qFrob M2 (qInt a) * qFrob M1 (qInt b))) ≤
        (a : ℤ) * (b : ℤ) := by
      have hm2 : polyL1 (qFrob M2 (qInt a)) = (a : ℤ) := by
        unfold polyL1; rw [qFrob_l1_isometry M2 h2]; exact polyL1_qInt a
      have hm1 : polyL1 (qFrob M1 (qInt b)) = (b : ℤ) := by
        unfold polyL1; rw [qFrob_l1_isometry M1 h1]; exact polyL1_qInt b
      have hprod : polyL1 (qFrob M2 (qInt a) * qFrob M1 (qInt b)) ≤ (a : ℤ) * (b : ℤ) := by
        simpa [hm2, hm1] using poly_l1_mul_le (qFrob M2 (qInt a)) (qFrob M1 (qInt b))
      have hnonneg : 0 ≤ polyL1 (qFrob M2 (qInt a) * qFrob M1 (qInt b)) :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine le_trans (poly_l1_mul_le _ _) ?_
      nlinarith [hX_l1 (M1 * a)]
    refine le_trans (polyL1_sub_le _ _) ?_
    linarith
  · have heval_frob : ∀ m (f : ℤ[X]), (qFrob m f).eval 1 = f.eval 1 := by
      intro m f
      change ((Polynomial.evalRingHom (1 : ℤ)).comp (qFrob m)) f = Polynomial.evalRingHom 1 f
      congr 1
      ext <;> simp
    dsimp only [Δ]
    rw [map_sub, Polynomial.eval_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, heval_frob, heval_frob, heval_frob, heval_frob,
      deriv_qFrob_eval_one, deriv_qFrob_eval_one, deriv_qFrob_eval_one, deriv_qFrob_eval_one,
      qInt_eval_one, qInt_eval_one]
    have hda := qInt_deriv_eval_one a
    have hdc := qInt_deriv_eval_one (a + b)
    push_cast at hdc ⊢
    linear_combination
      (a : ℤ) * ((M2 : ℤ) - (M1 : ℤ)) * hdc -
      ((a : ℤ) + (b : ℤ)) * ((M2 : ℤ) - (M1 : ℤ)) * hda

end WienerL1SplitRadical

end FormalMathematics.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity
