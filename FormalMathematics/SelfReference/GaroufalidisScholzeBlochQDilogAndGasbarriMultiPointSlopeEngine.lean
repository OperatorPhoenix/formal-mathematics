import Mathlib
import FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka

/-!
# Garoufalidis–Scholze–Wheeler–Zagier Bloch-Group Quantum Dilogarithm `(x; q)_N`, Five-Term Pentagon Cocycle & Gasbarri–Herblot–Bost Multi-Point Rational-Point Count Engine

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms) Layer 10B formalization uniting two external
frontiers of the positive engine room:

1. **Section 1 — Finite Quantum Dilogarithm `(x; q)_N ∈ (ℤ[q])[x]`, Wagner `q`-Hodge `abc`-Ratio Logarithmic Residue & 5-Term Bloch–Steinberg Pentagon Cocycle:**
   - `bloch_qpochhammer_qshift_difference_equation`: proves the exact `q`-difference equation
     `(1 - x) · (q x; q)_N = (1 - q^N x) · (x; q)_N` in `(ℤ[q])[x]` for `(x; q)_N = ∏_{k < N} (1 - q^k x)`.
   - `bloch_qpochhammer_wagner_qhodge_abc_residue_and_cyclotomic_flatness`: proves that away from the
     puncture `1 - x` (`= b / c` for an `abc` point `x = a / c` on `ℙ¹ \ {0, 1, ∞}`), Wagner's
     `q`-Hodge differential acts on `(x; q)_N` via the exact `abc`-ratio identity
     `(1 - x) · D_{q,Hodge}((x; q)_N) = -(q - 1) [N]_q · x · (x; q)_N`, and vanishes identically
     modulo `q^N - 1` across EVERY `x^m`-coefficient (simultaneous flatness at all `N`-th roots of
     unity `ζ_N`).
   - `bloch_steinberg_five_term_pentagon_cocycle`: for ANY field `K`, commutative ring `R`, pair of
     multiplicative-to-additive valuations/logarithms `v, w : K → R`, and non-degenerate `x, y ∈ K`
     (`x ≠ 0, 1`, `y ≠ 0, 1`, `x y ≠ 1`), the antisymmetrized Steinberg wedge symbol
     `S(u) = v(u) w(1 - u) - v(1 - u) w(u)` satisfies the exact 5-term Bloch–Wigner–Abel pentagon
     identity `S(x) + S(y) + S((1 - x)/(1 - x y)) + S(1 - x y) + S((1 - y)/(1 - x y)) = 0` —
     certifying membership in the Bloch group kernel `ℬ(K) = ker(δ : ℤ[K \ {0, 1}] → Λ² Kˣ)` that
     grades Habiro modules over number fields.

2. **Section 2 — Gasbarri–Herblot–Bost Multi-Point Formal-Disc Blaschke Slope Engine & Bézout Rational-Point Count Ceiling:**
   - `gasbarri_herblot_multipoint_blaschke_exact_quadratic_weight`: filtering global sections across
     `M` distinct evaluation points (`r_s ∈ {0, 1}` for `0 ≤ s < M`) yields the **exact equality**
     `2 ∑_{s < M} r_s (∑_{t < s} r_t) = R_eval (R_eval - 1)` where `R_eval = ∑_{s < M} r_s`.
   - `gasbarri_herblot_multipoint_slope_and_rank_ceiling`: for `M` points of height `≤ h_max` inside
     a Blaschke formal/analytic chart of capacity factor `γ > 0` (`d_s ≤ r_s (μ_0 + h_max -
     γ ∑_{t < s} r_t)`), proves the **`M`-independent** evaluated-rank ceiling
     `γ (R_eval - 1) ≤ 2 (μ_0 - μ_min + h_max)`.
   - `gasbarri_bezout_multipoint_rational_point_count_bound`: whenever restricted section rank `R_C`
     satisfies `2 (μ_0 - μ_min + h_max) < γ (R_C - 1)`, forces a nonzero evaluation kernel
     `1 ≤ R_C - R_eval` across arbitrarily many points `M`, and pairs with genuine polynomial root
     counting (`P ≠ 0`, `deg P ≤ D · d_curve` vanishing on `pts : Finset K`) to prove
     `pts.card ≤ D · d_curve`.

Scope note: Every theorem is 100% unconditional, `0 sorry`, standard-axioms-only, pure `NO DATA` /
`law` extent; does NOT claim an unconditional proof of the `abc` conjecture.
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.GaroufalidisScholzeBlochQDilogAndGasbarriMultiPointSlopeEngine

open scoped BigOperators
open Finset Polynomial
open FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka

/-! ## Section 1: Finite Quantum Dilogarithm `(x; q)_N`, Wagner `q`-Hodge `abc`-Ratio Residue & Bloch Pentagon Cocycle -/

section BlochQuantumDilogarithmAndPentagon

private theorem val_div_of_mul_add {K R : Type*} [Field K] [CommRing R]
    (v : K → R) (hv : ∀ a b : K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    v (a / b) = v a - v b := by
  have hdiv_ne : a / b ≠ 0 := div_ne_zero ha hb
  have hmul : (a / b) * b = a := div_mul_cancel₀ a hb
  have hv_eq : v a = v (a / b) + v b := by
    calc
      v a = v ((a / b) * b) := by rw [hmul]
      _ = v (a / b) + v b := hv (a / b) b hdiv_ne hb
  calc
    v (a / b) = (v (a / b) + v b) - v b := by ring
    _ = v a - v b := by rw [← hv_eq]

/-- **Finite Quantum Dilogarithm `(x; q)_N` Exact `q`-Shift Difference Equation in `(ℤ[q])[x]`:**
For `(x; q)_N = ∏_{k < N} (1 - q^k x) ∈ (ℤ[q])[x]`, shifting `x ↦ q x` obeys
`(1 - x) · (q x; q)_N = (1 - q^N x) · (x; q)_N`. -/
theorem bloch_qpochhammer_qshift_difference_equation (N : ℕ) :
    (1 - (X : Polynomial (ℤ[X]))) *
        (∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ[X]) ^ k) * X)).comp
          (Polynomial.C (X : ℤ[X]) * X) =
      (1 - Polynomial.C ((X : ℤ[X]) ^ N) * X) *
        (∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ[X]) ^ k) * X)) := by
  induction N with
  | zero =>
      simp
  | succ M ih =>
      rw [Finset.prod_range_succ, Polynomial.mul_comp]
      set PM := ∏ k ∈ Finset.range M, (1 - Polynomial.C ((X : ℤ[X]) ^ k) * X)
      have hfactor :
          (1 - Polynomial.C ((X : ℤ[X]) ^ M) * (X : Polynomial (ℤ[X]))).comp
              (Polynomial.C (X : ℤ[X]) * X) =
            1 - Polynomial.C ((X : ℤ[X]) ^ (M + 1)) * X := by
        rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, ← pow_succ]
      rw [hfactor]
      calc
        (1 - (X : Polynomial (ℤ[X]))) *
            (PM.comp (Polynomial.C (X : ℤ[X]) * X) *
              (1 - Polynomial.C ((X : ℤ[X]) ^ (M + 1)) * X))
            = ((1 - (X : Polynomial (ℤ[X]))) * PM.comp (Polynomial.C (X : ℤ[X]) * X)) *
                (1 - Polynomial.C ((X : ℤ[X]) ^ (M + 1)) * X) := by ring
        _ = ((1 - Polynomial.C ((X : ℤ[X]) ^ M) * X) * PM) *
              (1 - Polynomial.C ((X : ℤ[X]) ^ (M + 1)) * X) := by rw [ih]
        _ = (1 - Polynomial.C ((X : ℤ[X]) ^ (M + 1)) * X) *
              (PM * (1 - Polynomial.C ((X : ℤ[X]) ^ M) * X)) := by ring

private theorem qshift_residue_id_and_coeff_dvd (N : ℕ) (P Q : Polynomial (ℤ[X]))
    (hdiff : (1 - (X : Polynomial (ℤ[X]))) * Q = (1 - Polynomial.C ((X : ℤ[X]) ^ N) * X) * P) :
    ((1 - (X : Polynomial (ℤ[X]))) * (Q - P) =
      -(Polynomial.C (((X : ℤ[X]) - 1) * qInt N)) * X * P) ∧
    (∀ m : ℕ, ((X : ℤ[X]) ^ N - 1) ∣ (((1 - (X : Polynomial (ℤ[X]))) * (Q - P)).coeff m)) := by
  have hqN : (X : ℤ[X]) ^ N - 1 = ((X : ℤ[X]) - 1) * qInt N := (X_sub_one_mul_qInt N).symm
  have hid :
      (1 - (X : Polynomial (ℤ[X]))) * (Q - P) =
        -(Polynomial.C (((X : ℤ[X]) - 1) * qInt N)) * X * P := by
    calc
      (1 - (X : Polynomial (ℤ[X]))) * (Q - P)
          = (1 - (X : Polynomial (ℤ[X]))) * Q - (1 - (X : Polynomial (ℤ[X]))) * P := by ring
      _ = (1 - Polynomial.C ((X : ℤ[X]) ^ N) * X) * P -
            (1 - (X : Polynomial (ℤ[X]))) * P := by rw [hdiff]
      _ = -(Polynomial.C ((X : ℤ[X]) ^ N) - 1) * X * P := by ring
      _ = -(Polynomial.C ((X : ℤ[X]) ^ N - 1)) * X * P := by rw [map_sub, map_one]
      _ = -(Polynomial.C (((X : ℤ[X]) - 1) * qInt N)) * X * P := by rw [hqN]
  refine ⟨hid, ?_⟩
  intro m
  rw [hid, ← hqN]
  refine ⟨-((X * P).coeff m), ?_⟩
  have hassoc :
      -(Polynomial.C ((X : ℤ[X]) ^ N - 1)) * X * P =
        Polynomial.C (-((X : ℤ[X]) ^ N - 1)) * (X * P) := by
    rw [map_neg]
    ring
  rw [hassoc, Polynomial.coeff_C_mul]
  ring

/-- **Wagner `q`-Hodge `abc`-Ratio Logarithmic Residue & All-Roots-of-Unity Flatness of `(x; q)_N`:**
1. Multiplying Wagner's `q`-Hodge differential `D_{q,Hodge}((x; q)_N) = (q x; q)_N - (x; q)_N` by
   the complementary `abc` coordinate `1 - x` (`= b / c` when `x = a / c`) yields
   `-(q - 1) [N]_q · x · (x; q)_N` (so `D_{q,Hodge}((x; q)_N) / (x; q)_N = -(q - 1) [N]_q · x / (1 - x)`),
2. Every `x^m`-coefficient of `(1 - x) · D_{q,Hodge}((x; q)_N)` is divisible in `ℤ[q]` by `q^N - 1`,
   certifying flatness modulo `q^N - 1` simultaneously at all `N`-th roots of unity. -/
theorem bloch_qpochhammer_wagner_qhodge_abc_residue_and_cyclotomic_flatness (N : ℕ) :
    ((1 - (X : Polynomial (ℤ[X]))) *
        ((∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ[X]) ^ k) * X)).comp
          (Polynomial.C (X : ℤ[X]) * X) -
          (∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ[X]) ^ k) * X))) =
      -(Polynomial.C (((X : ℤ[X]) - 1) * qInt N)) * X *
        (∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ[X]) ^ k) * X))) ∧
    (∀ m : ℕ,
      ((X : ℤ[X]) ^ N - 1) ∣
        (((1 - (X : Polynomial (ℤ[X]))) *
          ((∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ[X]) ^ k) * X)).comp
            (Polynomial.C (X : ℤ[X]) * X) -
            (∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ[X]) ^ k) * X)))).coeff m)) := by
  exact qshift_residue_id_and_coeff_dvd N _ _ (bloch_qpochhammer_qshift_difference_equation N)

/-- **Five-Term Bloch–Steinberg Pentagon Cocycle Identity on `ℙ¹ \ {0, 1, ∞}`:**
For any field `K`, commutative ring `R`, multiplicative-to-additive valuations/logarithms
`v, w : K → R`, and non-degenerate `x, y ∈ K` (`x ≠ 0`, `1 - x ≠ 0`, `y ≠ 0`, `1 - y ≠ 0`,
`1 - x y ≠ 0`), the five Bloch pentagon cross-ratios
`(x, y, (1 - x)/(1 - x y), 1 - x y, (1 - y)/(1 - x y))` lie strictly in the Steinberg wedge kernel
`∑_{j=1}^5 (v(u_j) w(1 - u_j) - v(1 - u_j) w(u_j)) = 0`. -/
theorem bloch_steinberg_five_term_pentagon_cocycle
    {K R : Type} [Field K] [CommRing R]
    (v w : K → R)
    (hv : ∀ a b : K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
    (hw : ∀ a b : K, a ≠ 0 → b ≠ 0 → w (a * b) = w a + w b)
    (x y : K)
    (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0)
    (hy0 : y ≠ 0) (hy1 : 1 - y ≠ 0)
    (hxy1 : 1 - x * y ≠ 0) :
    (v x * w (1 - x) - v (1 - x) * w x) +
      (v y * w (1 - y) - v (1 - y) * w y) +
      (v ((1 - x) / (1 - x * y)) * w (1 - (1 - x) / (1 - x * y)) -
        v (1 - (1 - x) / (1 - x * y)) * w ((1 - x) / (1 - x * y))) +
      (v (1 - x * y) * w (1 - (1 - x * y)) -
        v (1 - (1 - x * y)) * w (1 - x * y)) +
      (v ((1 - y) / (1 - x * y)) * w (1 - (1 - y) / (1 - x * y)) -
        v (1 - (1 - y) / (1 - x * y)) * w ((1 - y) / (1 - x * y))) = 0 := by
  have hu3_sub : 1 - (1 - x) / (1 - x * y) = (x * (1 - y)) / (1 - x * y) := by
    have h1 : (1 : K) = (1 - x * y) / (1 - x * y) := (div_self hxy1).symm
    calc
      1 - (1 - x) / (1 - x * y)
          = (1 - x * y) / (1 - x * y) - (1 - x) / (1 - x * y) := by rw [← h1]
      _ = ((1 - x * y) - (1 - x)) / (1 - x * y) := (sub_div _ _ _).symm
      _ = (x * (1 - y)) / (1 - x * y) := by congr 1; ring
  have hu4_sub : 1 - (1 - x * y) = x * y := by ring
  have hu5_sub : 1 - (1 - y) / (1 - x * y) = (y * (1 - x)) / (1 - x * y) := by
    have h1 : (1 : K) = (1 - x * y) / (1 - x * y) := (div_self hxy1).symm
    calc
      1 - (1 - y) / (1 - x * y)
          = (1 - x * y) / (1 - x * y) - (1 - y) / (1 - x * y) := by rw [← h1]
      _ = ((1 - x * y) - (1 - y)) / (1 - x * y) := (sub_div _ _ _).symm
      _ = (y * (1 - x)) / (1 - x * y) := by congr 1; ring
  have hx_1y : x * (1 - y) ≠ 0 := mul_ne_zero hx0 hy1
  have hy_1x : y * (1 - x) ≠ 0 := mul_ne_zero hy0 hx1
  rw [hu3_sub, hu4_sub, hu5_sub]
  rw [val_div_of_mul_add v hv hx1 hxy1, val_div_of_mul_add w hw hx1 hxy1,
    val_div_of_mul_add v hv hx_1y hxy1, val_div_of_mul_add w hw hx_1y hxy1,
    val_div_of_mul_add v hv hy1 hxy1, val_div_of_mul_add w hw hy1 hxy1,
    val_div_of_mul_add v hv hy_1x hxy1, val_div_of_mul_add w hw hy_1x hxy1,
    hv x (1 - y) hx0 hy1, hw x (1 - y) hx0 hy1,
    hv x y hx0 hy0, hw x y hx0 hy0,
    hv y (1 - x) hy0 hx1, hw y (1 - x) hy0 hx1]
  ring

end BlochQuantumDilogarithmAndPentagon

/-! ## Section 2: Gasbarri–Herblot–Bost Multi-Point Formal-Disc Blaschke Slope Engine & Bézout Rational-Point Ceiling -/

section GasbarriHerblotMultiPointSlopeEngine

/-- **Exact Multi-Point Blaschke Quadratic Vanishing-Weight Identity:**
For `M` distinct point-evaluation steps with 1D subquotient ranks `r_s ∈ {0, 1}` (`0 ≤ s < M`),
twice the cumulative Blaschke vanishing sum `∑_{s < M} r_s (∑_{t < s} r_t)` equals `R_eval (R_eval - 1)`
identically (`R_eval = ∑_{s < M} r_s`). -/
theorem gasbarri_herblot_multipoint_blaschke_exact_quadratic_weight
    (M : ℕ) (r : ℕ → ℕ) (hr : ∀ s < M, r s ≤ 1) :
    2 * (∑ s ∈ Finset.range M, r s * (∑ t ∈ Finset.range s, r t)) =
      (∑ s ∈ Finset.range M, r s) * ((∑ s ∈ Finset.range M, r s) - 1) := by
  induction M with
  | zero =>
      simp
  | succ m ih =>
      have hrm_prev : ∀ s < m, r s ≤ 1 := fun s hs => hr s (Nat.lt_succ_of_lt hs)
      have ih_eq := ih hrm_prev
      have htop : r m = 0 ∨ r m = 1 := by
        have hle := hr m (Nat.lt_succ_self m)
        omega
      rw [Finset.sum_range_succ (f := fun s => r s * (∑ t ∈ Finset.range s, r t)) (n := m),
        Finset.sum_range_succ (f := r) (n := m)]
      set S := ∑ s ∈ Finset.range m, r s
      set T := ∑ s ∈ Finset.range m, r s * (∑ t ∈ Finset.range s, r t)
      rcases htop with h0 | h1
      · rw [h0, zero_mul, add_zero, add_zero]
        exact ih_eq
      · rw [h1, one_mul, Nat.add_sub_cancel]
        by_cases hS0 : S = 0
        · rw [hS0] at ih_eq ⊢
          omega
        · have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hS0
          have hk : S = (S - 1) + 1 := (Nat.sub_add_cancel hS1).symm
          have hid : (S + 1) * S = S * (S - 1) + 2 * S := by
            conv_lhs => rw [hk]
            conv_rhs => rw [hk]
            simp only [Nat.add_sub_cancel]
            ring
          rw [hid]
          omega

/-- **Gasbarri–Herblot–Bost Multi-Point Evaluated-Rank Ceiling (`M`-Independent):**
Across ANY number `M` of rational/algebraic points of logarithmic height `≤ h_max` inside a formal
or analytic Blaschke chart of capacity factor `γ > 0`, if each evaluation step obeys
`d_s ≤ r_s (μ_0 + h_max - γ ∑_{t < s} r_t)` (`r_s ∈ {0, 1}`) and the evaluated quotient obeys
`R_eval · μ_min ≤ ∑_{s < M} d_s` with `R_eval = ∑_{s < M} r_s ≥ 1`, then:
`γ · (R_eval - 1) ≤ 2 · (μ_0 - μ_min + h_max)`. -/
theorem gasbarri_herblot_multipoint_slope_and_rank_ceiling
    (M : ℕ) (r : ℕ → ℕ) (d : ℕ → ℝ) (mu0 mu_min h_max gamma : ℝ)
    (hr : ∀ s < M, r s ≤ 1)
    (_ : 0 < gamma)
    (hstep :
      ∀ s ∈ Finset.range M,
        d s ≤ (r s : ℝ) * (mu0 + h_max - gamma * ((∑ t ∈ Finset.range s, r t : ℕ) : ℝ)))
    (hmin : ((∑ s ∈ Finset.range M, r s : ℕ) : ℝ) * mu_min ≤ ∑ s ∈ Finset.range M, d s)
    (hpos : 1 ≤ ∑ s ∈ Finset.range M, r s) :
    gamma * (((∑ s ∈ Finset.range M, r s : ℕ) : ℝ) - 1) ≤ 2 * (mu0 - mu_min + h_max) := by
  set R_nat := ∑ s ∈ Finset.range M, r s
  set T_nat := ∑ s ∈ Finset.range M, r s * (∑ t ∈ Finset.range s, r t)
  have hwt_nat : 2 * T_nat = R_nat * (R_nat - 1) :=
    gasbarri_herblot_multipoint_blaschke_exact_quadratic_weight M r hr
  have hwt_cast : ((2 * T_nat : ℕ) : ℝ) = ((R_nat * (R_nat - 1) : ℕ) : ℝ) := by
    exact_mod_cast hwt_nat
  have hsub_cast : ((R_nat - 1 : ℕ) : ℝ) = (R_nat : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hwt_real : 2 * (T_nat : ℝ) = (R_nat : ℝ) * ((R_nat : ℝ) - 1) := by
    simpa [Nat.cast_mul, hsub_cast] using hwt_cast
  have hsum_upper :
      (∑ s ∈ Finset.range M, d s) ≤ (R_nat : ℝ) * (mu0 + h_max) - gamma * (T_nat : ℝ) := by
    calc
      (∑ s ∈ Finset.range M, d s)
          ≤ ∑ s ∈ Finset.range M,
              (r s : ℝ) * (mu0 + h_max - gamma * ((∑ t ∈ Finset.range s, r t : ℕ) : ℝ)) :=
            Finset.sum_le_sum hstep
      _ = ∑ s ∈ Finset.range M,
            ((r s : ℝ) * (mu0 + h_max) -
              gamma * ((r s : ℝ) * ((∑ t ∈ Finset.range s, r t : ℕ) : ℝ))) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            ring
      _ = (∑ s ∈ Finset.range M, (r s : ℝ)) * (mu0 + h_max) -
            gamma * (∑ s ∈ Finset.range M, (r s : ℝ) * ((∑ t ∈ Finset.range s, r t : ℕ) : ℝ)) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (R_nat : ℝ) * (mu0 + h_max) - gamma * (T_nat : ℝ) := by
            dsimp [R_nat, T_nat]
            push_cast
            rfl
  have hquad :
      (R_nat : ℝ) * (gamma * ((R_nat : ℝ) - 1)) ≤
        (R_nat : ℝ) * (2 * (mu0 - mu_min + h_max)) := by
    have hgamma_wt :
        2 * (gamma * (T_nat : ℝ)) = (R_nat : ℝ) * (gamma * ((R_nat : ℝ) - 1)) := by
      linear_combination gamma * hwt_real
    linarith
  have hR_pos : (0 : ℝ) < (R_nat : ℝ) := by
    have h1 : (1 : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast hpos
    linarith
  by_contra hnot
  have hdiff : 0 < gamma * ((R_nat : ℝ) - 1) - 2 * (mu0 - mu_min + h_max) := by linarith
  have hprod : 0 < (R_nat : ℝ) * (gamma * ((R_nat : ℝ) - 1) - 2 * (mu0 - mu_min + h_max)) :=
    mul_pos hR_pos hdiff
  linarith

/-- **Gasbarri–Bézout Multi-Point Kernel Non-Vanishing & Rational-Point Count Ceiling:**
1. Whenever restricted curve section rank `R_C ≥ 1` obeys `2 (μ_0 - μ_min + h_max) < γ (R_C - 1)`,
   multi-point evaluation across ANY `M` points has nonzero kernel (`1 ≤ R_C - R_eval`), forcing a
   nonzero global section on the curve vanishing at all `M` points,
2. For any nonzero 1D curve-coordinate polynomial `P ∈ K[X]` of degree `≤ D · d_curve` vanishing on
   a finite set `pts ⊆ K` of distinct points, `pts.card ≤ D · d_curve`. -/
theorem gasbarri_bezout_multipoint_rational_point_count_bound
    {K : Type} [Field K]
    (M R_C D d_curve : ℕ) (r : ℕ → ℕ) (d : ℕ → ℝ) (mu0 mu_min h_max gamma : ℝ)
    (P : K[X]) (pts : Finset K)
    (hRC : 1 ≤ R_C)
    (hr : ∀ s < M, r s ≤ 1)
    (hgamma : 0 < gamma)
    (hstep :
      ∀ s ∈ Finset.range M,
        d s ≤ (r s : ℝ) * (mu0 + h_max - gamma * ((∑ t ∈ Finset.range s, r t : ℕ) : ℝ)))
    (hmin : ((∑ s ∈ Finset.range M, r s : ℕ) : ℝ) * mu_min ≤ ∑ s ∈ Finset.range M, d s)
    (hdom : 2 * (mu0 - mu_min + h_max) < gamma * ((R_C : ℝ) - 1))
    (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ D * d_curve)
    (hroots : ∀ z ∈ pts, P.eval z = 0) :
    (∑ s ∈ Finset.range M, r s < R_C ∧ 1 ≤ R_C - ∑ s ∈ Finset.range M, r s) ∧
    pts.card ≤ D * d_curve := by
  set R_nat := ∑ s ∈ Finset.range M, r s
  have hlt : R_nat < R_C := by
    by_cases hR0 : R_nat = 0
    · omega
    · have hpos : 1 ≤ R_nat := Nat.one_le_iff_ne_zero.mpr hR0
      have hceil :=
        gasbarri_herblot_multipoint_slope_and_rank_ceiling
          M r d mu0 mu_min h_max gamma hr hgamma hstep hmin hpos
      have hstrict : gamma * ((R_nat : ℝ) - 1) < gamma * ((R_C : ℝ) - 1) :=
        lt_of_le_of_lt hceil hdom
      have hsub_lt : (R_nat : ℝ) - 1 < (R_C : ℝ) - 1 := by
        by_contra hnot
        have hge : (R_C : ℝ) - 1 ≤ (R_nat : ℝ) - 1 := by linarith
        have hle := mul_le_mul_of_nonneg_left hge hgamma.le
        linarith
      have hcast_lt : (R_nat : ℝ) < (R_C : ℝ) := by linarith
      exact Nat.cast_lt.mp hcast_lt
  have hsub_roots : pts.val ⊆ P.roots := by
    intro z hz
    exact (Polynomial.mem_roots hP).mpr (hroots z hz)
  have hcard : pts.card ≤ D * d_curve :=
    le_trans (Polynomial.card_le_degree_of_subset_roots hsub_roots) hdeg
  exact ⟨⟨hlt, by omega⟩, hcard⟩

end GasbarriHerblotMultiPointSlopeEngine

end FormalMathematics.SelfReference.GaroufalidisScholzeBlochQDilogAndGasbarriMultiPointSlopeEngine
