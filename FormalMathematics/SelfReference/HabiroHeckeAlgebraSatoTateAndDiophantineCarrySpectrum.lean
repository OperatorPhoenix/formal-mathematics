import Mathlib
import FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine

/-!
# Full Commutative Self-Adjoint Habiro–Hecke Algebra, Universal Divisor Ramanujan Bound, Exact Sato–Tate Catalan Spectral Moments & Orthogonal `abc` Carry-Bit Coupling

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms, ZERO tautological placeholder fields!)
Layer 8A positive engine room atop `PeterssonHabiroRamanujanAndBostSlopeEngine.lean`:

1. **Section 1 — Full Commutative Self-Adjoint Habiro–Hecke Algebra `{T_n^{(k)}}_{n ≥ 1}` on `ℤ[q]`:**
   - `qHecke k n f := ∑ d ∈ n.divisors, ((d ^ (k - 1) : ℕ) : ℤ) • qFrob d (qVerschiebung (n / d) f)`.
   - `qHecke_coeff`: exact symmetric divisor coefficient formula
     `(T_n^{(k)} f).coeff m = ∑ d ∈ (Nat.gcd n m).divisors, (d : ℤ)^(k - 1) * f.coeff (n * m / d²)`.
   - `qHecke_one`, `qHecke_prime` (`T_p^{(k)} = qPrimeHecke k p`), `qHecke_petersson_selfAdjoint`
     (`⟨T_n^{(k)} f, g⟩_k = ⟨f, T_n^{(k)} g⟩_k` for ALL `n ≥ 1`!).
   - `qHecke_mul_coprime` (`T_m^{(k)} ∘ T_n^{(k)} = T_{m n}^{(k)}` for coprime `m, n`),
     `qHecke_prime_pow_chebyshev` (exact Chebyshev of the second kind recursion
     `T_p^{(k)} (T_{p^{r+1}}^{(k)} f) = T_{p^{r+2}}^{(k)} f + p^{k-1} T_{p^r}^{(k)} f`),
     `qHecke_prime_pow_mul`, **`qHecke_mul_full`** (full classical Hecke algebra multiplicativity
     `T_m^{(k)} (T_n^{(k)} f) = ∑_{d ∣ gcd(m, n)} d^{k-1} T_{m n / d²}^{(k)} f` on ALL of `ℤ[q]`!),
     and **`qHecke_comm`** (global commutativity for ALL `m, n ≥ 1`!).

2. **Section 2 — Universal `σ`-Shifted Divisor Operator Bound & Deligne–Ramanujan–Petersson for EVERY `n ≥ 1`:**
   - `qHecke_sigma_operator_bound`: for EVERY `k, n ≥ 1`, `σ : ℝ`, and `f ∈ ℤ[q]`:
     `‖T_n^{(k)} f‖_{k, σ} ≤ (∑_{d ∣ n} d^{(k-1-σ)/2} (n/d)^{(k-1+σ)/2}) ‖f‖_{k, σ}`.
   - `qHecke_ramanujan_divisor_bound` (`σ = 0`): **universal Deligne–Ramanujan–Petersson divisor
     operator bound on `ℋ_k`** for EVERY `n ≥ 1`:
     `‖T_n^{(k)} f‖_k ≤ d(n) · √(n^{k-1}) · ‖f‖_k`!
   - `qHecke_rankin_selberg_bound` (`σ = 1`) and `qHecke_eisenstein_divisor_bound` (`σ = -(k-1)`).

3. **Section 3 — Vacuum Cyclicity, Fourier-Matrix-Element Duality, Eigenform Multiplicativity & Exact Sato–Tate Semicircle Catalan Spectral Moments:**
   - `qHecke_vacuum`: `T_n^{(k)}(q) = n^{k-1} q^n` for EVERY `n ≥ 1`!
   - `qHecke_vacuum_inner_eq_coeff`: `⟨T_n^{(k)} q, f⟩_k = f_n` (every Fourier coefficient is an
     exact Hecke-vacuum matrix element!).
   - `qHecke_vacuum_orthogonal`: `⟨T_m^{(k)} q, T_n^{(k)} q⟩_k = if m = n then n^{k-1} else 0`.
   - `qHecke_eigenform_multiplicative`: every normalized simultaneous eigenform (`f.coeff 1 = 1`,
     `T_n^{(k)} f = λ_n • f`) obeys `λ_n = f_n` and classical Euler-product multiplicativity
     `f_m * f_n = ∑_{d ∣ gcd(m, n)} d^{k-1} f_{m n / d²}`!
   - `ballotCount`, `qPrimeHecke_iter_vacuum_expansion`, `qPrimeHecke_vacuum_odd_moment_eq_zero`,
     **`qPrimeHecke_vacuum_even_moment_eq_catalan`**: proves the exact Ballot/Chebyshev operator
     expansion `(T_p^{(k)})^m(q) = ∑_{j ≤ m} B(m, j) p^{((m - j)/2)(k - 1)} T_{p^j}^{(k)}(q)` and
     deduces the **exact Sato–Tate semicircle spectral moments** at the vacuum `q`:
     `⟨(T_p^{(k)})^{2r + 1} q, q⟩_k = 0` and `⟨(T_p^{(k)})^{2r} q, q⟩_k = catalan r · (p^{k - 1})^r`,
     plus exact multi-prime independence `qPrimeHecke_vacuum_coprime_moment_factor`!

4. **Section 4 — Orthogonal Habiro `abc` Pythagorean Decomposition & Hecke Base-`p` Carry-Bit Coupling:**
   - `qInt_shift_abc_orthogonal`: in `ℋ_1`, the Habiro `abc` lift `q [a]_q + q^{a+1} [b]_q = q [a + b]_q`
     is an exact orthogonal Pythagorean decomposition `⟨q [a]_q, q^{a+1} [b]_q⟩_1 = 0`,
     `‖q [a + b]_q‖_1² = a + b`.
   - `qPrimeHecke_qInt_rayleigh_eq_two_div`: `⟨T_p^{(1)}(q [m]_q), q [m]_q⟩_1 = 2 * (m / p)`.
   - `qPrimeHecke_abc_carry_coupling`: exact coupling between the off-diagonal Hecke matrix element
     of the orthogonal `abc` summands and the exact base-`p` addition carry bit
     `(a + b) / p - a / p - b / p ∈ {0, 1}`!
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.HabiroHeckeAlgebraSatoTateAndDiophantineCarrySpectrum

open scoped BigOperators
open Finset Polynomial
open FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka
open FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice
open FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine

/-! ## Section 1: Full Commutative Self-Adjoint Habiro–Hecke Algebra `{T_n^{(k)}}_{n ≥ 1}` -/

section FullHeckeAlgebra

/-- Full weight-`k` Habiro–Hecke operator `T_n^{(k)} : ℤ[q] → ℤ[q]` for arbitrary `n : ℕ`:
`T_n^{(k)}(f) = ∑_{d ∣ n} d^{k - 1} · φ_d(U_{n / d}(f))`. -/
noncomputable def qHecke (k n : ℕ) (f : ℤ[X]) : ℤ[X] :=
  ∑ d ∈ n.divisors, ((d ^ (k - 1) : ℕ) : ℤ) • qFrob d (qVerschiebung (n / d) f)

theorem qHecke_add (k n : ℕ) (hn : 1 ≤ n) (f g : ℤ[X]) :
    qHecke k n (f + g) = qHecke k n f + qHecke k n g := by
  unfold qHecke
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)
  rw [qVerschiebung_add (n / d) hd_pos f g, map_add, smul_add]

theorem qFrob_smul (m : ℕ) (c : ℤ) (f : ℤ[X]) :
    qFrob m (c • f) = c • qFrob m f := by
  rw [zsmul_eq_mul, map_mul, map_intCast, ← zsmul_eq_mul]

theorem qHecke_smul (k n : ℕ) (hn : 1 ≤ n) (c : ℤ) (f : ℤ[X]) :
    qHecke k n (c • f) = c • qHecke k n f := by
  unfold qHecke
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)
  rw [qVerschiebung_smul (n / d) hd_pos c f, qFrob_smul, smul_comm]

theorem qHecke_zero (k n : ℕ) (hn : 1 ≤ n) : qHecke k n 0 = 0 := by
  have h := qHecke_smul k n hn 0 0
  simpa using h

theorem qHecke_sum {ι : Type*} (k n : ℕ) (hn : 1 ≤ n) (s : Finset ι) (g : ι → ℤ[X]) :
    qHecke k n (∑ i ∈ s, g i) = ∑ i ∈ s, qHecke k n (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qHecke_zero k n hn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, qHecke_add k n hn, ih, Finset.sum_insert ha]

theorem qHecke_one (k : ℕ) (f : ℤ[X]) : qHecke k 1 f = f := by
  unfold qHecke
  simp only [Nat.divisors_one, Finset.sum_singleton, one_pow, Nat.cast_one, one_smul, Nat.div_one]
  ext m
  have h := qFrob_coeff_mul 1 (by omega) (qVerschiebung 1 f) m
  rw [one_mul, qVerschiebung_coeff 1 (by omega), one_mul] at h
  exact h

theorem qHecke_prime (k p : ℕ) (hp : Nat.Prime p) (f : ℤ[X]) :
    qHecke k p f = qPrimeHecke k p f := by
  unfold qHecke qPrimeHecke
  rw [hp.divisors, Finset.sum_pair (by have := hp.one_lt; omega)]
  simp only [one_pow, Nat.cast_one, one_smul, Nat.div_one, Nat.div_self hp.pos]
  have h1 : qFrob 1 (qVerschiebung p f) = qVerschiebung p f := by
    ext m
    have h := qFrob_coeff_mul 1 (by omega) (qVerschiebung p f) m
    simpa using h
  have h2 : qVerschiebung 1 f = f := by
    ext m
    simp [qVerschiebung_coeff 1 (by omega)]
  rw [h1, h2]

/-- **Exact Symmetric Coefficient Formula for `T_n^{(k)}`:**
`(T_n^{(k)} f).coeff m = ∑ d ∈ (Nat.gcd n m).divisors, (d : ℤ)^(k - 1) * f.coeff (n * m / d²)`
for ALL `n ≥ 1`, `m ≥ 1` (and for `m = 0`, `∑ d ∣ n, d^{k - 1} f_0`)! -/
theorem qHecke_coeff (k n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (f : ℤ[X]) :
    (qHecke k n f).coeff m =
      ∑ d ∈ (Nat.gcd n m).divisors, ((d ^ (k - 1) : ℕ) : ℤ) * f.coeff (n * m / d ^ 2) := by
  unfold qHecke
  rw [Polynomial.finsetSum_coeff]
  have hsub : (Nat.gcd n m).divisors ⊆ n.divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨dvd_trans hd.1 (Nat.gcd_dvd_left n m), by omega⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.mem_divisors] at hd
    have hdn : d ∣ n := dvd_trans hd.1 (Nat.gcd_dvd_left n m)
    have hdm : d ∣ m := dvd_trans hd.1 (Nat.gcd_dvd_right n m)
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
    rw [Polynomial.coeff_smul, smul_eq_mul]
    congr 1
    rcases hdm with ⟨r, rfl⟩
    rw [qFrob_coeff_mul d hd_pos, qVerschiebung_coeff (n / d) hnd_pos]
    congr 1
    rcases hdn with ⟨s, rfl⟩
    have hd0 : d ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left s hd_pos]
    have heq : d * s * (d * r) = d ^ 2 * (s * r) := by ring
    rw [heq, Nat.mul_div_cancel_left (s * r) (pow_pos hd_pos 2)]
  · intro d hdn hnot
    rw [Nat.mem_divisors] at hdn
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn.1 (by omega)
    have hnot_m : ¬ (d ∣ m) := by
      intro hdm
      apply hnot
      rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_gcd hdn.1 hdm, (Nat.gcd_pos_of_pos_left m (by omega)).ne'⟩
    rw [Polynomial.coeff_smul, smul_eq_mul,
        qFrob_coeff_eq_zero_of_not_dvd d _ hnot_m, mul_zero]

/-- **Exact Self-Adjointness of EVERY `T_n^{(k)}` on `ℋ_k`:**
`⟨T_n^{(k)} f, g⟩_k = ⟨f, T_n^{(k)} g⟩_k` for ALL `k, n ≥ 1` and ALL `f, g ∈ ℤ[q]`! -/
theorem qHecke_petersson_selfAdjoint (k n : ℕ) (hn : 1 ≤ n) (f g : ℤ[X]) :
    peterssonInner k (qHecke k n f) g = peterssonInner k f (qHecke k n g) := by
  -- Use the divisor decomposition: adjoint of `d^{k-1} φ_d ∘ U_{n/d}` is `(n/d)^{k-1} φ_{n/d} ∘ U_d`!
  have hterm : ∀ d : ℕ, d ∈ n.divisors →
      peterssonInner k (((d ^ (k - 1) : ℕ) : ℤ) • qFrob d (qVerschiebung (n / d) f)) g =
        peterssonInner k f
          ((((n / d) ^ (k - 1) : ℕ) : ℤ) • qFrob (n / d) (qVerschiebung d g)) := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
    rw [peterssonInner_symm, ← qVerschiebung_petersson_adjoint k d hd_pos g (qVerschiebung (n / d) f),
        peterssonInner_symm, qVerschiebung_petersson_adjoint k (n / d) hnd_pos f (qVerschiebung d g)]
  have hlin_left : ∀ (s : Finset ℕ) (h : ℕ → ℤ[X]) (y : ℤ[X]),
      peterssonInner k (∑ d ∈ s, h d) y = ∑ d ∈ s, peterssonInner k (h d) y := by
    intro s h y
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [peterssonInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, peterssonInner_add_left, ih, Finset.sum_insert ha]
  have hlin_right : ∀ (s : Finset ℕ) (h : ℕ → ℤ[X]),
      peterssonInner k f (∑ d ∈ s, h d) = ∑ d ∈ s, peterssonInner k f (h d) := by
    intro s h
    rw [peterssonInner_symm, hlin_left]
    exact Finset.sum_congr rfl fun d _ => peterssonInner_symm k (h d) f
  unfold qHecke
  rw [hlin_left, hlin_right]
  refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
    have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
    have hnd_pos : 0 < n / d₁ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
    have hm : d₁ * (n / d₁) = d₂ * (n / d₁) := by rw [h1, heq, h2]
    exact Nat.eq_of_mul_eq_mul_right hnd_pos hm
  · intro d hd
    refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)
  · intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]
    exact hterm d hd

/-- **Exact Coprime Multiplicativity:** `T_m^{(k)} (T_n^{(k)} f) = T_{m * n}^{(k)} f` whenever
`Nat.Coprime m n`! -/
theorem qHecke_mul_coprime (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (f : ℤ[X]) :
    qHecke k m (qHecke k n f) = qHecke k (m * n) f := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  conv_lhs => arg 3; unfold qHecke
  rw [qHecke_sum k m hm]
  unfold qHecke
  -- Swap sum and distribute each `a ∣ m` over `b ∣ n`
  have hstep : ∀ a ∈ m.divisors,
      ∑ b ∈ n.divisors, ((a ^ (k - 1) : ℕ) : ℤ) •
        qFrob a (qVerschiebung (m / a)
          (((b ^ (k - 1) : ℕ) : ℤ) • qFrob b (qVerschiebung (n / b) f))) =
      ∑ b ∈ n.divisors, (((a * b) ^ (k - 1) : ℕ) : ℤ) •
        qFrob (a * b) (qVerschiebung ((m * n) / (a * b)) f) := by
    intro a ha
    refine Finset.sum_congr rfl fun b hb => ?_
    have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
    have hbn : b ∣ n := Nat.dvd_of_mem_divisors hb
    have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
    have hma_pos : 1 ≤ m / a := Nat.div_pos (Nat.le_of_dvd (by omega) ham) ha_pos
    have hnb_pos : 1 ≤ n / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbn) hb_pos
    have hcop_ab : Nat.Coprime (m / a) b :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ham)).coprime_dvd_right hbn
    rw [qVerschiebung_smul (m / a) hma_pos, qFrob_smul,
        smul_smul, qVerschiebung_qFrob_comm_of_coprime (m / a) b hma_pos hb_pos hcop_ab,
        qFrob_comp, qVerschiebung_comp (m / a) (n / b) hma_pos hnb_pos]
    congr 1
    · push_cast; ring
    · congr 2
      rcases ham with ⟨r, rfl⟩
      rcases hbn with ⟨s, rfl⟩
      rw [Nat.mul_div_cancel_left r ha_pos, Nat.mul_div_cancel_left s hb_pos]
      have hmul : a * r * (b * s) = (a * b) * (r * s) := by ring
      rw [hmul, Nat.mul_div_cancel_left (r * s) (Nat.mul_pos ha_pos hb_pos)]
  -- Rewrite outer sum over `m.divisors ×ˢ n.divisors` and bijection to `(m * n).divisors`
  calc
    ∑ b ∈ n.divisors, ∑ a ∈ m.divisors,
        ((a ^ (k - 1) : ℕ) : ℤ) • qFrob a (qVerschiebung (m / a)
          (((b ^ (k - 1) : ℕ) : ℤ) • qFrob b (qVerschiebung (n / b) f)))
      = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors,
          ((a ^ (k - 1) : ℕ) : ℤ) • qFrob a (qVerschiebung (m / a)
            (((b ^ (k - 1) : ℕ) : ℤ) • qFrob b (qVerschiebung (n / b) f))) := Finset.sum_comm
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors,
          (((a * b) ^ (k - 1) : ℕ) : ℤ) •
            qFrob (a * b) (qVerschiebung ((m * n) / (a * b)) f) :=
        Finset.sum_congr rfl hstep
    _ = ∑ ab ∈ m.divisors ×ˢ n.divisors,
          (((ab.1 * ab.2) ^ (k - 1) : ℕ) : ℤ) •
            qFrob (ab.1 * ab.2) (qVerschiebung ((m * n) / (ab.1 * ab.2)) f) :=
        (Finset.sum_product (s := m.divisors) (t := n.divisors)
          (f := fun ab => (((ab.1 * ab.2) ^ (k - 1) : ℕ) : ℤ) •
            qFrob (ab.1 * ab.2) (qVerschiebung ((m * n) / (ab.1 * ab.2)) f))).symm
    _ = ∑ d ∈ (m * n).divisors,
          ((d ^ (k - 1) : ℕ) : ℤ) • qFrob d (qVerschiebung ((m * n) / d) f) := by
        refine Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro ab hab
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          rw [Nat.mem_divisors] at ha hb ⊢
          exact ⟨mul_dvd_mul ha.1 hb.1, by positivity⟩
        · intro ab₁ h₁ ab₂ h₂ heq
          rcases Finset.mem_product.mp h₁ with ⟨ha₁, hb₁⟩
          rcases Finset.mem_product.mp h₂ with ⟨ha₂, hb₂⟩
          have ha₁m := Nat.dvd_of_mem_divisors ha₁
          have ha₂m := Nat.dvd_of_mem_divisors ha₂
          have hb₁n := Nat.dvd_of_mem_divisors hb₁
          have hb₂n := Nat.dvd_of_mem_divisors hb₂
          have hc₁ : Nat.Coprime ab₁.1 ab₂.2 := (hcop.coprime_dvd_left ha₁m).coprime_dvd_right hb₂n
          have hc₂ : Nat.Coprime ab₂.1 ab₁.2 := (hcop.coprime_dvd_left ha₂m).coprime_dvd_right hb₁n
          have h12 : ab₁.1 ∣ ab₂.1 := hc₁.dvd_of_dvd_mul_right ⟨ab₁.2, heq.symm⟩
          have h21 : ab₂.1 ∣ ab₁.1 := hc₂.dvd_of_dvd_mul_right ⟨ab₂.2, heq⟩
          have ha_eq : ab₁.1 = ab₂.1 := Nat.dvd_antisymm h12 h21
          have ha_pos : 0 < ab₁.1 := Nat.pos_of_mem_divisors ha₁
          have hb_eq : ab₁.2 = ab₂.2 := Nat.eq_of_mul_eq_mul_left ha_pos (by rw [heq, ha_eq])
          exact Prod.ext ha_eq hb_eq
        · intro d hd
          have hdm : d ∣ m * n := Nat.dvd_of_mem_divisors hd
          refine ⟨(Nat.gcd d m, Nat.gcd d n), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [Nat.mem_divisors]; exact ⟨Nat.gcd_dvd_right d m, by omega⟩
          · rw [Nat.mem_divisors]; exact ⟨Nat.gcd_dvd_right d n, by omega⟩
          · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hdm

/-- Explicit range form of `T_{p^r}^{(k)}` for a prime `p`. -/
theorem qHecke_prime_pow_eq_sum (k p r : ℕ) (hp : Nat.Prime p) (f : ℤ[X]) :
    qHecke k (p ^ r) f =
      ∑ j ∈ Finset.range (r + 1),
        (((p ^ j) ^ (k - 1) : ℕ) : ℤ) • qFrob (p ^ j) (qVerschiebung (p ^ (r - j)) f) := by
  unfold qHecke
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hjr hp.pos]

/-- **Exact Chebyshev of the Second Kind Prime-Power Recursion:**
`T_p^{(k)} (T_{p^{r+1}}^{(k)} f) = T_{p^{r+2}}^{(k)} f + p^{k-1} · T_{p^r}^{(k)} f`
for EVERY prime `p`, weight `k ≥ 1`, `r : ℕ`, and `f ∈ ℤ[q]`! -/
theorem qHecke_prime_pow_chebyshev (k p r : ℕ) (hp : Nat.Prime p) (f : ℤ[X]) :
    qPrimeHecke k p (qHecke k (p ^ (r + 1)) f) =
      qHecke k (p ^ (r + 2)) f + ((p ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ r) f := by
  have hp1 : 1 ≤ p := hp.one_le
  have hU_sum : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
      qVerschiebung p (∑ j ∈ s, g j) = ∑ j ∈ s, qVerschiebung p (g j) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty =>
      ext m; simp [qVerschiebung_coeff p hp1]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, qVerschiebung_add p hp1, ih, Finset.sum_insert ha]
  unfold qPrimeHecke
  rw [qHecke_prime_pow_eq_sum k p (r + 1) hp f,
      qHecke_prime_pow_eq_sum k p (r + 2) hp f,
      qHecke_prime_pow_eq_sum k p r hp f,
      hU_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  -- Split the `U_p` sum at `j = 0` vs `j = i + 1`
  rw [Finset.sum_range_succ' _ (r + 1)]
  -- Split the `T_{p^{r+2}}` sum at `j = 0` vs `j = i + 1`
  rw [Finset.sum_range_succ' _ (r + 2)]
  -- Simplify `j = 0` term of `U_p` sum
  have hU0 : qVerschiebung p ((((p ^ 0) ^ (k - 1) : ℕ) : ℤ) •
      qFrob (p ^ 0) (qVerschiebung (p ^ (r + 1 - 0)) f)) =
      (((p ^ 0) ^ (k - 1) : ℕ) : ℤ) • qFrob (p ^ 0) (qVerschiebung (p ^ (r + 2 - 0)) f) := by
    simp only [pow_zero, one_pow, Nat.cast_one, one_smul, Nat.sub_zero]
    have h1 : ∀ g : ℤ[X], qFrob 1 g = g := fun g => by
      ext m; simpa using qFrob_coeff_mul 1 (by omega) g m
    rw [h1, h1, qVerschiebung_comp p (p ^ (r + 1)) hp1 (pow_pos hp.pos _), ← pow_succ']
  -- Simplify `j = i + 1` terms of `U_p` sum = `p^{k-1} • T_{p^r}`
  have hU_tail : ∑ i ∈ Finset.range (r + 1),
      qVerschiebung p ((((p ^ (i + 1)) ^ (k - 1) : ℕ) : ℤ) •
        qFrob (p ^ (i + 1)) (qVerschiebung (p ^ (r + 1 - (i + 1))) f)) =
      ∑ i ∈ Finset.range (r + 1),
        ((p ^ (k - 1) : ℕ) : ℤ) • ((((p ^ i) ^ (k - 1) : ℕ) : ℤ) •
          qFrob (p ^ i) (qVerschiebung (p ^ (r - i)) f)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [qVerschiebung_smul p hp1, pow_succ', ← qFrob_comp, qVerschiebung_qFrob_id p hp1,
        smul_smul, Nat.add_sub_add_right]
    congr 1
    push_cast; ring
  -- Simplify `p^{k-1} • φ_p` sum = tail of `T_{p^{r+2}}`
  have hV_sum : ∑ j ∈ Finset.range (r + 2),
      ((p ^ (k - 1) : ℕ) : ℤ) •
        qFrob p ((((p ^ j) ^ (k - 1) : ℕ) : ℤ) • qFrob (p ^ j) (qVerschiebung (p ^ (r + 1 - j)) f)) =
      ∑ j ∈ Finset.range (r + 2),
        (((p ^ (j + 1)) ^ (k - 1) : ℕ) : ℤ) •
          qFrob (p ^ (j + 1)) (qVerschiebung (p ^ (r + 2 - (j + 1))) f) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qFrob_smul, smul_smul, qFrob_comp, ← pow_succ', show r + 2 - (j + 1) = r + 1 - j by omega]
    congr 1
    push_cast; ring
  rw [hU0, hU_tail, hV_sum]
  abel

/-- Prime-power Hecke multiplication law:
`T_{p^a}^{(k)} (T_{p^b}^{(k)} f) = ∑ i ∈ range (min a b + 1), p^{i(k-1)} • T_{p^{a+b-2i}}^{(k)} f`. -/
theorem qHecke_prime_pow_mul (k p : ℕ) (hp : Nat.Prime p) (a : ℕ) :
    ∀ (b : ℕ) (f : ℤ[X]),
      qHecke k (p ^ a) (qHecke k (p ^ b) f) =
        ∑ i ∈ Finset.range (min a b + 1),
          (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a + b - 2 * i)) f := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b f
    match a with
    | 0 =>
      simp [qHecke_one]
    | 1 =>
      match b with
      | 0 =>
        simp [qHecke_one]
      | b' + 1 =>
        rw [pow_one, qHecke_prime k p hp, qHecke_prime_pow_chebyshev k p b' hp f]
        have hmin : min 1 (b' + 1) = 1 := by omega
        rw [hmin, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, one_pow, Nat.cast_one, one_smul, pow_one, mul_zero, Nat.sub_zero,
          mul_one]
        congr 2
        · ring_nf
        · congr 2; omega
    | a' + 2 =>
      -- Use `T_{p^{a'+2}} = T_p ∘ T_{p^{a'+1}} - p^{k-1} T_{p^{a'}}`
      have hrec : ∀ g : ℤ[X],
          qHecke k (p ^ (a' + 2)) g =
            qPrimeHecke k p (qHecke k (p ^ (a' + 1)) g) -
              ((p ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ a') g := by
        intro g
        have h := qHecke_prime_pow_chebyshev k p a' hp g
        exact eq_sub_of_add_eq h.symm
      rw [hrec (qHecke k (p ^ b) f),
          ih (a' + 1) (by omega) b f,
          ih a' (by omega) b f]
      have hTp_sum : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
          qPrimeHecke k p (∑ i ∈ s, g i) = ∑ i ∈ s, qPrimeHecke k p (g i) := by
        intro s g
        rw [← qHecke_prime k p hp, qHecke_sum k p hp.one_le]
        exact Finset.sum_congr rfl fun i _ => qHecke_prime k p hp (g i)
      have hTp_smul : ∀ (c : ℤ) (g : ℤ[X]),
          qPrimeHecke k p (c • g) = c • qPrimeHecke k p g := by
        intro c g
        rw [← qHecke_prime k p hp, qHecke_smul k p hp.one_le, qHecke_prime k p hp]
      rw [hTp_sum]
      simp_rw [hTp_smul]
      -- Case split on `b = 0` vs `b = b' + 1`
      match b with
      | 0 =>
        have h := qHecke_prime_pow_chebyshev k p a' hp f
        have h0 : min (a' + 1) 0 = 0 := by omega
        have h1 : min a' 0 = 0 := by omega
        have h2 : min (a' + 2) 0 = 0 := by omega
        rw [h0, h1, h2]
        simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_pow, Nat.cast_one, one_smul,
          mul_zero, Nat.sub_zero, Nat.add_zero]
        exact (eq_sub_of_add_eq h.symm).symm
      | b' + 1 =>
        -- Compare coefficient by coefficient using `b ≥ 1`:
        -- Every term `i ≤ min(a'+1, b'+1)` has `a'+1 + b'+1 - 2i = (a'+b'+2-2i)`:
        -- If `2i < a'+b'+2` (always true when `i ≤ min(a'+1, b'+1)` except `a'=b' ∧ i=a'+1`!)
        by_cases hle : a' + 1 ≤ b'
        · -- Here `min(a'+2, b'+1) = a'+2`, `min(a'+1, b'+1) = a'+1`, `min(a', b'+1) = a'`
          have hm1 : min (a' + 1) (b' + 1) = a' + 1 := by omega
          have hm0 : min a' (b' + 1) = a' := by omega
          have hm2 : min (a' + 2) (b' + 1) = a' + 2 := by omega
          rw [hm1, hm0, hm2]
          have hexp : ∀ i ∈ Finset.range (a' + 2),
              qPrimeHecke k p (qHecke k (p ^ (a' + 1 + (b' + 1) - 2 * i)) f) =
                qHecke k (p ^ (a' + 2 + (b' + 1) - 2 * i)) f +
                  ((p ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * i)) f := by
            intro i hi
            have hi' : i ≤ a' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hge : 1 ≤ a' + 1 + (b' + 1) - 2 * i := by omega
            have h1 : a' + 1 + (b' + 1) - 2 * i = (a' + (b' + 1) - 2 * i) + 1 := by omega
            have h2 : a' + 2 + (b' + 1) - 2 * i = (a' + (b' + 1) - 2 * i) + 2 := by omega
            rw [h1, h2]
            exact qHecke_prime_pow_chebyshev k p (a' + (b' + 1) - 2 * i) hp f
          have hsum_split :
              ∑ i ∈ Finset.range (a' + 2),
                (((p ^ i) ^ (k - 1) : ℕ) : ℤ) •
                  qPrimeHecke k p (qHecke k (p ^ (a' + 1 + (b' + 1) - 2 * i)) f) =
              (∑ i ∈ Finset.range (a' + 2),
                (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + 2 + (b' + 1) - 2 * i)) f) +
              (∑ i ∈ Finset.range (a' + 2),
                (((p ^ (i + 1)) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * i)) f) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hexp i hi, smul_add, smul_smul]
            congr 2; push_cast; ring
          have hsplit2 :
              ∑ i ∈ Finset.range (a' + 2),
                (((p ^ (i + 1)) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * i)) f =
              (∑ i ∈ Finset.range (a' + 1),
                (((p ^ (i + 1)) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * i)) f) +
              (((p ^ (a' + 2)) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * (a' + 1))) f :=
            Finset.sum_range_succ _ (a' + 1)
          have hsplitR :
              ∑ i ∈ Finset.range (a' + 3),
                (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + 2 + (b' + 1) - 2 * i)) f =
              (∑ i ∈ Finset.range (a' + 2),
                (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + 2 + (b' + 1) - 2 * i)) f) +
              (((p ^ (a' + 2)) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + 2 + (b' + 1) - 2 * (a' + 2))) f :=
            Finset.sum_range_succ _ (a' + 2)
          have hshift :
              ∑ i ∈ Finset.range (a' + 1),
                (((p ^ (i + 1)) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * i)) f =
              ((p ^ (k - 1) : ℕ) : ℤ) •
                ∑ i ∈ Finset.range (a' + 1),
                  (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * i)) f := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul]; congr 1; push_cast; ring
          have hlast : a' + (b' + 1) - 2 * (a' + 1) = a' + 2 + (b' + 1) - 2 * (a' + 2) := by omega
          rw [hsum_split, hsplit2, hsplitR, hshift, hlast]
          abel
        · -- Here `b' ≤ a'`, so `min(a'+2, b'+1) = min(a'+1, b'+1) = b'+1`!
          have hm1 : min (a' + 1) (b' + 1) = b' + 1 := by omega
          have hm2 : min (a' + 2) (b' + 1) = b' + 1 := by omega
          rw [hm1, hm2]
          by_cases hstrict : b' + 1 ≤ a'
          · -- `b' + 1 ≤ a'`: `min(a', b'+1) = b'+1`, and EVERY `i ≤ b'+1` has `a' + 1 + b' + 1 - 2i ≥ 1`
            have hm0 : min a' (b' + 1) = b' + 1 := by omega
            rw [hm0]
            have hexp : ∀ i ∈ Finset.range (b' + 2),
                qPrimeHecke k p (qHecke k (p ^ (a' + 1 + (b' + 1) - 2 * i)) f) =
                  qHecke k (p ^ (a' + 2 + (b' + 1) - 2 * i)) f +
                    ((p ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * i)) f := by
              intro i hi
              have hi' : i ≤ b' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 : a' + 1 + (b' + 1) - 2 * i = (a' + (b' + 1) - 2 * i) + 1 := by omega
              have h2 : a' + 2 + (b' + 1) - 2 * i = (a' + (b' + 1) - 2 * i) + 2 := by omega
              rw [h1, h2]
              exact qHecke_prime_pow_chebyshev k p (a' + (b' + 1) - 2 * i) hp f
            have hsum_split :
                ∑ i ∈ Finset.range (b' + 2),
                  (((p ^ i) ^ (k - 1) : ℕ) : ℤ) •
                    qPrimeHecke k p (qHecke k (p ^ (a' + 1 + (b' + 1) - 2 * i)) f) =
                (∑ i ∈ Finset.range (b' + 2),
                  (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + 2 + (b' + 1) - 2 * i)) f) +
                ((p ^ (k - 1) : ℕ) : ℤ) •
                  (∑ i ∈ Finset.range (b' + 2),
                    (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (b' + 1) - 2 * i)) f) := by
              rw [Finset.smul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hexp i hi, smul_add, smul_comm]
            rw [hsum_split]
            abel
          · -- Exact diagonal boundary `b' = a'`!
            have hba : b' = a' := by omega
            rw [hba]
            have hm0 : min a' (a' + 1) = a' := by omega
            rw [hm0, Finset.sum_range_succ _ (a' + 1), Finset.sum_range_succ _ (a' + 1)]
            have hexp : ∀ i ∈ Finset.range (a' + 1),
                qPrimeHecke k p (qHecke k (p ^ (a' + 1 + (a' + 1) - 2 * i)) f) =
                  qHecke k (p ^ (a' + 2 + (a' + 1) - 2 * i)) f +
                    ((p ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (a' + 1) - 2 * i)) f := by
              intro i hi
              have hi' : i ≤ a' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 : a' + 1 + (a' + 1) - 2 * i = (a' + (a' + 1) - 2 * i) + 1 := by omega
              have h2 : a' + 2 + (a' + 1) - 2 * i = (a' + (a' + 1) - 2 * i) + 2 := by omega
              rw [h1, h2]
              exact qHecke_prime_pow_chebyshev k p (a' + (a' + 1) - 2 * i) hp f
            have hsum_split :
                ∑ i ∈ Finset.range (a' + 1),
                  (((p ^ i) ^ (k - 1) : ℕ) : ℤ) •
                    qPrimeHecke k p (qHecke k (p ^ (a' + 1 + (a' + 1) - 2 * i)) f) =
                (∑ i ∈ Finset.range (a' + 1),
                  (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + 2 + (a' + 1) - 2 * i)) f) +
                ((p ^ (k - 1) : ℕ) : ℤ) •
                  (∑ i ∈ Finset.range (a' + 1),
                    (((p ^ i) ^ (k - 1) : ℕ) : ℤ) • qHecke k (p ^ (a' + (a' + 1) - 2 * i)) f) := by
              rw [Finset.smul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hexp i hi, smul_add, smul_comm]
            have htop :
                qPrimeHecke k p (qHecke k (p ^ (a' + 1 + (a' + 1) - 2 * (a' + 1))) f) =
                  qHecke k (p ^ (a' + 2 + (a' + 1) - 2 * (a' + 1))) f := by
              have h0 : a' + 1 + (a' + 1) - 2 * (a' + 1) = 0 := by omega
              have h1 : a' + 2 + (a' + 1) - 2 * (a' + 1) = 1 := by omega
              rw [h0, h1, pow_zero, pow_one, qHecke_one, qHecke_prime k p hp]
            rw [hsum_split, htop]
            abel

/-- **Full Classical Hecke Algebra Multiplicativity on ALL of `ℤ[q]`:**
`T_m^{(k)} (T_n^{(k)} f) = ∑_{d ∣ gcd(m, n)} d^{k - 1} · T_{m n / d²}^{(k)} f`
for EVERY weight `k ≥ 1`, EVERY `m, n ≥ 1`, and EVERY `f ∈ ℤ[q]`! -/
theorem qHecke_mul_full (k m : ℕ) (hm : 1 ≤ m) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (f : ℤ[X]),
      qHecke k m (qHecke k n f) =
        ∑ d ∈ (Nat.gcd m n).divisors,
          ((d ^ (k - 1) : ℕ) : ℤ) • qHecke k (m * n / d ^ 2) f := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    intro n _hn f
    simp [qHecke_one]
  | prime_pow p a hp ha =>
    intro n hn f
    -- Factor `n = p^b * r` with `p ∤ r`
    set b := n.factorization p
    set r := n / p ^ b
    have hpb_dvd : p ^ b ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ b * r := (Nat.mul_div_cancel' hpb_dvd).symm
    have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hpb_dvd) (pow_pos hp.pos b)
    have hcop_pr : Nat.Coprime p r := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      exact Nat.not_dvd_ordCompl hp (by omega)
    have hcop_pa_r : Nat.Coprime (p ^ a) r := hcop_pr.pow_left a
    have hcop_pb_r : Nat.Coprime (p ^ b) r := hcop_pr.pow_left b
    have hgcd : Nat.gcd (p ^ a) n = p ^ min a b := by
      rw [hn_eq]
      have hcancel : Nat.gcd (p ^ a) (p ^ b * r) = Nat.gcd (p ^ a) (p ^ b) := by
        refine Nat.dvd_antisymm ?_ ?_
        · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((hcop_pa_r.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right
              (Nat.gcd_dvd_right _ _))
        · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) r)
      rw [hcancel]
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, Nat.gcd_eq_left (Nat.pow_dvd_pow p hab)]
      · rw [min_eq_right hba, Nat.gcd_eq_right (Nat.pow_dvd_pow p hba)]
    rw [hgcd, Nat.divisors_prime_pow hp, Finset.sum_map]
    conv_lhs => rw [hn_eq, ← qHecke_mul_coprime k (p ^ b) r (pow_pos hp.pos b) hr_pos hcop_pb_r f]
    rw [qHecke_prime_pow_mul k p hp a b (qHecke k r f)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Function.Embedding.coeFn_mk]
    congr 1
    rw [qHecke_mul_coprime k (p ^ (a + b - 2 * i)) r (pow_pos hp.pos _) hr_pos
        (hcop_pr.pow_left _)]
    congr 1
    rw [hn_eq]
    have hmul : p ^ a * (p ^ b * r) = (p ^ i) ^ 2 * (p ^ (a + b - 2 * i) * r) := by
      have hexp : 2 * i + (a + b - 2 * i) = a + b := by omega
      calc
        p ^ a * (p ^ b * r) = p ^ (a + b) * r := by rw [pow_add, mul_assoc]
        _ = p ^ (2 * i + (a + b - 2 * i)) * r := by rw [hexp]
        _ = (p ^ i) ^ 2 * (p ^ (a + b - 2 * i) * r) := by
          rw [pow_add, mul_assoc, ← pow_mul, mul_comm i 2]
    rw [hmul, Nat.mul_div_cancel_left _ (pow_pos (pow_pos hp.pos i) 2)]
  | coprime m₁ m₂ hm₁ hm₂ hcop ih₁ ih₂ =>
    intro n hn f
    rw [← qHecke_mul_coprime k m₁ m₂ (by omega) (by omega) hcop,
        ih₂ (by omega) n hn f,
        qHecke_sum k m₁ (by omega)]
    have hterm : ∀ d₂ ∈ (Nat.gcd m₂ n).divisors,
        qHecke k m₁ (((d₂ ^ (k - 1) : ℕ) : ℤ) • qHecke k (m₂ * n / d₂ ^ 2) f) =
          ∑ d₁ ∈ (Nat.gcd m₁ n).divisors,
            (((d₁ * d₂) ^ (k - 1) : ℕ) : ℤ) •
              qHecke k (m₁ * m₂ * n / (d₁ * d₂) ^ 2) f := by
      intro d₂ hd₂
      have hd₂_gcd : d₂ ∣ Nat.gcd m₂ n := Nat.dvd_of_mem_divisors hd₂
      have hd₂_m₂ : d₂ ∣ m₂ := dvd_trans hd₂_gcd (Nat.gcd_dvd_left m₂ n)
      have hd₂_n : d₂ ∣ n := dvd_trans hd₂_gcd (Nat.gcd_dvd_right m₂ n)
      have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
      have hsq_dvd : d₂ ^ 2 ∣ m₂ * n := by
        rw [sq]; exact mul_dvd_mul hd₂_m₂ hd₂_n
      have hq_pos : 1 ≤ m₂ * n / d₂ ^ 2 :=
        Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (by omega) hn) hsq_dvd) (pow_pos hd₂_pos 2)
      have hgcd_eq : Nat.gcd m₁ (m₂ * n / d₂ ^ 2) = Nat.gcd m₁ n := by
        have hcop_m1_d2 : Nat.Coprime m₁ d₂ := hcop.coprime_dvd_right hd₂_m₂
        have hcop_m1_q : Nat.Coprime m₁ (m₂ / d₂) :=
          hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hd₂_m₂)
        have hq_eq : m₂ * n / d₂ ^ 2 = (m₂ / d₂) * (n / d₂) := by
          rcases hd₂_m₂ with ⟨r, rfl⟩
          rcases hd₂_n with ⟨s, rfl⟩
          rw [Nat.mul_div_cancel_left r hd₂_pos, Nat.mul_div_cancel_left s hd₂_pos]
          have hmul : d₂ * r * (d₂ * s) = d₂ ^ 2 * (r * s) := by ring
          rw [hmul, Nat.mul_div_cancel_left (r * s) (pow_pos hd₂_pos 2)]
        have hcancel_l : ∀ x y : ℕ, Nat.Coprime m₁ x → Nat.gcd m₁ (x * y) = Nat.gcd m₁ y := by
          intro x y hcx
          refine Nat.dvd_antisymm ?_ ?_
          · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
              ((hcx.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left
                (Nat.gcd_dvd_right _ _))
          · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) x)
        rw [hq_eq, hcancel_l (m₂ / d₂) (n / d₂) hcop_m1_q]
        have hn_fac : n = d₂ * (n / d₂) := (Nat.mul_div_cancel' hd₂_n).symm
        conv_rhs => rw [hn_fac]
        exact (hcancel_l d₂ (n / d₂) hcop_m1_d2).symm
      rw [qHecke_smul k m₁ (by omega), ih₁ (by omega) _ hq_pos f, hgcd_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
      have hd₁_gcd : d₁ ∣ Nat.gcd m₁ n := Nat.dvd_of_mem_divisors hd₁
      have hd₁_m₁ : d₁ ∣ m₁ := dvd_trans hd₁_gcd (Nat.gcd_dvd_left m₁ n)
      have hd₁_n : d₁ ∣ n := dvd_trans hd₁_gcd (Nat.gcd_dvd_right m₁ n)
      rw [smul_smul]
      congr 1
      · push_cast; ring
      · congr 1
        have hnum : m₁ * (m₂ * n / d₂ ^ 2) / d₁ ^ 2 = m₁ * m₂ * n / (d₁ * d₂) ^ 2 := by
          rw [← Nat.mul_div_assoc m₁ hsq_dvd, Nat.div_div_eq_div_mul]
          congr 1
          · ring
          · ring
        exact hnum
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_product']
    have hcop_gcd : Nat.Coprime (Nat.gcd m₁ n) (Nat.gcd m₂ n) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_left m₁ n)).coprime_dvd_right (Nat.gcd_dvd_left m₂ n)
    have hgcd_mul : Nat.gcd (m₁ * m₂) n = Nat.gcd m₁ n * Nat.gcd m₂ n := by
      refine Nat.dvd_antisymm ?_ ?_
      · set g := Nat.gcd (m₁ * m₂) n
        have hg_eq : Nat.gcd g m₁ * Nat.gcd g m₂ = g :=
          (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr (Nat.gcd_dvd_left (m₁ * m₂) n)
        rw [← hg_eq]
        exact mul_dvd_mul
          (Nat.dvd_gcd (Nat.gcd_dvd_right g m₁) (dvd_trans (Nat.gcd_dvd_left g m₁) (Nat.gcd_dvd_right _ _)))
          (Nat.dvd_gcd (Nat.gcd_dvd_right g m₂) (dvd_trans (Nat.gcd_dvd_left g m₂) (Nat.gcd_dvd_right _ _)))
      · exact Nat.dvd_gcd
          (mul_dvd_mul (Nat.gcd_dvd_left m₁ n) (Nat.gcd_dvd_left m₂ n))
          (hcop_gcd.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right m₁ n) (Nat.gcd_dvd_right m₂ n))
    rw [hgcd_mul]
    refine Finset.sum_bij (fun p _ => p.2 * p.1) ?_ ?_ ?_ (fun p _ => by simp only [mul_comm p.2 p.1])
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h₂, h₁⟩
      rw [Nat.mem_divisors] at h₁ h₂ ⊢
      exact ⟨mul_dvd_mul h₁.1 h₂.1,
        mul_ne_zero (Nat.gcd_pos_of_pos_left n (by omega)).ne'
                    (Nat.gcd_pos_of_pos_left n (by omega)).ne'⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨h₂₁, h₁₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨h₂₂, h₁₂⟩
      have hd11 := Nat.dvd_of_mem_divisors h₁₁
      have hd12 := Nat.dvd_of_mem_divisors h₁₂
      have hd21 := Nat.dvd_of_mem_divisors h₂₁
      have hd22 := Nat.dvd_of_mem_divisors h₂₂
      have hc1 : Nat.Coprime p₁.2 p₂.1 := (hcop_gcd.coprime_dvd_left hd11).coprime_dvd_right hd22
      have hc2 : Nat.Coprime p₂.2 p₁.1 := (hcop_gcd.coprime_dvd_left hd12).coprime_dvd_right hd21
      have h12 : p₁.2 ∣ p₂.2 := hc1.dvd_of_dvd_mul_right ⟨p₁.1, heq.symm⟩
      have h21 : p₂.2 ∣ p₁.2 := hc2.dvd_of_dvd_mul_right ⟨p₂.1, heq⟩
      have h2_eq : p₁.2 = p₂.2 := Nat.dvd_antisymm h12 h21
      have hpos : 0 < p₁.2 := Nat.pos_of_mem_divisors h₁₁
      have h1_eq : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left hpos (by rw [heq, h2_eq])
      exact Prod.ext h1_eq h2_eq
    · intro d hd
      have hdm : d ∣ Nat.gcd m₁ n * Nat.gcd m₂ n := Nat.dvd_of_mem_divisors hd
      refine ⟨(Nat.gcd d (Nat.gcd m₂ n), Nat.gcd d (Nat.gcd m₁ n)),
        Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Nat.mem_divisors]
        exact ⟨Nat.gcd_dvd_right _ _, (Nat.gcd_pos_of_pos_left n (by omega)).ne'⟩
      · rw [Nat.mem_divisors]
        exact ⟨Nat.gcd_dvd_right _ _, (Nat.gcd_pos_of_pos_left n (by omega)).ne'⟩
      · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop_gcd).mpr hdm

/-- **Global Commutativity of the Full Habiro–Hecke Algebra:**
`T_m^{(k)} (T_n^{(k)} f) = T_n^{(k)} (T_m^{(k)} f)` for ALL `k, m, n ≥ 1` and ALL `f ∈ ℤ[q]`! -/
theorem qHecke_comm (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (f : ℤ[X]) :
    qHecke k m (qHecke k n f) = qHecke k n (qHecke k m f) := by
  rw [qHecke_mul_full k m hm n hn f, qHecke_mul_full k n hn m hm f, Nat.gcd_comm, mul_comm m n]

end FullHeckeAlgebra

/-! ## Section 2: Universal `σ`-Shifted Divisor Bound & Deligne–Ramanujan–Petersson for ALL `n ≥ 1` -/

section UniversalRamanujanDivisorBound

/-- Triangle inequality for finite sums in the `σ`-shifted Petersson norm `√(‖·‖_{k, σ}²)`. -/
theorem sqrt_peterssonNormSqShift_sum_le {ι : Type*} (k : ℕ) (σ : ℝ) (s : Finset ι)
    (g : ι → ℤ[X]) :
    Real.sqrt (peterssonNormSqShift k σ (∑ i ∈ s, g i)) ≤
      ∑ i ∈ s, Real.sqrt (peterssonNormSqShift k σ (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [peterssonNormSqShift]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (sqrt_peterssonNormSqShift_add_le k σ (g a) (∑ i ∈ s, g i))
      (add_le_add le_rfl ih)

/-- Exact bound on a single divisor summand `d^{k-1} φ_d(U_{n/d} f)` in the `σ`-shifted norm:
`‖d^{k-1} φ_d(U_{n/d} f)‖_{k, σ} ≤ d^{(k-1-σ)/2} (n/d)^{(k-1+σ)/2} ‖f‖_{k, σ}`. -/
theorem qHecke_divisor_term_sigma_bound (k n d : ℕ) (hn : 1 ≤ n) (hd : d ∈ n.divisors) (σ : ℝ)
    (f : ℤ[X]) :
    Real.sqrt (peterssonNormSqShift k σ
        (((d ^ (k - 1) : ℕ) : ℤ) • qFrob d (qVerschiebung (n / d) f))) ≤
      (d : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - σ) / 2) *
        ((n / d : ℕ) : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ) / 2) *
        Real.sqrt (peterssonNormSqShift k σ f) := by
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hndR_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := Nat.cast_pos.mpr hnd_pos
  set c : ℤ := ((d ^ (k - 1) : ℕ) : ℤ)
  have hsmul :
      peterssonNormSqShift k σ (c • qFrob d (qVerschiebung (n / d) f)) =
        (c : ℝ) ^ 2 * peterssonNormSqShift k σ (qFrob d (qVerschiebung (n / d) f)) := by
    have hc0 : c ≠ 0 := by
      dsimp only [c]; exact_mod_cast (pow_ne_zero (k - 1) (by omega : d ≠ 0))
    have hsupp : (c • qFrob d (qVerschiebung (n / d) f)).support.erase 0 =
        (qFrob d (qVerschiebung (n / d) f)).support.erase 0 := by
      ext r
      simp [Finset.mem_erase, Polynomial.mem_support_iff, hc0]
    unfold peterssonNormSqShift
    rw [hsupp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_smul, smul_eq_mul, Int.cast_mul]; ring
  have hV_sq :
      peterssonNormSqShift k σ (c • qFrob d (qVerschiebung (n / d) f)) =
        (d : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - σ)) *
          peterssonNormSqShift k σ (qVerschiebung (n / d) f) := by
    rw [hsmul, qFrob_peterssonNormSqShift k d hd_pos σ, ← mul_assoc]
    congr 1
    have hcR : (c : ℝ) ^ 2 = (d : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ)) := by
      dsimp only [c]
      push_cast
      rw [← Real.rpow_natCast (d : ℝ) (k - 1), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hdR_pos.le, mul_comm]
      push_cast; rfl
    rw [hcR, ← Real.rpow_add hdR_pos]
    congr 1; ring
  rw [hV_sq, Real.sqrt_mul (Real.rpow_pos_of_pos hdR_pos _).le,
      Real.sqrt_eq_rpow ((d : ℝ) ^ _), ← Real.rpow_mul hdR_pos.le]
  have h1 : (((k - 1 : ℕ) : ℝ) - σ) * (1 / 2) = (((k - 1 : ℕ) : ℝ) - σ) / 2 := by ring
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hdR_pos _).le
  have hU := Real.sqrt_le_sqrt (qVerschiebung_peterssonNormSqShift_le k (n / d) hnd_pos σ f)
  rw [Real.sqrt_mul (Real.rpow_pos_of_pos hndR_pos _).le,
      Real.sqrt_eq_rpow (((n / d : ℕ) : ℝ) ^ _), ← Real.rpow_mul hndR_pos.le] at hU
  have h2 : (((k - 1 : ℕ) : ℝ) + σ) * (1 / 2) = (((k - 1 : ℕ) : ℝ) + σ) / 2 := by ring
  rwa [h2] at hU

/-- **Universal `σ`-Shifted Divisor Operator Bound for ALL `n ≥ 1`:**
`‖T_n^{(k)} f‖_{k, σ} ≤ (∑_{d ∣ n} d^{(k-1-σ)/2} (n/d)^{(k-1+σ)/2}) · ‖f‖_{k, σ}`! -/
theorem qHecke_sigma_operator_bound (k n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (f : ℤ[X]) :
    Real.sqrt (peterssonNormSqShift k σ (qHecke k n f)) ≤
      (∑ d ∈ n.divisors,
        (d : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - σ) / 2) *
          ((n / d : ℕ) : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ) / 2)) *
        Real.sqrt (peterssonNormSqShift k σ f) := by
  unfold qHecke
  calc
    Real.sqrt (peterssonNormSqShift k σ
        (∑ d ∈ n.divisors, ((d ^ (k - 1) : ℕ) : ℤ) • qFrob d (qVerschiebung (n / d) f)))
      ≤ ∑ d ∈ n.divisors,
          Real.sqrt (peterssonNormSqShift k σ
            (((d ^ (k - 1) : ℕ) : ℤ) • qFrob d (qVerschiebung (n / d) f))) :=
        sqrt_peterssonNormSqShift_sum_le k σ n.divisors _
    _ ≤ ∑ d ∈ n.divisors,
          (d : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - σ) / 2) *
            ((n / d : ℕ) : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ) / 2) *
            Real.sqrt (peterssonNormSqShift k σ f) :=
        Finset.sum_le_sum fun d hd => qHecke_divisor_term_sigma_bound k n d hn hd σ f
    _ = (∑ d ∈ n.divisors,
          (d : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - σ) / 2) *
            ((n / d : ℕ) : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ) / 2)) *
          Real.sqrt (peterssonNormSqShift k σ f) :=
        (Finset.sum_mul ..).symm

/-- **Universal Deligne–Ramanujan–Petersson Divisor Bound on `ℋ_k` (`σ = 0`):**
`‖T_n^{(k)} f‖_k ≤ d(n) · √(n^{k - 1}) · ‖f‖_k` for EVERY `k, n ≥ 1` and EVERY `f ∈ ℤ[q]`! -/
theorem qHecke_ramanujan_divisor_bound (k n : ℕ) (hn : 1 ≤ n) (f : ℤ[X]) :
    Real.sqrt (peterssonNormSq k (qHecke k n f)) ≤
      (n.divisors.card : ℝ) * Real.sqrt ((n : ℝ) ^ (k - 1)) * Real.sqrt (peterssonNormSq k f) := by
  have h0_eq : ∀ g : ℤ[X], peterssonNormSqShift k 0 g = peterssonNormSq k g := by
    intro g
    unfold peterssonNormSqShift peterssonNormSq peterssonInner
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [add_zero, Real.rpow_natCast, sq]
  have hbound := qHecke_sigma_operator_bound k n hn 0 f
  rw [h0_eq, h0_eq] at hbound
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum :
      (∑ d ∈ n.divisors,
        (d : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - 0) / 2) *
          ((n / d : ℕ) : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + 0) / 2)) =
      (n.divisors.card : ℝ) * Real.sqrt ((n : ℝ) ^ (k - 1)) := by
    have hterm : ∀ d ∈ n.divisors,
        (d : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - 0) / 2) *
          ((n / d : ℕ) : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + 0) / 2) =
        Real.sqrt ((n : ℝ) ^ (k - 1)) := by
      intro d hd
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      have hnd_pos : 0 < ((n / d : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (Nat.pos_of_mem_divisors hd))
      rw [sub_zero, add_zero, ← Real.mul_rpow hd_pos.le hnd_pos.le]
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdn
      rw [hmul, Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) (k - 1),
          ← Real.rpow_mul hnR_pos.le]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rwa [hsum] at hbound

end UniversalRamanujanDivisorBound

/-! ## Section 3: Vacuum Cyclicity, Fourier Duality, Eigenforms & Exact Sato–Tate Catalan Moments -/

section VacuumAndSatoTateCatalan

/-- **Exact Vacuum Cyclicity:** `T_n^{(k)}(q) = n^{k - 1} q^n` for EVERY `n ≥ 1`! -/
theorem qHecke_vacuum (k n : ℕ) (hn : 1 ≤ n) :
    qHecke k n (Polynomial.X : ℤ[X]) = Polynomial.monomial n (((n ^ (k - 1) : ℕ) : ℤ)) := by
  ext m
  rw [Polynomial.coeff_monomial]
  by_cases hm : m = 0
  · subst hm
    unfold qHecke
    rw [Polynomial.finsetSum_coeff]
    have h0 : n ≠ 0 := by omega
    simp only [h0, ↓reduceIte]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hnd_pos : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hd_pos
    rw [Polynomial.coeff_smul, smul_eq_mul]
    have h0' : (qFrob d (qVerschiebung (n / d) Polynomial.X)).coeff 0 = 0 := by
      have h := qFrob_coeff_mul d hd_pos (qVerschiebung (n / d) Polynomial.X) 0
      rw [mul_zero] at h
      rw [h, qVerschiebung_coeff (n / d) hnd_pos, mul_zero, Polynomial.coeff_X_zero]
    rw [h0', mul_zero]
  · have hm_pos : 1 ≤ m := by omega
    rw [qHecke_coeff k n m hn hm_pos Polynomial.X]
    by_cases hnm : n = m
    · subst hnm
      rw [if_pos rfl, Nat.gcd_self]
      rw [Finset.sum_eq_single n]
      · have h1 : n * n / n ^ 2 = 1 := by
          rw [sq]; exact Nat.div_self (Nat.mul_pos hn hn)
        rw [h1, Polynomial.coeff_X_one, mul_one]
      · intro d hd hdn
        have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hdn
        have hgt : 1 < n * n / d ^ 2 := by
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have h2 : d ^ 2 * 2 ≤ n * n := by
            rcases Nat.dvd_of_mem_divisors hd with ⟨t, ht⟩
            have ht2 : 2 ≤ t := by nlinarith
            have heq : n * n = d ^ 2 * (t * t) := by rw [ht]; ring
            rw [heq]
            exact Nat.mul_le_mul_left (d ^ 2) (by nlinarith)
          have h2_le : 2 ≤ n * n / d ^ 2 :=
            (Nat.le_div_iff_mul_le (pow_pos hd_pos 2)).mpr (by linarith)
          omega
        have hne1 : n * n / d ^ 2 ≠ 1 := by omega
        rw [Polynomial.coeff_X, if_neg hne1.symm, mul_zero]
      · intro hnot; exfalso; exact hnot (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
    · rw [if_neg hnm]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdg := Nat.dvd_of_mem_divisors hd
      have hdn : d ∣ n := dvd_trans hdg (Nat.gcd_dvd_left n m)
      have hdm : d ∣ m := dvd_trans hdg (Nat.gcd_dvd_right n m)
      have hne1 : n * m / d ^ 2 ≠ 1 := by
        intro heq
        rcases hdn with ⟨a, rfl⟩
        rcases hdm with ⟨b, rfl⟩
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hcalc : d * a * (d * b) / d ^ 2 = a * b := by
          have h1 : d * a * (d * b) = d ^ 2 * (a * b) := by ring
          rw [h1, Nat.mul_div_cancel_left _ (pow_pos hd_pos 2)]
        rw [hcalc] at heq
        have ha1 : a = 1 := (mul_eq_one.mp heq).1
        have hb1 : b = 1 := (mul_eq_one.mp heq).2
        subst ha1; subst hb1
        exact hnm rfl
      rw [Polynomial.coeff_X, if_neg hne1.symm, mul_zero]

/-- **Exact Fourier-Matrix-Element Duality:** `⟨T_n^{(k)} q, f⟩_k = f.coeff n` for EVERY `n ≥ 1`
and EVERY `f ∈ ℤ[q]`! -/
theorem qHecke_vacuum_inner_eq_coeff (k n : ℕ) (hn : 1 ≤ n) (f : ℤ[X]) :
    peterssonInner k (qHecke k n (Polynomial.X : ℤ[X])) f = (f.coeff n : ℝ) := by
  rw [qHecke_vacuum k n hn]
  unfold peterssonInner
  have hsupp : (Polynomial.monomial n (((n ^ (k - 1) : ℕ) : ℤ))).support.erase 0 = {n} := by
    have hne : (((n ^ (k - 1) : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast (pow_ne_zero (k - 1) (by omega))
    rw [Polynomial.support_monomial n hne, Finset.erase_eq_of_notMem]
    simp; omega
  rw [hsupp, Finset.sum_singleton, Polynomial.coeff_monomial_same]
  have hneR : ((n : ℝ) ^ (k - 1)) ≠ 0 := pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr (by omega))
  push_cast
  field_simp [hneR]

/-- **Exact Orthogonality of Hecke Vacuum States:**
`⟨T_m^{(k)} q, T_n^{(k)} q⟩_k = if m = n then n^{k - 1} else 0`! -/
theorem qHecke_vacuum_orthogonal (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    peterssonInner k (qHecke k m (Polynomial.X : ℤ[X])) (qHecke k n (Polynomial.X : ℤ[X])) =
      if m = n then ((n : ℝ) ^ (k - 1)) else 0 := by
  rw [qHecke_vacuum_inner_eq_coeff k m hm, qHecke_vacuum k n hn, Polynomial.coeff_monomial]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [if_neg hmn, if_neg (Ne.symm hmn)]; simp

/-- **Hecke Eigenform Multiplicativity:** every normalized simultaneous eigenform
(`f.coeff 1 = 1` and `T_n^{(k)} f = λ n • f`) satisfies `λ n = f.coeff n` and the exact
classical Euler-product coefficient relation
`f.coeff m * f.coeff n = ∑ d ∈ (Nat.gcd m n).divisors, d^{k - 1} * f.coeff (m * n / d²)`! -/
theorem qHecke_eigenform_multiplicative (k : ℕ) (f : ℤ[X]) (h1 : f.coeff 1 = 1)
    (lam : ℕ → ℤ) (heig : ∀ n, 1 ≤ n → qHecke k n f = lam n • f) :
    (∀ n, 1 ≤ n → lam n = f.coeff n) ∧
    (∀ m n, 1 ≤ m → 1 ≤ n →
      f.coeff m * f.coeff n =
        ∑ d ∈ (Nat.gcd m n).divisors, ((d ^ (k - 1) : ℕ) : ℤ) * f.coeff (m * n / d ^ 2)) := by
  have hlam : ∀ n, 1 ≤ n → lam n = f.coeff n := by
    intro n hn
    have h := congr_arg (fun g : ℤ[X] => g.coeff 1) (heig n hn)
    rw [Polynomial.coeff_smul, smul_eq_mul, h1, mul_one,
        qHecke_coeff k n 1 hn (by omega) f] at h
    simpa using h.symm
  refine ⟨hlam, fun m n hm hn => ?_⟩
  have h := congr_arg (fun g : ℤ[X] => g.coeff 1) (qHecke_mul_full k m hm n hn f)
  rw [heig n hn, qHecke_smul k m hm, heig m hm, smul_smul,
      Polynomial.coeff_smul, smul_eq_mul, h1, mul_one,
      hlam m hm, hlam n hn] at h
  rw [Polynomial.finsetSum_coeff] at h
  rw [mul_comm, h]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdg := Nat.dvd_of_mem_divisors hd
  have hsq : d ^ 2 ∣ m * n := by
    rw [sq]; exact mul_dvd_mul (dvd_trans hdg (Nat.gcd_dvd_left m n))
      (dvd_trans hdg (Nat.gcd_dvd_right m n))
  have hq : 1 ≤ m * n / d ^ 2 :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm hn) hsq) (pow_pos (Nat.pos_of_mem_divisors hd) 2)
  rw [Polynomial.coeff_smul, smul_eq_mul, heig _ hq, Polynomial.coeff_smul, smul_eq_mul,
      h1, mul_one, hlam _ hq]

/-- Ballot / Dyck path count `B(m, j)`: number of lattice walks from `(0, 0)` to `(m, j)` staying
in `ℤ_{≥ 0}` with steps `±1`. Closed form: `C(m, (m - j)/2) - C(m, (m - j)/2 - 1)` when
`j ≤ m` and `2 ∣ (m - j)`, else `0`. -/
def ballotCount (m j : ℕ) : ℕ :=
  if j ≤ m ∧ (m - j) % 2 = 0 then
    if m = j then 1
    else Nat.choose m ((m - j) / 2) - Nat.choose m ((m - j) / 2 - 1)
  else 0

theorem ballotCount_zero_zero : ballotCount 0 0 = 1 := by simp [ballotCount]

theorem ballotCount_zero_succ (j : ℕ) : ballotCount 0 (j + 1) = 0 := by simp [ballotCount]

theorem ballotCount_gt (m j : ℕ) (h : m < j) : ballotCount m j = 0 := by
  have hnot : ¬ j ≤ m := by omega
  simp [ballotCount, hnot]

theorem ballotCount_odd_parity (m j : ℕ) (h : (m + j) % 2 = 1) : ballotCount m j = 0 := by
  unfold ballotCount
  rw [if_neg]
  omega

theorem ballotCount_succ_zero (m : ℕ) : ballotCount (m + 1) 0 = ballotCount m 1 := by
  unfold ballotCount
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hpar : (m + 1) % 2 = 0
    · have hpar' : (m - 1) % 2 = 0 := by omega
      have hle : 1 ≤ m := by omega
      simp only [Nat.sub_zero, Nat.zero_le, true_and, hpar, ↓reduceIte, Nat.succ_ne_zero, hle, hpar']
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · rw [if_neg hm1]
        have hs : (m + 1) / 2 = (m - 1) / 2 + 1 := by omega
        set s := (m - 1) / 2
        have hs_pos : 1 ≤ s := by omega
        have hm_eq : m = 2 * s + 1 := by omega
        rw [hs, Nat.add_sub_cancel, hm_eq]
        obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        rw [hs']
        have hsub' : s' + 1 - 1 = s' := rfl
        rw [hsub']
        have h1 : Nat.choose (2 * (s' + 1) + 1 + 1) (s' + 1 + 1) =
            Nat.choose (2 * (s' + 1) + 1) (s' + 1) + Nat.choose (2 * (s' + 1) + 1) (s' + 2) :=
          Nat.choose_succ_succ _ _
        have h2 : Nat.choose (2 * (s' + 1) + 1 + 1) (s' + 1) =
            Nat.choose (2 * (s' + 1) + 1) s' + Nat.choose (2 * (s' + 1) + 1) (s' + 1) :=
          Nat.choose_succ_succ _ _
        have hsym : Nat.choose (2 * (s' + 1) + 1) (s' + 2) =
            Nat.choose (2 * (s' + 1) + 1) (s' + 1) := by
          rw [← Nat.choose_symm (by omega : s' + 2 ≤ 2 * (s' + 1) + 1)]
          congr 1; omega
        have hmono : Nat.choose (2 * (s' + 1) + 1) s' ≤ Nat.choose (2 * (s' + 1) + 1) (s' + 1) := by
          have hstep := Nat.choose_succ_right_eq (2 * (s' + 1) + 1) s'
          have hle' : s' + 1 ≤ 2 * (s' + 1) + 1 - s' := by omega
          have hmul' : Nat.choose (2 * (s' + 1) + 1) s' * (s' + 1) ≤
              Nat.choose (2 * (s' + 1) + 1) (s' + 1) * (s' + 1) := by
            rw [hstep]; exact Nat.mul_le_mul_left _ hle'
          exact Nat.le_of_mul_le_mul_right hmul' (by omega)
        rw [h1, h2, hsym]
        omega
    · have hnot : ¬ (m - 1) % 2 = 0 := by omega
      simp [hpar, hnot]

theorem ballotCount_succ_succ (m j : ℕ) :
    ballotCount (m + 1) (j + 1) = ballotCount m j + ballotCount m (j + 2) := by
  unfold ballotCount
  by_cases hpar : (m - j) % 2 = 0
  · by_cases hjm : j ≤ m
    · by_cases heq : m = j
      · subst heq
        have hnot : ¬ (m + 2 ≤ m) := by omega
        simp [hnot]
      · have hle1 : j + 1 ≤ m + 1 := by omega
        have hne1 : m + 1 ≠ j + 1 := by omega
        have hle2 : j + 2 ≤ m := by omega
        have hpar2 : (m - (j + 2)) % 2 = 0 := by omega
        simp only [Nat.add_sub_add_right, hle1, hpar, and_self, ↓reduceIte, hne1, hjm, heq,
          hle2, hpar2]
        set s := (m - j) / 2
        have hs_pos : 1 ≤ s := by omega
        have hm_sub : m - (j + 2) = 2 * (s - 1) := by omega
        have hs2 : (m - (j + 2)) / 2 = s - 1 := by omega
        by_cases hm2 : m = j + 2
        · have hs1 : s = 1 := by omega
          rw [if_pos hm2, hs1]
          simp only [Nat.sub_self, Nat.choose_one_right, Nat.choose_zero_right]
          omega
        · rw [if_neg hm2, hs2]
          have hs_ge2 : 2 ≤ s := by omega
          obtain ⟨t, ht⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
          rw [ht]
          have hP1 := Nat.choose_succ_succ m (t + 1)
          have hP2 := Nat.choose_succ_succ m t
          have hmono : ∀ u : ℕ, 2 * (u + 1) ≤ m + 1 → Nat.choose m u ≤ Nat.choose m (u + 1) := by
            intro u hu
            have hstep := Nat.choose_succ_right_eq m u
            have hle' : u + 1 ≤ m - u := by omega
            have hmul' : Nat.choose m u * (u + 1) ≤ Nat.choose m (u + 1) * (u + 1) := by
              rw [hstep]; exact Nat.mul_le_mul_left _ hle'
            exact Nat.le_of_mul_le_mul_right hmul' (by omega)
          have hmono1 : Nat.choose m (t + 1) ≤ Nat.choose m (t + 2) := hmono (t + 1) (by omega)
          have hmono2 : Nat.choose m t ≤ Nat.choose m (t + 1) := hmono t (by omega)
          have hs1' : t + 2 - 1 = t + 1 := rfl
          have hs2' : t + 1 - 1 = t := rfl
          rw [hs1', hs2', hP1, hP2]
          change Nat.choose m (t + 1) + Nat.choose m (t + 2) -
              (Nat.choose m t + Nat.choose m (t + 1)) =
            (Nat.choose m (t + 2) - Nat.choose m (t + 1)) +
              (Nat.choose m (t + 1) - Nat.choose m t)
          omega
    · have h1 : ¬ (j + 1 ≤ m + 1) := by omega
      have h2 : ¬ (j + 2 ≤ m) := by omega
      simp [h1, hjm, h2]
  · have hnot2 : ¬ (j + 2 ≤ m ∧ (m - (j + 2)) % 2 = 0) := by omega
    simp [Nat.add_sub_add_right, hpar, hnot2]

/-- **Exact Closed-Form Catalan Identification:** `ballotCount (2 * r) 0 = catalan r` for ALL `r`! -/
theorem ballotCount_two_mul_zero_eq_catalan (r : ℕ) : ballotCount (2 * r) 0 = catalan r := by
  cases r with
  | zero => simp [ballotCount]
  | succ s =>
    unfold ballotCount
    have hpar : 2 * (s + 1) % 2 = 0 := by omega
    have hne : 2 * (s + 1) ≠ 0 := by omega
    simp only [Nat.zero_le, Nat.sub_zero, hpar, and_self, ↓reduceIte, hne]
    have hdiv : 2 * (s + 1) / 2 = s + 1 := by omega
    rw [hdiv, Nat.add_sub_cancel]
    have hstep := Nat.choose_succ_right_eq (2 * (s + 1)) s
    have hsub : 2 * (s + 1) - s = s + 2 := by omega
    rw [hsub] at hstep
    have hcat := succ_mul_catalan_eq_centralBinom (s + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at hcat
    have hmul : (s + 2) * (Nat.choose (2 * (s + 1)) (s + 1) - Nat.choose (2 * (s + 1)) s) =
        (s + 2) * catalan (s + 1) := by
      rw [Nat.mul_sub, mul_comm (s + 2) (Nat.choose (2 * (s + 1)) s), ← hstep,
          mul_comm (Nat.choose (2 * (s + 1)) (s + 1)) (s + 1), ← Nat.sub_mul]
      have h1 : s + 2 - (s + 1) = 1 := by omega
      rw [h1, one_mul, ← hcat]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s + 2) hmul

/-- **Exact Ballot–Chebyshev Operator Expansion of `(T_p^{(k)})^m(q)`:**
`(T_p^{(k)})^m(q) = ∑_{j = 0}^m B(m, j) · (p^{k - 1})^{(m - j)/2} · T_{p^j}^{(k)}(q)`
for EVERY prime `p`, weight `k ≥ 1`, and `m : ℕ`! -/
theorem qPrimeHecke_iter_vacuum_expansion (k p : ℕ) (hp : Nat.Prime p) :
    ∀ m : ℕ,
      (qPrimeHecke k p)^[m] (Polynomial.X : ℤ[X]) =
        ∑ j ∈ Finset.range (m + 1),
          ((ballotCount m j * (p ^ (k - 1)) ^ ((m - j) / 2) : ℕ) : ℤ) •
            qHecke k (p ^ j) (Polynomial.X : ℤ[X]) := by
  intro m
  induction m with
  | zero =>
    simp [ballotCount_zero_zero, qHecke_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hTp_sum : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
        qPrimeHecke k p (∑ j ∈ s, g j) = ∑ j ∈ s, qPrimeHecke k p (g j) := by
      intro s g
      rw [← qHecke_prime k p hp, qHecke_sum k p hp.one_le]
      exact Finset.sum_congr rfl fun j _ => qHecke_prime k p hp (g j)
    have hTp_smul : ∀ (c : ℤ) (g : ℤ[X]),
        qPrimeHecke k p (c • g) = c • qPrimeHecke k p g := by
      intro c g
      rw [← qHecke_prime k p hp, qHecke_smul k p hp.one_le, qHecke_prime k p hp]
    rw [hTp_sum]
    simp_rw [hTp_smul]
    -- Split `j = 0` vs `j = i + 1` in the LHS sum over `range (m + 1)`
    rw [Finset.sum_range_succ' _ m]
    have h0 : qPrimeHecke k p (qHecke k (p ^ 0) Polynomial.X) =
        qHecke k (p ^ 1) Polynomial.X := by
      rw [pow_zero, pow_one, qHecke_one, qHecke_prime k p hp]
    rw [h0]
    have htail :
        ∑ i ∈ Finset.range m,
          ((ballotCount m (i + 1) * (p ^ (k - 1)) ^ ((m - (i + 1)) / 2) : ℕ) : ℤ) •
            qPrimeHecke k p (qHecke k (p ^ (i + 1)) Polynomial.X) =
        (∑ i ∈ Finset.range m,
          ((ballotCount m (i + 1) * (p ^ (k - 1)) ^ ((m - (i + 1)) / 2) : ℕ) : ℤ) •
            qHecke k (p ^ (i + 2)) Polynomial.X) +
        (∑ i ∈ Finset.range m,
          ((ballotCount m (i + 1) * (p ^ (k - 1)) ^ ((m - (i + 1)) / 2 + 1) : ℕ) : ℤ) •
            qHecke k (p ^ i) Polynomial.X) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [qHecke_prime_pow_chebyshev k p i hp Polynomial.X, smul_add, smul_smul]
      congr 2; push_cast; rw [pow_succ]; ring
    rw [htail]
    -- Compare coefficients of `qHecke k (p ^ j) X` via `Polynomial.ext`? Even simpler: match sums!
    -- Rewrite the three LHS pieces as sums over `range (m + 2)` with `0`-padded boundary terms!
    have hup :
        (∑ i ∈ Finset.range m,
          ((ballotCount m (i + 1) * (p ^ (k - 1)) ^ ((m - (i + 1)) / 2) : ℕ) : ℤ) •
            qHecke k (p ^ (i + 2)) Polynomial.X) +
        ((ballotCount m 0 * (p ^ (k - 1)) ^ ((m - 0) / 2) : ℕ) : ℤ) •
          qHecke k (p ^ 1) Polynomial.X =
        ∑ j ∈ Finset.range (m + 2),
          (if j = 0 then (0 : ℤ)
           else ((ballotCount m (j - 1) * (p ^ (k - 1)) ^ (((m + 1) - j) / 2) : ℕ) : ℤ)) •
            qHecke k (p ^ j) Polynomial.X := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [↓reduceIte, zero_smul, add_zero]
      rw [Finset.sum_range_succ' _ m]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      refine congr_arg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        have heq : m + 1 - (i + 2) = m - (i + 1) := by omega
        rw [heq]
      · simp only [Nat.sub_zero, zero_add]
    have hdn :
        ∑ i ∈ Finset.range m,
          ((ballotCount m (i + 1) * (p ^ (k - 1)) ^ ((m - (i + 1)) / 2 + 1) : ℕ) : ℤ) •
            qHecke k (p ^ i) Polynomial.X =
        ∑ j ∈ Finset.range (m + 2),
          ((ballotCount m (j + 1) * (p ^ (k - 1)) ^ (((m + 1) - j) / 2) : ℕ) : ℤ) •
            qHecke k (p ^ j) Polynomial.X := by
      rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m,
          ballotCount_gt m (m + 2) (by omega), ballotCount_gt m (m + 1) (by omega)]
      simp only [zero_mul, Nat.cast_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < m := Finset.mem_range.mp hi
      have hpar : (m - (i + 1)) / 2 + 1 = (m + 1 - i) / 2 := by omega
      rw [hpar]
    rw [add_right_comm, hup, hdn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    cases j with
    | zero =>
      simp only [↓reduceIte, zero_add, ballotCount_succ_zero]
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ballotCount_succ_succ]
      push_cast; ring

/-- **Odd Sato–Tate Vacuum Moments Vanish Identically:**
`⟨(T_p^{(k)})^{2r + 1} q, q⟩_k = 0` for EVERY prime `p`, weight `k ≥ 1`, and `r : ℕ`! -/
theorem qPrimeHecke_vacuum_odd_moment_eq_zero (k p r : ℕ) (hp : Nat.Prime p) :
    peterssonInner k ((qPrimeHecke k p)^[2 * r + 1] (Polynomial.X : ℤ[X])) (Polynomial.X : ℤ[X]) =
      0 := by
  rw [qPrimeHecke_iter_vacuum_expansion k p hp (2 * r + 1)]
  have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
      peterssonInner k (∑ j ∈ s, g j) Polynomial.X =
        ∑ j ∈ s, peterssonInner k (g j) Polynomial.X := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [peterssonInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, peterssonInner_add_left, ih, Finset.sum_insert ha]
  rw [hlin]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [peterssonInner_smul_left, qHecke_vacuum_inner_eq_coeff k (p ^ j) (pow_pos hp.pos j)]
  cases j with
  | zero =>
    have h0 : ballotCount (2 * r + 1) 0 = 0 := ballotCount_odd_parity (2 * r + 1) 0 (by omega)
    simp [h0]
  | succ j' =>
    have hgt : 1 < p ^ (j' + 1) := one_lt_pow₀ hp.one_lt (by omega)
    have hne : p ^ (j' + 1) ≠ 1 := by omega
    rw [Polynomial.coeff_X, if_neg hne.symm]
    simp

/-- **Exact Sato–Tate Semicircle Catalan Spectral Moment Theorem:**
for EVERY prime `p`, weight `k ≥ 1`, and `r : ℕ`:
`⟨(T_p^{(k)})^{2r} q, q⟩_k = catalan r · (p^{k - 1})^r`
(the exact `2r`-th moment of the Sato–Tate semicircle law `(2 / π) sin² θ dθ` on
`[-2 √(p^{k - 1}), +2 √(p^{k - 1})]`!) -/
theorem qPrimeHecke_vacuum_even_moment_eq_catalan (k p r : ℕ) (hp : Nat.Prime p) :
    peterssonInner k ((qPrimeHecke k p)^[2 * r] (Polynomial.X : ℤ[X])) (Polynomial.X : ℤ[X]) =
      (catalan r : ℝ) * ((p : ℝ) ^ (k - 1)) ^ r := by
  rw [qPrimeHecke_iter_vacuum_expansion k p hp (2 * r)]
  have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
      peterssonInner k (∑ j ∈ s, g j) Polynomial.X =
        ∑ j ∈ s, peterssonInner k (g j) Polynomial.X := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [peterssonInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, peterssonInner_add_left, ih, Finset.sum_insert ha]
  rw [hlin, Finset.sum_eq_single 0]
  · rw [peterssonInner_smul_left, pow_zero,
        qHecke_vacuum_inner_eq_coeff k 1 (by omega) Polynomial.X]
    simp only [Nat.sub_zero, Polynomial.coeff_X_one, Int.cast_one, mul_one,
      ballotCount_two_mul_zero_eq_catalan]
    have hdiv : 2 * r / 2 = r := by omega
    rw [hdiv]
    push_cast; rfl
  · intro j _ hj0
    rw [peterssonInner_smul_left, qHecke_vacuum_inner_eq_coeff k (p ^ j) (pow_pos hp.pos j)]
    have hgt : 1 < p ^ j := one_lt_pow₀ hp.one_lt hj0
    have hne : p ^ j ≠ 1 := by omega
    rw [Polynomial.coeff_X, if_neg hne.symm]
    simp
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

/-- **Exact Two-Prime Sato–Tate Product Independence on the Vacuum `q`:**
for any two distinct primes `p ≠ l` and any `m₁, m₂ : ℕ`, the joint vacuum moment factors as the
exact product of the individual prime Sato–Tate moments! -/
theorem qPrimeHecke_vacuum_coprime_moment_factor (k p l m₁ m₂ : ℕ)
    (hp : Nat.Prime p) (hl : Nat.Prime l) (hpl : p ≠ l) :
    peterssonInner k ((qPrimeHecke k p)^[m₁] ((qPrimeHecke k l)^[m₂] (Polynomial.X : ℤ[X])))
        (Polynomial.X : ℤ[X]) =
      peterssonInner k ((qPrimeHecke k p)^[m₁] (Polynomial.X : ℤ[X])) (Polynomial.X : ℤ[X]) *
      peterssonInner k ((qPrimeHecke k l)^[m₂] (Polynomial.X : ℤ[X])) (Polynomial.X : ℤ[X]) := by
  have hTp_sum : ∀ (n : ℕ) (s : Finset ℕ) (g : ℕ → ℤ[X]),
      (qPrimeHecke k p)^[n] (∑ j ∈ s, g j) = ∑ j ∈ s, (qPrimeHecke k p)^[n] (g j) := by
    intro n s g
    induction n with
    | zero => simp
    | succ t iht =>
      rw [Function.iterate_succ_apply', iht, ← qHecke_prime k p hp, qHecke_sum k p hp.one_le]
      exact Finset.sum_congr rfl fun j _ => by
        rw [qHecke_prime k p hp]
        exact (Function.iterate_succ_apply' (qPrimeHecke k p) t (g j)).symm
  have hTp_smul : ∀ (n : ℕ) (c : ℤ) (g : ℤ[X]),
      (qPrimeHecke k p)^[n] (c • g) = c • (qPrimeHecke k p)^[n] g := by
    intro n c g
    induction n with
    | zero => simp
    | succ t iht =>
      rw [Function.iterate_succ_apply', iht, ← qHecke_prime k p hp, qHecke_smul k p hp.one_le,
          qHecke_prime k p hp]
      exact congr_arg (c • ·) (Function.iterate_succ_apply' (qPrimeHecke k p) t g).symm
  have hcomm_iter : ∀ (n j : ℕ) (g : ℤ[X]),
      (qPrimeHecke k p)^[n] (qHecke k (l ^ j) g) = qHecke k (l ^ j) ((qPrimeHecke k p)^[n] g) := by
    intro n j g
    induction n with
    | zero => rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply', iht, ← qHecke_prime k p hp,
          qHecke_comm k p (l ^ j) hp.one_le (pow_pos hl.pos j),
          qHecke_prime k p hp]
      exact congr_arg (qHecke k (l ^ j)) (Function.iterate_succ_apply' (qPrimeHecke k p) t g).symm
  have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
      peterssonInner k (∑ j ∈ s, g j) Polynomial.X =
        ∑ j ∈ s, peterssonInner k (g j) Polynomial.X := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [peterssonInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, peterssonInner_add_left, ih, Finset.sum_insert ha]
  rw [qPrimeHecke_iter_vacuum_expansion k l hl m₂, hTp_sum, hlin, hlin]
  -- Expand each `j`-th term on LHS: for `j ≥ 1`, `p^i` and `l^j` are coprime, so `qHecke (l^j)` kills `X`!
  have hcoeff_kill : ∀ j : ℕ, j ≠ 0 →
      peterssonInner k ((qPrimeHecke k p)^[m₁] (qHecke k (l ^ j) Polynomial.X)) Polynomial.X = 0 := by
    intro j hj
    rw [hcomm_iter, qHecke_petersson_selfAdjoint k (l ^ j) (pow_pos hl.pos j),
        qPrimeHecke_iter_vacuum_expansion k p hp m₁]
    have hlin2 : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
        peterssonInner k (∑ i ∈ s, g i) (qHecke k (l ^ j) Polynomial.X) =
          ∑ i ∈ s, peterssonInner k (g i) (qHecke k (l ^ j) Polynomial.X) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [peterssonInner]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, peterssonInner_add_left, ih, Finset.sum_insert ha]
    rw [hlin2]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [peterssonInner_smul_left,
        qHecke_vacuum_orthogonal k (p ^ i) (l ^ j) (pow_pos hp.pos i) (pow_pos hl.pos j)]
    have hne : p ^ i ≠ l ^ j := by
      intro heq
      have hldvd : l ∣ p ^ i := by
        rw [heq]; exact dvd_pow_self l hj
      have hlp : l ∣ p := hl.dvd_of_dvd_pow hldvd
      rcases hp.eq_one_or_self_of_dvd l hlp with h1 | h2
      · exact hl.ne_one h1
      · exact hpl h2.symm
    rw [if_neg hne, mul_zero]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp only [pow_zero, qHecke_one, hTp_smul, peterssonInner_smul_left]
    rw [show peterssonInner k (Polynomial.X : ℤ[X]) Polynomial.X = 1 by
      simpa [qHecke_one] using qHecke_vacuum_inner_eq_coeff k 1 (by omega) Polynomial.X]
    ring
  · intro j _ hj0
    rw [peterssonInner_smul_left, qHecke_vacuum_inner_eq_coeff k (l ^ j) (pow_pos hl.pos j)]
    have hgt : 1 < l ^ j := one_lt_pow₀ hl.one_lt hj0
    have hne : l ^ j ≠ 1 := by omega
    rw [Polynomial.coeff_X, if_neg hne.symm]; simp
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · intro j _ hj0
    rw [hTp_smul, peterssonInner_smul_left, hcoeff_kill j hj0, mul_zero]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

end VacuumAndSatoTateCatalan

/-! ## Section 4: Orthogonal Habiro `abc` Pythagorean Lift & Hecke Base-`p` Carry-Bit Coupling -/

section HabiroAbcCarrySpectrum

/-- Coefficient formula for the shifted Habiro `q`-integer `q · [m]_q = q + q² + ⋯ + q^m`. -/
theorem coeff_X_mul_qInt (m n : ℕ) :
    ((Polynomial.X : ℤ[X]) * qInt m).coeff n = if 1 ≤ n ∧ n ≤ m then 1 else 0 := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul]
    unfold qInt
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    by_cases hkm : k < m
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]; rw [if_pos (by omega)]
      · intro i _ hik; rw [if_neg hik.symm]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hkm)
    · rw [Finset.sum_eq_zero]
      · rw [if_neg (by omega)]
      · intro i hi
        have him : i < m := Finset.mem_range.mp hi
        rw [if_neg (by omega : k ≠ i)]

/-- Coefficient formula for the shifted summand `q^{a + 1} · [b]_q = q^{a + 1} + ⋯ + q^{a + b}`. -/
theorem coeff_X_pow_mul_qInt (a b n : ℕ) :
    ((Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b).coeff n =
      if a + 1 ≤ n ∧ n ≤ a + b then 1 else 0 := by
  have h1 : (Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b =
      (Polynomial.X : ℤ[X]) ^ a * ((Polynomial.X : ℤ[X]) * qInt b) := by
    rw [pow_succ, mul_assoc]
  rw [h1, Polynomial.coeff_X_pow_mul']
  by_cases hge : a ≤ n
  · rw [if_pos hge, coeff_X_mul_qInt]
    by_cases h2 : a + 1 ≤ n ∧ n ≤ a + b
    · rw [if_pos (by omega : 1 ≤ n - a ∧ n - a ≤ b), if_pos h2]
    · rw [if_neg (by omega : ¬ (1 ≤ n - a ∧ n - a ≤ b)), if_neg h2]
  · rw [if_neg hge, if_neg (by omega)]

/-- **Orthogonal Habiro `abc` Pythagorean Decomposition in `ℋ_1`:**
the Habiro `abc` identity `q [a]_q + q^{a + 1} [b]_q = q [a + b]_q` is an exact orthogonal sum in
`ℋ_1`: `⟨q [a]_q, q^{a + 1} [b]_q⟩_1 = 0` and `‖q [a + b]_q‖_1² = a + b`! -/
theorem qInt_shift_abc_orthogonal (a b : ℕ) :
    (Polynomial.X : ℤ[X]) * qInt a + (Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b =
      (Polynomial.X : ℤ[X]) * qInt (a + b) ∧
    peterssonInner 1 ((Polynomial.X : ℤ[X]) * qInt a) ((Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b) = 0 ∧
    peterssonNormSq 1 ((Polynomial.X : ℤ[X]) * qInt (a + b)) = ((a + b : ℕ) : ℝ) := by
  have hadd : (Polynomial.X : ℤ[X]) * qInt a + (Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b =
      (Polynomial.X : ℤ[X]) * qInt (a + b) := by
    calc
      (Polynomial.X : ℤ[X]) * qInt a + (Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b
        = (Polynomial.X : ℤ[X]) * (qInt a + (Polynomial.X : ℤ[X]) ^ a * qInt b) := by
          rw [pow_succ', mul_add, mul_assoc]
      _ = (Polynomial.X : ℤ[X]) * qInt (a + b) := by rw [qInt_abc_lift a b]
  have horth :
      peterssonInner 1 ((Polynomial.X : ℤ[X]) * qInt a)
        ((Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b) = 0 := by
    unfold peterssonInner
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [coeff_X_mul_qInt, coeff_X_pow_mul_qInt]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp
  have hnorm : ∀ m : ℕ, peterssonNormSq 1 ((Polynomial.X : ℤ[X]) * qInt m) = (m : ℝ) := by
    intro m
    have hsub : (((Polynomial.X : ℤ[X]) * qInt m).support.erase 0) ⊆ Finset.Icc 1 m := by
      intro n hn
      rw [Finset.mem_erase, Polynomial.mem_support_iff, coeff_X_mul_qInt] at hn
      rw [Finset.mem_Icc]
      split_ifs at hn with h
      · exact h
      · exact absurd rfl hn.2
    rw [peterssonNormSq, peterssonInner_eq_sum_of_subset 1 _ _ (Finset.Icc 1 m) hsub (by simp)]
    have hterm : ∀ n ∈ Finset.Icc 1 m,
        ((((Polynomial.X : ℤ[X]) * qInt m).coeff n : ℝ) *
          (((Polynomial.X : ℤ[X]) * qInt m).coeff n : ℝ)) / (n : ℝ) ^ (1 - 1) = 1 := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [coeff_X_mul_qInt, if_pos hn]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  exact ⟨hadd, horth, hnorm (a + b)⟩

/-- **Exact Weight-1 Hecke Rayleigh Value on Habiro `q`-Integers:**
`⟨T_p^{(1)}(q [m]_q), q [m]_q⟩_1 = 2 * (m / p)` for EVERY `p ≥ 1` and `m : ℕ`! -/
theorem qPrimeHecke_qInt_rayleigh_eq_two_div (p m : ℕ) (hp : 1 ≤ p) :
    peterssonInner 1 (qPrimeHecke 1 p ((Polynomial.X : ℤ[X]) * qInt m))
      ((Polynomial.X : ℤ[X]) * qInt m) = 2 * ((m / p : ℕ) : ℝ) := by
  -- Use `⟨T_p^{(1)} f, f⟩_1 = 2 ⟨f, φ_p f⟩_1`!
  have hT : peterssonInner 1 (qPrimeHecke 1 p ((Polynomial.X : ℤ[X]) * qInt m))
      ((Polynomial.X : ℤ[X]) * qInt m) =
      2 * peterssonInner 1 ((Polynomial.X : ℤ[X]) * qInt m)
        (qFrob p ((Polynomial.X : ℤ[X]) * qInt m)) := by
    unfold qPrimeHecke
    rw [peterssonInner_add_left, qVerschiebung_petersson_adjoint 1 p hp]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_smul]
    rw [peterssonInner_symm 1 (qFrob p ((Polynomial.X : ℤ[X]) * qInt m)) _]
    ring
  rw [hT]
  -- Evaluate `⟨q[m]_q, φ_p(q[m]_q)⟩_1 = ∑_{n ∈ Icc 1 m} 1_{p ∣ n} = m / p`
  have hsub : (((Polynomial.X : ℤ[X]) * qInt m).support.erase 0) ⊆ Finset.Icc 1 m := by
    intro n hn
    rw [Finset.mem_erase, Polynomial.mem_support_iff, coeff_X_mul_qInt] at hn
    rw [Finset.mem_Icc]
    split_ifs at hn with h
    · exact h
    · exact absurd rfl hn.2
  rw [peterssonInner_eq_sum_of_subset 1 _ _ (Finset.Icc 1 m) hsub (by simp)]
  -- Show the sum over `Icc 1 m` equals `(m / p : ℝ)` by bijection `r ∈ Icc 1 (m / p) ↦ p * r`
  have hval :
      ∑ n ∈ Finset.Icc 1 m,
        ((((Polynomial.X : ℤ[X]) * qInt m).coeff n : ℝ) *
          ((qFrob p ((Polynomial.X : ℤ[X]) * qInt m)).coeff n : ℝ)) / (n : ℝ) ^ (1 - 1) =
      ((m / p : ℕ) : ℝ) := by
    have hfilt : (Finset.Icc 1 (m / p)).image (fun r => p * r) ⊆ Finset.Icc 1 m := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
      rw [Finset.mem_Icc] at hr ⊢
      exact ⟨Nat.mul_pos hp hr.1, le_trans (Nat.mul_le_mul_left p hr.2) (Nat.mul_div_le m p)⟩
    rw [← Finset.sum_subset hfilt]
    · rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp hxy)]
      have hterm : ∀ r ∈ Finset.Icc 1 (m / p),
          ((((Polynomial.X : ℤ[X]) * qInt m).coeff (p * r) : ℝ) *
            ((qFrob p ((Polynomial.X : ℤ[X]) * qInt m)).coeff (p * r) : ℝ)) /
              ((p * r : ℕ) : ℝ) ^ (1 - 1) = 1 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hpr_le : p * r ≤ m := le_trans (Nat.mul_le_mul_left p hr.2) (Nat.mul_div_le m p)
        have hr_le : r ≤ m := le_trans hr.2 (Nat.div_le_self m p)
        rw [qFrob_coeff_mul p hp, coeff_X_mul_qInt, coeff_X_mul_qInt,
            if_pos ⟨Nat.mul_pos hp hr.1, hpr_le⟩, if_pos ⟨hr.1, hr_le⟩]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      simp
    · intro n hn hnot
      rw [Finset.mem_Icc] at hn
      by_cases hdvd : p ∣ n
      · rcases hdvd with ⟨r, rfl⟩
        exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0; have : r = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hp).mpr (by linarith [hn.2])
      · rw [qFrob_coeff_eq_zero_of_not_dvd p _ hdvd]
        simp
  rw [hval]

/-- **Exact Hecke Base-`p` Carry-Bit Coupling for the Orthogonal Habiro `abc` Lift:**
for ANY `a, b : ℕ` (`c = a + b`) and ANY `p ≥ 1`, letting `f_a = q [a]_q` and `g_b = q^{a + 1} [b]_q`
be the orthogonal summands of `q [c]_q`:
`2 ⟨T_p^{(1)} f_a, g_b⟩_1 + ⟨T_p^{(1)} g_b, g_b⟩_1 = 2 * (b / p + carry_p(a, b))`,
where `carry_p(a, b) = (a + b) / p - a / p - b / p` is the exact base-`p` addition carry bit! -/
theorem qPrimeHecke_abc_carry_coupling (p a b : ℕ) (hp : 1 ≤ p) :
    2 * peterssonInner 1 (qPrimeHecke 1 p ((Polynomial.X : ℤ[X]) * qInt a))
        ((Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b) +
      peterssonInner 1 (qPrimeHecke 1 p ((Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b))
        ((Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b) =
      2 * ((b / p : ℕ) : ℝ) +
        2 * ((((a + b) / p : ℕ) : ℝ) - ((a / p : ℕ) : ℝ) - ((b / p : ℕ) : ℝ)) := by
  set fa : ℤ[X] := (Polynomial.X : ℤ[X]) * qInt a
  set gb : ℤ[X] := (Polynomial.X : ℤ[X]) ^ (a + 1) * qInt b
  set fc : ℤ[X] := (Polynomial.X : ℤ[X]) * qInt (a + b)
  have hadd : fa + gb = fc := (qInt_shift_abc_orthogonal a b).1
  have hTp_add : qPrimeHecke 1 p (fa + gb) = qPrimeHecke 1 p fa + qPrimeHecke 1 p gb := by
    unfold qPrimeHecke
    rw [qVerschiebung_add p hp, map_add, smul_add]
    abel
  have hexp :
      peterssonInner 1 (qPrimeHecke 1 p fc) fc =
        peterssonInner 1 (qPrimeHecke 1 p fa) fa +
        2 * peterssonInner 1 (qPrimeHecke 1 p fa) gb +
        peterssonInner 1 (qPrimeHecke 1 p gb) gb := by
    rw [← hadd, hTp_add, peterssonInner_add_left,
        peterssonInner_symm 1 (qPrimeHecke 1 p fa), peterssonInner_add_left,
        peterssonInner_symm 1 (qPrimeHecke 1 p gb), peterssonInner_add_left,
        peterssonInner_symm 1 fa (qPrimeHecke 1 p fa),
        peterssonInner_symm 1 gb (qPrimeHecke 1 p fa),
        peterssonInner_symm 1 fa (qPrimeHecke 1 p gb),
        peterssonInner_symm 1 gb (qPrimeHecke 1 p gb),
        qPrimeHecke_petersson_selfAdjoint 1 p hp fa gb,
        peterssonInner_symm 1 fa (qPrimeHecke 1 p gb)]
    ring
  rw [qPrimeHecke_qInt_rayleigh_eq_two_div p (a + b) hp,
      qPrimeHecke_qInt_rayleigh_eq_two_div p a hp] at hexp
  linarith

end HabiroAbcCarrySpectrum

end FormalMathematics.SelfReference.HabiroHeckeAlgebraSatoTateAndDiophantineCarrySpectrum
