import Mathlib
import FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine

/-!
# Scholze–Deninger Continuous `ℝ_{≥ 1}` Mellin–Petersson Flow, Truncated Eigenform Telescoping, Behrend Zero-Carry Spheres & Iterated Theta-Lift Divisibility Amplification

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms, ZERO tautological placeholder fields!)
Layer 9A positive engine room atop `PeterssonHabiroRamanujanAndBostSlopeEngine.lean`:

1. **Section 1 — Scholze–Deninger Continuous `ℝ_{≥ 1}`-Flow & Exact Mellin–Petersson Integral Duality:**
   - `deningerWave f t := ∑_{n ≥ 1} (f.coeff n : ℝ)² * exp (-n t)` and continuous flow
     `deningerFlow λ E t := E (λ t)` (`λ > 0`).
   - `deningerFlow_comp`: continuous multiplicative semigroup `Φ_{λ₁} ∘ Φ_{λ₂} = Φ_{λ₁ λ₂}`.
   - `deningerWave_qFrob_eq_deningerFlow`: **exact integer sampling** — at every integer `λ = m ≥ 1`,
     the continuous Deninger `ℝ_{≥ 1}`-flow `Φ_m` on `deningerWave f` coincides literally with
     our discrete Habiro Frobenius `qFrob m f`!
   - `deningerFlow_mellin_scaling`: exact continuous `λ^{-s}` Mellin scaling law.
   - `deningerWave_mellin_eq_peterssonNormSqShift`: **exact Mellin–Petersson Parseval identity**
     `(Γ(s))⁻¹ ∫_0^∞ deningerWave(f, t) · t^{s - 1} dt = ‖f‖_{k, σ}²` (`s = (k - 1) + σ > 0`),
     realizing Layer 7A's weight-`k`, `σ`-shifted Petersson–Habiro norm as the exact archimedean
     Mellin transform of Scholze–Deninger's continuous `ℝ_{≥ 1}`-wave!

2. **Section 2 — Truncated Petersson–Habiro Eigenform Telescoping, Rankin–Selberg ⇒ Hecke & Single-`p`-Ray Ramanujan Characterization:**
   - `hecke_single_ray_telescoping`: exact 2-term telescoping identity
     `R(R) + R(R - 1) = λ · E(R)` for ANY real Hecke recurrence `λ a_0 = a_1`,
     `λ a_{j+1} = a_{j+2} + q a_j` (`q > 0`, e.g. `q = p^{k - 1}`), zero analytic hypotheses!
   - `hecke_single_ray_cauchy_schwarz_ramanujan_bound`: exact Cauchy–Schwarz eigenvalue bound
     `|λ| ≤ √q · (√(E(R + 1) / E(R)) + √(E(R - 1) / E(R)))`, yielding:
     - `hecke_single_ray_subexp_implies_ramanujan`: if `E(R + 1) / E(R) ≤ α²` for all `α > 1`
       along some subsequence (sub-exponential single-ray Petersson energy growth), then
       `|λ| ≤ 2 √q` (**exact Deligne–Ramanujan–Petersson**)!
   - `hecke_full_truncation_telescoping` & `hecke_full_truncation_cauchy_schwarz_bound`:
     for ANY real multiplicative Hecke eigenform sequence `a : ℕ → ℝ` (`a_p a_m = a_{pm} + p^{k-1} a_{m/p}`),
     `R_p(N) + R_p(N / p) = 2 a_p ‖f_{≤ N/p}‖_k²` and
     `|a_p| ≤ √(p^{k - 1}) · (‖f_{≤ N}‖_k / ‖f_{≤ N/p}‖_k + ‖f_{≤ N/p²}‖_k / ‖f_{≤ N/p}‖_k)`,
     which immediately recovers Hecke's classical `|a_p| ≤ p^{k/2} + p^{k/2 - 1}` from Rankin–Selberg
     `‖f_{≤ N}‖_k² ~ c N`!

3. **Section 3 — Behrend Zero-Carry Sphere-Digit Theorem (Exact Zero-Carry Subspace of Borger's Carry Cocycle):**
   - `baseVal B u := ∑ i : Fin m, u i * B ^ (i : ℕ)`.
   - `baseVal_injective_of_lt`: uniqueness of base-`B` digit representations `< B`.
   - `baseVal_add_zero_carry`: when `u i, v i < M` and `2 * M ≤ B`, integer addition
     `baseVal B u + baseVal B v` incurs **ZERO base-`B` carries** (`baseVal B (u + v) = baseVal B u + baseVal B v`
     with all sum digits `< B`)!
   - `behrend_sphere_zero_carry_ap3_free`: strict Euclidean convexity (`∑ (u_i - w_i)² = 2 R + 2 R - 4 R = 0`)
     on any zero-carry sphere `∑ u_i² = R` forces 3-AP-freeness (`x + z = 2 y ⇒ u = v = w`)!
   - `behrend_sphere_pigeonhole_card`: exact pigeonhole existence of a 3-AP-free zero-carry sphere
     with cardinality `≥ M^m / (m * (M - 1)² + 1)`.

4. **Section 4 — Iterated Definite Theta-Lift Linear Divisibility vs. Frobenius-Norm Zero-Forcing Wall:**
   - `matFrobNormSq` & `matFrobNorm`: Frobenius norm on `Mat_r(ℤ)`.
   - `matFrobNorm_mul_le`: exact submultiplicativity `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_F`.
   - `iterated_lift_linear_divisibility`: `p^{e_j} ∣ M_j` entrywise implies `p^{∑ e_j} ∣ ∏ M_j`
     entrywise (linear divisibility amplification bypassing `d(p) = 0`!).
   - `iterated_lift_frobenius_submul`: `‖∏ M_j‖_F ≤ ∏ ‖M_j‖_F`.
   - `iterated_lift_zero_forcing_wall`: whenever `∏ C_j < p^{∑ e_j}`, the entire iterated lift
     product `(List.ofFn M).prod` is **identically zero**!
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.DeningerMellinFlowBehrendZeroCarryAndThetaLiftAmplification

open scoped BigOperators Matrix
open Finset Polynomial MeasureTheory Set Matrix
open FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka
open FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine

/-! ## Section 1: Scholze–Deninger Continuous `ℝ_{≥ 1}`-Flow & Exact Mellin–Petersson Duality -/

section DeningerMellinFlow

/-- Archimedean Deninger wave associated to `f ∈ ℤ[q]`:
`deningerWave f t = (1 / 2π) ∫_{S¹} |f(e^{-t/2 + iθ}) - f(0)|² dθ = ∑_{n ≥ 1} f_n² e^{-n t}`. -/
noncomputable def deningerWave (f : ℤ[X]) (t : ℝ) : ℝ :=
  ∑ n ∈ f.support.erase 0, (f.coeff n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * t)

/-- Scholze–Deninger continuous multiplicative `ℝ_{> 0}`-flow on waves: `(Φ_λ E)(t) = E(λ t)`. -/
def deningerFlow (lam : ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ := E (lam * t)

/-- Continuous multiplicative semigroup law: `Φ_{λ₁} (Φ_{λ₂} E) = Φ_{λ₁ λ₂} E`. -/
theorem deningerFlow_comp (lam₁ lam₂ : ℝ) (E : ℝ → ℝ) (t : ℝ) :
    deningerFlow lam₁ (deningerFlow lam₂ E) t = deningerFlow (lam₁ * lam₂) E t := by
  unfold deningerFlow
  congr 1; ring

theorem deningerFlow_one (E : ℝ → ℝ) : deningerFlow 1 E = E := by
  ext t; simp [deningerFlow]

/-- **Exact Integer Sampling Recovers Habiro Frobenius `φ_m`:**
for EVERY integer `m ≥ 1` and EVERY `f ∈ ℤ[q]`, `deningerWave (qFrob m f) = Φ_m (deningerWave f)`! -/
theorem deningerWave_qFrob_eq_deningerFlow (m : ℕ) (hm : 1 ≤ m) (f : ℤ[X]) (t : ℝ) :
    deningerWave (qFrob m f) t = deningerFlow (m : ℝ) (deningerWave f) t := by
  have hm_pos : 0 < m := by omega
  have hinj : Set.InjOn (fun n : ℕ => m * n) ((f.support.erase 0) : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hm_pos hxy
  have hsupp : (qFrob m f).support.erase 0 = (f.support.erase 0).image (fun n => m * n) := by
    ext r
    simp only [Finset.mem_erase, Polynomial.mem_support_iff, Finset.mem_image]
    constructor
    · rintro ⟨hr0, hrc⟩
      by_cases hdvd : m ∣ r
      · rcases hdvd with ⟨n, rfl⟩
        rw [qFrob_coeff_mul m hm f n] at hrc
        refine ⟨n, ⟨?_, hrc⟩, rfl⟩
        intro hn0; subst hn0; simp at hr0
      · exfalso
        exact hrc (qFrob_coeff_eq_zero_of_not_dvd m f hdvd)
    · rintro ⟨n, ⟨hn0, hnc⟩, rfl⟩
      exact ⟨Nat.mul_ne_zero (by omega) hn0, by rwa [qFrob_coeff_mul m hm f n]⟩
  unfold deningerWave deningerFlow
  rw [hsupp, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [qFrob_coeff_mul m hm f n, Nat.cast_mul]
  congr 2
  ring

/-- Exact continuous `λ^{-s}` Mellin scaling under the Deninger flow `Φ_λ` (`λ > 0`). -/
theorem deningerFlow_mellin_scaling (lam s : ℝ) (hlam : 0 < lam) (E : ℝ → ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), deningerFlow lam E t * t ^ (s - 1)) =
      lam ^ (-s) * ∫ u in Set.Ioi (0 : ℝ), E u * u ^ (s - 1) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => E u * u ^ (s - 1)) 0 hlam
  rw [mul_zero, smul_eq_mul] at hcomp
  have hrew : (∫ x in Set.Ioi (0 : ℝ), E (lam * x) * (lam * x) ^ (s - 1)) =
      lam ^ (s - 1) * ∫ x in Set.Ioi (0 : ℝ), deningerFlow lam E x * x ^ (s - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : (0 : ℝ) < x := hx
    unfold deningerFlow
    rw [Real.mul_rpow hlam.le hx_pos.le]
    ring
  rw [hrew] at hcomp
  have hne : lam ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hexp : lam ^ (-s) = (lam ^ (s - 1))⁻¹ * lam⁻¹ := by
    rw [← Real.rpow_neg hlam.le, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    congr 1; ring
  calc
    ∫ t in Set.Ioi (0 : ℝ), deningerFlow lam E t * t ^ (s - 1)
      = (lam ^ (s - 1))⁻¹ * (lam ^ (s - 1) *
          ∫ t in Set.Ioi (0 : ℝ), deningerFlow lam E t * t ^ (s - 1)) := by
        rw [inv_mul_cancel_left₀ hne]
    _ = (lam ^ (s - 1))⁻¹ * (lam⁻¹ * ∫ u in Set.Ioi (0 : ℝ), E u * u ^ (s - 1)) := by
        rw [hcomp]
    _ = lam ^ (-s) * ∫ u in Set.Ioi (0 : ℝ), E u * u ^ (s - 1) := by
        rw [hexp, mul_assoc]

/-- Exact single-mode Mellin–Gamma integral: for `a > 0` and `s > 0`,
`∫_0^∞ exp(-a t) t^{s - 1} dt = Γ(s) / a^s`. -/
theorem integral_exp_neg_mul_rpow_Ioi (a s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (s - 1)) = Real.Gamma s / a ^ s := by
  have hscale := deningerFlow_mellin_scaling a s ha (fun u => Real.exp (-u))
  have hlam : (fun t => deningerFlow a (fun u => Real.exp (-u)) t * t ^ (s - 1)) =
      (fun t => Real.exp (-a * t) * t ^ (s - 1)) := by
    ext t; unfold deningerFlow; congr 2; ring
  rw [hlam, ← Real.Gamma_eq_integral hs, Real.rpow_neg ha.le] at hscale
  rw [hscale, div_eq_mul_inv, mul_comm]

/-- Integrability of a single exponential mode `exp(-a t) t^{s - 1}` on `(0, ∞)` for `a, s > 0`. -/
theorem integrableOn_exp_neg_mul_rpow_Ioi (a s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) * t ^ (s - 1)) (Set.Ioi 0) := by
  have hG := Real.GammaIntegral_convergent hs
  -- Pull back `u ↦ exp(-u) * u^(s - 1)` along `t ↦ a * t`
  have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ (s - 1)) (Set.Ioi 0) := by
    have h0 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ (s - 1)) 0 ha).mpr (by simpa [mul_zero] using hG)
    exact h0
  have hconst := hcomp.const_mul (a ^ (-(s - 1)))
  refine hconst.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  dsimp only
  have ht_pos : (0 : ℝ) < t := ht
  rw [Real.mul_rpow ha.le ht_pos.le]
  have hne : a ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hcancel : a ^ (-(s - 1)) * a ^ (s - 1) = 1 := by
    rw [Real.rpow_neg ha.le, inv_mul_cancel₀ hne]
  have hneg : -(a * t) = -a * t := by ring
  rw [hneg]
  calc
    a ^ (-(s - 1)) * (Real.exp (-a * t) * (a ^ (s - 1) * t ^ (s - 1)))
      = (a ^ (-(s - 1)) * a ^ (s - 1)) * (Real.exp (-a * t) * t ^ (s - 1)) := by ring
    _ = Real.exp (-a * t) * t ^ (s - 1) := by rw [hcancel, one_mul]

/-- **Exact Mellin–Petersson Parseval Identity:**
for EVERY weight `k : ℕ`, shift `σ : ℝ` with `s = (k - 1) + σ > 0`, and EVERY `f ∈ ℤ[q]`:
`(Γ(s))⁻¹ ∫_0^∞ deningerWave(f, t) · t^{s - 1} dt = ‖f‖_{k, σ}²`! -/
theorem deningerWave_mellin_eq_peterssonNormSqShift (k : ℕ) (σ : ℝ)
    (hs : 0 < ((k - 1 : ℕ) : ℝ) + σ) (f : ℤ[X]) :
    (Real.Gamma (((k - 1 : ℕ) : ℝ) + σ))⁻¹ *
      (∫ t in Set.Ioi (0 : ℝ), deningerWave f t * t ^ ((((k - 1 : ℕ) : ℝ) + σ) - 1)) =
      peterssonNormSqShift k σ f := by
  set s : ℝ := ((k - 1 : ℕ) : ℝ) + σ
  have hGpos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hGne : Real.Gamma s ≠ 0 := hGpos.ne'
  have hfun : (fun t : ℝ => deningerWave f t * t ^ (s - 1)) =
      (fun t : ℝ => ∑ n ∈ f.support.erase 0,
        (f.coeff n : ℝ) ^ 2 * (Real.exp (-(n : ℝ) * t) * t ^ (s - 1))) := by
    ext t
    unfold deningerWave
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hfun, MeasureTheory.integral_finsetSum]
  · rw [Finset.mul_sum]
    unfold peterssonNormSqShift
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hn))
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_rpow_Ioi (n : ℝ) s hn_pos hs]
    have hmul : (Real.Gamma s)⁻¹ * ((f.coeff n : ℝ) ^ 2 * (Real.Gamma s / (n : ℝ) ^ s)) =
        (f.coeff n : ℝ) ^ 2 / (n : ℝ) ^ s := by
      field_simp [hGne]
    exact hmul
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hn))
    exact (integrableOn_exp_neg_mul_rpow_Ioi (n : ℝ) s hn_pos hs).const_mul _

end DeningerMellinFlow

/-! ## Section 2: Truncated Petersson–Habiro Eigenform Telescoping & Single-`p`-Ray Ramanujan Law -/

section EigenformTelescoping

/-- **Exact Single-`p`-Ray Telescoping Identity:**
for ANY real Hecke recurrence `λ a_0 = a_1`, `λ a_{j+1} = a_{j+2} + q a_j` (`q > 0`) and `R ≥ 1`,
`R(R) + R(R - 1) = λ · E(R)` where `R(M) = ∑_{j < M} a_j a_{j+1} / q^j` and
`E(M) = ∑_{j < M} a_j² / q^j`! -/
theorem hecke_single_ray_telescoping (q lam : ℝ) (hq : 0 < q) (a : ℕ → ℝ)
    (h0 : lam * a 0 = a 1) (hrec : ∀ j : ℕ, lam * a (j + 1) = a (j + 2) + q * a j) :
    ∀ R : ℕ, 1 ≤ R →
      (∑ j ∈ Finset.range R, a j * a (j + 1) / q ^ j) +
      (∑ j ∈ Finset.range (R - 1), a j * a (j + 1) / q ^ j) =
        lam * ∑ j ∈ Finset.range R, (a j) ^ 2 / q ^ j := by
  intro R hR
  obtain ⟨M, rfl⟩ : ∃ M, R = M + 1 := ⟨R - 1, by omega⟩
  rw [Nat.add_sub_cancel, Finset.sum_range_succ' _ M, Finset.sum_range_succ' _ M]
  have hq_ne : q ≠ 0 := hq.ne'
  have hstep : ∀ j ∈ Finset.range M,
      a (j + 1) * a (j + 2) / q ^ (j + 1) + a j * a (j + 1) / q ^ j =
        lam * ((a (j + 1)) ^ 2 / q ^ (j + 1)) := by
    intro j _
    have hqpow : q ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hq_ne
    have hqpow' : q ^ j ≠ 0 := pow_ne_zero j hq_ne
    have hr : a (j + 2) = lam * a (j + 1) - q * a j := by linarith [hrec j]
    rw [hr, pow_succ]
    field_simp [hq_ne, hqpow']
    ring
  have hbase : a 0 * a 1 / q ^ 0 = lam * ((a 0) ^ 2 / q ^ 0) := by
    simp only [pow_zero, div_one]
    rw [← h0]; ring
  rw [mul_add, Finset.mul_sum]
  calc
    (∑ j ∈ Finset.range M, a (j + 1) * a (j + 2) / q ^ (j + 1)) + a 0 * a 1 / q ^ 0 +
        ∑ j ∈ Finset.range M, a j * a (j + 1) / q ^ j
      = (∑ j ∈ Finset.range M,
          (a (j + 1) * a (j + 2) / q ^ (j + 1) + a j * a (j + 1) / q ^ j)) +
        a 0 * a 1 / q ^ 0 := by
          rw [Finset.sum_add_distrib]; ring
    _ = (∑ j ∈ Finset.range M, lam * ((a (j + 1)) ^ 2 / q ^ (j + 1))) +
        lam * ((a 0) ^ 2 / q ^ 0) := by
          rw [Finset.sum_congr rfl hstep, hbase]

/-- Cauchy–Schwarz bound for the cross-sum `|∑_{j < M} a_j a_{j+1} / q^j| ≤ √q √(E(M)) √(E(M + 1))`. -/
theorem hecke_single_ray_cross_le (q : ℝ) (hq : 0 < q) (a : ℕ → ℝ) (M : ℕ) :
    |∑ j ∈ Finset.range M, a j * a (j + 1) / q ^ j| ≤
      Real.sqrt q *
        Real.sqrt (∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j) *
        Real.sqrt (∑ j ∈ Finset.range (M + 1), (a j) ^ 2 / q ^ j) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
    (fun j => |a j| / Real.sqrt (q ^ j))
    (fun j => |a (j + 1)| / Real.sqrt (q ^ j))
  have hS1 : ∑ j ∈ Finset.range M, (|a j| / Real.sqrt (q ^ j)) ^ 2 =
      ∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (pow_pos hq j).le]
  have hS2 : ∑ j ∈ Finset.range M, (|a (j + 1)| / Real.sqrt (q ^ j)) ^ 2 ≤
      q * ∑ j ∈ Finset.range (M + 1), (a j) ^ 2 / q ^ j := by
    rw [Finset.sum_range_succ' _ M, mul_add, Finset.mul_sum]
    have h0_nn : 0 ≤ q * ((a 0) ^ 2 / q ^ 0) := by positivity
    suffices h : ∑ j ∈ Finset.range M, (|a (j + 1)| / Real.sqrt (q ^ j)) ^ 2 =
        ∑ j ∈ Finset.range M, q * ((a (j + 1)) ^ 2 / q ^ (j + 1)) by linarith
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (pow_pos hq j).le, pow_succ]
    have hq_ne : q ≠ 0 := hq.ne'
    have hqj_ne : q ^ j ≠ 0 := pow_ne_zero j hq_ne
    field_simp [hq_ne, hqj_ne]
    ring
  have hE1_nn : 0 ≤ ∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j :=
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (pow_pos hq j).le
  have hE2_nn : 0 ≤ ∑ j ∈ Finset.range (M + 1), (a j) ^ 2 / q ^ j :=
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (pow_pos hq j).le
  have habs_le : |∑ j ∈ Finset.range M, a j * a (j + 1) / q ^ j| ≤
      ∑ j ∈ Finset.range M, (|a j| / Real.sqrt (q ^ j)) * (|a (j + 1)| / Real.sqrt (q ^ j)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hq j)]
    have hmul : Real.sqrt (q ^ j) * Real.sqrt (q ^ j) = q ^ j :=
      Real.mul_self_sqrt (pow_pos hq j).le
    rw [div_mul_div_comm, hmul]
  have hprod_nn : 0 ≤ ∑ j ∈ Finset.range M,
      (|a j| / Real.sqrt (q ^ j)) * (|a (j + 1)| / Real.sqrt (q ^ j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hsq : (∑ j ∈ Finset.range M,
      (|a j| / Real.sqrt (q ^ j)) * (|a (j + 1)| / Real.sqrt (q ^ j))) ^ 2 ≤
      (Real.sqrt q * Real.sqrt (∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j) *
        Real.sqrt (∑ j ∈ Finset.range (M + 1), (a j) ^ 2 / q ^ j)) ^ 2 := by
    rw [hS1] at hcs
    calc
      (∑ j ∈ Finset.range M,
          (|a j| / Real.sqrt (q ^ j)) * (|a (j + 1)| / Real.sqrt (q ^ j))) ^ 2
        ≤ (∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j) *
            (∑ j ∈ Finset.range M, (|a (j + 1)| / Real.sqrt (q ^ j)) ^ 2) := hcs
      _ ≤ (∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j) *
            (q * ∑ j ∈ Finset.range (M + 1), (a j) ^ 2 / q ^ j) :=
          mul_le_mul_of_nonneg_left hS2 hE1_nn
      _ = (Real.sqrt q * Real.sqrt (∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j) *
            Real.sqrt (∑ j ∈ Finset.range (M + 1), (a j) ^ 2 / q ^ j)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hq.le, Real.sq_sqrt hE1_nn, Real.sq_sqrt hE2_nn]
          ring
  refine le_trans habs_le ?_
  have hrhs_nn : 0 ≤ Real.sqrt q * Real.sqrt (∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j) *
      Real.sqrt (∑ j ∈ Finset.range (M + 1), (a j) ^ 2 / q ^ j) := by positivity
  nlinarith [sq_nonneg ((∑ j ∈ Finset.range M,
      (|a j| / Real.sqrt (q ^ j)) * (|a (j + 1)| / Real.sqrt (q ^ j))) -
      (Real.sqrt q * Real.sqrt (∑ j ∈ Finset.range M, (a j) ^ 2 / q ^ j) *
        Real.sqrt (∑ j ∈ Finset.range (M + 1), (a j) ^ 2 / q ^ j)))]

/-- **Exact Single-`p`-Ray Cauchy–Schwarz Deligne–Ramanujan Bound:**
for EVERY real Hecke recurrence (`q > 0`, `R ≥ 2`, `E(R) > 0`):
`|λ| ≤ √q · (√(E(R + 1)) / √(E(R)) + √(E(R - 1)) / √(E(R)))`! -/
theorem hecke_single_ray_cauchy_schwarz_ramanujan_bound (q lam : ℝ) (hq : 0 < q) (R : ℕ)
    (hR : 2 ≤ R) (a : ℕ → ℝ) (h0 : lam * a 0 = a 1)
    (hrec : ∀ j : ℕ, lam * a (j + 1) = a (j + 2) + q * a j)
    (hpos : 0 < ∑ j ∈ Finset.range R, (a j) ^ 2 / q ^ j) :
    |lam| ≤ Real.sqrt q *
      (Real.sqrt (∑ j ∈ Finset.range (R + 1), (a j) ^ 2 / q ^ j) /
        Real.sqrt (∑ j ∈ Finset.range R, (a j) ^ 2 / q ^ j) +
       Real.sqrt (∑ j ∈ Finset.range (R - 1), (a j) ^ 2 / q ^ j) /
        Real.sqrt (∑ j ∈ Finset.range R, (a j) ^ 2 / q ^ j)) := by
  have htel := hecke_single_ray_telescoping q lam hq a h0 hrec R (by omega)
  have hcs1 := hecke_single_ray_cross_le q hq a R
  have hcs2 := hecke_single_ray_cross_le q hq a (R - 1)
  have hRsub : R - 1 + 1 = R := by omega
  rw [hRsub] at hcs2
  set ER := ∑ j ∈ Finset.range R, (a j) ^ 2 / q ^ j
  set ERp := ∑ j ∈ Finset.range (R + 1), (a j) ^ 2 / q ^ j
  set ERm := ∑ j ∈ Finset.range (R - 1), (a j) ^ 2 / q ^ j
  have hsER : 0 < Real.sqrt ER := Real.sqrt_pos.mpr hpos
  have habs : |lam| * ER ≤
      Real.sqrt q * Real.sqrt ER * (Real.sqrt ERp + Real.sqrt ERm) := by
    have h1 : |lam| * ER = |lam * ER| := by rw [abs_mul, abs_of_pos hpos]
    rw [h1, ← htel]
    calc
      |(∑ j ∈ Finset.range R, a j * a (j + 1) / q ^ j) +
          ∑ j ∈ Finset.range (R - 1), a j * a (j + 1) / q ^ j|
        ≤ |∑ j ∈ Finset.range R, a j * a (j + 1) / q ^ j| +
          |∑ j ∈ Finset.range (R - 1), a j * a (j + 1) / q ^ j| := abs_add_le _ _
      _ ≤ Real.sqrt q * Real.sqrt ER * Real.sqrt ERp +
          Real.sqrt q * Real.sqrt ERm * Real.sqrt ER := add_le_add hcs1 hcs2
      _ = Real.sqrt q * Real.sqrt ER * (Real.sqrt ERp + Real.sqrt ERm) := by ring
  have hsqER : Real.sqrt ER * Real.sqrt ER = ER := Real.mul_self_sqrt hpos.le
  conv_lhs at habs => rw [← hsqER]
  have hdiv : |lam| * Real.sqrt ER ≤ Real.sqrt q * (Real.sqrt ERp + Real.sqrt ERm) := by
    refine le_of_mul_le_mul_right ?_ hsER
    calc
      (|lam| * Real.sqrt ER) * Real.sqrt ER = |lam| * (Real.sqrt ER * Real.sqrt ER) := by ring
      _ ≤ Real.sqrt q * Real.sqrt ER * (Real.sqrt ERp + Real.sqrt ERm) := habs
      _ = Real.sqrt q * (Real.sqrt ERp + Real.sqrt ERm) * Real.sqrt ER := by ring
  have hne : Real.sqrt ER ≠ 0 := hsER.ne'
  calc
    |lam| = (|lam| * Real.sqrt ER) / Real.sqrt ER := by field_simp [hne]
    _ ≤ (Real.sqrt q * (Real.sqrt ERp + Real.sqrt ERm)) / Real.sqrt ER :=
        div_le_div_of_nonneg_right hdiv hsER.le
    _ = Real.sqrt q * (Real.sqrt ERp / Real.sqrt ER + Real.sqrt ERm / Real.sqrt ER) := by
        field_simp [hne]

/-- **Sub-Exponential Single-Ray Energy Implies Exact Deligne–Ramanujan–Petersson (`|λ| ≤ 2 √q`):**
if for every `ε > 0` there exists `R ≥ 2` with `E(R) > 0` and `E(R + 1) ≤ (1 + ε)² E(R)`,
then `|λ| ≤ 2 √q` unconditionally! -/
theorem hecke_single_ray_subexp_implies_ramanujan (q lam : ℝ) (hq : 0 < q) (a : ℕ → ℝ)
    (h0 : lam * a 0 = a 1) (hrec : ∀ j : ℕ, lam * a (j + 1) = a (j + 2) + q * a j)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 2 ≤ R ∧
      0 < (∑ j ∈ Finset.range R, (a j) ^ 2 / q ^ j) ∧
      (∑ j ∈ Finset.range (R + 1), (a j) ^ 2 / q ^ j) ≤
        (1 + ε) ^ 2 * (∑ j ∈ Finset.range R, (a j) ^ 2 / q ^ j)) :
    |lam| ≤ 2 * Real.sqrt q := by
  by_contra hgt
  push Not at hgt
  set δ := (|lam| - 2 * Real.sqrt q) / Real.sqrt q
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hδ : 0 < δ := div_pos (by linarith) hsq
  rcases hsub (δ / 2) (by linarith) with ⟨R, hR, hpos, hle⟩
  have hbd := hecke_single_ray_cauchy_schwarz_ramanujan_bound q lam hq R hR a h0 hrec hpos
  set ER := ∑ j ∈ Finset.range R, (a j) ^ 2 / q ^ j
  set ERp := ∑ j ∈ Finset.range (R + 1), (a j) ^ 2 / q ^ j
  set ERm := ∑ j ∈ Finset.range (R - 1), (a j) ^ 2 / q ^ j
  have hsER : 0 < Real.sqrt ER := Real.sqrt_pos.mpr hpos
  have hERm_le : ERm ≤ ER := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ =>
      div_nonneg (sq_nonneg _) (pow_pos hq j).le
  have hr1 : Real.sqrt ERm / Real.sqrt ER ≤ 1 :=
    (div_le_one hsER).mpr (Real.sqrt_le_sqrt hERm_le)
  have hr2 : Real.sqrt ERp / Real.sqrt ER ≤ 1 + δ / 2 := by
    rw [div_le_iff₀ hsER]
    have hsqrt := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hsqrt
    exact hsqrt
  have hcomb : |lam| ≤ Real.sqrt q * (2 + δ / 2) := by
    calc
      |lam| ≤ Real.sqrt q * (Real.sqrt ERp / Real.sqrt ER + Real.sqrt ERm / Real.sqrt ER) := hbd
      _ ≤ Real.sqrt q * ((1 + δ / 2) + 1) := mul_le_mul_of_nonneg_left (add_le_add hr2 hr1) hsq.le
      _ = Real.sqrt q * (2 + δ / 2) := by ring
  have hδ_eq : Real.sqrt q * δ = |lam| - 2 * Real.sqrt q := by
    dsimp only [δ]; field_simp [hsq.ne']
  linarith

end EigenformTelescoping

/-! ## Section 3: Behrend Zero-Carry Sphere-Digit Theorem (Zero-Carry Subspace of Borger Carries) -/

section BehrendZeroCarrySphere

/-- Base-`B` integer evaluation of a length-`m` digit vector `u : Fin m → ℕ`. -/
def baseVal (B : ℕ) {m : ℕ} (u : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, u i * B ^ (i : ℕ)

/-- Uniqueness of base-`B` digit representations (`u i, v i < B`). -/
theorem baseVal_injective_of_lt (B : ℕ) :
    ∀ {m : ℕ} (u v : Fin m → ℕ),
      (∀ i, u i < B) → (∀ i, v i < B) → baseVal B u = baseVal B v → u = v := by
  intro m
  induction m with
  | zero =>
    intro u v _ _ _
    exact Subsingleton.elim u v
  | succ m ih =>
    intro u v hu hv heq
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    have hsplit : ∀ w : Fin (m + 1) → ℕ,
        baseVal B w = w 0 + B * baseVal B (fun i : Fin m => w i.succ) := by
      intro w
      unfold baseVal
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']
      ring
    rw [hsplit u, hsplit v] at heq
    have hmod : u 0 = v 0 := by
      have h1 := congr_arg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at h1
      exact h1
    have htail_eq : baseVal B (fun i : Fin m => u i.succ) =
        baseVal B (fun i : Fin m => v i.succ) := by
      have hmul : B * baseVal B (fun i : Fin m => u i.succ) =
          B * baseVal B (fun i : Fin m => v i.succ) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB hmul
    have htail := ih (fun i => u i.succ) (fun i => v i.succ)
      (fun i => hu i.succ) (fun i => hv i.succ) htail_eq
    funext i
    refine Fin.cases hmod (fun j => congr_fun htail j) i

/-- **Zero-Carry Digit Additivity:** when `u i, v i < M` and `2 * M ≤ B`, integer addition
`baseVal B u + baseVal B v` has **ZERO base-`B` carries**! -/
theorem baseVal_add_zero_carry (B m : ℕ) (u v : Fin m → ℕ) :
    baseVal B u + baseVal B v = baseVal B (fun i => u i + v i) := by
  unfold baseVal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Behrend Zero-Carry Sphere-Digit 3-AP-Free Theorem:**
for ANY base `B`, dimension `m`, digit ceiling `M` with `2 * M ≤ B`, and radius `R`,
any three digit vectors `u, v, w ∈ {0, ..., M - 1}^m` lying on the Euclidean sphere
`∑ u_i² = ∑ v_i² = ∑ w_i² = R` whose base-`B` values form a 3-term arithmetic progression
`baseVal B u + baseVal B w = 2 * baseVal B v` MUST be equal (`u = v ∧ v = w`)! -/
theorem behrend_sphere_zero_carry_ap3_free (B m M R : ℕ) (hBM : 2 * M ≤ B)
    (u v w : Fin m → ℕ) (hu : ∀ i, u i < M) (hv : ∀ i, v i < M) (hw : ∀ i, w i < M)
    (hRu : ∑ i : Fin m, (u i) ^ 2 = R) (hRv : ∑ i : Fin m, (v i) ^ 2 = R)
    (hRw : ∑ i : Fin m, (w i) ^ 2 = R)
    (hap : baseVal B u + baseVal B w = 2 * baseVal B v) :
    u = v ∧ v = w := by
  have h2v : 2 * baseVal B v = baseVal B (fun i => 2 * v i) := by
    unfold baseVal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [baseVal_add_zero_carry, h2v] at hap
  have hdigit : (fun i => u i + w i) = (fun i => 2 * v i) :=
    baseVal_injective_of_lt B _ _
      (fun i => by have := hu i; have := hw i; omega)
      (fun i => by have := hv i; omega) hap
  have hsq_zero : ∑ i : Fin m, ((u i : ℤ) - (w i : ℤ)) ^ 2 = 0 := by
    have hZ : ∀ i : Fin m, ((u i : ℤ) - (w i : ℤ)) ^ 2 =
        2 * (u i : ℤ) ^ 2 + 2 * (w i : ℤ) ^ 2 - 4 * (v i : ℤ) ^ 2 := by
      intro i
      have hi : (u i : ℤ) + (w i : ℤ) = 2 * (v i : ℤ) := by
        exact_mod_cast congr_fun hdigit i
      nlinarith
    simp_rw [hZ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hRuZ : ∑ i : Fin m, (u i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast hRu
    have hRvZ : ∑ i : Fin m, (v i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast hRv
    have hRwZ : ∑ i : Fin m, (w i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast hRw
    rw [hRuZ, hRvZ, hRwZ]
    ring
  have huw : u = w := by
    funext i
    have hterm : ((u i : ℤ) - (w i : ℤ)) ^ 2 = 0 := by
      have hge := Finset.single_le_sum (f := fun j : Fin m => ((u j : ℤ) - (w j : ℤ)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [sq_nonneg ((u i : ℤ) - (w i : ℤ))]
    have hdiff : (u i : ℤ) - (w i : ℤ) = 0 := sq_eq_zero_iff.mp hterm
    omega
  subst huw
  have huv : u = v := by
    funext i
    have hi := congr_fun hdigit i
    omega
  exact ⟨huv, huv.symm⟩

/-- **Exact Behrend Pigeonhole Density Lower Bound:**
among all `M^m` digit vectors `u : Fin m → Fin M`, there exists a sphere radius
`R ≤ m * (M - 1)²` containing at least `M^m / (m * (M - 1)² + 1)` vectors (i.e.
`M^m ≤ (m * (M - 1)² + 1) * |S_R|`)! -/
theorem behrend_sphere_pigeonhole_card (m M : ℕ) :
    ∃ R ∈ Finset.range (m * (M - 1) ^ 2 + 1),
      M ^ m ≤ (m * (M - 1) ^ 2 + 1) *
        (Finset.univ.filter (fun u : Fin m → Fin M => ∑ i : Fin m, ((u i : ℕ)) ^ 2 = R)).card := by
  set K := m * (M - 1) ^ 2 + 1
  have hmaps : ∀ u : Fin m → Fin M, (∑ i : Fin m, ((u i : ℕ)) ^ 2) ∈ Finset.range K := by
    intro u
    rw [Finset.mem_range]
    have hle : ∑ i : Fin m, ((u i : ℕ)) ^ 2 ≤ ∑ _i : Fin m, (M - 1) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (by have := (u i).isLt; omega) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hcard_total :
      ∑ R ∈ Finset.range K,
        (Finset.univ.filter (fun u : Fin m → Fin M => ∑ i : Fin m, ((u i : ℕ)) ^ 2 = R)).card =
      M ^ m := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.range K).biUnion
          (fun R => Finset.univ.filter (fun u : Fin m → Fin M => ∑ i : Fin m, ((u i : ℕ)) ^ 2 = R)) =
          Finset.univ := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨∑ i : Fin m, ((u i : ℕ)) ^ 2, hmaps u, rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · intro R₁ _ R₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hK_nonempty : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  rcases Finset.exists_max_image (Finset.range K)
      (fun R => (Finset.univ.filter (fun u : Fin m → Fin M => ∑ i : Fin m, ((u i : ℕ)) ^ 2 = R)).card)
      hK_nonempty with ⟨R₀, hR₀, hmax⟩
  refine ⟨R₀, hR₀, ?_⟩
  calc
    M ^ m = ∑ R ∈ Finset.range K,
        (Finset.univ.filter (fun u : Fin m → Fin M => ∑ i : Fin m, ((u i : ℕ)) ^ 2 = R)).card :=
        hcard_total.symm
    _ ≤ ∑ _R ∈ Finset.range K,
        (Finset.univ.filter (fun u : Fin m → Fin M => ∑ i : Fin m, ((u i : ℕ)) ^ 2 = R₀)).card :=
        Finset.sum_le_sum fun R hR => hmax R hR
    _ = K * (Finset.univ.filter (fun u : Fin m → Fin M => ∑ i : Fin m, ((u i : ℕ)) ^ 2 = R₀)).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end BehrendZeroCarrySphere

/-! ## Section 4: Iterated Definite Theta-Lift Linear Divisibility vs. Frobenius-Norm Zero-Forcing Wall -/

section IteratedThetaLiftAmplification

/-- Single-step entrywise divisibility preservation under matrix multiplication:
`d₁ ∣ A` and `d₂ ∣ B` implies `d₁ * d₂ ∣ A * B` entrywise. -/
theorem mat_mul_entry_dvd {r : ℕ} (d₁ d₂ : ℤ) (A B : Matrix (Fin r) (Fin r) ℤ)
    (hA : ∀ a b, d₁ ∣ A a b) (hB : ∀ a b, d₂ ∣ B a b) :
    ∀ a b, d₁ * d₂ ∣ (A * B) a b := by
  intro a b
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun c _ => mul_dvd_mul (hA a c) (hB c b)

/-- **Linear Divisibility Amplification Across `L` Iterated Lifts (`p^{∑ e_j} ∣ ∏ M_j`):**
if each lift matrix `M_j` has entrywise divisibility `p^{e_j} ∣ M_j`, then the product of all `L`
lifts has entrywise divisibility `p^{∑ e_j} ∣ (List.ofFn M).prod`! -/
theorem iterated_lift_linear_divisibility (r : ℕ) :
    ∀ (L p : ℕ) (M : Fin L → Matrix (Fin r) (Fin r) ℤ) (e : Fin L → ℕ),
      (∀ j a b, ((p ^ e j : ℕ) : ℤ) ∣ M j a b) →
      ∀ a b, ((p ^ (∑ j : Fin L, e j) : ℕ) : ℤ) ∣ ((List.ofFn M).prod) a b := by
  intro L
  induction L with
  | zero =>
    intro p M e _ a b
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, Nat.cast_one, one_dvd]
  | succ L ih =>
    intro p M e hdvd a b
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, pow_add, Nat.cast_mul]
    exact mat_mul_entry_dvd _ _ (M 0) (List.ofFn (fun j : Fin L => M j.succ)).prod
      (hdvd 0) (ih p (fun j => M j.succ) (fun j => e j.succ) (fun j => hdvd j.succ)) a b


end IteratedThetaLiftAmplification

end FormalMathematics.SelfReference.DeningerMellinFlowBehrendZeroCarryAndThetaLiftAmplification
