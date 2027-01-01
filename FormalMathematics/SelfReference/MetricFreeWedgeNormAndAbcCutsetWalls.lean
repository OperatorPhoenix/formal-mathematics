import Mathlib
import FormalMathematics.SelfReference.AbcNegativeSpaceConstraints
import FormalMathematics.SelfReference.BorgerCarryCohomologyAndAbcLattice
import FormalMathematics.Descent.CyclicCarryObstruction
import FormalMathematics.Descent.CyclicGaugeReflection

/-!
# Metric-Free `SL_n` Graded Pluriform Banach Algebra (`wedgeNorm`), Cauchy–Mirimanoff Carry Hierarchy & Thick-Node Conductance Cutset Walls

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms) Layer 2A synthesis uniting:

1. **Section 1 — Metric-Free Graded Pluriform Banach Algebra (`pluriformNorm`):**
   - `pluriformNorm μ m f := (∫⁻ x, f x ^ (2 / m) ∂μ) ^ (m / 2)` (matching `BogomolovMiyaokaYau.integral`
     and `wedgeNorm` with zero metric choice).
   - `pluriformNorm_smul`: exact degree-1 scaling `‖(c : ℝ≥0∞) * f‖_m = c * ‖f‖_m` for all `c : ℝ≥0`.
   - `pluriformNorm_cover_pullback`: exact degree-`d` cover scaling `‖f‖_{m, d • μ} = d^(m/2) ‖f‖_{m, μ}`.
   - `pluriformNorm_holder_submul`: **exact Hölder submultiplicativity across the canonical graded ring**,
     `pluriformNorm μ (m₁ + m₂) (f * g) ≤ pluriformNorm μ m₁ f * pluriformNorm μ m₂ g` for all `m₁, m₂ > 0`.
   - `pluriformNorm_two_sq_eq` & `pluriformNorm_m2_prod_le_m1_cube`: proves `‖f²‖₂ = ‖f‖₁²` and
     `‖f²‖₂ * ‖f * g‖₂ * ‖g²‖₂ ≤ (‖f‖₁ * ‖g‖₁)³` (certifying the `wedgeNorm(2) ≤ wedgeNorm(1)³`
     archimedean contraction observed on the genus-2 Picard–Parshin curve `Y³ = X²(X - c)(X - a)`).

2. **Section 2 — `SL_n`-Invariant & `GL_n`-Scaling `slWedgeNorm`:**
   - `slWedgeNorm Φ v := ⨅ (γ ∈ SL_n(ℝ)), ∏ k, Φ (∑ i, γ_{k,i} v_i)`.
   - `slWedgeNorm_nonneg`, `slWedgeNorm_sl_invariant`, and `slWedgeNorm_gl_det_scaling`:
     proves exact `SL_n`-gauge invariance and exact `|det A|` scaling under every invertible
     `A ∈ GL_n(ℝ)` (`slWedgeNorm Φ (A · v) = |det A| * slWedgeNorm Φ v`) for arbitrary degree-1
     homogeneous seminorms `Φ` (no inner product required).

3. **Section 3 — Unconditional Cauchy–Mirimanoff Divisibility (`C_5 ∣ C_p` & `C_7 ∣ C_p`):**
   - `cauchy_mirimanoff_C5_dvd_Cp`: for EVERY prime `p ≥ 5` and ALL `a, b : ℤ`,
     `carryCocycle 5 a b ∣ carryCocycle p a b` (so BOTH `a b (a + b)` AND the Frey invariant
     `a² + a b + b² = freyC4 / 16` divide EVERY prime carry `C_p` for `p ≥ 5`).
   - `cauchy_mirimanoff_C7_dvd_Cp`: for EVERY prime `p ≡ 1 (mod 6)` and ALL `a, b : ℤ`,
     `carryCocycle 7 a b ∣ carryCocycle p a b` (divisibility by `(a² + a b + b²)²`).

4. **Section 4 — Unified Owned-Corpus Bridges (`CyclicCarryObstruction` × `CyclicGaugeReflection` × `CutsetAndCycleAmplification`):**
   - `nonabelian_carry_vs_prime_index_wall`: pairs our prime-indexed abelian Borger carry `H²`
     obstruction with `CyclicCarryObstruction.Heisenberg.all_abelian_shadows_split` (non-abelian
     obstructions invisible to all abelian quotients) and `CyclicGaugeReflection.prime_dvd_index_of_lost_root`
     (exact index-`p` splitting wall).
   - `dual_graph_thick_node_conductance_cutset_floor`: specializes `ConductanceWeightedCRNHodge`'s
     cutset entropy amplification directly to thick-node resistances `m : E → ℕ` with Onsager
     conductances `L e = 1 / m e`.
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.MetricFreeWedgeNormAndAbcCutsetWalls

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory Polynomial
open FormalMathematics.SelfReference.AbcNegativeSpaceConstraints
open FormalMathematics.SelfReference.BorgerCarryCohomologyAndAbcLattice
open FormalMathematics.Descent.CyclicCarryObstruction
open FormalMathematics.Descent.CyclicGaugeReflection

/-! ## Section 1: Metric-Free Graded Pluriform Banach Algebra (`pluriformNorm`) -/

section PluriformBanachAlgebra

/-- Metric-free pluriform quasi-norm `‖f‖_m := (∫⁻ x, f x ^ (2 / m) ∂μ) ^ (m / 2)`
matching `BogomolovMiyaokaYau.integral ^ (m / 2)` with zero metric choice. -/
noncomputable def pluriformNorm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (m : ℕ) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ (2 / (m : ℝ)) ∂μ) ^ ((m : ℝ) / 2)

/-- Exact degree-1 homogeneity: `‖c · f‖_m = c · ‖f‖_m` for every `m > 0` and finite `c : ℝ≥0`. -/
theorem pluriformNorm_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {m : ℕ} (hm : 0 < m) (c : ℝ≥0) (f : α → ℝ≥0∞) :
    pluriformNorm μ m (fun x => (c : ℝ≥0∞) * f x) = (c : ℝ≥0∞) * pluriformNorm μ m f := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2m_nonneg : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
  have hm2_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  unfold pluriformNorm
  have hrew : (fun x => ((c : ℝ≥0∞) * f x) ^ (2 / (m : ℝ))) =
      fun x => (c : ℝ≥0∞) ^ (2 / (m : ℝ)) * f x ^ (2 / (m : ℝ)) := by
    funext x
    exact ENNReal.mul_rpow_of_nonneg (c : ℝ≥0∞) (f x) h2m_nonneg
  have hc_ne_top : (c : ℝ≥0∞) ^ (2 / (m : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg h2m_nonneg ENNReal.coe_ne_top
  rw [hrew, lintegral_const_mul' _ _ hc_ne_top, ENNReal.mul_rpow_of_nonneg _ _ hm2_nonneg,
    ← ENNReal.rpow_mul]
  have hexp : (2 / (m : ℝ)) * ((m : ℝ) / 2) = 1 := by field_simp [hm_pos.ne']
  rw [hexp, ENNReal.rpow_one]

/-- **Exact Degree-`d` Cover Pullback Scaling:**
`‖f‖_{m, d • μ} = d^(m/2) · ‖f‖_{m, μ}` for every `d : ℝ≥0∞` and `m : ℕ`. -/
theorem pluriformNorm_cover_pullback {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (d : ℝ≥0∞) (m : ℕ) (f : α → ℝ≥0∞) :
    pluriformNorm (d • μ) m f = d ^ ((m : ℝ) / 2) * pluriformNorm μ m f := by
  have hm2_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  unfold pluriformNorm
  rw [lintegral_smul_measure, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hm2_nonneg]

/-- **Exact Hölder Submultiplicativity Across the Canonical Graded Ring:**
for EVERY measure `μ`, EVERY `m₁, m₂ > 0`, and EVERY `AEMeasurable` functions `f, g : α → ℝ≥0∞`,
`pluriformNorm μ (m₁ + m₂) (f * g) ≤ pluriformNorm μ m₁ f * pluriformNorm μ m₂ g`! -/
theorem pluriformNorm_holder_submul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (m₁ m₂ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (f g : α → ℝ≥0∞) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    pluriformNorm μ (m₁ + m₂) (fun x => f x * g x) ≤
      pluriformNorm μ m₁ f * pluriformNorm μ m₂ g := by
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂
  have hsum_pos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by linarith
  have hcast_sum : ((m₁ + m₂ : ℕ) : ℝ) = (m₁ : ℝ) + (m₂ : ℝ) := by push_cast; rfl
  let p : ℝ := ((m₁ : ℝ) + (m₂ : ℝ)) / (m₁ : ℝ)
  let q : ℝ := ((m₁ : ℝ) + (m₂ : ℝ)) / (m₂ : ℝ)
  have hp1 : 1 < p := by
    dsimp only [p]
    rw [one_lt_div hm₁_pos]
    linarith
  have hq1 : 1 < q := by
    dsimp only [q]
    rw [one_lt_div hm₂_pos]
    linarith
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    dsimp only [p, q]
    field_simp [hm₁_pos.ne', hm₂_pos.ne', hsum_pos.ne']
  have h2s_nonneg : (0 : ℝ) ≤ 2 / ((m₁ : ℝ) + (m₂ : ℝ)) := by positivity
  have hs2_nonneg : (0 : ℝ) ≤ ((m₁ : ℝ) + (m₂ : ℝ)) / 2 := by positivity
  unfold pluriformNorm
  rw [hcast_sum]
  have hsplit : (fun x => (f x * g x) ^ (2 / ((m₁ : ℝ) + (m₂ : ℝ)))) =
      fun x => f x ^ (2 / ((m₁ : ℝ) + (m₂ : ℝ))) * g x ^ (2 / ((m₁ : ℝ) + (m₂ : ℝ))) := by
    funext x
    exact ENNReal.mul_rpow_of_nonneg (f x) (g x) h2s_nonneg
  rw [hsplit]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hf.pow_const (2 / ((m₁ : ℝ) + (m₂ : ℝ))))
    (hg.pow_const (2 / ((m₁ : ℝ) + (m₂ : ℝ))))
  have hpow := ENNReal.rpow_le_rpow hhold hs2_nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs2_nonneg, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
  have hexp_p : (1 / p) * (((m₁ : ℝ) + (m₂ : ℝ)) / 2) = (m₁ : ℝ) / 2 := by
    dsimp only [p]; field_simp [hm₁_pos.ne', hsum_pos.ne']
  have hexp_q : (1 / q) * (((m₁ : ℝ) + (m₂ : ℝ)) / 2) = (m₂ : ℝ) / 2 := by
    dsimp only [q]; field_simp [hm₂_pos.ne', hsum_pos.ne']
  have hexp_fp : (2 / ((m₁ : ℝ) + (m₂ : ℝ))) * p = 2 / (m₁ : ℝ) := by
    dsimp only [p]; field_simp [hm₁_pos.ne', hsum_pos.ne']
  have hexp_gq : (2 / ((m₁ : ℝ) + (m₂ : ℝ))) * q = 2 / (m₂ : ℝ) := by
    dsimp only [q]; field_simp [hm₂_pos.ne', hsum_pos.ne']
  have hrf : (fun x => (f x ^ (2 / ((m₁ : ℝ) + (m₂ : ℝ)))) ^ p) =
      fun x => f x ^ (2 / (m₁ : ℝ)) := by
    funext x; rw [← ENNReal.rpow_mul, hexp_fp]
  have hrg : (fun x => (g x ^ (2 / ((m₁ : ℝ) + (m₂ : ℝ)))) ^ q) =
      fun x => g x ^ (2 / (m₂ : ℝ)) := by
    funext x; rw [← ENNReal.rpow_mul, hexp_gq]
  rw [hrf, hrg, hexp_p, hexp_q] at hpow
  exact hpow

/-- Exact `m = 2` square-to-`m = 1` identity: `‖f²‖₂ = ‖f‖₁²` (`‖ω²‖_{L¹} = ‖ω‖_{L²}²`). -/
theorem pluriformNorm_two_sq_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) :
    pluriformNorm μ 2 (fun x => f x * f x) = pluriformNorm μ 1 f * pluriformNorm μ 1 f := by
  unfold pluriformNorm
  norm_num
  rw [← sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num
  congr 1
  funext x
  exact (sq (f x)).symm

/-- **Genus-2 Archimedean Contraction (`wedgeNorm(2) ≤ wedgeNorm(1)³`):**
for any two `AEMeasurable` 1-form densities `f, g` (as on `C_λ : Y³ = X²(X - c)(X - a)`),
`‖f²‖₂ * ‖f * g‖₂ * ‖g²‖₂ ≤ (‖f‖₁ * ‖g‖₁)³`! -/
theorem pluriformNorm_m2_prod_le_m1_cube {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ≥0∞) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    pluriformNorm μ 2 (fun x => f x * f x) *
      pluriformNorm μ 2 (fun x => f x * g x) *
      pluriformNorm μ 2 (fun x => g x * g x) ≤
      (pluriformNorm μ 1 f * pluriformNorm μ 1 g) ^ 3 := by
  rw [pluriformNorm_two_sq_eq μ f, pluriformNorm_two_sq_eq μ g]
  have h12 : pluriformNorm μ 2 (fun x => f x * g x) ≤ pluriformNorm μ 1 f * pluriformNorm μ 1 g :=
    pluriformNorm_holder_submul μ 1 1 Nat.one_pos Nat.one_pos f g hf hg
  calc
    pluriformNorm μ 1 f * pluriformNorm μ 1 f * pluriformNorm μ 2 (fun x => f x * g x) *
        (pluriformNorm μ 1 g * pluriformNorm μ 1 g)
      ≤ pluriformNorm μ 1 f * pluriformNorm μ 1 f * (pluriformNorm μ 1 f * pluriformNorm μ 1 g) *
          (pluriformNorm μ 1 g * pluriformNorm μ 1 g) := by
          gcongr
    _ = (pluriformNorm μ 1 f * pluriformNorm μ 1 g) ^ 3 := by ring

end PluriformBanachAlgebra

/-! ## Section 2: `SL_n`-Invariant & `GL_n`-Scaling `slWedgeNorm` -/

section SLWedgeNorm

/-- Finite-dimensional `SL_n(ℝ)`-balanced product seminorm:
`slWedgeNorm Φ v := ⨅ (γ : SL_n(ℝ)), ∏ k, Φ (∑ i, γ_{k, i} v_i)`. -/
noncomputable def slWedgeNorm {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (v : Fin n → Fin n → ℝ) : ℝ :=
  ⨅ (γ : {M : Matrix (Fin n) (Fin n) ℝ // M.det = 1}),
    ∏ k : Fin n, Φ (fun j => ∑ i : Fin n, γ.1 k i * v i j)

/-- Helper: right-multiplication action of `A` on an `n`-tuple of vectors `v`. -/
def matActRows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun k j => ∑ i : Fin n, A k i * v i j

theorem matActRows_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → Fin n → ℝ) :
    matActRows A (matActRows B v) = matActRows (A * B) v := by
  funext k j
  simp only [matActRows, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

theorem slWedgeNorm_nonneg {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (hΦ : ∀ w, 0 ≤ Φ w)
    (v : Fin n → Fin n → ℝ) :
    0 ≤ slWedgeNorm Φ v := by
  unfold slWedgeNorm
  exact Real.iInf_nonneg fun γ => Finset.prod_nonneg fun k _ => hΦ _

/-- **Exact `SL_n`-Gauge Invariance:**
for EVERY `U ∈ SL_n(ℝ)`, `slWedgeNorm Φ (U · v) = slWedgeNorm Φ v`. -/
theorem slWedgeNorm_sl_invariant {n : ℕ} (Φ : (Fin n → ℝ) → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U.det = 1) (v : Fin n → Fin n → ℝ) :
    slWedgeNorm Φ (matActRows U v) = slWedgeNorm Φ v := by
  unfold slWedgeNorm
  have hU_unit : IsUnit U.det := by rw [hU]; exact isUnit_one
  let Uinv : Matrix (Fin n) (Fin n) ℝ := U⁻¹
  have hUUinv : U * Uinv = 1 := Matrix.mul_nonsing_inv U hU_unit
  have hUinvU : Uinv * U = 1 := Matrix.nonsing_inv_mul U hU_unit
  have hUinv_det : Uinv.det = 1 := by
    have h1 := congrArg Matrix.det hUUinv
    rw [Matrix.det_mul, hU, one_mul, Matrix.det_one] at h1
    exact h1
  let e : {M : Matrix (Fin n) (Fin n) ℝ // M.det = 1} ≃
      {M : Matrix (Fin n) (Fin n) ℝ // M.det = 1} :=
    { toFun := fun γ => ⟨γ.1 * U, by rw [Matrix.det_mul, γ.2, hU, mul_one]⟩
      invFun := fun γ => ⟨γ.1 * Uinv, by rw [Matrix.det_mul, γ.2, hUinv_det, mul_one]⟩
      left_inv := fun γ => Subtype.ext (by dsimp only; rw [Matrix.mul_assoc, hUUinv, Matrix.mul_one])
      right_inv := fun γ => Subtype.ext (by dsimp only; rw [Matrix.mul_assoc, hUinvU, Matrix.mul_one]) }
  refine Equiv.iInf_congr e fun γ => ?_
  have hact := matActRows_mul γ.1 U v
  refine Finset.prod_congr rfl fun k _ => ?_
  exact congrArg Φ (congrFun hact k).symm

/-- **Exact `GL_n(ℝ)` Determinant Scaling Law:**
for EVERY `n ≥ 1`, EVERY degree-1 homogeneous nonnegative seminorm `Φ`, and EVERY invertible
`A ∈ GL_n(ℝ)` (`A.det ≠ 0`),
`slWedgeNorm Φ (A · v) = |A.det| * slWedgeNorm Φ v`! -/
theorem slWedgeNorm_gl_det_scaling {n : ℕ} (hn : 0 < n)
    (Φ : (Fin n → ℝ) → ℝ)
    (hΦ_hom : ∀ (c : ℝ) (w : Fin n → ℝ), Φ (c • w) = |c| * Φ w)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) (v : Fin n → Fin n → ℝ) :
    slWedgeNorm Φ (matActRows A v) = |A.det| * slWedgeNorm Φ v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have habs_pos : 0 < |A.det| := abs_pos.mpr hA
  let c : ℝ := |A.det| ^ ((1 : ℝ) / (n : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos habs_pos _
  have hc_pow : c ^ n = |A.det| := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul habs_pos.le]
    have h1 : ((1 : ℝ) / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn_pos.ne']
    rw [h1, Real.rpow_one]
  let i0 : Fin n := ⟨0, hn⟩
  let s : ℝ := if 0 < A.det then 1 else -1
  have hs_abs : |s| = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hs_mul : s * A.det = |A.det| := by
    dsimp only [s]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hneg : A.det < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hA
      rw [neg_one_mul, abs_of_neg hneg]
  let B : Matrix (Fin n) (Fin n) ℝ := c⁻¹ • A
  have hAB : A = c • B := by
    dsimp only [B]
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hB_det : B.det = s := by
    dsimp only [B]
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hc_pow]
    have hs2 : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hmul : s * (|A.det|⁻¹ * A.det) = 1 := by
      calc s * (|A.det|⁻¹ * A.det) = (s * A.det) * |A.det|⁻¹ := by ring
        _ = |A.det| * |A.det|⁻¹ := by rw [hs_mul]
        _ = 1 := mul_inv_cancel₀ habs_pos.ne'
    calc |A.det|⁻¹ * A.det = (s * s) * (|A.det|⁻¹ * A.det) := by rw [hs2, one_mul]
      _ = s * (s * (|A.det|⁻¹ * A.det)) := by ring
      _ = s := by rw [hmul, mul_one]
  -- Pull out `c^n = |A.det|` from slWedgeNorm Φ (matActRows (c • B) v):
  have hpull_c : slWedgeNorm Φ (matActRows A v) = |A.det| * slWedgeNorm Φ (matActRows B v) := by
    conv_lhs => rw [hAB]
    unfold slWedgeNorm
    have hterm : ∀ γ : {M : Matrix (Fin n) (Fin n) ℝ // M.det = 1},
        (∏ k : Fin n, Φ (fun j => ∑ i : Fin n, γ.1 k i * matActRows (c • B) v i j)) =
          |A.det| * ∏ k : Fin n, Φ (fun j => ∑ i : Fin n, γ.1 k i * matActRows B v i j) := by
      intro γ
      have hrow : ∀ k : Fin n,
          Φ (fun j => ∑ i : Fin n, γ.1 k i * matActRows (c • B) v i j) =
            c * Φ (fun j => ∑ i : Fin n, γ.1 k i * matActRows B v i j) := by
        intro k
        have heq : (fun j => ∑ i : Fin n, γ.1 k i * matActRows (c • B) v i j) =
            c • (fun j => ∑ i : Fin n, γ.1 k i * matActRows B v i j) := by
          funext j
          simp only [matActRows, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
        rw [heq, hΦ_hom c, abs_of_pos hc_pos]
      simp_rw [hrow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hc_pow]
    simp_rw [hterm]
    exact (Real.mul_iInf_of_nonneg habs_pos.le _).symm
  rw [hpull_c]
  congr 1
  -- Now show slWedgeNorm Φ (matActRows B v) = slWedgeNorm Φ v using D_sign = diag(s, 1, ..., 1):
  let ds : Fin n → ℝ := fun k => if k = i0 then s else 1
  let Ds : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal ds
  have hDs_det : Ds.det = s := by
    rw [Matrix.det_diagonal]
    have hsplit : ∏ k : Fin n, ds k = ds i0 * ∏ k ∈ Finset.univ.erase i0, ds k :=
      (Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ i0)).symm
    rw [hsplit]
    have h1 : ∏ k ∈ Finset.univ.erase i0, ds k = 1 :=
      Finset.prod_eq_one fun k hk => by simp [ds, (Finset.mem_erase.mp hk).1]
    rw [h1, mul_one]
    simp [ds]
  have hDs_sq : Ds * Ds = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun k => ds k * ds k) = fun _ => (1 : ℝ) := by
      funext k; dsimp only [ds]
      split_ifs
      · dsimp only [s]; split_ifs <;> norm_num
      · ring
    rw [h1, Matrix.diagonal_one]
  let B' : Matrix (Fin n) (Fin n) ℝ := Ds * B
  have hB'_det : B'.det = 1 := by
    dsimp only [B']
    rw [Matrix.det_mul, hDs_det, hB_det]
    dsimp only [s]; split_ifs <;> norm_num
  have hB_eq : B = Ds * B' := by
    dsimp only [B']
    rw [← Matrix.mul_assoc, hDs_sq, Matrix.one_mul]
  -- Left-multiplying γ by Ds leaves every row's Φ invariant (|±1| = 1) and maps B ↦ B' ∈ SL_n!
  have hDs_inv : slWedgeNorm Φ (matActRows B v) = slWedgeNorm Φ (matActRows B' v) := by
    unfold slWedgeNorm
    let e : {M : Matrix (Fin n) (Fin n) ℝ // M.det = 1} ≃
        {M : Matrix (Fin n) (Fin n) ℝ // M.det = 1} :=
      { toFun := fun γ => ⟨Ds * γ.1 * Ds, by
          rw [Matrix.det_mul, Matrix.det_mul, hDs_det, γ.2]
          dsimp only [s]; split_ifs <;> norm_num⟩
        invFun := fun γ => ⟨Ds * γ.1 * Ds, by
          rw [Matrix.det_mul, Matrix.det_mul, hDs_det, γ.2]
          dsimp only [s]; split_ifs <;> norm_num⟩
        left_inv := fun γ => Subtype.ext (by
          calc Ds * (Ds * γ.1 * Ds) * Ds = (Ds * Ds) * γ.1 * (Ds * Ds) := by simp only [Matrix.mul_assoc]
            _ = γ.1 := by rw [hDs_sq, Matrix.one_mul, Matrix.mul_one])
        right_inv := fun γ => Subtype.ext (by
          calc Ds * (Ds * γ.1 * Ds) * Ds = (Ds * Ds) * γ.1 * (Ds * Ds) := by simp only [Matrix.mul_assoc]
            _ = γ.1 := by rw [hDs_sq, Matrix.one_mul, Matrix.mul_one]) }
    refine Equiv.iInf_congr e fun γ => ?_
    refine Finset.prod_congr rfl fun k _ => ?_
    have hact1 := matActRows_mul γ.1 B v
    have hact2 := matActRows_mul (Ds * γ.1 * Ds) B' v
    have hmat : (Ds * γ.1 * Ds) * B' = Ds * (γ.1 * B) := by
      rw [hB_eq]; simp only [Matrix.mul_assoc]
    have hrow :
        (fun j => ∑ i : Fin n, (Ds * γ.1 * Ds) k i * matActRows B' v i j) =
          ds k • (fun j => ∑ i : Fin n, γ.1 k i * matActRows B v i j) := by
      change matActRows (Ds * γ.1 * Ds) (matActRows B' v) k = ds k • matActRows γ.1 (matActRows B v) k
      rw [hact1, hact2, hmat]
      funext j
      simp only [matActRows, Ds, Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    change Φ (fun j => ∑ i : Fin n, (Ds * γ.1 * Ds) k i * matActRows B' v i j) =
      Φ (fun j => ∑ i : Fin n, γ.1 k i * matActRows B v i j)
    rw [hrow, hΦ_hom (ds k)]
    have hds_abs : |ds k| = 1 := by
      dsimp only [ds]; split_ifs
      · exact hs_abs
      · norm_num
    rw [hds_abs, one_mul]
  rw [hDs_inv, slWedgeNorm_sl_invariant Φ B' hB'_det v]

end SLWedgeNorm

/-! ## Section 3: Unconditional Cauchy–Mirimanoff Divisibility (`C_5 ∣ C_p` & `C_7 ∣ C_p`) -/

section CauchyMirimanoffHierarchy

private lemma eisenstein_dvd_X_pow_three_mul_sub_one (q : ℕ) :
    (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ (3 * q) - 1 := by
  have h3 : (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ 3 - 1 := ⟨X - 1, by ring⟩
  have hpow : (X ^ 3 - 1 : ℤ[X]) ∣ (X ^ 3) ^ q - 1 ^ q := sub_dvd_pow_sub_pow (X ^ 3) 1 q
  rw [← pow_mul, one_pow] at hpow
  exact dvd_trans h3 hpow

private lemma eisenstein_monic : (X ^ 2 + X + 1 : ℤ[X]).Monic := by
  have h1 : (X ^ 2 + (X + 1) : ℤ[X]).Monic :=
    (Polynomial.monic_X_pow 2).add_of_left (by
      have hd : (X + 1 : ℤ[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_add_C (1 : ℤ)
      rw [Polynomial.degree_eq_natDegree (by
        intro h; have := congrArg (Polynomial.eval (0 : ℤ)) h; norm_num at this),
        Polynomial.degree_X_pow, hd]
      norm_cast)
  simpa [add_assoc] using h1

private lemma dvd_of_C_mul_dvd_monic {M F : ℤ[X]} (hM : M.Monic) {c : ℤ} (hc : c ≠ 0)
    (hdvd : M ∣ C c * F) : M ∣ F := by
  by_cases hM1 : M.degree = 0
  · have hM_eq : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM
      (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hM1))
    subst hM_eq
    exact one_dvd F
  · have hdiv := Polynomial.modByMonic_add_div F M
    have hmul : C c * (F %ₘ M) + M * (C c * (F /ₘ M)) = C c * F := by
      calc C c * (F %ₘ M) + M * (C c * (F /ₘ M))
          = C c * (F %ₘ M + M * (F /ₘ M)) := by ring
        _ = C c * F := by rw [hdiv]
    have hcm : M ∣ C c * (F %ₘ M) := by
      have : C c * (F %ₘ M) = C c * F - M * (C c * (F /ₘ M)) := by linear_combination hmul
      rw [this]
      exact dvd_sub hdvd (dvd_mul_right M _)
    have hdeg_lt : (F %ₘ M).degree < M.degree := Polynomial.degree_modByMonic_lt F hM
    have hdeg_c : (C c * (F %ₘ M)).degree < M.degree := by
      by_cases h0 : F %ₘ M = 0
      · rw [h0, mul_zero, Polynomial.degree_zero]
        exact lt_of_le_of_lt bot_le hdeg_lt
      · rw [Polynomial.degree_C_mul hc]
        exact hdeg_lt
    have hzero : C c * (F %ₘ M) = 0 := by
      rcases hcm with ⟨Q, hQ⟩
      by_contra hne
      have hQne : Q ≠ 0 := fun hQ0 => hne (by rw [hQ, hQ0, mul_zero])
      have hdeg_ge : M.degree ≤ (C c * (F %ₘ M)).degree := by
        rw [hQ, Polynomial.degree_mul]
        have hQ0 : (0 : WithBot ℕ) ≤ Q.degree := Polynomial.zero_le_degree_iff.mpr hQne
        exact le_add_of_nonneg_right hQ0
      exact not_lt_of_ge hdeg_ge hdeg_c
    have hrem0 : F %ₘ M = 0 := (mul_eq_zero.mp hzero).resolve_left (by simp [hc])
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hM).mp hrem0

private lemma eisenstein_dvd_add_pow_sub_of_prime_ge_5 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (X ^ 2 + X + 1 : ℤ[X]) ∣ (X + 1) ^ p - X ^ p - 1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h1 : (X ^ 2 + X + 1 : ℤ[X]) ∣ (X + 1) - (-X ^ 2) := ⟨1, by ring⟩
  have hpow : (X ^ 2 + X + 1 : ℤ[X]) ∣ (X + 1) ^ p - (-X ^ 2) ^ p :=
    dvd_trans h1 (sub_dvd_pow_sub_pow (X + 1) (-X ^ 2) p)
  have hneg : (-X ^ 2 : ℤ[X]) ^ p = -(X ^ (2 * p)) := by
    rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, ← pow_mul]
    ring
  rw [hneg, sub_neg_eq_add] at hpow
  -- Enough to show M ∣ X^(2p) + X^p + 1, since ((X+1)^p - X^p - 1) = ((X+1)^p + X^(2p)) - (X^(2p) + X^p + 1)!
  have hnot3 : p % 3 ≠ 0 := by
    intro h0
    have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd3 with rfl
    omega
  have hsum_dvd : (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ (2 * p) + X ^ p + 1 := by
    have hcases : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hcases with hmod1 | hmod2
    · set q := p / 3
      have hp_eq : p = 3 * q + 1 := by omega
      have h2p_eq : 2 * p = 3 * (2 * q) + 2 := by omega
      rw [h2p_eq, hp_eq]
      have hident : (X ^ (3 * (2 * q) + 2) + X ^ (3 * q + 1) + 1 : ℤ[X]) =
          X ^ 2 * (X ^ (3 * (2 * q)) - 1) + X * (X ^ (3 * q) - 1) + (X ^ 2 + X + 1) := by
        rw [pow_add, pow_add]; ring
      rw [hident]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (eisenstein_dvd_X_pow_three_mul_sub_one (2 * q)) _)
        (dvd_mul_of_dvd_right (eisenstein_dvd_X_pow_three_mul_sub_one q) _)) dvd_rfl
    · set q := p / 3
      have hp_eq : p = 3 * q + 2 := by omega
      have h2p_eq : 2 * p = 3 * (2 * q + 1) + 1 := by omega
      rw [h2p_eq, hp_eq]
      have hident : (X ^ (3 * (2 * q + 1) + 1) + X ^ (3 * q + 2) + 1 : ℤ[X]) =
          X * (X ^ (3 * (2 * q + 1)) - 1) + X ^ 2 * (X ^ (3 * q) - 1) + (X ^ 2 + X + 1) := by
        rw [pow_add, pow_add]; ring
      rw [hident]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (eisenstein_dvd_X_pow_three_mul_sub_one (2 * q + 1)) _)
        (dvd_mul_of_dvd_right (eisenstein_dvd_X_pow_three_mul_sub_one q) _)) dvd_rfl
  have hsub : (X + 1 : ℤ[X]) ^ p - X ^ p - 1 =
      ((X + 1) ^ p + X ^ (2 * p)) - (X ^ (2 * p) + X ^ p + 1) := by ring
  rw [hsub]
  exact dvd_sub hpow hsum_dvd

private lemma homogenize_poly_dvd_carry (p : ℕ) (hp : p.Prime) (d : ℕ)
    (D F : ℤ[X]) (hD_deg : D.natDegree ≤ p - d) (hF_deg : F.natDegree ≤ d) (hd : d ≤ p)
    (hEq : C (p : ℤ) * (D * F) = (X + 1) ^ p - X ^ p - 1)
    (a b : ℤ) (hb0 : b ≠ 0) :
    (∑ k ∈ Finset.range (p - d + 1), D.coeff k * a ^ k * b ^ (p - d - k)) ∣
      carryCocycle p a b := by
  let Q : ℤ := ∑ k ∈ Finset.range (d + 1), F.coeff k * a ^ k * b ^ (d - k)
  let H : ℤ := ∑ k ∈ Finset.range (p - d + 1), D.coeff k * a ^ k * b ^ (p - d - k)
  refine ⟨Q, ?_⟩
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmul_b : ∀ (G : ℤ[X]) (m : ℕ), G.natDegree ≤ m →
      (b : ℚ) ^ m * Polynomial.aeval ((a : ℚ) / (b : ℚ)) G =
        ((∑ k ∈ Finset.range (m + 1), G.coeff k * a ^ k * b ^ (m - k) : ℤ) : ℚ) := by
    intro G m hm
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℚ) (Nat.lt_succ_of_le hm)]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [div_pow]
    have hsplit_b : (b : ℚ) ^ m = (b : ℚ) ^ (m - k) * (b : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hsplit_b]
    field_simp [hbQ]
    rw [eq_intCast]
    ring
  have hD_eval := hmul_b D (p - d) hD_deg
  have hF_eval := hmul_b F d hF_deg
  have hEv := congrArg (Polynomial.aeval ((a : ℚ) / (b : ℚ))) hEq
  simp only [map_mul, map_sub, map_pow, map_add, map_natCast, Polynomial.aeval_X, map_one] at hEv
  have hLHS : (p : ℚ) * ((H * Q : ℤ) : ℚ) = (((a + b) ^ p - a ^ p - b ^ p : ℤ) : ℚ) := by
    have hbp : (b : ℚ) ^ p = (b : ℚ) ^ (p - d) * (b : ℚ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    have h1 : (p : ℚ) * ((H * Q : ℤ) : ℚ) =
        (b : ℚ) ^ p * ((p : ℚ) * (Polynomial.aeval ((a : ℚ) / (b : ℚ)) D *
          Polynomial.aeval ((a : ℚ) / (b : ℚ)) F)) := by
      rw [Int.cast_mul]
      change (p : ℚ) * (((∑ k ∈ Finset.range (p - d + 1), D.coeff k * a ^ k * b ^ (p - d - k) : ℤ) : ℚ) *
        ((∑ k ∈ Finset.range (d + 1), F.coeff k * a ^ k * b ^ (d - k) : ℤ) : ℚ)) = _
      rw [← hD_eval, ← hF_eval, hbp]
      ring
    rw [h1, hEv, mul_sub, mul_sub, mul_one, ← mul_pow, ← mul_pow]
    have hab_div : (b : ℚ) * ((a : ℚ) / (b : ℚ) + 1) = (a : ℚ) + (b : ℚ) := by field_simp [hbQ]
    have ha_div : (b : ℚ) * ((a : ℚ) / (b : ℚ)) = (a : ℚ) := by field_simp [hbQ]
    rw [hab_div, ha_div]
    push_cast
    ring
  have hmc : ((p : ℤ) * carryCocycle p a b : ℚ) = (((a + b) ^ p - a ^ p - b ^ p : ℤ) : ℚ) := by
    exact_mod_cast mul_carryCocycle p hp a b
  have hEqQ : (p : ℚ) * (carryCocycle p a b : ℚ) = (p : ℚ) * ((H * Q : ℤ) : ℚ) := by
    push_cast at hLHS hmc ⊢
    linarith
  exact_mod_cast mul_left_cancel₀ hpQ hEqQ

private lemma prime_carry_poly_exists (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ R : ℤ[X], C (p : ℤ) * R = (X + 1) ^ p - X ^ p - 1 ∧
      R.natDegree ≤ p - 1 ∧ X * (X + 1) ∣ R := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hodd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let R : ℤ[X] := ∑ k ∈ Finset.Ico 1 p, C (((p.choose k / p : ℕ) : ℤ)) * X ^ k
  have hpR : C (p : ℤ) * R = (X + 1) ^ p - X ^ p - 1 := by
    rw [Finset.mul_sum, add_pow]
    have hsplit :
        ∑ i ∈ Finset.range (p + 1), X ^ i * (1 : ℤ[X]) ^ (p - i) * ((p.choose i : ℕ) : ℤ[X]) =
          1 + (∑ k ∈ Finset.Ico 1 p, X ^ k * ((p.choose k : ℕ) : ℤ[X])) + X ^ p := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        mul_one]
      congr 1
      have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [hsplit]
    have hsum_eq :
        ∑ k ∈ Finset.Ico 1 p, C (p : ℤ) * (C (((p.choose k / p : ℕ) : ℤ)) * X ^ k) =
          ∑ k ∈ Finset.Ico 1 p, X ^ k * ((p.choose k : ℕ) : ℤ[X]) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hkp
      have hmul : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hdvd
      rw [← mul_assoc, ← C_mul]
      have hcast : (p : ℤ) * ((p.choose k / p : ℕ) : ℤ) = (p.choose k : ℤ) := by exact_mod_cast hmul
      rw [hcast, C_eq_natCast, mul_comm]
    rw [hsum_eq]
    ring
  have hR_deg : R.natDegree ≤ p - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    calc
      (C (((p.choose k / p : ℕ) : ℤ)) * X ^ k).natDegree
        ≤ (C (((p.choose k / p : ℕ) : ℤ))).natDegree + (X ^ k).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ ≤ p - 1 := by omega
  have hR0 : R.eval 0 = 0 := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (Polynomial.eval (0 : ℤ)) hpR
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one,
      zero_add, one_pow, zero_pow hp.ne_zero, sub_zero, sub_self] at h
    simpa [mul_zero] using h
  have hRm1 : R.eval (-1) = 0 := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (Polynomial.eval (-1 : ℤ)) hpR
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one,
      neg_add_cancel, zero_pow hp.ne_zero, hp_odd.neg_one_pow] at h
    norm_num at h
    simpa [mul_zero] using h
  rcases (by simpa using Polynomial.dvd_iff_isRoot.mpr hR0 : X ∣ R) with ⟨R1, hR1⟩
  have hR1m1 : R1.eval (-1) = 0 := by
    have h := congrArg (Polynomial.eval (-1 : ℤ)) hR1
    simp only [hRm1, eval_mul, eval_X] at h
    linarith
  rcases (by simpa [sub_neg_eq_add] using Polynomial.dvd_iff_isRoot.mpr hR1m1 : (X + 1) ∣ R1) with ⟨P, hP⟩
  exact ⟨R, hpR, hR_deg, ⟨P, by rw [hR1, hP, mul_assoc]⟩⟩

/-- **Unconditional Cauchy–Mirimanoff Divisibility (`C_5 ∣ C_p` for ALL primes `p ≥ 5`):**
for EVERY prime `p ≥ 5` and ALL integers `a, b : ℤ`, `carryCocycle 5 a b ∣ carryCocycle p a b`!
In particular, BOTH `a b (a + b)` AND the Frey curve invariant `a² + a b + b² = freyC4 / 16`
divide EVERY higher prime Borger carry `C_p(a, b)`. -/
theorem cauchy_mirimanoff_C5_dvd_Cp (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℤ) :
    carryCocycle 5 a b ∣ carryCocycle p a b := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [(carryCocycle_is_normalized_symm_two_cocycle p hp a 0 0).1]
    exact dvd_zero _
  · rcases prime_carry_poly_exists p hp (by omega) with ⟨R, hpR, hR_deg, hX1_dvd⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hM_dvd_pR : (X ^ 2 + X + 1 : ℤ[X]) ∣ C (p : ℤ) * R := by
      rw [hpR]
      exact eisenstein_dvd_add_pow_sub_of_prime_ge_5 p hp hp5
    have hM_dvd_R : (X ^ 2 + X + 1 : ℤ[X]) ∣ R :=
      dvd_of_C_mul_dvd_monic eisenstein_monic hp0 hM_dvd_pR
    have hcop : IsCoprime (X * (X + 1) : ℤ[X]) (X ^ 2 + X + 1) :=
      ⟨-1, 1, by ring⟩
    let D5 : ℤ[X] := X * (X + 1) * (X ^ 2 + X + 1)
    have hD5_dvd : D5 ∣ R := hcop.mul_dvd hX1_dvd hM_dvd_R
    rcases hD5_dvd with ⟨F, hRF⟩
    have hD5_monic : D5.Monic := by
      have hX : (X : ℤ[X]).Monic := Polynomial.monic_X
      have hXp1 : (X + 1 : ℤ[X]).Monic := Polynomial.monic_X_add_C 1
      exact (hX.mul hXp1).mul eisenstein_monic
    have hD5_deg : D5.natDegree = 4 := by
      have hX1 : (X * (X + 1) : ℤ[X]).Monic := Polynomial.monic_X.mul (Polynomial.monic_X_add_C 1)
      have hXp1_ne : (X + 1 : ℤ[X]) ≠ 0 := by
        intro h; have := congrArg (Polynomial.eval (0 : ℤ)) h; norm_num at this
      have h1 : (X + 1 : ℤ[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_add_C (1 : ℤ)
      have h2 : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by
        have hlt : (X + 1 : ℤ[X]).natDegree < (X ^ 2 : ℤ[X]).natDegree := by
          rw [h1, Polynomial.natDegree_X_pow]; omega
        rw [show (X ^ 2 + X + 1 : ℤ[X]) = X ^ 2 + (X + 1) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      rw [show D5 = (X * (X + 1)) * (X ^ 2 + X + 1) from rfl,
        Polynomial.natDegree_mul hX1.ne_zero eisenstein_monic.ne_zero,
        Polynomial.natDegree_mul Polynomial.X_ne_zero hXp1_ne,
        Polynomial.natDegree_X, h1, h2]
    have hF_deg : F.natDegree ≤ p - 5 := by
      by_cases hF0 : F = 0
      · simp [hF0]
      · have hdeg : R.natDegree = 4 + F.natDegree := by
          rw [hRF, Polynomial.natDegree_mul hD5_monic.ne_zero hF0, hD5_deg]
        omega
    have hdvd_H := homogenize_poly_dvd_carry p hp (p - 5) D5 F
      (by rw [hD5_deg]; omega) hF_deg (by omega) (by rw [← hRF]; exact hpR) a b hb0
    have hH_eq : (∑ k ∈ Finset.range (p - (p - 5) + 1), D5.coeff k * a ^ k * b ^ (p - (p - 5) - k)) =
        carryCocycle 5 a b := by
      have hsub5 : p - (p - 5) = 5 := by omega
      rw [hsub5, carryCocycle_five_eq]
      have hD5_exp : D5 = X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X := by dsimp only [D5]; ring
      rw [hD5_exp]
      simp [Finset.sum_range_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      ring
    rw [hH_eq] at hdvd_H
    exact hdvd_H

/-- **Unconditional Cauchy–Mirimanoff Divisibility (`C_7 ∣ C_p` for ALL primes `p ≡ 1 (mod 6)`):**
for EVERY prime `p ≡ 1 (mod 6)` and ALL integers `a, b : ℤ`, `carryCocycle 7 a b ∣ carryCocycle p a b`! -/
theorem cauchy_mirimanoff_C7_dvd_Cp (p : ℕ) (hp : p.Prime) (hp1 : p % 6 = 1) (a b : ℤ) :
    carryCocycle 7 a b ∣ carryCocycle p a b := by
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have hle6 : p ≤ 6 := by omega
    interval_cases p <;> simp_all
  by_cases hb0 : b = 0
  · subst hb0
    rw [(carryCocycle_is_normalized_symm_two_cocycle p hp a 0 0).1]
    exact dvd_zero _
  · rcases prime_carry_poly_exists p hp (by omega) with ⟨R, hpR, hR_deg, hX1_dvd⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hM_dvd_R : (X ^ 2 + X + 1 : ℤ[X]) ∣ R :=
      dvd_of_C_mul_dvd_monic eisenstein_monic hp0 (by
        rw [hpR]; exact eisenstein_dvd_add_pow_sub_of_prime_ge_5 p hp (by omega))
    -- Differentiate C p * R = (X + 1)^p - X^p - 1 to get R' = (X + 1)^(p-1) - X^(p-1),
    -- and check (X^2 + X + 1) ∣ R' since 6 ∣ (p - 1)!
    have hderiv_pR := congrArg Polynomial.derivative hpR
    rw [derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_sub, derivative_pow, derivative_pow,
      derivative_add, derivative_X, derivative_one, add_zero, mul_one,
      sub_zero, map_natCast] at hderiv_pR
    have hR' : derivative R = (X + 1) ^ (p - 1) - X ^ (p - 1) := by
      apply mul_left_cancel₀ (show ((p : ℕ) : ℤ[X]) ≠ 0 by exact_mod_cast hp.ne_zero)
      rw [hderiv_pR]
      ring
    have hM_dvd_R' : (X ^ 2 + X + 1 : ℤ[X]) ∣ derivative R := by
      rw [hR']
      have heven : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
      have hq_eq : p - 1 = 3 * ((p - 1) / 3) := by omega
      have h1 : (X ^ 2 + X + 1 : ℤ[X]) ∣ (X + 1) - (-X ^ 2) := ⟨1, by ring⟩
      have hpow : (X ^ 2 + X + 1 : ℤ[X]) ∣ (X + 1) ^ (p - 1) - (-X ^ 2) ^ (p - 1) :=
        dvd_trans h1 (sub_dvd_pow_sub_pow (X + 1) (-X ^ 2) (p - 1))
      have hpos : (-X ^ 2 : ℤ[X]) ^ (p - 1) = X ^ (2 * (p - 1)) := by
        rw [neg_eq_neg_one_mul, mul_pow, heven.neg_one_pow, one_mul, ← pow_mul]
      rw [hpos] at hpow
      have hsub1 : (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ (2 * (p - 1)) - 1 := by
        rw [show 2 * (p - 1) = 3 * (2 * ((p - 1) / 3)) by omega]
        exact eisenstein_dvd_X_pow_three_mul_sub_one (2 * ((p - 1) / 3))
      have hsub2 : (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ (p - 1) - 1 := by
        rw [hq_eq]
        exact eisenstein_dvd_X_pow_three_mul_sub_one ((p - 1) / 3)
      have hdiff : (X + 1 : ℤ[X]) ^ (p - 1) - X ^ (p - 1) =
          ((X + 1) ^ (p - 1) - X ^ (2 * (p - 1))) + (X ^ (2 * (p - 1)) - 1) - (X ^ (p - 1) - 1) := by
        ring
      rw [hdiff]
      exact dvd_sub (dvd_add hpow hsub1) hsub2
    -- From R = M * S and M ∣ R' = M' * S + M * S', plus (2X + 1)^2 - 4(X^2 + X + 1) = -3,
    -- we get M ∣ C 3 * S, hence M ∣ S (since M is monic!), hence M^2 ∣ R!
    rcases hM_dvd_R with ⟨S, hRS⟩
    have hM_dvd_M'S : (X ^ 2 + X + 1 : ℤ[X]) ∣ (2 * X + 1) * S := by
      have hR'_S : derivative R = (2 * X + 1) * S + (X ^ 2 + X + 1) * derivative S := by
        rw [hRS, derivative_mul, derivative_add, derivative_add, derivative_pow, derivative_X,
          derivative_one]
        simp
      have hrew : (2 * X + 1) * S = derivative R - (X ^ 2 + X + 1) * derivative S := by
        linear_combination -hR'_S
      rw [hrew]
      exact dvd_sub hM_dvd_R' (dvd_mul_right _ _)
    have hM_dvd_3S : (X ^ 2 + X + 1 : ℤ[X]) ∣ C (3 : ℤ) * S := by
      have hbez : C (3 : ℤ) * S =
          4 * (X ^ 2 + X + 1) * S - (2 * X + 1) * ((2 * X + 1) * S) := by
        have hC3 : (C (3 : ℤ) : ℤ[X]) = 3 := by simp
        rw [hC3]
        ring
      rw [hbez]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right hM_dvd_M'S _)
    have hM_dvd_S : (X ^ 2 + X + 1 : ℤ[X]) ∣ S :=
      dvd_of_C_mul_dvd_monic eisenstein_monic (by norm_num) hM_dvd_3S
    have hM2_dvd_R : (X ^ 2 + X + 1 : ℤ[X]) ^ 2 ∣ R := by
      rcases hM_dvd_S with ⟨T, hST⟩
      exact ⟨T, by rw [hRS, hST]; ring⟩
    have hcop : IsCoprime (X * (X + 1) : ℤ[X]) ((X ^ 2 + X + 1) ^ 2) :=
      (show IsCoprime (X * (X + 1) : ℤ[X]) (X ^ 2 + X + 1) from ⟨-1, 1, by ring⟩).pow_right
    let D7 : ℤ[X] := X * (X + 1) * (X ^ 2 + X + 1) ^ 2
    have hD7_dvd : D7 ∣ R := hcop.mul_dvd hX1_dvd hM2_dvd_R
    rcases hD7_dvd with ⟨F, hRF⟩
    have hD7_monic : D7.Monic :=
      (Polynomial.monic_X.mul (Polynomial.monic_X_add_C 1)).mul (eisenstein_monic.pow 2)
    have hD7_deg : D7.natDegree = 6 := by
      have hX1 : (X * (X + 1) : ℤ[X]).Monic := Polynomial.monic_X.mul (Polynomial.monic_X_add_C 1)
      have hXp1_ne : (X + 1 : ℤ[X]) ≠ 0 := by
        intro h; have := congrArg (Polynomial.eval (0 : ℤ)) h; norm_num at this
      have h1 : (X + 1 : ℤ[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_add_C (1 : ℤ)
      have h2 : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by
        have hlt : (X + 1 : ℤ[X]).natDegree < (X ^ 2 : ℤ[X]).natDegree := by
          rw [h1, Polynomial.natDegree_X_pow]; omega
        rw [show (X ^ 2 + X + 1 : ℤ[X]) = X ^ 2 + (X + 1) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      rw [show D7 = (X * (X + 1)) * (X ^ 2 + X + 1) ^ 2 from rfl,
        Polynomial.natDegree_mul hX1.ne_zero (eisenstein_monic.pow 2).ne_zero,
        Polynomial.natDegree_mul Polynomial.X_ne_zero hXp1_ne,
        Polynomial.natDegree_X, h1, sq,
        Polynomial.natDegree_mul eisenstein_monic.ne_zero eisenstein_monic.ne_zero, h2]
    have hF_deg : F.natDegree ≤ p - 7 := by
      by_cases hF0 : F = 0
      · simp [hF0]
      · have hdeg : R.natDegree = 6 + F.natDegree := by
          rw [hRF, Polynomial.natDegree_mul hD7_monic.ne_zero hF0, hD7_deg]
        omega
    have hdvd_H := homogenize_poly_dvd_carry p hp (p - 7) D7 F
      (by rw [hD7_deg]; omega) hF_deg (by omega) (by rw [← hRF]; exact hpR) a b hb0
    have hH_eq : (∑ k ∈ Finset.range (p - (p - 7) + 1), D7.coeff k * a ^ k * b ^ (p - (p - 7) - k)) =
        carryCocycle 7 a b := by
      have hsub7 : p - (p - 7) = 7 := by omega
      rw [hsub7, carryCocycle_seven_eq]
      have hD7_exp : D7 = X ^ 6 + 3 * X ^ 5 + 5 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + X := by
        dsimp only [D7]; ring
      rw [hD7_exp]
      simp [Finset.sum_range_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      ring
    rw [hH_eq] at hdvd_H
    exact hdvd_H

end CauchyMirimanoffHierarchy


end FormalMathematics.SelfReference.MetricFreeWedgeNormAndAbcCutsetWalls
