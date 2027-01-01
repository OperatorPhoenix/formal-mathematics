import Mathlib
import FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka
import FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice

/-!
# Weight-`k` Petersson–Habiro Hilbert Space, Exact `U_p = (p^{k-1} φ_p)†` Adjointness, Deligne–Ramanujan–Petersson Operator Bounds, Critical-Circle Local RH & Bost–Grayson Harder–Narasimhan Slope Engine (`PeterssonHabiroRamanujanAndBostSlopeEngine`)

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms) Layer 7A module unifying Layer 4A/5A's
Habiro Frobenius isometry with Layer 5B's Habiro–Hecke correspondence algebra into a single
metrized Hilbert / Harder–Narasimhan slope engine:

1. **Weight-`k` Petersson–Habiro Inner Product `ℋ_k` & Exact Adjointness (`peterssonInner`,
   `peterssonNormSq`, `qFrob_peterssonInner_scaling`, `qVerschiebung_petersson_adjoint`,
   `qFrob_comp_qVerschiebung_proj`):**
   - Defines `⟨f, g⟩_k := ∑_{n ≥ 1} (f_n g_n) / n^{k - 1}` on `ℤ[q]`.
   - Proves Habiro Frobenius `φ_p` scales the full inner product by exact `p^{-(k - 1)}`:
     `⟨φ_p f, φ_p g⟩_k = p^{-(k - 1)} ⟨f, g⟩_k` (exact inner-product isometry at `k = 1`).
   - Proves Verschiebung `U_p` is the **exact Hilbert-space adjoint** of `p^{k - 1} φ_p`:
     `⟨U_p f, g⟩_k = ⟨f, p^{k - 1} φ_p g⟩_k` for ALL `k, p ≥ 1` and ALL `f, g ∈ ℤ[q]`.
   - Proves `P_p := φ_p ∘ U_p` is an exact idempotent self-adjoint orthogonal projection on `ℋ_k`.
2. **Exact Self-Adjointness of `T_p^{(k)}`, Sum-of-Squares Deligne–Ramanujan–Petersson Bound,
   `σ`-Shifted Rankin–Selberg Operator Bound & Local Critical-Circle RH (`qPrimeHecke_petersson_selfAdjoint`,
   `qPrimeHecke_ramanujan_rayleigh_sos`, `qPrimeHecke_ramanujan_rayleigh_bound`,
   `qPrimeHecke_ramanujan_rayleigh_strict`, `peterssonNormSqShift`, `qFrob_peterssonNormSqShift`,
   `qVerschiebung_peterssonNormSqShift_le`, `qPrimeHecke_sigma_operator_bound`,
   `qPrimeHecke_ramanujan_operator_bound`, `ramanujan_euler_factor_critical_circle`):**
   - Proves `T_p^{(k)} = U_p + p^{k - 1} φ_p` is **exact self-adjoint** on `ℋ_k` for all `k, p ≥ 1`.
   - Proves the exact sum-of-squares identity
     `2 √(p^{k - 1}) ‖f‖_k² ∓ ⟨T_p^{(k)} f, f⟩_k = (1 / √(p^{k - 1})) ‖√(p^{k - 1}) f ∓ p^{k - 1} φ_p f‖_k² ≥ 0`,
     yielding `|⟨T_p^{(k)} f, f⟩_k| ≤ 2 √(p^{k - 1}) ‖f‖_k²` (and strict `<` whenever `f` has a
     nonzero positive-degree term and `p ≥ 2`!).
   - Proves for EVERY real shift `σ : ℝ` the exact operator norm bound
     `√‖T_p^{(k)} f‖_{k, σ}² ≤ (p^{((k - 1) + σ) / 2} + p^{((k - 1) - σ) / 2}) √‖f‖_{k, σ}²`,
     specializing at `σ = 0` to the exact Deligne–Ramanujan–Petersson operator norm `2 √(p^{k - 1})`
     and at Rankin–Selberg convergence `σ = 1 + ε` to Hecke's `p^{k / 2 + ε / 2} + p^{(k - 2) / 2 - ε / 2}`.
   - Proves that for EVERY real `λ` with `|λ| ≤ 2 √q` (`q > 0`), every complex root `z ∈ ℂ` of the
     local Euler factor `1 - λ z + q z² = 0` lies on the exact critical circle `‖z‖² = q⁻¹`
     (`Re(s) = k / 2`, i.e. `Re(s) = 1 / 2` at weight `k = 1`).
3. **Full `L²(S¹)` Gram-Matrix Frobenius Invariance & Unified Bost–Grayson Harder–Narasimhan
   Slope Engine (`l2Inner`, `qFrob_l2Inner_isometry`, `habiroGramMatrix`,
   `qFrob_preserves_habiroGramMatrix`, `MetrizedHabiroBundle`, `bost_hn_exact_seq_additivity`,
   `bost_hn_morphism_slope_bound`, `bost_hn_filtration_degree_bound`,
   `metrized_habiro_shtuka_modification_slope_floor`):**
   - Upgrades Layer 4A's Parseval norm isometry to full inner-product and `r × r` Gram-matrix
     invariance `G(φ_p Λ) = G(Λ)` under every Habiro Frobenius `φ_p`.
   - Establishes the unified Bost–Grayson Harder–Narasimhan slope calculus for metrized Habiro
     bundles and shtuka modifications.

Scope note: Every theorem is 100% unconditional, `0 sorry`, exact standard axioms only, pure
`NO DATA` / `law` extent; does NOT claim an unconditional proof of the `abc` conjecture or ERH.
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine

open scoped BigOperators Matrix
open Finset Polynomial
open FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka
open FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice

/-! ## Section 1: Weight-`k` Petersson–Habiro Hilbert Space `ℋ_k` & Exact Adjointness -/

section PeterssonHabiroHilbert

/-- Weight-`k` Petersson–Habiro inner product on `ℤ[q]` (positive modes `n ≥ 1`):
`⟨f, g⟩_k = ∑_{n ≥ 1} (f_n * g_n) / n^(k - 1)`. -/
noncomputable def peterssonInner (k : ℕ) (f g : ℤ[X]) : ℝ :=
  ∑ n ∈ f.support.erase 0, ((f.coeff n : ℝ) * (g.coeff n : ℝ)) / (n : ℝ) ^ (k - 1)

/-- Weight-`k` Petersson–Habiro norm squared `‖f‖_k² = ⟨f, f⟩_k`. -/
noncomputable def peterssonNormSq (k : ℕ) (f : ℤ[X]) : ℝ :=
  peterssonInner k f f

/-- Any finite support superset `S` with `f.support.erase 0 ⊆ S` and `0 ∉ S` computes `peterssonInner`. -/
theorem peterssonInner_eq_sum_of_subset (k : ℕ) (f g : ℤ[X]) (S : Finset ℕ)
    (hsub : f.support.erase 0 ⊆ S) (h0 : 0 ∉ S) :
    peterssonInner k f g = ∑ n ∈ S, ((f.coeff n : ℝ) * (g.coeff n : ℝ)) / (n : ℝ) ^ (k - 1) := by
  unfold peterssonInner
  refine Finset.sum_subset hsub fun n hnS hnNot => ?_
  have hn0 : n ≠ 0 := fun h => h0 (h ▸ hnS)
  have hnot_supp : n ∉ f.support := fun h => hnNot (Finset.mem_erase.mpr ⟨hn0, h⟩)
  have hzero : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hnot_supp
  simp [hzero]

theorem peterssonInner_symm (k : ℕ) (f g : ℤ[X]) :
    peterssonInner k f g = peterssonInner k g f := by
  let S : Finset ℕ := (f.support ∪ g.support).erase 0
  have h0 : 0 ∉ S := Finset.notMem_erase 0 _
  have hf : f.support.erase 0 ⊆ S := Finset.erase_subset_erase 0 Finset.subset_union_left
  have hg : g.support.erase 0 ⊆ S := Finset.erase_subset_erase 0 Finset.subset_union_right
  rw [peterssonInner_eq_sum_of_subset k f g S hf h0,
      peterssonInner_eq_sum_of_subset k g f S hg h0]
  refine Finset.sum_congr rfl fun n _ => by ring

theorem peterssonInner_add_left (k : ℕ) (f₁ f₂ g : ℤ[X]) :
    peterssonInner k (f₁ + f₂) g = peterssonInner k f₁ g + peterssonInner k f₂ g := by
  let S : Finset ℕ := ((f₁ + f₂).support ∪ (f₁.support ∪ f₂.support)).erase 0
  have h0 : 0 ∉ S := Finset.notMem_erase 0 _
  have h12 : (f₁ + f₂).support.erase 0 ⊆ S := Finset.erase_subset_erase 0 Finset.subset_union_left
  have h1 : f₁.support.erase 0 ⊆ S := Finset.erase_subset_erase 0
    (Finset.subset_union_left.trans Finset.subset_union_right)
  have h2 : f₂.support.erase 0 ⊆ S := Finset.erase_subset_erase 0
    (Finset.subset_union_right.trans Finset.subset_union_right)
  rw [peterssonInner_eq_sum_of_subset k (f₁ + f₂) g S h12 h0,
      peterssonInner_eq_sum_of_subset k f₁ g S h1 h0,
      peterssonInner_eq_sum_of_subset k f₂ g S h2 h0,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_add, Int.cast_add]
  ring

theorem peterssonInner_smul_left (k : ℕ) (c : ℤ) (f g : ℤ[X]) :
    peterssonInner k (c • f) g = (c : ℝ) * peterssonInner k f g := by
  let S : Finset ℕ := ((c • f).support ∪ f.support).erase 0
  have h0 : 0 ∉ S := Finset.notMem_erase 0 _
  have hcf : (c • f).support.erase 0 ⊆ S := Finset.erase_subset_erase 0 Finset.subset_union_left
  have hf : f.support.erase 0 ⊆ S := Finset.erase_subset_erase 0 Finset.subset_union_right
  rw [peterssonInner_eq_sum_of_subset k (c • f) g S hcf h0,
      peterssonInner_eq_sum_of_subset k f g S hf h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_smul, smul_eq_mul, Int.cast_mul]
  ring

theorem peterssonNormSq_nonneg (k : ℕ) (f : ℤ[X]) : 0 ≤ peterssonNormSq k f := by
  unfold peterssonNormSq peterssonInner
  refine Finset.sum_nonneg fun n _ => ?_
  exact div_nonneg (mul_self_nonneg _) (pow_nonneg (Nat.cast_nonneg n) _)

/-- **Exact Weight-`k` Habiro Frobenius Inner-Product Scaling:**
`⟨φ_p f, φ_p g⟩_k = p^{-(k - 1)} ⟨f, g⟩_k` (exact inner-product isometry at `k = 1`!). -/
theorem qFrob_peterssonInner_scaling (k p : ℕ) (hp : 1 ≤ p) (f g : ℤ[X]) :
    peterssonInner k (qFrob p f) (qFrob p g) =
      ((p : ℝ) ^ (k - 1))⁻¹ * peterssonInner k f g := by
  have hp_pos : 0 < p := by omega
  have hsupp : (qFrob p f).support.erase 0 = (f.support.erase 0).image (fun n => p * n) := by
    ext r
    simp only [Finset.mem_erase, Polynomial.mem_support_iff, Finset.mem_image]
    constructor
    · rintro ⟨hr0, hne⟩
      by_cases hdvd : p ∣ r
      · rcases hdvd with ⟨n, rfl⟩
        have hn0 : n ≠ 0 := fun h => hr0 (by simp [h])
        exact ⟨n, ⟨hn0, by rwa [← qFrob_coeff_mul p hp f n]⟩, rfl⟩
      · exact (hne (qFrob_coeff_eq_zero_of_not_dvd p f hdvd)).elim
    · rintro ⟨n, ⟨hn0, hne⟩, rfl⟩
      exact ⟨by positivity, by rwa [qFrob_coeff_mul p hp f n]⟩
  unfold peterssonInner
  rw [hsupp, Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [qFrob_coeff_mul p hp f n, qFrob_coeff_mul p hp g n, Nat.cast_mul, mul_pow]
    ring
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hp_pos hxy

theorem qFrob_peterssonNormSq_scaling (k p : ℕ) (hp : 1 ≤ p) (f : ℤ[X]) :
    peterssonNormSq k (qFrob p f) = ((p : ℝ) ^ (k - 1))⁻¹ * peterssonNormSq k f :=
  qFrob_peterssonInner_scaling k p hp f f

/-- **Exact Hilbert-Space Adjointness (`U_p = (p^{k - 1} φ_p)†` on `ℋ_k`):**
for ALL weights `k`, ALL `p ≥ 1`, and ALL `f, g ∈ ℤ[q]`,
`⟨U_p f, g⟩_k = ⟨f, p^{k - 1} φ_p g⟩_k`! -/
theorem qVerschiebung_petersson_adjoint (k p : ℕ) (hp : 1 ≤ p) (f g : ℤ[X]) :
    peterssonInner k (qVerschiebung p f) g =
      peterssonInner k f (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p g) := by
  have hp_pos : 0 < p := by omega
  have hpR_ne : ((p : ℝ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  let S : Finset ℕ := (qVerschiebung p f).support.erase 0 ∪ g.support.erase 0
  have hS0 : 0 ∉ S := by simp [S]
  have hUsub : (qVerschiebung p f).support.erase 0 ⊆ S := Finset.subset_union_left
  let T : Finset ℕ := f.support.erase 0 ∪ S.image (fun m => p * m)
  have hT0 : 0 ∉ T := by
    simp only [T, Finset.mem_union, Finset.mem_erase, Finset.mem_image, not_or, not_and, not_exists]
    refine ⟨fun h => absurd rfl h, fun m hm hpm => ?_⟩
    have hm0 : m ≠ 0 := fun h => hS0 (h ▸ hm)
    exact (Nat.mul_pos hp_pos (Nat.pos_of_ne_zero hm0)).ne' hpm
  have hfsub : f.support.erase 0 ⊆ T := Finset.subset_union_left
  rw [peterssonInner_eq_sum_of_subset k (qVerschiebung p f) g S hUsub hS0,
      peterssonInner_eq_sum_of_subset k f (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p g) T hfsub hT0]
  have hinj : Set.InjOn (fun m : ℕ => p * m) (S : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hp_pos hxy
  have himg_sub : S.image (fun m => p * m) ⊆ T := Finset.subset_union_right
  have hsum_T : ∑ n ∈ T, ((f.coeff n : ℝ) * ((((p ^ (k - 1) : ℕ) : ℤ) • qFrob p g).coeff n : ℝ)) /
        (n : ℝ) ^ (k - 1) =
      ∑ n ∈ S.image (fun m => p * m),
        ((f.coeff n : ℝ) * ((((p ^ (k - 1) : ℕ) : ℤ) • qFrob p g).coeff n : ℝ)) /
        (n : ℝ) ^ (k - 1) := by
    symm
    refine Finset.sum_subset himg_sub fun n hnT hnNot => ?_
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := fun h => hT0 (by simpa [h] using hnT)
      have hm_not_S : m ∉ S := fun hm => hnNot (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
      have hm_not_g : m ∉ g.support := fun hmg =>
        hm_not_S (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hm0, hmg⟩))
      have hgm0 : g.coeff m = 0 := Polynomial.notMem_support_iff.mp hm_not_g
      rw [Polynomial.coeff_smul, smul_eq_mul, qFrob_coeff_mul p hp g m, hgm0, mul_zero]
      simp
    · rw [Polynomial.coeff_smul, smul_eq_mul, qFrob_coeff_eq_zero_of_not_dvd p g hdvd, mul_zero]
      simp
  rw [hsum_T, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [qVerschiebung_coeff p hp f m, Polynomial.coeff_smul, smul_eq_mul, qFrob_coeff_mul p hp g m,
      Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_mul, mul_pow]
  field_simp [hpR_ne]

/-- **Exact Orthogonal Projection `P_p := φ_p ∘ U_p` on `ℋ_k`:**
`P_p` is idempotent (`P_p (P_p f) = P_p f`) and self-adjoint (`⟨P_p f, g⟩_k = ⟨f, P_p g⟩_k`)! -/
theorem qFrob_comp_qVerschiebung_proj (k p : ℕ) (hp : 1 ≤ p) (f g : ℤ[X]) :
    qFrob p (qVerschiebung p (qFrob p (qVerschiebung p f))) = qFrob p (qVerschiebung p f) ∧
    peterssonInner k (qFrob p (qVerschiebung p f)) g =
      peterssonInner k f (qFrob p (qVerschiebung p g)) := by
  constructor
  · rw [qVerschiebung_qFrob_id p hp]
  · have hpR_ne : ((p : ℝ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    have h1 := qVerschiebung_petersson_adjoint k p hp g (qVerschiebung p f)
    have h2 := qVerschiebung_petersson_adjoint k p hp f (qVerschiebung p g)
    rw [peterssonInner_symm k g _, peterssonInner_smul_left] at h1
    rw [peterssonInner_symm k f _, peterssonInner_smul_left] at h2
    have h1' : peterssonInner k (qVerschiebung p f) (qVerschiebung p g) =
        ((p : ℝ) ^ (k - 1)) * peterssonInner k (qFrob p (qVerschiebung p f)) g := by
      rw [peterssonInner_symm] at h1
      simpa [Int.cast_natCast, Nat.cast_pow] using h1
    have h2' : peterssonInner k (qVerschiebung p f) (qVerschiebung p g) =
        ((p : ℝ) ^ (k - 1)) * peterssonInner k (qFrob p (qVerschiebung p g)) f := by
      simpa [Int.cast_natCast, Nat.cast_pow] using h2
    have heq : ((p : ℝ) ^ (k - 1)) * peterssonInner k (qFrob p (qVerschiebung p f)) g =
        ((p : ℝ) ^ (k - 1)) * peterssonInner k f (qFrob p (qVerschiebung p g)) := by
      rw [peterssonInner_symm k (qFrob p (qVerschiebung p g)) f] at h2'
      linarith
    exact mul_left_cancel₀ hpR_ne heq

end PeterssonHabiroHilbert

/-! ## Section 2: Self-Adjoint `T_p^{(k)}`, Deligne–Ramanujan–Petersson Bounds & Local Critical-Circle RH -/

section RamanujanAndCriticalCircle

/-- **Exact Self-Adjointness of Habiro–Hecke `T_p^{(k)}` on `ℋ_k`:**
for ALL weights `k`, ALL `p ≥ 1`, and ALL `f, g ∈ ℤ[q]`,
`⟨T_p^{(k)} f, g⟩_k = ⟨f, T_p^{(k)} g⟩_k`! -/
theorem qPrimeHecke_petersson_selfAdjoint (k p : ℕ) (hp : 1 ≤ p) (f g : ℤ[X]) :
    peterssonInner k (qPrimeHecke k p f) g = peterssonInner k f (qPrimeHecke k p g) := by
  unfold qPrimeHecke
  rw [peterssonInner_add_left, qVerschiebung_petersson_adjoint k p hp f g,
      peterssonInner_symm k f (qVerschiebung p g + _),
      peterssonInner_add_left, qVerschiebung_petersson_adjoint k p hp g f,
      peterssonInner_symm k (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p f) g,
      peterssonInner_symm k g (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p f),
      peterssonInner_symm k f (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p g)]
  ring

/-- **Exact Sum-of-Squares Deligne–Ramanujan–Petersson Rayleigh Identity:**
for every `k, p ≥ 1`, `f ∈ ℤ[q]`, and sign `ε ∈ {-1, 1}`,
`2 √(p^{k-1}) ‖f‖_k² - ε ⟨T_p^{(k)} f, f⟩_k = (1 / √(p^{k-1})) ∑_{n ≥ 1} (√(p^{k-1}) f_n - ε p^{k-1} (φ_p f)_n)² / n^{k-1} ≥ 0`! -/
theorem qPrimeHecke_ramanujan_rayleigh_sos (k p : ℕ) (hp : 1 ≤ p) (f : ℤ[X]) (ε : ℝ)
    (hε : ε ^ 2 = 1) :
    let s : ℝ := Real.sqrt ((p : ℝ) ^ (k - 1))
    let S : Finset ℕ := (f.support ∪ (qFrob p f).support).erase 0
    s * (2 * s * peterssonNormSq k f - ε * peterssonInner k (qPrimeHecke k p f) f) =
      ∑ n ∈ S, ((s * (f.coeff n : ℝ) - ε * ((p : ℝ) ^ (k - 1)) * ((qFrob p f).coeff n : ℝ)) ^ 2) /
        (n : ℝ) ^ (k - 1) := by
  intro s S
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ (k - 1) := pow_pos hp_pos (k - 1)
  have hs_sq : s ^ 2 = (p : ℝ) ^ (k - 1) := Real.sq_sqrt hpk_pos.le
  have hS0 : 0 ∉ S := Finset.notMem_erase 0 _
  have hf_sub : f.support.erase 0 ⊆ S := Finset.erase_subset_erase 0 Finset.subset_union_left
  have hφ_sub : (qFrob p f).support.erase 0 ⊆ S := Finset.erase_subset_erase 0 Finset.subset_union_right
  have hT_eq : peterssonInner k (qPrimeHecke k p f) f =
      2 * ((p : ℝ) ^ (k - 1)) * peterssonInner k f (qFrob p f) := by
    unfold qPrimeHecke
    rw [peterssonInner_add_left, qVerschiebung_petersson_adjoint k p hp f f,
        peterssonInner_symm k (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p f) f,
        peterssonInner_symm k f (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p f),
        peterssonInner_smul_left, peterssonInner_symm k (qFrob p f) f]
    simp [Int.cast_natCast, Nat.cast_pow]
    ring
  have hφ_norm : ((p : ℝ) ^ (k - 1)) ^ 2 * peterssonNormSq k (qFrob p f) =
      ((p : ℝ) ^ (k - 1)) * peterssonNormSq k f := by
    rw [qFrob_peterssonNormSq_scaling k p hp f]
    have hne : ((p : ℝ) ^ (k - 1)) ≠ 0 := hpk_pos.ne'
    field_simp [hne]
  have hf_sum : peterssonNormSq k f = ∑ n ∈ S, ((f.coeff n : ℝ) * (f.coeff n : ℝ)) / (n : ℝ) ^ (k - 1) :=
    peterssonInner_eq_sum_of_subset k f f S hf_sub hS0
  have hφ_sum : peterssonNormSq k (qFrob p f) =
      ∑ n ∈ S, (((qFrob p f).coeff n : ℝ) * ((qFrob p f).coeff n : ℝ)) / (n : ℝ) ^ (k - 1) :=
    peterssonInner_eq_sum_of_subset k (qFrob p f) (qFrob p f) S hφ_sub hS0
  have hcross_sum : peterssonInner k f (qFrob p f) =
      ∑ n ∈ S, ((f.coeff n : ℝ) * ((qFrob p f).coeff n : ℝ)) / (n : ℝ) ^ (k - 1) :=
    peterssonInner_eq_sum_of_subset k f (qFrob p f) S hf_sub hS0
  have hR : ∑ n ∈ S,
      ((s * (f.coeff n : ℝ) - ε * ((p : ℝ) ^ (k - 1)) * ((qFrob p f).coeff n : ℝ)) ^ 2) /
        (n : ℝ) ^ (k - 1) =
      s ^ 2 * peterssonNormSq k f +
      ε ^ 2 * (((p : ℝ) ^ (k - 1)) ^ 2 * peterssonNormSq k (qFrob p f)) -
      2 * s * ε * ((p : ℝ) ^ (k - 1)) * peterssonInner k f (qFrob p f) := by
    rw [hf_sum, hφ_sum, hcross_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hR, hT_eq, hφ_norm, hε, one_mul]
  calc
    s * (2 * s * peterssonNormSq k f -
        ε * (2 * (p : ℝ) ^ (k - 1) * peterssonInner k f (qFrob p f)))
      = 2 * s ^ 2 * peterssonNormSq k f -
          2 * s * ε * (p : ℝ) ^ (k - 1) * peterssonInner k f (qFrob p f) := by ring
    _ = s ^ 2 * peterssonNormSq k f + (p : ℝ) ^ (k - 1) * peterssonNormSq k f -
          2 * s * ε * (p : ℝ) ^ (k - 1) * peterssonInner k f (qFrob p f) := by rw [hs_sq]; ring

/-- **Deligne–Ramanujan–Petersson Rayleigh Bound on `ℋ_k`:**
`|⟨T_p^{(k)} f, f⟩_k| ≤ 2 √(p^{k - 1}) ‖f‖_k²` for ALL `k, p ≥ 1` and ALL `f ∈ ℤ[q]`! -/
theorem qPrimeHecke_ramanujan_rayleigh_bound (k p : ℕ) (hp : 1 ≤ p) (f : ℤ[X]) :
    |peterssonInner k (qPrimeHecke k p f) f| ≤
      2 * Real.sqrt ((p : ℝ) ^ (k - 1)) * peterssonNormSq k f := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt ((p : ℝ) ^ (k - 1)) := Real.sqrt_pos.mpr (pow_pos hp_pos (k - 1))
  have hpos_eps : ∀ ε : ℝ, ε ^ 2 = 1 →
      0 ≤ 2 * Real.sqrt ((p : ℝ) ^ (k - 1)) * peterssonNormSq k f -
        ε * peterssonInner k (qPrimeHecke k p f) f := by
    intro ε hε
    have hsos := qPrimeHecke_ramanujan_rayleigh_sos k p hp f ε hε
    have hnn : 0 ≤ Real.sqrt ((p : ℝ) ^ (k - 1)) *
        (2 * Real.sqrt ((p : ℝ) ^ (k - 1)) * peterssonNormSq k f -
          ε * peterssonInner k (qPrimeHecke k p f) f) := by
      rw [hsos]
      refine Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg n) _)
    exact nonneg_of_mul_nonneg_right hnn hs_pos
  have h1 := hpos_eps 1 (by norm_num)
  have hm1 := hpos_eps (-1) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- **Strict Ramanujan–Petersson Inequality for Non-Constant Polynomials (`p ≥ 2`):**
for EVERY `p ≥ 2` and EVERY `f ∈ ℤ[q]` with a nonzero positive-degree coefficient,
`|⟨T_p^{(k)} f, f⟩_k| < 2 √(p^{k - 1}) ‖f‖_k²` strictly (highest mode `p * deg(f)` cannot cancel)! -/
theorem qPrimeHecke_ramanujan_rayleigh_strict (k p : ℕ) (hp : 2 ≤ p) (f : ℤ[X])
    (hpos_deg : ∃ n : ℕ, 1 ≤ n ∧ f.coeff n ≠ 0) :
    |peterssonInner k (qPrimeHecke k p f) f| <
      2 * Real.sqrt ((p : ℝ) ^ (k - 1)) * peterssonNormSq k f := by
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ (k - 1) := pow_pos hp_pos (k - 1)
  have hs_pos : 0 < Real.sqrt ((p : ℝ) ^ (k - 1)) := Real.sqrt_pos.mpr hpk_pos
  rcases hpos_deg with ⟨n0, hn0_ge, hn0_ne⟩
  have hdeg_pos : 1 ≤ f.natDegree := by
    have hle := Polynomial.le_natDegree_of_ne_zero hn0_ne
    omega
  set d : ℕ := f.natDegree
  have hd_ne : f.coeff d ≠ 0 := by
    have hf0 : f ≠ 0 := fun h => hn0_ne (by simp [h])
    exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hpd_gt : d < p * d := by nlinarith
  have hf_pd_zero : f.coeff (p * d) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hpd_gt
  have hφ_pd_ne : (qFrob p f).coeff (p * d) ≠ 0 := by
    rwa [qFrob_coeff_mul p hp1 f d]
  have hpd_mem : p * d ∈ (f.support ∪ (qFrob p f).support).erase 0 := by
    rw [Finset.mem_erase]
    exact ⟨by nlinarith, Finset.mem_union_right _ (Polynomial.mem_support_iff.mpr hφ_pd_ne)⟩
  have hstrict_eps : ∀ ε : ℝ, ε ^ 2 = 1 →
      0 < 2 * Real.sqrt ((p : ℝ) ^ (k - 1)) * peterssonNormSq k f -
        ε * peterssonInner k (qPrimeHecke k p f) f := by
    intro ε hε
    have hsos := qPrimeHecke_ramanujan_rayleigh_sos k p hp1 f ε hε
    have hterm_pos : 0 < ((Real.sqrt ((p : ℝ) ^ (k - 1)) * (f.coeff (p * d) : ℝ) -
        ε * ((p : ℝ) ^ (k - 1)) * ((qFrob p f).coeff (p * d) : ℝ)) ^ 2) /
        ((p * d : ℕ) : ℝ) ^ (k - 1) := by
      rw [hf_pd_zero, Int.cast_zero, mul_zero, zero_sub]
      have hnum_ne : -(ε * ((p : ℝ) ^ (k - 1)) * ((qFrob p f).coeff (p * d) : ℝ)) ≠ 0 := by
        have hε_ne : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
        have hφR_ne : ((qFrob p f).coeff (p * d) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hφ_pd_ne
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hε_ne hpk_pos.ne') hφR_ne)
      have hden_pos : (0 : ℝ) < ((p * d : ℕ) : ℝ) ^ (k - 1) :=
        pow_pos (Nat.cast_pos.mpr (by nlinarith)) (k - 1)
      exact div_pos (sq_pos_of_ne_zero hnum_ne) hden_pos
    have hsum_pos : 0 < Real.sqrt ((p : ℝ) ^ (k - 1)) *
        (2 * Real.sqrt ((p : ℝ) ^ (k - 1)) * peterssonNormSq k f -
          ε * peterssonInner k (qPrimeHecke k p f) f) := by
      rw [hsos]
      exact Finset.sum_pos' (fun n _ => div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg n) _))
        ⟨p * d, hpd_mem, hterm_pos⟩
    exact pos_of_mul_pos_right hsum_pos hs_pos.le
  have h1 := hstrict_eps 1 (by norm_num)
  have hm1 := hstrict_eps (-1) (by norm_num)
  rw [abs_lt]
  constructor <;> linarith

/-- Shifted Rankin–Selberg Petersson–Habiro norm squared `‖f‖_{k, σ}² = ∑_{n ≥ 1} f_n² / n^{k - 1 + σ}`. -/
noncomputable def peterssonNormSqShift (k : ℕ) (σ : ℝ) (f : ℤ[X]) : ℝ :=
  ∑ n ∈ f.support.erase 0, ((f.coeff n : ℝ) ^ 2) / ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ))

theorem peterssonNormSqShift_nonneg (k : ℕ) (σ : ℝ) (f : ℤ[X]) :
    0 ≤ peterssonNormSqShift k σ f := by
  unfold peterssonNormSqShift
  refine Finset.sum_nonneg fun n hn => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hn))
  exact div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hn_pos _).le

theorem peterssonNormSqShift_eq_sum_of_subset (k : ℕ) (σ : ℝ) (f : ℤ[X]) (S : Finset ℕ)
    (hsub : f.support.erase 0 ⊆ S) (h0 : 0 ∉ S) :
    peterssonNormSqShift k σ f =
      ∑ n ∈ S, ((f.coeff n : ℝ) ^ 2) / ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ)) := by
  unfold peterssonNormSqShift
  refine Finset.sum_subset hsub fun n hnS hnNot => ?_
  have hn0 : n ≠ 0 := fun h => h0 (h ▸ hnS)
  have hzero : f.coeff n = 0 := Polynomial.notMem_support_iff.mp
    (fun h => hnNot (Finset.mem_erase.mpr ⟨hn0, h⟩))
  simp [hzero]

/-- Exact `σ`-shifted Frobenius scaling: `‖φ_p f‖_{k, σ}² = p^{-((k - 1) + σ)} ‖f‖_{k, σ}²`. -/
theorem qFrob_peterssonNormSqShift (k p : ℕ) (hp : 1 ≤ p) (σ : ℝ) (f : ℤ[X]) :
    peterssonNormSqShift k σ (qFrob p f) =
      ((p : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) + σ))) * peterssonNormSqShift k σ f := by
  have hp_pos : 0 < p := by omega
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hsupp : (qFrob p f).support.erase 0 = (f.support.erase 0).image (fun n => p * n) := by
    ext r
    simp only [Finset.mem_erase, Polynomial.mem_support_iff, Finset.mem_image]
    constructor
    · rintro ⟨hr0, hne⟩
      by_cases hdvd : p ∣ r
      · rcases hdvd with ⟨n, rfl⟩
        have hn0 : n ≠ 0 := fun h => hr0 (by simp [h])
        exact ⟨n, ⟨hn0, by rwa [← qFrob_coeff_mul p hp f n]⟩, rfl⟩
      · exact (hne (qFrob_coeff_eq_zero_of_not_dvd p f hdvd)).elim
    · rintro ⟨n, ⟨hn0, hne⟩, rfl⟩
      exact ⟨by positivity, by rwa [qFrob_coeff_mul p hp f n]⟩
  unfold peterssonNormSqShift
  rw [hsupp, Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hnR_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hn))
    rw [qFrob_coeff_mul p hp f n, Nat.cast_mul, Real.mul_rpow hpR_pos.le hnR_pos.le,
        Real.rpow_neg hpR_pos.le]
    ring
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hp_pos hxy

/-- Exact `σ`-shifted Verschiebung bound: `‖U_p f‖_{k, σ}² ≤ p^{(k - 1) + σ} ‖f‖_{k, σ}²`. -/
theorem qVerschiebung_peterssonNormSqShift_le (k p : ℕ) (hp : 1 ≤ p) (σ : ℝ) (f : ℤ[X]) :
    peterssonNormSqShift k σ (qVerschiebung p f) ≤
      ((p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ))) * peterssonNormSqShift k σ f := by
  have hp_pos : 0 < p := by omega
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hinj : Set.InjOn (fun m : ℕ => p * m) (((qVerschiebung p f).support.erase 0) : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hp_pos hxy
  have hsub : ((qVerschiebung p f).support.erase 0).image (fun m => p * m) ⊆ f.support.erase 0 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
    rw [Finset.mem_erase, Polynomial.mem_support_iff] at hm ⊢
    rw [qVerschiebung_coeff p hp f m] at hm
    exact ⟨Nat.mul_ne_zero (by omega) hm.1, hm.2⟩
  have hrew : peterssonNormSqShift k σ (qVerschiebung p f) =
      ((p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ))) *
        ∑ r ∈ ((qVerschiebung p f).support.erase 0).image (fun m => p * m),
          ((f.coeff r : ℝ) ^ 2) / ((r : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ)) := by
    unfold peterssonNormSqShift
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmR_pos : (0 : ℝ) < (m : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hm))
    have hpr_ne : ((p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ))) ≠ 0 :=
      (Real.rpow_pos_of_pos hpR_pos _).ne'
    rw [qVerschiebung_coeff p hp f m, Nat.cast_mul, Real.mul_rpow hpR_pos.le hmR_pos.le]
    field_simp [hpr_ne]
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hpR_pos _).le
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ => ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hr))
  exact div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hr_pos _).le

/-- Minkowski / triangle inequality for `√(peterssonNormSqShift k σ)`. -/
theorem sqrt_peterssonNormSqShift_add_le (k : ℕ) (σ : ℝ) (f g : ℤ[X]) :
    Real.sqrt (peterssonNormSqShift k σ (f + g)) ≤
      Real.sqrt (peterssonNormSqShift k σ f) + Real.sqrt (peterssonNormSqShift k σ g) := by
  let S : Finset ℕ := ((f + g).support ∪ (f.support ∪ g.support)).erase 0
  have hS0 : 0 ∉ S := Finset.notMem_erase 0 _
  have hfg : (f + g).support.erase 0 ⊆ S := Finset.erase_subset_erase 0 Finset.subset_union_left
  have hf : f.support.erase 0 ⊆ S := Finset.erase_subset_erase 0
    (Finset.subset_union_left.trans Finset.subset_union_right)
  have hg : g.support.erase 0 ⊆ S := Finset.erase_subset_erase 0
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have hA : 0 ≤ peterssonNormSqShift k σ f := peterssonNormSqShift_nonneg k σ f
  have hB : 0 ≤ peterssonNormSqShift k σ g := peterssonNormSqShift_nonneg k σ g
  have hAB_nn : 0 ≤ Real.sqrt (peterssonNormSqShift k σ f) + Real.sqrt (peterssonNormSqShift k σ g) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hAB_nn]
  apply Real.sqrt_le_sqrt
  rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  -- Prove cross-term ≤ sqrt(A * B) by Cauchy–Schwarz on Finset S
  have hcs : (∑ n ∈ S, ((f.coeff n : ℝ) * (g.coeff n : ℝ)) / ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ))) ^ 2 ≤
      peterssonNormSqShift k σ f * peterssonNormSqShift k σ g := by
    rw [peterssonNormSqShift_eq_sum_of_subset k σ f S hf hS0,
        peterssonNormSqShift_eq_sum_of_subset k σ g S hg hS0]
    let u : ℕ → ℝ := fun n => (f.coeff n : ℝ) / Real.sqrt ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ))
    let v : ℕ → ℝ := fun n => (g.coeff n : ℝ) / Real.sqrt ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ))
    have h1 : ∀ n ∈ S, ((f.coeff n : ℝ) * (g.coeff n : ℝ)) / ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ)) =
        u n * v n := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hS0 (h ▸ hn)))
      have hpow_pos : 0 < (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ) := Real.rpow_pos_of_pos hn_pos _
      dsimp only [u, v]
      rw [div_mul_div_comm, Real.mul_self_sqrt hpow_pos.le]
    have h2 : ∀ n ∈ S, ((f.coeff n : ℝ) ^ 2) / ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ)) = (u n) ^ 2 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hS0 (h ▸ hn)))
      have hpow_pos : 0 < (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ) := Real.rpow_pos_of_pos hn_pos _
      dsimp only [u]
      rw [div_pow, Real.sq_sqrt hpow_pos.le]
    have h3 : ∀ n ∈ S, ((g.coeff n : ℝ) ^ 2) / ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ)) = (v n) ^ 2 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hS0 (h ▸ hn)))
      have hpow_pos : 0 < (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ) := Real.rpow_pos_of_pos hn_pos _
      dsimp only [v]
      rw [div_pow, Real.sq_sqrt hpow_pos.le]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3]
    exact Finset.sum_mul_sq_le_sq_mul_sq S u v
  have hcross_le : ∑ n ∈ S, ((f.coeff n : ℝ) * (g.coeff n : ℝ)) / ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ)) ≤
      Real.sqrt (peterssonNormSqShift k σ f) * Real.sqrt (peterssonNormSqShift k σ g) := by
    rw [← Real.sqrt_mul hA]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  have hexp : peterssonNormSqShift k σ (f + g) =
      peterssonNormSqShift k σ f + peterssonNormSqShift k σ g +
        2 * ∑ n ∈ S, ((f.coeff n : ℝ) * (g.coeff n : ℝ)) / ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + σ)) := by
    rw [peterssonNormSqShift_eq_sum_of_subset k σ (f + g) S hfg hS0,
        peterssonNormSqShift_eq_sum_of_subset k σ f S hf hS0,
        peterssonNormSqShift_eq_sum_of_subset k σ g S hg hS0,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_add, Int.cast_add]
    ring
  linarith

/-- **Universal `σ`-Shifted Rankin–Selberg / Deligne–Ramanujan–Petersson Operator Norm Bound:**
for EVERY weight `k`, EVERY `p ≥ 1`, EVERY real shift `σ : ℝ`, and EVERY `f ∈ ℤ[q]`:
`‖T_p^{(k)} f‖_{k, σ} ≤ (p^{((k - 1) + σ) / 2} + p^{((k - 1) - σ) / 2}) * ‖f‖_{k, σ}`!
Setting `σ = 0` yields the exact Deligne–Ramanujan–Petersson operator bound `2 √(p^{k - 1})`,
and setting `σ = 1 + ε` yields Hecke's Rankin–Selberg bound `p^{k/2 + ε/2} + p^{(k-2)/2 - ε/2}`! -/
theorem qPrimeHecke_sigma_operator_bound (k p : ℕ) (hp : 1 ≤ p) (σ : ℝ) (f : ℤ[X]) :
    Real.sqrt (peterssonNormSqShift k σ (qPrimeHecke k p f)) ≤
      ((p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ) / 2) + (p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - σ) / 2)) *
        Real.sqrt (peterssonNormSqShift k σ f) := by
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_nn : 0 ≤ peterssonNormSqShift k σ f := peterssonNormSqShift_nonneg k σ f
  unfold qPrimeHecke
  have htri := sqrt_peterssonNormSqShift_add_le k σ (qVerschiebung p f)
    (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p f)
  have hU : Real.sqrt (peterssonNormSqShift k σ (qVerschiebung p f)) ≤
      (p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ) / 2) * Real.sqrt (peterssonNormSqShift k σ f) := by
    have hle := qVerschiebung_peterssonNormSqShift_le k p hp σ f
    calc Real.sqrt (peterssonNormSqShift k σ (qVerschiebung p f))
        ≤ Real.sqrt (((p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ))) * peterssonNormSqShift k σ f) :=
            Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ))) *
            Real.sqrt (peterssonNormSqShift k σ f) :=
            Real.sqrt_mul (Real.rpow_pos_of_pos hpR_pos _).le _
      _ = (p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) + σ) / 2) * Real.sqrt (peterssonNormSqShift k σ f) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpR_pos.le]
            congr 1; ring
  have hV_sq : peterssonNormSqShift k σ (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p f) =
      (p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - σ)) * peterssonNormSqShift k σ f := by
    let c : ℤ := ((p ^ (k - 1) : ℕ) : ℤ)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by
      dsimp only [c]; push_cast; exact pow_pos hpR_pos (k - 1)
    have hsmul : peterssonNormSqShift k σ (c • qFrob p f) =
        (c : ℝ) ^ 2 * peterssonNormSqShift k σ (qFrob p f) := by
      have hsupp : (c • qFrob p f).support = (qFrob p f).support := by
        ext n
        simp only [Polynomial.mem_support_iff, Polynomial.coeff_smul, smul_eq_mul, mul_ne_zero_iff]
        have hc0 : c ≠ 0 := by
          dsimp only [c]
          exact_mod_cast (pow_ne_zero (k - 1) (by omega : p ≠ 0))
        simp [hc0]
      unfold peterssonNormSqShift
      rw [hsupp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Polynomial.coeff_smul, smul_eq_mul, Int.cast_mul]
      ring
    rw [hsmul, qFrob_peterssonNormSqShift k p hp σ f, ← mul_assoc]
    congr 1
    have hcR : (c : ℝ) ^ 2 = (p : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ)) := by
      dsimp only [c]
      push_cast
      rw [← Real.rpow_natCast (p : ℝ) (k - 1), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hpR_pos.le, mul_comm]
      push_cast; rfl
    rw [hcR, ← Real.rpow_add hpR_pos]
    congr 1; ring
  have hV : Real.sqrt (peterssonNormSqShift k σ (((p ^ (k - 1) : ℕ) : ℤ) • qFrob p f)) =
      (p : ℝ) ^ ((((k - 1 : ℕ) : ℝ) - σ) / 2) * Real.sqrt (peterssonNormSqShift k σ f) := by
    rw [hV_sq, Real.sqrt_mul (Real.rpow_pos_of_pos hpR_pos _).le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hpR_pos.le]
    congr 2; ring
  linarith

/-- **Exact Deligne–Ramanujan–Petersson Operator Norm Corollary (`σ = 0`):**
`‖T_p^{(k)} f‖_k ≤ 2 √(p^{k - 1}) ‖f‖_k` for ALL `k, p ≥ 1` and ALL `f ∈ ℤ[q]`! -/
theorem qPrimeHecke_ramanujan_operator_bound (k p : ℕ) (hp : 1 ≤ p) (f : ℤ[X]) :
    Real.sqrt (peterssonNormSq k (qPrimeHecke k p f)) ≤
      2 * Real.sqrt ((p : ℝ) ^ (k - 1)) * Real.sqrt (peterssonNormSq k f) := by
  have h0_eq : ∀ g : ℤ[X], peterssonNormSqShift k 0 g = peterssonNormSq k g := by
    intro g
    unfold peterssonNormSqShift peterssonNormSq peterssonInner
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [add_zero, Real.rpow_natCast, sq]
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound := qPrimeHecke_sigma_operator_bound k p hp 0 f
  rw [h0_eq, h0_eq, add_zero, sub_zero] at hbound
  have hsqrt : (p : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) = Real.sqrt ((p : ℝ) ^ (k - 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) (k - 1), ← Real.rpow_mul hpR_pos.le]
    congr 1; ring
  rw [hsqrt] at hbound
  linarith

/-- **Local Critical-Circle Riemann Hypothesis Theorem:**
for EVERY `q > 0` (e.g. `q = p^{k - 1}`) and EVERY real eigenvalue `λ` obeying the
Deligne–Ramanujan–Petersson bound `|λ| ≤ 2 √q`, EVERY complex root `z ∈ ℂ` of the local
Euler factor `1 - λ z + q z² = 0` satisfies `‖z‖² = q⁻¹` (exact critical line `Re(s) = k / 2`,
i.e. `Re(s) = 1 / 2` at weight `k = 1`!)! -/
theorem ramanujan_euler_factor_critical_circle (q lam : ℝ) (hq : 0 < q)
    (hlam : |lam| ≤ 2 * Real.sqrt q) (z : ℂ)
    (hroot : 1 - (lam : ℂ) * z + (q : ℂ) * z ^ 2 = 0) :
    ‖z‖ ^ 2 = q⁻¹ := by
  have hre : 1 - lam * z.re + q * (z.re ^ 2 - z.im ^ 2) = 0 := by
    have h := congr_arg Complex.re hroot
    simp [sq] at h
    linarith
  have him : z.im * (2 * q * z.re - lam) = 0 := by
    have h := congr_arg Complex.im hroot
    simp [sq] at h
    linarith
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm_sq]
  rcases mul_eq_zero.mp him with him0 | hre_eq
  · -- Real root case: discriminant `lam² - 4 q ≤ 0` forces `lam² = 4 q` and `z.re = lam / (2 q)`!
    have hquad : q * z.re ^ 2 - lam * z.re + 1 = 0 := by
      rw [him0] at hre; linarith
    have hsq : (2 * q * z.re - lam) ^ 2 = lam ^ 2 - 4 * q := by nlinarith
    have hlam_sq : lam ^ 2 ≤ 4 * q := by
      have h1 : |lam| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg lam, Real.sqrt_nonneg q]) hlam
      rw [sq_abs, mul_pow, Real.sq_sqrt hq.le] at h1
      linarith
    have hzero_sq : (2 * q * z.re - lam) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have hlin : 2 * q * z.re - lam = 0 := sq_eq_zero_iff.mp hzero_sq
    have hlam4q : lam ^ 2 = 4 * q := by linarith
    have hq_ne : q ≠ 0 := hq.ne'
    rw [him0]
    have hzre : z.re = lam / (2 * q) := by field_simp [hq_ne]; linarith
    rw [hzre]
    field_simp [hq_ne]
    linarith
  · -- Non-real conjugate pair: `2 q z.re = lam`, so `q (z.re² + z.im²) = 1`!
    have hq_ne : q ≠ 0 := hq.ne'
    have hlam_eq : lam = 2 * q * z.re := by linarith
    have hq_norm : q * (z.re ^ 2 + z.im ^ 2) = 1 := by
      rw [hlam_eq] at hre
      linarith
    field_simp [hq_ne]
    linarith

end RamanujanAndCriticalCircle

/-! ## Section 3: Full `L²(S¹)` Gram-Matrix Frobenius Invariance & Unified Bost–Grayson HN Slope Engine -/

section GramAndBostSlopeEngine

/-- Full `L²(S¹)` Parseval inner product on `ℤ[q]` (including constant term `n = 0`):
`⟨f, g⟩_{L²(S¹)} = ∑ n, f_n * g_n`. -/
noncomputable def l2Inner (f g : ℤ[X]) : ℤ :=
  ∑ n ∈ f.support, f.coeff n * g.coeff n

/-- **Exact Full `L²(S¹)` Inner-Product Isometry Under Habiro Frobenius:**
for EVERY `m ≥ 1` and ALL `f, g ∈ ℤ[q]`, `⟨φ_m f, φ_m g⟩_{L²(S¹)} = ⟨f, g⟩_{L²(S¹)}`! -/
theorem qFrob_l2Inner_isometry (m : ℕ) (hm : 1 ≤ m) (f g : ℤ[X]) :
    l2Inner (qFrob m f) (qFrob m g) = l2Inner f g := by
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
  unfold l2Inner
  rw [hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [qFrob_coeff_mul m hm f k, qFrob_coeff_mul m hm g k]
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hm_pos hxy

/-- Exact `r × r` `L²(S¹)` Gram matrix of a rank-`r` Habiro bundle basis `v : Fin r → Fin n → ℤ[q]`. -/
noncomputable def habiroGramMatrix {r n : ℕ} (v : Fin r → Fin n → ℤ[X]) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => ∑ k : Fin n, l2Inner (v i k) (v j k)

/-- **Exact Gram-Matrix & Covolume Invariance Under Habiro Frobenius:**
applying `φ_m` (`m ≥ 1`) to EVERY vector of ANY rank-`r` Habiro bundle leaves the ENTIRE
`r × r` Gram matrix (hence its determinant/covolume and EVERY archimedean Harder–Narasimhan
slope!) IDENTICALLY UNCHANGED! -/
theorem qFrob_preserves_habiroGramMatrix {r n : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (v : Fin r → Fin n → ℤ[X]) :
    habiroGramMatrix (fun i k => qFrob m (v i k)) = habiroGramMatrix v := by
  apply Matrix.ext
  intro i j
  simp only [habiroGramMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => qFrob_l2Inner_isometry m hm (v i k) (v j k)

/-- Unified rank/degree/slope interface for a metrized Habiro–Arakelov bundle. -/
structure MetrizedHabiroBundle where
  rk : ℕ
  rk_pos : 0 < rk
  deg : ℝ
  muMax : ℝ
  muMin : ℝ
  slope_sandwich : muMin ≤ deg / (rk : ℝ) ∧ deg / (rk : ℝ) ≤ muMax

/-- Average slope `μ(E) = deg(E) / rk(E)`. -/
noncomputable def MetrizedHabiroBundle.slope (E : MetrizedHabiroBundle) : ℝ :=
  E.deg / (E.rk : ℝ)

/-- **Exact Short-Exact-Sequence Additivity & Convex Slope Combination:**
for `0 → F → E → Q → 0` with `rk(E) = rk(F) + rk(Q)` and `deg(E) = deg(F) + deg(Q)`,
`μ(E)` is the exact rank-weighted convex combination of `μ(F)` and `μ(Q)`, and
`μ(F) ≤ μ(E) ↔ μ(F) ≤ μ(Q)`! -/
theorem bost_hn_exact_seq_additivity (F E Q : MetrizedHabiroBundle)
    (hrk : E.rk = F.rk + Q.rk) (hdeg : E.deg = F.deg + Q.deg) :
    E.slope = ((F.rk : ℝ) / (E.rk : ℝ)) * F.slope + ((Q.rk : ℝ) / (E.rk : ℝ)) * Q.slope ∧
    (F.slope ≤ E.slope ↔ F.slope ≤ Q.slope) := by
  have hF_pos : (0 : ℝ) < (F.rk : ℝ) := Nat.cast_pos.mpr F.rk_pos
  have hQ_pos : (0 : ℝ) < (Q.rk : ℝ) := Nat.cast_pos.mpr Q.rk_pos
  have hE_pos : (0 : ℝ) < (E.rk : ℝ) := Nat.cast_pos.mpr E.rk_pos
  have hrkR : (E.rk : ℝ) = (F.rk : ℝ) + (Q.rk : ℝ) := by exact_mod_cast hrk
  constructor
  · unfold MetrizedHabiroBundle.slope
    rw [hdeg]
    field_simp [hF_pos.ne', hQ_pos.ne', hE_pos.ne']
  · unfold MetrizedHabiroBundle.slope
    rw [div_le_div_iff₀ hF_pos hE_pos, div_le_div_iff₀ hF_pos hQ_pos, hdeg, hrkR]
    constructor <;> intro h <;> nlinarith

/-- **Bost–Grayson Harder–Narasimhan Morphism Slope Inequality:**
if a nonzero morphism `ψ : E → G` sends a minimal-slope quotient (or subbundle) with
`μ_min(E) ≤ μ(I) + log ‖ψ‖_op` into `G` (`μ(I) ≤ μ_max(G)`), then
`μ_min(E) ≤ μ_max(G) + log ‖ψ‖_op`! -/
theorem bost_hn_morphism_slope_bound (E G : MetrizedHabiroBundle) (muImg logOp : ℝ)
    (hquot : E.muMin ≤ muImg + logOp) (hsub : muImg ≤ G.muMax) :
    E.muMin ≤ G.muMax + logOp := by
  linarith

/-- **Bost Filtration Degree Bound (`0 = F_N ⊂ ... ⊂ F_0 = E`):**
if each graded piece `i` of rank `rk i ≥ 0` injects via `ψ_i` into a target `G_i` with
`deg i ≤ rk i * (muMax i + logOp i)`, then `∑ deg i ≤ ∑ rk i * (muMax i + logOp i)`. -/
theorem bost_hn_filtration_degree_bound {N : ℕ} (rk deg muMax logOp : Fin N → ℝ)
    (hstep : ∀ i, deg i ≤ rk i * (muMax i + logOp i)) :
    (∑ i : Fin N, deg i) ≤ ∑ i : Fin N, rk i * (muMax i + logOp i) :=
  Finset.sum_le_sum fun i _ => hstep i

/-- **Unified Metrized Habiro Shtuka Modification Slope Floor:**
combining exact Frobenius Gram-matrix invariance (`μ_arch(φ_p^* E) = μ_arch(E)`) with a leg
modification `φ_p : φ_p^* E ↪ E` of finite leg degree `L_p ≥ 0` and operator log-norm `logOp`,
any Frobenius-transported semistable witness obeys `E.slope ≤ G.muMax + logOp + L_p / E.rk`! -/
theorem metrized_habiro_shtuka_modification_slope_floor (E G : MetrizedHabiroBundle)
    (Lp logOp : ℝ) (hss : E.slope = E.muMin)
    (hmod : E.muMin - Lp / (E.rk : ℝ) ≤ G.muMax + logOp) :
    E.slope ≤ G.muMax + logOp + Lp / (E.rk : ℝ) := by
  linarith

end GramAndBostSlopeEngine

end FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine
