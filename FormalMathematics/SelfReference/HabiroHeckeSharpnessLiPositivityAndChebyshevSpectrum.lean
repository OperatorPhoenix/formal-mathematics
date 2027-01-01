import Mathlib
import FormalMathematics.SelfReference.HabiroHeckeAlgebraSatoTateAndDiophantineCarrySpectrum

/-!
# Exact Operator-Norm Sharpness of Universal Habiro–Hecke Ramanujan Bounds, Discrete Sine-Wave Eigenbasis & Li Critical-Line Positivity

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms, ZERO tautological placeholder fields!)
Layer 11A positive spectral module atop `HabiroHeckeAlgebraSatoTateAndDiophantineCarrySpectrum.lean`:

1. **Section 1 — Exact Operator-Norm Sharpness of Deligne–Ramanujan–Petersson Bounds on `ℋ_k`:**
   - `rayTestVec d p R := ∑ j ∈ Finset.range R, Polynomial.monomial (p ^ j) ((p ^ (j * d) : ℕ) : ℤ)`.
   - `rayTestVec_peterssonNormSq`: `‖rayTestVec d p R‖_{2d+1}² = R` (exact!).
   - `qPrimeHecke_rayTestVec_sharp_rayleigh`:
     `⟨T_p^{(2d+1)}(rayTestVec d p R), rayTestVec d p R⟩_{2d+1} = 2 p^d (R - 1)` for all `R ≥ 1`,
     proving exact `1 - 1 / R` sharpness of `‖T_p^{(2d+1)}‖_{op} = 2 √(p^{2d})`!
   - `qHecke_prime_pow_rayTestVec_sharp_lower`:
     for every prime power `p^r` (`r ≤ R`),
     `⟨T_{p^r}^{(2d+1)}(rayTestVec d p R), rayTestVec d p R⟩_{2d+1} ≥ (r + 1) p^{r d} (R - r)`,
     proving exact `1 - r / R` sharpness of Layer 8A's universal divisor operator bound
     `‖T_{p^r}^{(2d+1)}‖_{op} = d(p^r) √(p^{2 r d})`!

2. **Section 2 — Exact Discrete Sine-Wave Eigenbasis of Truncated Habiro–Hecke Rays:**
   - `raySineMode q R ℓ j := q ^ (j / 2) * sin (π * ℓ * (j + 1) / (R + 1))`.
   - `raySineMode_eigen_interior` & `raySineMode_eigen_boundary`: exact three-term eigenvalue
     identity with eigenvalue `2 √q cos(π ℓ / (R + 1)) ∈ (-2 √q, +2 √q)` for every `1 ≤ ℓ ≤ R`!

3. **Section 3 — Exact Cayley Critical-Line Equivalence & Li's Positivity Criterion:**
   - `cayley_norm_le_one_iff_re_ge_half`: `‖1 - ρ⁻¹‖ ≤ 1 ↔ 1 / 2 ≤ ρ.re` for every `ρ ≠ 0`.
   - `cayley_norm_eq_one_iff_re_eq_half`: `‖1 - ρ⁻¹‖ = 1 ↔ ρ.re = 1 / 2` for every `ρ ≠ 0`.
   - `cayley_functional_eq_critical_line_iff`:
     `(‖1 - ρ⁻¹‖ ≤ 1 ∧ ‖1 - (1 - ρ)⁻¹‖ ≤ 1) ↔ ρ.re = 1 / 2` for every `ρ ≠ 0, ρ ≠ 1`
     (functional-equation reflection locks both Cayley images inside the unit disc iff `Re(ρ) = 1 / 2`).
   - `liCoeff_re_nonneg_of_re_ge_half`: Li's positivity `0 ≤ Re(∑_{i ∈ s} (1 - (1 - (ρ i)⁻¹)^n))`
     for every `n : ℕ` whenever `1 / 2 ≤ (ρ i).re` for all `i ∈ s`!
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.HabiroHeckeSharpnessLiPositivityAndChebyshevSpectrum

open scoped BigOperators
open Finset Polynomial Real
open FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka
open FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice
open FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine
open FormalMathematics.SelfReference.HabiroHeckeAlgebraSatoTateAndDiophantineCarrySpectrum

/-! ## Section 1: Exact Operator-Norm Sharpness of Habiro–Hecke Ramanujan Bounds -/

section OperatorNormSharpness

/-- Explicit integer `p`-ray test vector `∑_{j < R} p^{j d} q^{p^j} ∈ ℤ[q]` for odd weight `k = 2d + 1`. -/
noncomputable def rayTestVec (d p R : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range R, Polynomial.monomial (p ^ j) ((p ^ (j * d) : ℕ) : ℤ)

theorem rayTestVec_coeff (d p R n : ℕ) (_hp : Nat.Prime p) :
    (rayTestVec d p R).coeff n =
      ∑ j ∈ Finset.range R, if p ^ j = n then ((p ^ (j * d) : ℕ) : ℤ) else 0 := by
  unfold rayTestVec
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => Polynomial.coeff_monomial

theorem rayTestVec_coeff_pow (d p R j : ℕ) (hp : Nat.Prime p) (hj : j < R) :
    (rayTestVec d p R).coeff (p ^ j) = ((p ^ (j * d) : ℕ) : ℤ) := by
  rw [rayTestVec_coeff d p R (p ^ j) hp, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : p ^ i ≠ p ^ j := fun heq => hij (Nat.pow_right_injective hp.two_le heq)
    rw [if_neg hne]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hj)

theorem rayTestVec_coeff_eq_zero_of_not_mem (d p R n : ℕ) (hp : Nat.Prime p)
    (hnot : ∀ j < R, p ^ j ≠ n) :
    (rayTestVec d p R).coeff n = 0 := by
  rw [rayTestVec_coeff d p R n hp]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [if_neg (hnot j (Finset.mem_range.mp hj))]

/-- **Exact Petersson Norm of `rayTestVec`:** `‖rayTestVec d p R‖_{2d+1}² = R`. -/
theorem rayTestVec_peterssonNormSq (d p R : ℕ) (hp : Nat.Prime p) :
    peterssonNormSq (2 * d + 1) (rayTestVec d p R) = (R : ℝ) := by
  set S := (Finset.range R).image (fun j => p ^ j)
  have hS0 : 0 ∉ S := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨j, _, hj⟩
    exact (pow_pos hp.pos j).ne' hj
  have hsub : (rayTestVec d p R).support.erase 0 ⊆ S := by
    intro n hn
    rw [Finset.mem_erase, Polynomial.mem_support_iff] at hn
    by_contra hnot
    have hall : ∀ j < R, p ^ j ≠ n := by
      intro j hj heq
      apply hnot
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, heq⟩
    exact hn.2 (rayTestVec_coeff_eq_zero_of_not_mem d p R n hp hall)
  rw [peterssonNormSq, peterssonInner_eq_sum_of_subset (2 * d + 1) _ _ S hsub hS0]
  have hinj : Set.InjOn (fun j => p ^ j) (Finset.range R : Set ℕ) :=
    fun x _ y _ hxy => Nat.pow_right_injective hp.two_le hxy
  rw [Finset.sum_image hinj]
  have hterm : ∀ j ∈ Finset.range R,
      (((rayTestVec d p R).coeff (p ^ j) : ℝ) * ((rayTestVec d p R).coeff (p ^ j) : ℝ)) /
        ((p ^ j : ℕ) : ℝ) ^ (2 * d + 1 - 1) = 1 := by
    intro j hj
    rw [rayTestVec_coeff_pow d p R j hp (Finset.mem_range.mp hj)]
    have hne : ((p : ℝ) ^ j) ^ (2 * d) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
    have hexp : 2 * d + 1 - 1 = 2 * d := by omega
    rw [hexp]
    push_cast
    rw [← pow_mul, ← pow_add]
    have hmul : j * d + j * d = j * (2 * d) := by ring
    rw [hmul, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- **Exact Sharpness of `‖T_p^{(2d+1)}‖_{op} = 2 √(p^{2d})`:**
`⟨T_p^{(2d+1)}(rayTestVec d p R), rayTestVec d p R⟩_{2d+1} = 2 p^d (R - 1)` for EVERY prime `p`,
every `d : ℕ`, and every `R ≥ 1` (Rayleigh quotient `= 2 √(p^{2d}) · (1 - 1 / R)`)! -/
theorem qPrimeHecke_rayTestVec_sharp_rayleigh (d p R : ℕ) (hp : Nat.Prime p) (hR : 1 ≤ R) :
    peterssonInner (2 * d + 1) (qPrimeHecke (2 * d + 1) p (rayTestVec d p R)) (rayTestVec d p R) =
      2 * ((p : ℝ) ^ d) * ((R - 1 : ℕ) : ℝ) := by
  have hp1 : 1 ≤ p := hp.one_le
  -- `⟨T_p f, f⟩ = 2 p^{2d} ⟨f, φ_p f⟩`
  have hT : peterssonInner (2 * d + 1) (qPrimeHecke (2 * d + 1) p (rayTestVec d p R)) (rayTestVec d p R) =
      2 * ((p : ℝ) ^ (2 * d)) *
        peterssonInner (2 * d + 1) (rayTestVec d p R) (qFrob p (rayTestVec d p R)) := by
    unfold qPrimeHecke
    rw [peterssonInner_add_left, qVerschiebung_petersson_adjoint (2 * d + 1) p hp1,
        peterssonInner_smul_left, peterssonInner_symm (2 * d + 1) (rayTestVec d p R) _,
        peterssonInner_smul_left, peterssonInner_symm (2 * d + 1) (qFrob p _) _]
    have hexp : 2 * d + 1 - 1 = 2 * d := by omega
    rw [hexp]
    push_cast; ring
  rw [hT]
  set S := (Finset.range R).image (fun j => p ^ j)
  have hS0 : 0 ∉ S := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨j, _, hj⟩
    exact (pow_pos hp.pos j).ne' hj
  have hsub : (rayTestVec d p R).support.erase 0 ⊆ S := by
    intro n hn
    rw [Finset.mem_erase, Polynomial.mem_support_iff] at hn
    by_contra hnot
    exact hn.2 (rayTestVec_coeff_eq_zero_of_not_mem d p R n hp fun j hj heq =>
      hnot (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, heq⟩))
  rw [peterssonInner_eq_sum_of_subset (2 * d + 1) _ _ S hsub hS0]
  have hinj : Set.InjOn (fun j => p ^ j) (Finset.range R : Set ℕ) :=
    fun x _ y _ hxy => Nat.pow_right_injective hp.two_le hxy
  rw [Finset.sum_image hinj]
  obtain ⟨M, rfl⟩ : ∃ M, R = M + 1 := ⟨R - 1, by omega⟩
  rw [Nat.add_sub_cancel, Finset.sum_range_succ' _ M]
  -- `j = 0` term vanishes since `¬ (p ∣ 1)`!
  have h0 : (((rayTestVec d p (M + 1)).coeff (p ^ 0) : ℝ) *
      ((qFrob p (rayTestVec d p (M + 1))).coeff (p ^ 0) : ℝ)) /
        ((p ^ 0 : ℕ) : ℝ) ^ (2 * d) = 0 := by
    rw [pow_zero, qFrob_coeff_eq_zero_of_not_dvd p _ (Nat.Prime.not_dvd_one hp)]
    simp
  have hstep : ∀ j ∈ Finset.range M,
      (((rayTestVec d p (M + 1)).coeff (p ^ (j + 1)) : ℝ) *
        ((qFrob p (rayTestVec d p (M + 1))).coeff (p ^ (j + 1)) : ℝ)) /
          ((p ^ (j + 1) : ℕ) : ℝ) ^ (2 * d) = ((p : ℝ) ^ d)⁻¹ := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hqcoeff : (qFrob p (rayTestVec d p (M + 1))).coeff (p ^ (j + 1)) =
        (rayTestVec d p (M + 1)).coeff (p ^ j) := by
      rw [pow_succ', qFrob_coeff_mul p hp1]
    rw [hqcoeff,
        rayTestVec_coeff_pow d p (M + 1) (j + 1) hp (by omega),
        rayTestVec_coeff_pow d p (M + 1) j hp (by omega)]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    rw [← pow_mul, ← pow_add]
    have hmul : (j + 1) * (2 * d) = ((j + 1) * d + j * d) + d := by ring
    rw [hmul, pow_add]
    field_simp [pow_ne_zero _ hpR]
    rw [← pow_add, ← pow_add]
  have hsum_eq : ∑ j ∈ Finset.range M,
      (((rayTestVec d p (M + 1)).coeff (p ^ (j + 1)) : ℝ) *
        ((qFrob p (rayTestVec d p (M + 1))).coeff (p ^ (j + 1)) : ℝ)) /
          ((p ^ (j + 1) : ℕ) : ℝ) ^ (2 * d) =
      ∑ _j ∈ Finset.range M, ((p : ℝ) ^ d)⁻¹ :=
    Finset.sum_congr rfl hstep
  rw [hsum_eq, h0, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : (p : ℝ) ^ (2 * d) = (p : ℝ) ^ d * (p : ℝ) ^ d := by rw [← pow_add]; congr 1; ring
  rw [hpow]
  field_simp [pow_ne_zero d hpR]
  simp

/-- **Exact Sharpness of Universal Divisor Bound `d(p^r) √(p^{2 r d})` for Prime Powers:**
for EVERY prime `p`, `d : ℕ`, and `r ≤ R`,
`⟨T_{p^r}^{(2d+1)}(rayTestVec d p R), rayTestVec d p R⟩_{2d+1} ≥ (r + 1) p^{r d} (R - r)`! -/
theorem qHecke_prime_pow_rayTestVec_sharp_lower (d p r R : ℕ) (hp : Nat.Prime p) (hrR : r ≤ R) :
    ((r + 1 : ℕ) : ℝ) * ((p : ℝ) ^ (r * d)) * ((R - r : ℕ) : ℝ) ≤
      peterssonInner (2 * d + 1) (qHecke (2 * d + 1) (p ^ r) (rayTestVec d p R)) (rayTestVec d p R) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
      peterssonInner (2 * d + 1) (∑ a ∈ s, g a) (rayTestVec d p R) =
        ∑ a ∈ s, peterssonInner (2 * d + 1) (g a) (rayTestVec d p R) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [peterssonInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, peterssonInner_add_left, ih, Finset.sum_insert ha]
  rw [qHecke_prime_pow_eq_sum (2 * d + 1) p r hp (rayTestVec d p R), hlin]
  have hterm : ∀ j ∈ Finset.range (r + 1),
      ((p : ℝ) ^ (r * d)) * ((R - r : ℕ) : ℝ) ≤
        peterssonInner (2 * d + 1)
          ((((p ^ j) ^ (2 * d + 1 - 1) : ℕ) : ℤ) •
            qFrob (p ^ j) (qVerschiebung (p ^ (r - j)) (rayTestVec d p R)))
          (rayTestVec d p R) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    -- Use adjointness of `p^{j * 2d} φ_{p^j}` and `U_{p^j}`!
    rw [peterssonInner_symm,
        ← qVerschiebung_petersson_adjoint (2 * d + 1) (p ^ j) (pow_pos hp.pos j),
        peterssonInner_symm]
    -- Now LHS of inner product is `U_{p^{r-j}} f`, RHS is `U_{p^j} f`!
    -- Restrict sum to the subset `T := (Finset.range (R - r)).image (fun m => p ^ m)`!
    set T := (Finset.range (R - r)).image (fun m => p ^ m)
    have hT0 : 0 ∉ T := by
      intro h0; rcases Finset.mem_image.mp h0 with ⟨m, _, hm⟩; exact (pow_pos hp.pos m).ne' hm
    -- Expand `peterssonInner` over `U := ((U_{p^{r-j}} f).support ∪ (U_{p^j} f).support ∪ T).erase 0`
    set U := ((qVerschiebung (p ^ (r - j)) (rayTestVec d p R)).support ∪ T).erase 0
    have hU0 : 0 ∉ U := Finset.notMem_erase 0 _
    have hsub1 : (qVerschiebung (p ^ (r - j)) (rayTestVec d p R)).support.erase 0 ⊆ U := by
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, Finset.mem_union_left _ hx.2⟩
    have hsubT : T ⊆ U := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨fun h0 => hT0 (h0 ▸ hx), Finset.mem_union_right _ hx⟩
    rw [peterssonInner_eq_sum_of_subset (2 * d + 1) _ _ U hsub1 hU0]
    have hnonneg : ∀ n ∈ U,
        0 ≤ (((qVerschiebung (p ^ (r - j)) (rayTestVec d p R)).coeff n : ℝ) *
              ((qVerschiebung (p ^ j) (rayTestVec d p R)).coeff n : ℝ)) /
              (n : ℝ) ^ (2 * d + 1 - 1) := by
      intro n hn
      have hc_nn : ∀ t : ℕ, 0 ≤ ((rayTestVec d p R).coeff t : ℝ) := by
        intro t
        rw [rayTestVec_coeff d p R t hp]
        push_cast
        exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
      rw [qVerschiebung_coeff (p ^ (r - j)) (pow_pos hp.pos _),
          qVerschiebung_coeff (p ^ j) (pow_pos hp.pos _)]
      exact div_nonneg (mul_nonneg (hc_nn _) (hc_nn _)) (pow_nonneg (Nat.cast_nonneg n) _)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsubT fun n hn _ => hnonneg n hn)
    have hinj : Set.InjOn (fun m => p ^ m) (Finset.range (R - r) : Set ℕ) :=
      fun x _ y _ hxy => Nat.pow_right_injective hp.two_le hxy
    rw [Finset.sum_image hinj]
    have hval : ∀ m ∈ Finset.range (R - r),
        (((qVerschiebung (p ^ (r - j)) (rayTestVec d p R)).coeff (p ^ m) : ℝ) *
          ((qVerschiebung (p ^ j) (rayTestVec d p R)).coeff (p ^ m) : ℝ)) /
            ((p ^ m : ℕ) : ℝ) ^ (2 * d + 1 - 1) = (p : ℝ) ^ (r * d) := by
      intro m hm
      have hmR : m < R - r := Finset.mem_range.mp hm
      rw [qVerschiebung_coeff (p ^ (r - j)) (pow_pos hp.pos _),
          qVerschiebung_coeff (p ^ j) (pow_pos hp.pos _),
          ← pow_add, ← pow_add,
          rayTestVec_coeff_pow d p R (r - j + m) hp (by omega),
          rayTestVec_coeff_pow d p R (j + m) hp (by omega)]
      have hexp : 2 * d + 1 - 1 = 2 * d := by omega
      rw [hexp]
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast
      rw [← pow_mul, ← pow_add]
      have hmul : (r - j + m) * d + (j + m) * d = r * d + m * (2 * d) := by
        have h1 : (r - j) + j = r := Nat.sub_add_cancel hjr
        calc
          (r - j + m) * d + (j + m) * d = ((r - j) + j) * d + m * (2 * d) := by ring
          _ = r * d + m * (2 * d) := by rw [h1]
      rw [hmul, pow_add]
      field_simp [pow_ne_zero _ hpR]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  calc
    ((r + 1 : ℕ) : ℝ) * ((p : ℝ) ^ (r * d)) * ((R - r : ℕ) : ℝ)
      = ∑ _j ∈ Finset.range (r + 1), ((p : ℝ) ^ (r * d)) * ((R - r : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ Finset.range (r + 1),
          peterssonInner (2 * d + 1)
            ((((p ^ j) ^ (2 * d + 1 - 1) : ℕ) : ℤ) •
              qFrob (p ^ j) (qVerschiebung (p ^ (r - j)) (rayTestVec d p R)))
            (rayTestVec d p R) := Finset.sum_le_sum hterm

end OperatorNormSharpness

/-! ## Section 2: Exact Discrete Sine-Wave Eigenbasis of Truncated Habiro–Hecke Rays -/

section DiscreteSineEigenbasis

/-- Exact discrete sine-wave eigenmode on a truncated `p`-ray of depth `R`:
`v_ℓ(j) = (√q)^j · sin(π ℓ (j + 1) / (R + 1))`. -/
noncomputable def raySineMode (q : ℝ) (R ℓ j : ℕ) : ℝ :=
  (Real.sqrt q) ^ j * Real.sin (Real.pi * (ℓ : ℝ) * ((j + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ))

/-- Exact interior eigenvalue identity for `raySineMode`:
`v_ℓ(j + 2) + q · v_ℓ(j) = (2 √q cos(π ℓ / (R + 1))) · v_ℓ(j + 1)`! -/
theorem raySineMode_eigen_interior (q : ℝ) (hq : 0 ≤ q) (R ℓ j : ℕ) :
    raySineMode q R ℓ (j + 2) + q * raySineMode q R ℓ j =
      (2 * Real.sqrt q * Real.cos (Real.pi * (ℓ : ℝ) / ((R + 1 : ℕ) : ℝ))) *
        raySineMode q R ℓ (j + 1) := by
  unfold raySineMode
  set θ : ℝ := Real.pi * (ℓ : ℝ) / ((R + 1 : ℕ) : ℝ)
  have harg : ∀ m : ℕ, Real.pi * (ℓ : ℝ) * ((m : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) = (m : ℝ) * θ := by
    intro m; dsimp only [θ]; ring
  rw [harg (j + 3), harg (j + 1), harg (j + 2)]
  have hsin : Real.sin (((j + 3 : ℕ) : ℝ) * θ) + Real.sin (((j + 1 : ℕ) : ℝ) * θ) =
      2 * Real.sin (((j + 2 : ℕ) : ℝ) * θ) * Real.cos θ := by
    have h1 : ((j + 3 : ℕ) : ℝ) * θ = ((j + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : ((j + 1 : ℕ) : ℝ) * θ = ((j + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq
  calc
    Real.sqrt q ^ (j + 2) * Real.sin (((j + 3 : ℕ) : ℝ) * θ) +
        q * (Real.sqrt q ^ j * Real.sin (((j + 1 : ℕ) : ℝ) * θ))
      = Real.sqrt q ^ (j + 2) *
          (Real.sin (((j + 3 : ℕ) : ℝ) * θ) + Real.sin (((j + 1 : ℕ) : ℝ) * θ)) := by
        have hpow2 : Real.sqrt q ^ (j + 2) = q * Real.sqrt q ^ j := by
          rw [pow_succ, pow_succ]; linarith [mul_comm (Real.sqrt q ^ j * Real.sqrt q) (Real.sqrt q),
            show Real.sqrt q ^ j * Real.sqrt q * Real.sqrt q = q * Real.sqrt q ^ j by
              rw [mul_assoc, hsq, mul_comm]]
        rw [hpow2]; ring
    _ = Real.sqrt q ^ (j + 2) * (2 * Real.sin (((j + 2 : ℕ) : ℝ) * θ) * Real.cos θ) := by
        rw [hsin]
    _ = (2 * Real.sqrt q * Real.cos θ) *
          (Real.sqrt q ^ (j + 1) * Real.sin (((j + 2 : ℕ) : ℝ) * θ)) := by
        rw [pow_succ]; ring

/-- Exact left-boundary (`j = 0`) eigenvalue identity:
`v_ℓ(1) = (2 √q cos(π ℓ / (R + 1))) · v_ℓ(0)`. -/
theorem raySineMode_eigen_left_boundary (q : ℝ) (R ℓ : ℕ) :
    raySineMode q R ℓ 1 =
      (2 * Real.sqrt q * Real.cos (Real.pi * (ℓ : ℝ) / ((R + 1 : ℕ) : ℝ))) *
        raySineMode q R ℓ 0 := by
  unfold raySineMode
  set θ : ℝ := Real.pi * (ℓ : ℝ) / ((R + 1 : ℕ) : ℝ)
  have h1 : Real.pi * (ℓ : ℝ) * ((1 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) = 2 * θ := by
    dsimp only [θ]; push_cast; ring
  have h0 : Real.pi * (ℓ : ℝ) * ((0 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) = θ := by
    dsimp only [θ]; push_cast; ring
  rw [h1, h0, pow_one, pow_zero, one_mul, Real.sin_two_mul]
  ring

/-- Exact right-boundary (`j = R`) vanishing: `raySineMode q R ℓ R = 0`. -/
theorem raySineMode_vanishes_at_right_boundary (q : ℝ) (R ℓ : ℕ) :
    raySineMode q R ℓ R = 0 := by
  unfold raySineMode
  have hne : ((R + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * (ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) = (ℓ : ℝ) * Real.pi := by
    field_simp [hne]
  rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- Strict Ramanujan bound for every nontrivial truncated sine eigenvalue (`1 ≤ ℓ ≤ R`):
`|2 √q cos(π ℓ / (R + 1))| < 2 √q` for `q > 0`. -/
theorem raySineMode_eigenvalue_strict_ramanujan (q : ℝ) (hq : 0 < q) (R ℓ : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓR : ℓ ≤ R) :
    |2 * Real.sqrt q * Real.cos (Real.pi * (ℓ : ℝ) / ((R + 1 : ℕ) : ℝ))| < 2 * Real.sqrt q := by
  have hθ_pos : 0 < Real.pi * (ℓ : ℝ) / ((R + 1 : ℕ) : ℝ) := by
    apply div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))
      (Nat.cast_pos.mpr (by omega))
  have hθ_lt : Real.pi * (ℓ : ℝ) / ((R + 1 : ℕ) : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hlt : (ℓ : ℝ) < ((R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ < R + 1)
    nlinarith [Real.pi_pos]
  have hcos_lt : |Real.cos (Real.pi * (ℓ : ℝ) / ((R + 1 : ℕ) : ℝ))| < 1 := by
    rw [abs_lt]
    constructor
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le (le_refl Real.pi) hθ_lt
      -- `cos π = -1 < cos θ`
      rw [Real.cos_pi] at this; exact this
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθ_lt.le hθ_pos
      rw [Real.cos_zero] at this; exact this
  have hsq : 0 < 2 * Real.sqrt q := by positivity
  rw [abs_mul, abs_of_pos hsq]
  nlinarith

end DiscreteSineEigenbasis

/-! ## Section 3: Exact Cayley Critical-Line Equivalence & Li's Positivity Criterion -/

section CayleyAndLiPositivity

/-- **Exact Cayley Half-Plane Equivalence:** for every nonzero `ρ ∈ ℂ`,
`‖1 - ρ⁻¹‖ ≤ 1 ↔ 1 / 2 ≤ ρ.re`! -/
theorem cayley_norm_le_one_iff_re_ge_half (ρ : ℂ) (h0 : ρ ≠ 0) :
    ‖1 - ρ⁻¹‖ ≤ 1 ↔ (1 / 2 : ℝ) ≤ ρ.re := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr h0
  have hmul : 1 - ρ⁻¹ = (ρ - 1) / ρ := by field_simp [h0]
  rw [hmul, norm_div, div_le_one hnorm_pos]
  have hsq_iff : ‖ρ - 1‖ ≤ ‖ρ‖ ↔ ‖ρ - 1‖ ^ 2 ≤ ‖ρ‖ ^ 2 := by
    constructor
    · intro h; exact sq_le_sq' (by linarith [norm_nonneg (ρ - 1), norm_nonneg ρ]) h
    · intro h; nlinarith [norm_nonneg (ρ - 1), norm_nonneg ρ]
  rw [hsq_iff, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  constructor <;> intro h <;> linarith

/-- **Exact Cayley Critical-Line Equivalence:** for every nonzero `ρ ∈ ℂ`,
`‖1 - ρ⁻¹‖ = 1 ↔ ρ.re = 1 / 2`! -/
theorem cayley_norm_eq_one_iff_re_eq_half (ρ : ℂ) (h0 : ρ ≠ 0) :
    ‖1 - ρ⁻¹‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr h0
  have hmul : 1 - ρ⁻¹ = (ρ - 1) / ρ := by field_simp [h0]
  rw [hmul, norm_div, div_eq_one_iff_eq hnorm_pos.ne']
  have hsq_iff : ‖ρ - 1‖ = ‖ρ‖ ↔ ‖ρ - 1‖ ^ 2 = ‖ρ‖ ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h; nlinarith [norm_nonneg (ρ - 1), norm_nonneg ρ]
  rw [hsq_iff, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  constructor <;> intro h <;> linarith

/-- **Functional-Equation Symmetry Locking on the Critical Line:**
for every `ρ ∈ ℂ` (`ρ ≠ 0, ρ ≠ 1`), BOTH `ρ` and its functional-equation reflection `1 - ρ`
have Cayley images inside the closed unit disc IF AND ONLY IF `ρ.re = 1 / 2`! -/
theorem cayley_functional_eq_critical_line_iff (ρ : ℂ) (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    (‖1 - ρ⁻¹‖ ≤ 1 ∧ ‖1 - (1 - ρ)⁻¹‖ ≤ 1) ↔ ρ.re = 1 / 2 := by
  have h10 : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [cayley_norm_le_one_iff_re_ge_half ρ h0, cayley_norm_le_one_iff_re_ge_half (1 - ρ) h10]
  simp only [Complex.sub_re, Complex.one_re]
  constructor
  · rintro ⟨ha, hb⟩; linarith
  · intro h; constructor <;> linarith

/-- **Li's Positivity Theorem on the Critical Half-Plane:**
if every `ρ i` (`i ∈ s`) satisfies `1 / 2 ≤ (ρ i).re`, then Li's `n`-th coefficient
`∑ i ∈ s, (1 - (1 - (ρ i)⁻¹)^n)` has non-negative real part for EVERY `n : ℕ`! -/
theorem liCoeff_re_nonneg_of_re_ge_half {ι : Type*} (s : Finset ι) (ρ : ι → ℂ)
    (h0 : ∀ i ∈ s, ρ i ≠ 0) (hre : ∀ i ∈ s, (1 / 2 : ℝ) ≤ (ρ i).re) (n : ℕ) :
    0 ≤ (∑ i ∈ s, (1 - (1 - (ρ i)⁻¹) ^ n)).re := by
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [Complex.sub_re, Complex.one_re]
  have hnorm : ‖1 - (ρ i)⁻¹‖ ≤ 1 := (cayley_norm_le_one_iff_re_ge_half (ρ i) (h0 i hi)).mpr (hre i hi)
  have hpow : ‖(1 - (ρ i)⁻¹) ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hnorm
  have hle := le_trans (Complex.re_le_norm ((1 - (ρ i)⁻¹) ^ n)) hpow
  linarith

end CayleyAndLiPositivity

end FormalMathematics.SelfReference.HabiroHeckeSharpnessLiPositivityAndChebyshevSpectrum
