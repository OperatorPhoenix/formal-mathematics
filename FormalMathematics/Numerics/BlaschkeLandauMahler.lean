import Mathlib

/-!
# Blaschke-Reflection Proof of Landau's Mahler-Measure Inequality (`M(P) ≤ ‖P‖_{L²(S¹)}`)

Self-contained complex polynomial height geometry in `FormalMathematics.Numerics`:

1. **Definitions:**
   - `mahlerProd c roots := ‖c‖ * (roots.map (fun α => max 1 ‖α‖)).prod`
   - `splitPoly c roots := C c * (roots.map (fun α => X - C α)).prod`
   - `blaschkeFactor α := if ‖α‖ ≤ 1 then X - C α else 1 - C (star α) * X`
   - `blaschkeReflect c roots := C c * (roots.map blaschkeFactor).prod`
2. **Unit-Circle Pointwise Isometry:**
   - `blaschkeFactor_unit_circle_norm_eq`: `‖(blaschkeFactor α).eval z‖ = ‖z - α‖` for `‖z‖ = 1`.
   - `blaschkeReflect_unit_circle_norm_eq`: `‖(blaschkeReflect c roots).eval z‖ = ‖(splitPoly c roots).eval z‖` for `‖z‖ = 1`.
3. **Exact Degree Bound & Top-Degree Coefficient Norm:**
   - `blaschkeReflect_degree_and_top_coeff`: `(blaschkeReflect c roots).coeff k = 0` for `k > roots.card`
     and `‖(blaschkeReflect c roots).coeff roots.card‖ = mahlerProd c roots`.
4. **Landau's Mahler-Measure Inequality (via Unit-Circle Parseval):**
   - `landau_mahler_le_l2_norm`: `(mahlerProd c roots)² ≤ ∑ k ∈ (splitPoly c roots).support, ‖(splitPoly c roots).coeff k‖²`.
   - `landau_mahler_le_l2_norm_of_poly`: for EVERY `P : ℂ[X]`,
     `(mahlerProd P.leadingCoeff P.roots)² ≤ ∑ k ∈ P.support, ‖P.coeff k‖²`.
   - `landau_mahler_le_sqrt_l2_norm_of_poly`: `mahlerProd P.leadingCoeff P.roots ≤ Real.sqrt (∑ k ∈ P.support, ‖P.coeff k‖²)`.
5. **Converse Vieta–Binomial Coefficient Bounds:**
   - `poly_coeff_norm_le_choose_mul_mahler`: `‖(splitPoly c roots).coeff k‖ ≤ (roots.card.choose k) * mahlerProd c roots`.
   - `poly_coeff_norm_le_choose_mul_mahler_of_poly`: for EVERY `P : ℂ[X]`,
     `‖P.coeff k‖ ≤ (P.natDegree.choose k) * mahlerProd P.leadingCoeff P.roots`.

All theorems are unconditional, `0 sorry`, standard axioms only (`[Classical.choice,
Quot.sound, propext]`), and pure `NO DATA` / `law` extent.
-/

set_option autoImplicit false

namespace FormalMathematics.Numerics.BlaschkeLandauMahler

open scoped BigOperators Polynomial
open Finset

/-- Algebraic Mahler measure product `M(c, roots) = ‖c‖ · ∏_{α ∈ roots} max(1, ‖α‖)`. -/
noncomputable def mahlerProd (c : ℂ) (roots : Multiset ℂ) : ℝ :=
  ‖c‖ * (roots.map (fun α : ℂ => max 1 ‖α‖)).prod

/-- The split polynomial `C c * ∏_{α ∈ roots} (X - C α)`. -/
noncomputable def splitPoly (c : ℂ) (roots : Multiset ℂ) : ℂ[X] :=
  Polynomial.C c * (roots.map (fun α : ℂ => Polynomial.X - Polynomial.C α)).prod

/-- Blaschke factor of a single root `α`: keeps `(X - C α)` when `‖α‖ ≤ 1`, and reflects
outer roots (`1 < ‖α‖`) to `(1 - C (star α) * X)`. -/
noncomputable def blaschkeFactor (α : ℂ) : ℂ[X] :=
  if ‖α‖ ≤ 1 then Polynomial.X - Polynomial.C α else 1 - Polynomial.C (star α) * Polynomial.X

/-- Full Blaschke-reflected polynomial `C c * ∏_{α ∈ roots} blaschkeFactor α`. -/
noncomputable def blaschkeReflect (c : ℂ) (roots : Multiset ℂ) : ℂ[X] :=
  Polynomial.C c * (roots.map blaschkeFactor).prod

theorem mahlerProd_nonneg (c : ℂ) (roots : Multiset ℂ) :
    0 ≤ mahlerProd c roots := by
  unfold mahlerProd
  refine mul_nonneg (norm_nonneg c) (Multiset.prod_nonneg fun x hx => ?_)
  rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩
  exact le_trans zero_le_one (le_max_left 1 ‖α‖)

theorem mahlerProd_mul (c₁ c₂ : ℂ) (r₁ r₂ : Multiset ℂ) :
    mahlerProd (c₁ * c₂) (r₁ + r₂) = mahlerProd c₁ r₁ * mahlerProd c₂ r₂ := by
  unfold mahlerProd
  rw [norm_mul, Multiset.map_add, Multiset.prod_add]
  ring

/-- **Unit-Circle Pointwise Isometry of a Single Blaschke Reflection:**
for every `α, z : ℂ` with `‖z‖ = 1`, `‖(blaschkeFactor α).eval z‖ = ‖z - α‖`. -/
theorem blaschkeFactor_unit_circle_norm_eq (α z : ℂ) (hz : ‖z‖ = 1) :
    ‖(blaschkeFactor α).eval z‖ = ‖z - α‖ := by
  unfold blaschkeFactor
  split_ifs with hα
  · simp
  · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have hsq : ‖1 - star α * z‖ ^ 2 = ‖z - α‖ ^ 2 := by
      have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w => by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hzz : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hz]; norm_num
      rw [h1, h1]
      congr 1
      simp only [star_sub, star_one, star_mul, star_star]
      calc (1 - star α * z) * (1 - star z * α)
          = 1 - star α * z - star z * α + (star α * α) * (z * star z) := by ring
        _ = (z * star z) - star α * z - star z * α + (star α * α) * 1 := by rw [hzz]
        _ = (z - α) * (star z - star α) := by ring
    nlinarith [norm_nonneg (1 - star α * z), norm_nonneg (z - α)]

/-- **Unit-Circle Pointwise Isometry of Full Blaschke Reflection:**
for every `c : ℂ`, `roots : Multiset ℂ`, and `z : ℂ` with `‖z‖ = 1`,
`‖(blaschkeReflect c roots).eval z‖ = ‖(splitPoly c roots).eval z‖`. -/
theorem blaschkeReflect_unit_circle_norm_eq (c : ℂ) (roots : Multiset ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(blaschkeReflect c roots).eval z‖ = ‖(splitPoly c roots).eval z‖ := by
  unfold blaschkeReflect splitPoly
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      norm_mul, norm_mul]
  congr 1
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul]
    rw [blaschkeFactor_unit_circle_norm_eq α z hz, ih]
    simp

/-- Degree upper bound and exact top-degree coefficient norm of `blaschkeReflect`:
`(blaschkeReflect c roots).coeff k = 0` for `k > roots.card` and
`‖(blaschkeReflect c roots).coeff roots.card‖ = mahlerProd c roots`. -/
theorem blaschkeReflect_degree_and_top_coeff (c : ℂ) (roots : Multiset ℂ) :
    (∀ k, Multiset.card roots < k → (blaschkeReflect c roots).coeff k = 0) ∧
      ‖(blaschkeReflect c roots).coeff (Multiset.card roots)‖ = mahlerProd c roots := by
  unfold blaschkeReflect mahlerProd
  have hcore : ∀ (s : Multiset ℂ),
      (∀ k, s.card < k → (s.map blaschkeFactor).prod.coeff k = 0) ∧
      ‖(s.map blaschkeFactor).prod.coeff s.card‖ = (s.map (fun α : ℂ => max 1 ‖α‖)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨fun k hk => ?_, by simp⟩
      simp only [Multiset.card_zero] at hk
      simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
    | cons α s ih =>
      rcases ih with ⟨hdeg_s, htop_s⟩
      have hbf_deg : ∀ k, 1 < k → (blaschkeFactor α).coeff k = 0 := by
        intro k hk
        unfold blaschkeFactor
        split_ifs
        · simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ k by omega, show k ≠ 0 by omega]
        · rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
          simp [show k ≠ 0 by omega, show 1 ≠ k by omega]
      have hbf_top : ‖(blaschkeFactor α).coeff 1‖ = max 1 ‖α‖ := by
        unfold blaschkeFactor
        split_ifs with hα
        · simp [max_eq_left hα]
        · push Not at hα
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
          simp [max_eq_right hα.le]
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      constructor
      · intro k hk
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases h1 : 1 < ab.1
        · rw [hbf_deg ab.1 h1, zero_mul]
        · have h2 : s.card < ab.2 := by omega
          rw [hdeg_s ab.2 h2, mul_zero]
      · rw [Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (1, s.card)]
        · rw [norm_mul, hbf_top, htop_s]
        · intro ab hab hne
          have hsum : ab.1 + ab.2 = s.card + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          by_cases h1 : 1 < ab.1
          · rw [hbf_deg ab.1 h1, zero_mul]
          · have h2 : s.card < ab.2 := by
              have : ab.1 ≠ 1 := fun h => hne (Prod.ext h (by omega))
              omega
            rw [hdeg_s ab.2 h2, mul_zero]
        · intro hnot
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
  rcases hcore roots with ⟨hdeg, htop⟩
  constructor
  · intro k hk
    rw [Polynomial.coeff_C_mul, hdeg k hk, mul_zero]
  · rw [Polynomial.coeff_C_mul, norm_mul, htop]

private theorem integral_exp_int_mul_I_unit (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    have hc : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have heq : (fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
        (fun θ : ℝ => Complex.exp (((n : ℂ) * Complex.I) * (θ : ℂ))) := by
      funext θ; congr 1; ring
    rw [heq, integral_exp_mul_complex hc]
    have hexp : Complex.exp (((n : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : ((n : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I n
    push_cast at hexp
    simp [hexp]

private theorem eval_poly_unit_circle_eq_sum (P : ℂ[X]) (θ : ℝ) :
    P.eval (Complex.exp ((θ : ℂ) * Complex.I)) =
      ∑ n ∈ P.support, P.coeff n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  rw [← Complex.exp_nat_mul]
  congr 2; ring

private theorem unit_circle_parseval_poly (P : ℂ[X]) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
      (2 * Real.pi) * ∑ n ∈ P.support, ‖P.coeff n‖ ^ 2 := by
  have hnorm : ∀ θ : ℝ,
      ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
        (∑ n ∈ P.support, ∑ m ∈ P.support,
          P.coeff n * star (P.coeff m) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    intro θ
    set z : ℂ := P.eval (Complex.exp ((θ : ℂ) * Complex.I))
    have h1 : ‖z‖ ^ 2 = (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1]
    congr 1
    dsimp only [z]
    rw [eval_poly_unit_circle_eq_sum, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [star_mul, Complex.star_def]
    have hconj : (starRingEnd ℂ) (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
    rw [hconj]
    have hexp :
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc P.coeff n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
          (Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) * (starRingEnd ℂ) (P.coeff m))
        = P.coeff n * (starRingEnd ℂ) (P.coeff m) *
            (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))) := by ring
      _ = P.coeff n * (starRingEnd ℂ) (P.coeff m) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by rw [hexp]
  simp_rw [hnorm]
  have hint_c : IntervalIntegrable
      (fun θ : ℝ => ∑ n ∈ P.support, ∑ m ∈ P.support,
        P.coeff n * star (P.coeff m) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.reCLM (∑ n ∈ P.support, ∑ m ∈ P.support,
        P.coeff n * star (P.coeff m) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) = _
  rw [ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_c,
      intervalIntegral.integral_finsetSum]
  · simp only [Complex.reCLM_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_eq_single n]
      · simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
            intervalIntegral.integral_const, sub_zero]
        have hre : ((2 * Real.pi : ℝ) • (P.coeff n * star (P.coeff n))).re =
            (2 * Real.pi) * ‖P.coeff n‖ ^ 2 := by
          rw [Complex.real_smul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
              ← Complex.ofReal_mul, Complex.ofReal_re]
        simpa [Complex.real_smul] using hre
      · intro m _ hmn
        rw [intervalIntegral.integral_const_mul]
        have hsub : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
        rw [integral_exp_int_mul_I_unit ((n : ℤ) - (m : ℤ)), if_neg hsub, mul_zero]
      · intro hnot; exact absurd hn hnot
    · intro m _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro n _; exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **Landau's Mahler-Measure Inequality (`M(P)² ≤ ‖P‖_{L²(S¹)}²`) via Blaschke Reflection:**
for every leading coefficient `c : ℂ` and root multiset `roots : Multiset ℂ`,
`(‖c‖ · ∏_{α ∈ roots} max(1, ‖α‖))² ≤ ∑ k ∈ P.support, ‖P.coeff k‖²`. -/
theorem landau_mahler_le_l2_norm (c : ℂ) (roots : Multiset ℂ) :
    (mahlerProd c roots) ^ 2 ≤
      ∑ k ∈ (splitPoly c roots).support, ‖(splitPoly c roots).coeff k‖ ^ 2 := by
  set P := splitPoly c roots
  set Q := blaschkeReflect c roots
  have hl2_eq :
      ∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2 = ∑ k ∈ P.support, ‖P.coeff k‖ ^ 2 := by
    have hP := unit_circle_parseval_poly P
    have hQ := unit_circle_parseval_poly Q
    have hint_eq :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hz1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      rw [blaschkeReflect_unit_circle_norm_eq c roots _ hz1]
    rw [hQ, hP] at hint_eq
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hint_eq
  rw [← hl2_eq, ← (blaschkeReflect_degree_and_top_coeff c roots).2]
  by_cases hmem : Multiset.card roots ∈ Q.support
  · exact Finset.single_le_sum (f := fun k => ‖Q.coeff k‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
  · have hc0 : Q.coeff (Multiset.card roots) = 0 := by
      simpa [Polynomial.mem_support_iff] using hmem
    rw [hc0, norm_zero, zero_pow (by omega)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem card_roots_eq_natDegree (P : ℂ[X]) :
    Multiset.card P.roots = P.natDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  · exact ((IsAlgClosed.splits P).natDegree_eq_card_roots).symm

private theorem splitPoly_roots_eq (P : ℂ[X]) :
    splitPoly P.leadingCoeff P.roots = P := by
  unfold splitPoly
  exact Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (card_roots_eq_natDegree P)

/-- **Landau's Mahler-Measure Inequality for every complex polynomial `P : ℂ[X]`:**
`(‖P.leadingCoeff‖ · ∏_{α ∈ P.roots} max(1, ‖α‖))² ≤ ∑ k ∈ P.support, ‖P.coeff k‖²`. -/
theorem landau_mahler_le_l2_norm_of_poly (P : ℂ[X]) :
    (mahlerProd P.leadingCoeff P.roots) ^ 2 ≤
      ∑ k ∈ P.support, ‖P.coeff k‖ ^ 2 := by
  have h := landau_mahler_le_l2_norm P.leadingCoeff P.roots
  rwa [splitPoly_roots_eq P] at h

/-- **Square-root form of Landau's Inequality (`M(P) ≤ ‖P‖_{L²(S¹)}`):** -/
theorem landau_mahler_le_sqrt_l2_norm_of_poly (P : ℂ[X]) :
    mahlerProd P.leadingCoeff P.roots ≤
      Real.sqrt (∑ k ∈ P.support, ‖P.coeff k‖ ^ 2) := by
  have hnn : 0 ≤ mahlerProd P.leadingCoeff P.roots := mahlerProd_nonneg P.leadingCoeff P.roots
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (landau_mahler_le_l2_norm_of_poly P)

/-- **Converse Vieta–Binomial Coefficient Bound (`‖P.coeff k‖ ≤ (roots.card.choose k) * M(P)`):** -/
theorem poly_coeff_norm_le_choose_mul_mahler (c : ℂ) (roots : Multiset ℂ) (k : ℕ) :
    ‖(splitPoly c roots).coeff k‖ ≤ ((Multiset.card roots).choose k : ℝ) * mahlerProd c roots := by
  unfold splitPoly mahlerProd
  rw [Polynomial.coeff_C_mul, norm_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  induction roots using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k' => simp [Polynomial.coeff_one]
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set P := (s.map (fun β : ℂ => Polynomial.X - Polynomial.C β)).prod
    set M := (s.map (fun β : ℂ => max 1 ‖β‖)).prod
    have hM_nn : 0 ≤ M := Multiset.prod_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨β, _, rfl⟩
      exact le_trans zero_le_one (le_max_left 1 ‖β‖)
    have h1_le : (1 : ℝ) ≤ max 1 ‖α‖ := le_max_left 1 ‖α‖
    have hα_le : ‖α‖ ≤ max 1 ‖α‖ := le_max_right 1 ‖α‖
    cases k with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
          zero_mul, zero_sub, norm_neg, Polynomial.coeff_C_mul, norm_mul, Nat.choose_zero_right,
          Nat.cast_one, one_mul]
      have h0 := ih 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at h0
      calc ‖α‖ * ‖P.coeff 0‖ ≤ (max 1 ‖α‖) * M :=
        mul_le_mul hα_le h0 (norm_nonneg _) (le_trans zero_le_one h1_le)
    | succ k' =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have htri := norm_sub_le (P.coeff k') (α * P.coeff (k' + 1))
      rw [norm_mul] at htri
      have hA := ih k'
      have hB := ih (k' + 1)
      have hch : ((s.card + 1).choose (k' + 1) : ℝ) =
          (s.card.choose k' : ℝ) + (s.card.choose (k' + 1) : ℝ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hch]
      calc ‖P.coeff k' - α * P.coeff (k' + 1)‖
          ≤ ‖P.coeff k'‖ + ‖α‖ * ‖P.coeff (k' + 1)‖ := htri
        _ ≤ (s.card.choose k' : ℝ) * M + ‖α‖ * ((s.card.choose (k' + 1) : ℝ) * M) :=
            add_le_add hA (mul_le_mul_of_nonneg_left hB (norm_nonneg α))
        _ ≤ (s.card.choose k' : ℝ) * (max 1 ‖α‖ * M) +
              (s.card.choose (k' + 1) : ℝ) * (max 1 ‖α‖ * M) := by
            refine add_le_add ?_ ?_
            · have : M ≤ max 1 ‖α‖ * M := by nlinarith
              exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
            · rw [mul_left_comm]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hα_le hM_nn) (Nat.cast_nonneg _)
        _ = ((s.card.choose k' : ℝ) + (s.card.choose (k' + 1) : ℝ)) * (max 1 ‖α‖ * M) := by ring

/-- **Converse Vieta–Binomial Coefficient Bound for every complex polynomial `P : ℂ[X]`:**
`‖P.coeff k‖ ≤ (P.natDegree.choose k) * M(P)`. -/
theorem poly_coeff_norm_le_choose_mul_mahler_of_poly (P : ℂ[X]) (k : ℕ) :
    ‖P.coeff k‖ ≤ (P.natDegree.choose k : ℝ) * mahlerProd P.leadingCoeff P.roots := by
  have h := poly_coeff_norm_le_choose_mul_mahler P.leadingCoeff P.roots k
  rwa [splitPoly_roots_eq P, card_roots_eq_natDegree P] at h

end FormalMathematics.Numerics.BlaschkeLandauMahler
