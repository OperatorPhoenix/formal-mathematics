import Mathlib

/-!
# Repeated-Block Bypass Obstruction, Local-Slab Edit Spectral Cost & Conjugation Gauge Recovery

Machine-checked (`0 sorry`, 3 standard axioms `[Classical.choice, Quot.sound, propext]`, `law`
extent, zero number theory, zero ultrafilters) formalization of three finite-dimensional algebraic
and spectral cores extracted from OpenAI Math (Dec 12, 2026):

1. **Chord-vs-Station Bypass Obstruction (`Paper 3 (382B) Lem 5.1`, Section 1):**
   - `kroneckerLeft`, `chainProd`, `finrank_iInf_ker_ge`, `chain_perturbation_bypass_kernel_survival`,
     `repeatedBlock_kronecker_bypass_kernel_survival`: exact bypass-kernel survival of dimension
     `≥ C₀ * R₀ - ∑_j rank(E_j)` for chains `I_{C₀} ⊗ B_j + E_j` on `K^{C₀} ⊗ K^{R₀}`, plus exact
     rank-deviation ceiling `≤ ∑_j rank(E_j)`.
2. **Local-Slab vs. Global Edit Spectral Cost & Norm-Free Spectral Drop (`Paper 1 §17.2` & `Paper 3 Lem 5.1`, Section 2):**
   - `slabOverhead`, `softSum2`, `softSum2_eq_add_slabOverhead`, `slabOverhead_le_exp_bound`,
     `slabOverhead_strictMono_width`, `localSlab_edit_overhead_exponential_damping`,
     `localSlab_factorization_deficit`, `localSlab_vs_global_edit_strict_separation`,
     `chord_vs_station_normFree_spectral_drop`.
3. **Slope-Intercept / Affine-Shift Obstruction Lift (`Paper 3 (382B) Lem 5.2`, Section 3):**
   - `slopeIntercept_quadratic_telescoping`, `slopeGauge_conjugation_decouples_slope`,
     `matrix_gauge_conjugation_chain_cancel`, `slopeCoupledEntry_zero_selects_affine_line`,
     `bini_polynomial_power_specialization`.
4. **Finite-Dim Conjugation-Orbit Gauge Recovery (`Paper 4 (382A) §2.2 eq:descended`, Section 4):**
   - `conjOp`, `conjSpanSubalgebra`, `conjSpanSubalgebra_preserves_subspace`,
     `finiteDim_subalgebra_inv_mem`, `recoveredGaugeGroup`, `subgroup_le_recoveredGaugeGroup`,
     `conjugation_orbit_lie_gauge_recovery`, `mem_centralizer_iff_conjOp_fixed`.
-/

namespace FormalMathematics.TensorSpectrum.RepeatedBlockBypassAndLocalSlab

open scoped BigOperators Matrix

/-!
## 1. Chord-vs-Station Bypass Obstruction & Kernel Survival (Paper 3 (382B) Lem 5.1)
-/

section BypassObstruction

/-- Left-Kronecker action `I_{C₀} ⊗ L` on `K^{C₀} ⊗ K^{R₀} ≃ (Fin C₀ → Fin R₀ → K)`. -/
def kroneckerLeft {K : Type*} [Semiring K] {C₀ R₀ : ℕ}
    (L : (Fin R₀ → K) →ₗ[K] (Fin R₀ → K)) : (Fin C₀ → Fin R₀ → K) →ₗ[K] (Fin C₀ → Fin R₀ → K) where
  toFun f c := L (f c)
  map_add' _ _ := by ext c r; simp
  map_smul' _ _ := by ext c r; simp

@[simp] lemma kroneckerLeft_apply {K : Type*} [Semiring K] {C₀ R₀ : ℕ}
    (L : (Fin R₀ → K) →ₗ[K] (Fin R₀ → K)) (f : Fin C₀ → Fin R₀ → K) (c : Fin C₀) :
    kroneckerLeft L f c = L (f c) := rfl

lemma kroneckerLeft_id {K : Type*} [Semiring K] {C₀ R₀ : ℕ} :
    kroneckerLeft (C₀ := C₀) (LinearMap.id : (Fin R₀ → K) →ₗ[K] (Fin R₀ → K)) = LinearMap.id := by
  ext f c r; rfl

lemma kroneckerLeft_comp {K : Type*} [Semiring K] {C₀ R₀ : ℕ}
    (L₂ L₁ : (Fin R₀ → K) →ₗ[K] (Fin R₀ → K)) :
    (kroneckerLeft (C₀ := C₀) L₂).comp (kroneckerLeft L₁) = kroneckerLeft (L₂.comp L₁) := by
  ext f c r; rfl

/-- Ordered composition `M (n-1) ∘ ⋯ ∘ M 0` of a length-`n` chain of linear maps. -/
def chainProd {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V] :
    {n : ℕ} → (Fin n → V →ₗ[K] V) → (V →ₗ[K] V)
  | 0, _ => LinearMap.id
  | n + 1, M => (M (Fin.last n)).comp (chainProd (fun j : Fin n => M j.castSucc))

/-- Prefix product `M (j-1) ∘ ⋯ ∘ M 0` preceding step `j`. -/
def prefixProd {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {n : ℕ} (M : Fin n → V →ₗ[K] V) (j : Fin n) : V →ₗ[K] V :=
  chainProd (fun i : Fin j.1 => M ⟨i.1, Nat.lt_trans i.2 j.2⟩)

lemma chainProd_kroneckerLeft {K : Type*} [Semiring K] {C₀ R₀ : ℕ} :
    ∀ {n : ℕ} (B : Fin n → (Fin R₀ → K) →ₗ[K] (Fin R₀ → K)),
      chainProd (fun j => kroneckerLeft (C₀ := C₀) (B j)) = kroneckerLeft (chainProd B)
  | 0, _ => kroneckerLeft_id.symm
  | n + 1, B => by
      simp only [chainProd]
      rw [chainProd_kroneckerLeft (fun j : Fin n => B j.castSucc), kroneckerLeft_comp]

lemma finrank_inf_ker_ge {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) (T : V →ₗ[K] V) :
    Module.finrank K U - Module.finrank K (LinearMap.range T) ≤
      Module.finrank K (U ⊓ LinearMap.ker T : Submodule K V) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker T)
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  have hsup : Module.finrank K (U ⊔ LinearMap.ker T : Submodule K V) ≤ Module.finrank K V :=
    Submodule.finrank_le _
  omega

/-- Subadditivity of kernel codimension across a finite family of endomorphisms. -/
theorem finrank_iInf_ker_ge {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    ∀ {n : ℕ} (T : Fin n → V →ₗ[K] V),
      Module.finrank K V - ∑ j : Fin n, Module.finrank K (LinearMap.range (T j)) ≤
        Module.finrank K (⨅ j : Fin n, LinearMap.ker (T j) : Submodule K V)
  | 0, T => by
      have htop : (⨅ j : Fin 0, LinearMap.ker (T j) : Submodule K V) = ⊤ := by ext x; simp
      rw [htop, finrank_top]; simp
  | n + 1, T => by
      have ih := finrank_iInf_ker_ge (fun j : Fin n => T j.castSucc)
      have h_inf_eq :
          (⨅ j : Fin (n + 1), LinearMap.ker (T j) : Submodule K V) =
            (⨅ j : Fin n, LinearMap.ker (T j.castSucc) : Submodule K V) ⊓
              LinearMap.ker (T (Fin.last n)) := by
        ext x
        simp only [Submodule.mem_iInf, Submodule.mem_inf]
        exact Fin.forall_fin_succ'
      have hstep := finrank_inf_ker_ge
        (⨅ j : Fin n, LinearMap.ker (T j.castSucc) : Submodule K V) (T (Fin.last n))
      rw [h_inf_eq, Fin.sum_univ_castSucc]
      omega

lemma finrank_range_comp_le_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : V →ₗ[K] V) :
    Module.finrank K (LinearMap.range (A.comp B)) ≤ Module.finrank K (LinearMap.range A) :=
  Submodule.finrank_mono fun _ ⟨x, hx⟩ => ⟨B x, hx⟩

lemma chainProd_eq_on_bypassKernel {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V] :
    ∀ {n : ℕ} (L E : Fin n → V →ₗ[K] V) (x : V),
      (∀ j : Fin n, E j (prefixProd L j x) = 0) →
      chainProd (fun j => L j + E j) x = chainProd L x
  | 0, _, _, _, _ => rfl
  | n + 1, L, E, x, hx => by
      simp only [chainProd, LinearMap.comp_apply, LinearMap.add_apply]
      have hpre : chainProd (fun j : Fin n => L j.castSucc + E j.castSucc) x =
          chainProd (fun j : Fin n => L j.castSucc) x := by
        refine chainProd_eq_on_bypassKernel (fun j => L j.castSucc) (fun j => E j.castSucc) x ?_
        intro j
        exact hx j.castSucc
      rw [hpre]
      have hlast : E (Fin.last n) (chainProd (fun j : Fin n => L j.castSucc) x) = 0 :=
        hx (Fin.last n)
      rw [hlast, add_zero]

/-- **Exact Bypass-Kernel Survival & Rank-Deviation Bound:**
For any length-`n` perturbed linear chain `M_j = L_j + E_j` on finite-dimensional `V`, the bypass
subspace `K_bypass = ⋂_j ker(E_j ∘ P_{j-1})` has dimension at least `dim V - ∑_j rank(E_j)`, the
perturbed chain agrees identically with `L` on `K_bypass`, and
`rank(∏(L_j + E_j) - ∏ L_j) ≤ ∑_j rank(E_j)`. -/
theorem chain_perturbation_bypass_kernel_survival {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {n : ℕ} (L E : Fin n → V →ₗ[K] V) :
    let K_bypass : Submodule K V := ⨅ j : Fin n, LinearMap.ker ((E j).comp (prefixProd L j))
    Module.finrank K V - ∑ j : Fin n, Module.finrank K (LinearMap.range (E j)) ≤
        Module.finrank K K_bypass ∧
      (∀ x ∈ K_bypass, chainProd (fun j => L j + E j) x = chainProd L x) ∧
      Module.finrank K (LinearMap.range (chainProd (fun j => L j + E j) - chainProd L)) ≤
        ∑ j : Fin n, Module.finrank K (LinearMap.range (E j)) := by
  intro K_bypass
  have hsum_le : ∑ j : Fin n, Module.finrank K (LinearMap.range ((E j).comp (prefixProd L j))) ≤
      ∑ j : Fin n, Module.finrank K (LinearMap.range (E j)) :=
    Finset.sum_le_sum fun j _ => finrank_range_comp_le_left (E j) (prefixProd L j)
  have hdim : Module.finrank K V - ∑ j : Fin n, Module.finrank K (LinearMap.range (E j)) ≤
      Module.finrank K K_bypass := by
    have h := finrank_iInf_ker_ge (fun j : Fin n => (E j).comp (prefixProd L j))
    dsimp only [K_bypass]; omega
  have hagree : ∀ x ∈ K_bypass, chainProd (fun j => L j + E j) x = chainProd L x := by
    intro x hx
    refine chainProd_eq_on_bypassKernel L E x ?_
    intro j
    have hj : x ∈ LinearMap.ker ((E j).comp (prefixProd L j)) :=
      (Submodule.mem_iInf _).mp hx j
    simpa [LinearMap.mem_ker] using hj
  have hker_le : K_bypass ≤ LinearMap.ker (chainProd (fun j => L j + E j) - chainProd L) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact hagree x hx
  have hrank : Module.finrank K (LinearMap.range (chainProd (fun j => L j + E j) - chainProd L)) ≤
      ∑ j : Fin n, Module.finrank K (LinearMap.range (E j)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (chainProd (fun j => L j + E j) - chainProd L)
    have h2 : Module.finrank K K_bypass ≤
        Module.finrank K (LinearMap.ker (chainProd (fun j => L j + E j) - chainProd L)) :=
      Submodule.finrank_mono hker_le
    omega
  exact ⟨hdim, hagree, hrank⟩

/-- **Repeated-Block Kronecker Bypass Kernel Survival (Paper 3 (382B) `Lem 5.1` algebraic core):**
On `K^{C₀} ⊗ K^{R₀}`, a perturbed Kronecker chain `I_{C₀} ⊗ B_j + E_j` with
`∑_j rank(E_j) < C₀ * R₀` preserves a bypass subspace of dimension `≥ C₀ * R₀ - ∑_j rank(E_j)`
on which the perturbed chain acts identically as `I_{C₀} ⊗ (∏ B_j)`. -/
theorem repeatedBlock_kronecker_bypass_kernel_survival {K : Type*} [Field K]
    {C₀ R₀ n : ℕ} (B : Fin n → (Fin R₀ → K) →ₗ[K] (Fin R₀ → K))
    (E : Fin n → (Fin C₀ → Fin R₀ → K) →ₗ[K] (Fin C₀ → Fin R₀ → K)) :
    let V := Fin C₀ → Fin R₀ → K
    let L : Fin n → V →ₗ[K] V := fun j => kroneckerLeft (B j)
    let K_bypass : Submodule K V := ⨅ j : Fin n, LinearMap.ker ((E j).comp (prefixProd L j))
    C₀ * R₀ - ∑ j : Fin n, Module.finrank K (LinearMap.range (E j)) ≤
        Module.finrank K K_bypass ∧
      (∀ x ∈ K_bypass,
        chainProd (fun j => kroneckerLeft (B j) + E j) x = kroneckerLeft (chainProd B) x) := by
  intro V L K_bypass
  have hV : Module.finrank K V = C₀ * R₀ := by
    simp [V, Module.finrank_pi_fintype, Fintype.card_fin]
  obtain ⟨hdim, hagree, _⟩ := chain_perturbation_bypass_kernel_survival L E
  refine ⟨by rwa [hV] at hdim, ?_⟩
  intro x hx
  rw [hagree x hx, chainProd_kroneckerLeft]

end BypassObstruction

/-!
## 2. Local-Slab vs. Global Edit Spectral Cost (Paper 1 §17.2) & Norm-Free Spectral Drop (Paper 3 Lem 5.1)
-/

section LocalSlabAndSpectralDrop

/-- Local direct-sum overhead `Δ log₂(1 + 2^{-g / Δ})` for width `Δ > 0` and spectral deficit `g`. -/
noncomputable def slabOverhead (Δ g : ℝ) : ℝ :=
  Δ * Real.logb 2 (1 + (2 : ℝ) ^ (-(g / Δ)))

/-- Base-2 soft-sum direct-sum price `Δ log₂(2^{a/Δ} + 2^{b/Δ})`. -/
noncomputable def softSum2 (Δ a b : ℝ) : ℝ :=
  Δ * Real.logb 2 ((2 : ℝ) ^ (a / Δ) + (2 : ℝ) ^ (b / Δ))

lemma softSum2_eq_add_slabOverhead {Δ a b : ℝ} (hΔ : 0 < Δ) :
    softSum2 Δ a b = a + slabOverhead Δ (a - b) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (a / Δ) := Real.rpow_pos_of_pos h2pos _
  have h1_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-((a - b) / Δ)) := by
    linarith [Real.rpow_pos_of_pos h2pos (-((a - b) / Δ))]
  have hfact : (2 : ℝ) ^ (a / Δ) + (2 : ℝ) ^ (b / Δ) =
      (2 : ℝ) ^ (a / Δ) * (1 + (2 : ℝ) ^ (-((a - b) / Δ))) := by
    rw [mul_add, mul_one, ← Real.rpow_add h2pos]
    congr 2; field_simp [ne_of_gt hΔ]; ring
  unfold softSum2 slabOverhead
  rw [hfact, Real.logb_mul (ne_of_gt hpow_pos) (ne_of_gt h1_pos),
    Real.logb_rpow h2pos h2ne1, mul_add]
  congr 1; field_simp [ne_of_gt hΔ]

lemma slabOverhead_nonneg {Δ g : ℝ} (hΔ : 0 < Δ) : 0 ≤ slabOverhead Δ g := by
  unfold slabOverhead
  have hge1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-(g / Δ)) := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(g / Δ))]
  exact mul_nonneg (le_of_lt hΔ) (Real.logb_nonneg (by norm_num) hge1)

lemma slabOverhead_zero_deficit {Δ : ℝ} : slabOverhead Δ 0 = Δ := by
  unfold slabOverhead
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  norm_num [hlog2]

/-- Exponential damping bound: `Δ log₂(1 + 2^{-g/Δ}) ≤ (Δ / ln 2) 2^{-g/Δ}`. -/
theorem slabOverhead_le_exp_bound {Δ g : ℝ} (hΔ : 0 < Δ) :
    slabOverhead Δ g ≤ (Δ / Real.log 2) * (2 : ℝ) ^ (-(g / Δ)) := by
  unfold slabOverhead
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_pos : 0 < (2 : ℝ) ^ (-(g / Δ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog_le : Real.log (1 + (2 : ℝ) ^ (-(g / Δ))) ≤ (2 : ℝ) ^ (-(g / Δ)) := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (2 : ℝ) ^ (-(g / Δ)))
    linarith
  calc
    Δ * (Real.log (1 + (2 : ℝ) ^ (-(g / Δ))) / Real.log 2)
      = (Δ / Real.log 2) * Real.log (1 + (2 : ℝ) ^ (-(g / Δ))) := by ring
    _ ≤ (Δ / Real.log 2) * (2 : ℝ) ^ (-(g / Δ)) :=
        mul_le_mul_of_nonneg_left hlog_le (div_nonneg (le_of_lt hΔ) (le_of_lt hlog2_pos))

/-- **Strict Monotonicity in Slab Width (`Paper 1 §17.2`):**
For any positive spectral deficit `g > 0`, `Δ ↦ Δ log₂(1 + 2^{-g/Δ})` is strictly increasing on
`(0, ∞)` (narrower slabs strictly reduce direct-sum spectral overhead). -/
theorem slabOverhead_strictMono_width {g : ℝ} (hg : 0 < g) :
    StrictMonoOn (fun Δ => slabOverhead Δ g) (Set.Ioi 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := g * Real.log 2 with hc_def
  have hc_pos : 0 < c := mul_pos hg hlog2_pos
  have heq : ∀ Δ ∈ Set.Ioi (0 : ℝ),
      slabOverhead Δ g = (Δ * Real.log (1 + Real.exp (-(c / Δ)))) / Real.log 2 := by
    intro Δ _
    unfold slabOverhead
    rw [Real.logb, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have harg : Real.log 2 * -(g / Δ) = -(c / Δ) := by rw [hc_def]; ring
    rw [harg]; ring
  have hmono : StrictMonoOn (fun Δ => Δ * Real.log (1 + Real.exp (-(c / Δ)))) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · refine ContinuousOn.mul continuousOn_id ?_
      refine ContinuousOn.log ?_ (fun x _ => ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))
      refine continuousOn_const.add (ContinuousOn.rexp ?_)
      exact (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx).neg
    · intro x hx
      rw [interior_Ioi] at hx
      have hx_ne : x ≠ 0 := ne_of_gt hx
      have hpos : 0 < 1 + Real.exp (-(c / x)) := by positivity
      have h_inner : HasDerivAt (fun t => -(c / t)) (c / x ^ 2) x := by
        have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx_ne
        have h2 := h1.const_mul (-c)
        have hf : (fun t : ℝ => -(c / t)) = (fun t : ℝ => -c * t⁻¹) := by
          ext t; simp [div_eq_mul_inv]
        have hd : c / x ^ 2 = -c * -(x ^ 2)⁻¹ := by simp [div_eq_mul_inv]
        rw [hf, hd]; exact h2
      have h_exp : HasDerivAt (fun t => 1 + Real.exp (-(c / t)))
          (Real.exp (-(c / x)) * (c / x ^ 2)) x := by
        simpa using (h_inner.exp).const_add 1
      have h_log : HasDerivAt (fun t => Real.log (1 + Real.exp (-(c / t))))
          ((Real.exp (-(c / x)) * (c / x ^ 2)) / (1 + Real.exp (-(c / x)))) x :=
        h_exp.log (ne_of_gt hpos)
      have h_prod : HasDerivAt (fun t => t * Real.log (1 + Real.exp (-(c / t))))
          (1 * Real.log (1 + Real.exp (-(c / x))) +
            x * ((Real.exp (-(c / x)) * (c / x ^ 2)) / (1 + Real.exp (-(c / x))))) x :=
        (hasDerivAt_id x).mul h_log
      rw [h_prod.deriv]
      have hlog_pos : 0 < Real.log (1 + Real.exp (-(c / x))) :=
        Real.log_pos (by linarith [Real.exp_pos (-(c / x))])
      have hxpos : 0 < x := hx
      have hterm_pos : 0 < x * ((Real.exp (-(c / x)) * (c / x ^ 2)) /
          (1 + Real.exp (-(c / x)))) := by positivity
      linarith
  intro x hx y hy hxy
  dsimp only
  rw [heq x hx, heq y hy]
  exact div_lt_div_of_pos_right (hmono hx hy hxy) hlog2_pos

/-- **Local-Slab Exponentially-Damped Edit Cost (`Paper 1 §17.2`):**
Inserting a rank-bounded edit with deficit `g ≥ c τ` inside a thin slab of width `0 < Δ ≤ 2 τ`
incurs overhead at most `(2 τ / ln 2) 2^{-c / 2}`. -/
theorem localSlab_edit_overhead_exponential_damping {Δ τ c g : ℝ}
    (hΔ : 0 < Δ) (hc : 0 < c) (hΔ_le : Δ ≤ 2 * τ) (hg : c * τ ≤ g) :
    slabOverhead Δ g ≤ (2 * τ / Real.log 2) * (2 : ℝ) ^ (-(c / 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : slabOverhead Δ g ≤ (Δ / Real.log 2) * (2 : ℝ) ^ (-(g / Δ)) :=
    slabOverhead_le_exp_bound hΔ
  have hratio : c / 2 ≤ g / Δ := by
    have hct : c / 2 ≤ c * τ / Δ := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hΔ]; nlinarith
    exact le_trans hct (div_le_div_of_nonneg_right hg (le_of_lt hΔ))
  have hpow : (2 : ℝ) ^ (-(g / Δ)) ≤ (2 : ℝ) ^ (-(c / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hratio)
  have hcoeff : Δ / Real.log 2 ≤ 2 * τ / Real.log 2 :=
    div_le_div_of_nonneg_right hΔ_le (le_of_lt hlog2_pos)
  calc
    slabOverhead Δ g ≤ (Δ / Real.log 2) * (2 : ℝ) ^ (-(g / Δ)) := h1
    _ ≤ (Δ / Real.log 2) * (2 : ℝ) ^ (-(c / 2)) :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg (le_of_lt hΔ) (le_of_lt hlog2_pos))
    _ ≤ (2 * τ / Real.log 2) * (2 : ℝ) ^ (-(c / 2)) :=
        mul_le_mul_of_nonneg_right hcoeff (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))

/-- **Slab-Factorization Deficit Geometry (`Paper 1 §17.2`):**
Factoring a rank-reduced edit of log-dimension `N - δ_rank` across the middle third of a width-`τ`
slab with incoming/outgoing wire lengths `≤ τ/3 + ε` per bit yields deficit
`g ≥ (τ / 3) δ_rank - 2 N ε`. -/
theorem localSlab_factorization_deficit {N τ δ_rank ε mainCost editCost : ℝ}
    (hmain : N * τ ≤ mainCost)
    (hedit : editCost ≤ 2 * N * (τ / 3 + ε) + (τ / 3) * (N - δ_rank)) :
    (τ / 3) * δ_rank - 2 * N * ε ≤ mainCost - editCost := by
  linarith

/-- **Local-Slab vs. Global Edit Strict Separation (`Paper 1 §17.2`):**
Narrower slabs strictly decrease overhead, `M` thin slabs incur exponentially damped overhead
`≤ M (2 τ / ln 2) 2^{-c/2}`, whereas an equal-level global edit incurs exact cost `Δ_glob`. -/
theorem localSlab_vs_global_edit_strict_separation {Δ_loc Δ_glob τ c g : ℝ} {M : ℕ}
    (hΔloc : 0 < Δ_loc) (hΔlt : Δ_loc < Δ_glob) (hc : 0 < c)
    (hg_pos : 0 < g) (hΔ_le : Δ_loc ≤ 2 * τ) (hg : c * τ ≤ g) :
    slabOverhead Δ_loc g < slabOverhead Δ_glob g ∧
      (M : ℝ) * slabOverhead Δ_loc g ≤ (M : ℝ) * ((2 * τ / Real.log 2) * (2 : ℝ) ^ (-(c / 2))) ∧
      slabOverhead Δ_glob 0 = Δ_glob := by
  refine ⟨slabOverhead_strictMono_width hg_pos hΔloc (lt_trans hΔloc hΔlt) hΔlt, ?_,
    slabOverhead_zero_deficit⟩
  exact mul_le_mul_of_nonneg_left
    (localSlab_edit_overhead_exponential_damping hΔloc hc hΔ_le hg) (Nat.cast_nonneg M)

/-- **Chord-vs-Station Norm-Free Spectral Drop (`Paper 3 (382B) Lem 5.1`):**
Summing local-slab station bounds across an `n`-step repeated-block chain with chord length `1`,
detour length `1 + 2 γ`, local widths `0 < Δ_j ≤ 2 l_j`, and low-rank deficits `c₀ l_j log₂ U`
yields a strict norm-free spectral drop `≤ w(T_id) - γ / 2` independent of operator norms. -/
theorem chord_vs_station_normFree_spectral_drop {n : ℕ}
    {C₀ R₀ d₀ U γ c₀ δ₁ : ℝ}
    (hC₀ : 0 < C₀) (hR₀ : 0 < R₀) (hU : 1 < U) (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (h l Δ stationCost : Fin n → ℝ)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_le : ∀ j, Δ j ≤ 2 * l j)
    (h_chord : ∑ j : Fin n, h j = 1)
    (h_detour : ∑ j : Fin n, l j = 1 + 2 * γ)
    (h_station : ∀ j : Fin n,
      stationCost j ≤ h j * Real.logb 2 C₀ + l j * Real.logb 2 R₀ +
        slabOverhead (Δ j) (c₀ * l j * Real.logb 2 U))
    (h_dim : Real.logb 2 (C₀ * R₀) ≤ (n : ℝ) + Real.logb 2 d₀ + δ₁)
    (h_margin : 1 ≤ (n : ℝ) - 2 * Real.logb 2 R₀)
    (h_err : δ₁ + (∑ j : Fin n, Δ j) * Real.logb 2 (1 + U ^ (-(c₀ / 2))) ≤ γ / 2) :
    ∑ j : Fin n, stationCost j ≤ ((1 + γ) * (n : ℝ) + Real.logb 2 d₀) - γ / 2 := by
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hUpos : 0 < U := lt_trans zero_lt_one hU
  have hlogU_pos : 0 < Real.logb 2 U := Real.logb_pos h2gt1 hU
  have hstep_oh : ∀ j : Fin n,
      slabOverhead (Δ j) (c₀ * l j * Real.logb 2 U) ≤
        Δ j * Real.logb 2 (1 + U ^ (-(c₀ / 2))) := by
    intro j
    unfold slabOverhead
    have hrat : c₀ / 2 ≤ c₀ * l j / Δ j := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (hΔ_pos j)]; nlinarith [hΔ_le j]
    have hexp : -(c₀ * l j * Real.logb 2 U / Δ j) ≤ -(c₀ / 2) * Real.logb 2 U := by
      have := mul_le_mul_of_nonneg_right hrat (le_of_lt hlogU_pos)
      linarith [show c₀ * l j * Real.logb 2 U / Δ j = c₀ * l j / Δ j * Real.logb 2 U by ring]
    have hrpow : (2 : ℝ) ^ (-(c₀ * l j * Real.logb 2 U / Δ j)) ≤ U ^ (-(c₀ / 2)) := by
      have hUeq : U ^ (-(c₀ / 2)) = (2 : ℝ) ^ (-(c₀ / 2) * Real.logb 2 U) := by
        rw [mul_comm, Real.rpow_mul (le_of_lt h2pos),
          Real.rpow_logb h2pos (by norm_num : (2 : ℝ) ≠ 1) hUpos]
      rw [hUeq]; exact Real.rpow_le_rpow_of_exponent_le (le_of_lt h2gt1) hexp
    have hpos : 0 < 1 + (2 : ℝ) ^ (-(c₀ * l j * Real.logb 2 U / Δ j)) := by
      linarith [Real.rpow_pos_of_pos h2pos (-(c₀ * l j * Real.logb 2 U / Δ j))]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le h2gt1 hpos (by linarith)) (le_of_lt (hΔ_pos j))
  have hsum : ∑ j : Fin n, stationCost j ≤
      Real.logb 2 (C₀ * R₀) + 2 * γ * Real.logb 2 R₀ +
        (∑ j : Fin n, Δ j) * Real.logb 2 (1 + U ^ (-(c₀ / 2))) := by
    calc
      ∑ j : Fin n, stationCost j
        ≤ ∑ j : Fin n, (h j * Real.logb 2 C₀ + l j * Real.logb 2 R₀ +
            Δ j * Real.logb 2 (1 + U ^ (-(c₀ / 2)))) :=
          Finset.sum_le_sum fun j _ => le_trans (h_station j) (by linarith [hstep_oh j])
      _ = (∑ j : Fin n, h j) * Real.logb 2 C₀ + (∑ j : Fin n, l j) * Real.logb 2 R₀ +
            (∑ j : Fin n, Δ j) * Real.logb 2 (1 + U ^ (-(c₀ / 2))) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = Real.logb 2 (C₀ * R₀) + 2 * γ * Real.logb 2 R₀ +
            (∑ j : Fin n, Δ j) * Real.logb 2 (1 + U ^ (-(c₀ / 2))) := by
          rw [h_chord, h_detour, one_mul, Real.logb_mul (ne_of_gt hC₀) (ne_of_gt hR₀)]; ring
  nlinarith

end LocalSlabAndSpectralDrop

/-!
## 3. Slope-Intercept / Affine-Shift Obstruction Lift (Paper 3 (382B) Lem 5.2)
-/

section SlopeInterceptLift

/-- **Exact Quadratic Telescoping Identity (Paper 3 (382B) `Lem 5.2`):**
Splits `(y' - y - s)²` into a slope-free weight `(y' - y)²` plus a telescoping gauge difference. -/
theorem slopeIntercept_quadratic_telescoping (y y' s j : ℤ) :
    (y' - y - s) ^ 2 =
      (y' - y) ^ 2 + (-2 * s * y' + j * s ^ 2) - (-2 * s * y + (j - 1) * s ^ 2) := by
  ring

/-- Diagonal gauge entry `x^{-2 s y + j s²}` for unit parameter `x : Kˣ` at station `j`. -/
def slopeGauge {K : Type*} [CommRing K] (x : Kˣ) (j s y : ℤ) : Kˣ :=
  x ^ (-2 * s * y + j * s ^ 2)

/-- Slope-coupled station transition entry `δ_{s', s} x^{(y' - y - s)²} B(y', y)`. -/
def slopeCoupledEntry {K : Type*} [CommRing K] (x : Kˣ) (B : ℤ → ℤ → K)
    (s' y' s y : ℤ) : K :=
  if s' = s then ((x ^ ((y' - y - s) ^ 2) : Kˣ) : K) * B y' y else 0

/-- **Exact Diagonal Gauge Decoupling (Paper 3 (382B) `Lem 5.2`):**
Conjugating `slopeCoupledEntry` by `D_j⁻¹` on the left and `D_{j-1}` on the right removes all
dependence on the chord slope `s`, putting the station operator into Kronecker form `I_S ⊗ L_j(x)`. -/
theorem slopeGauge_conjugation_decouples_slope {K : Type*} [CommRing K]
    (x : Kˣ) (B : ℤ → ℤ → K) (j s' y' s y : ℤ) :
    ((slopeGauge x j s' y')⁻¹ : Kˣ) * slopeCoupledEntry x B s' y' s y *
      (slopeGauge x (j - 1) s y : Kˣ) =
      if s' = s then ((x ^ ((y' - y) ^ 2) : Kˣ) : K) * B y' y else 0 := by
  unfold slopeCoupledEntry slopeGauge
  split_ifs with hs
  · subst hs
    have hmul :
        (((x ^ (-2 * s' * y' + j * s' ^ 2))⁻¹ : Kˣ) : K) *
          (((x ^ ((y' - y - s') ^ 2) : Kˣ) : K) * B y' y) *
          ((x ^ (-2 * s' * y + (j - 1) * s' ^ 2) : Kˣ) : K) =
        (((x ^ (-2 * s' * y' + j * s' ^ 2))⁻¹ * x ^ ((y' - y - s') ^ 2) *
          x ^ (-2 * s' * y + (j - 1) * s' ^ 2) : Kˣ) : K) * B y' y := by
      simp [mul_assoc, mul_left_comm, mul_comm]
    rw [hmul]
    congr 2
    rw [← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    linarith [slopeIntercept_quadratic_telescoping y y' s' j]
  · simp

/-- Ordered matrix-product chain `A (n-1) * ⋯ * A 0`. -/
def matChainProd {K α : Type*} [CommRing K] [Fintype α] [DecidableEq α] :
    {n : ℕ} → (Fin n → Matrix α α K) → Matrix α α K
  | 0, _ => 1
  | n + 1, A => A (Fin.last n) * matChainProd (fun j : Fin n => A j.castSucc)

/-- Exact telescoping cancellation of diagonal gauge conjugations in any matrix-product chain. -/
theorem matrix_gauge_conjugation_chain_cancel {K α : Type*} [CommRing K] [Fintype α]
    [DecidableEq α] :
    ∀ {n : ℕ} (A : Fin n → Matrix α α K) (D Dinv : Fin (n + 1) → Matrix α α K),
      (∀ k : Fin (n + 1), D k * Dinv k = 1) →
      matChainProd (fun j : Fin n => Dinv j.succ * A j * D j.castSucc) =
        Dinv (Fin.last n) * matChainProd A * D 0
  | 0, _, D, Dinv, hD => by
      simp [matChainProd]
      have h0' : Dinv 0 * D 0 = 1 := mul_eq_one_comm.mp (hD 0)
      simpa using h0'.symm
  | n + 1, A, D, Dinv, hD => by
      simp only [matChainProd]
      have ih := matrix_gauge_conjugation_chain_cancel
        (fun j : Fin n => A j.castSucc)
        (fun k : Fin (n + 1) => D k.castSucc)
        (fun k : Fin (n + 1) => Dinv k.castSucc)
        (fun k => hD k.castSucc)
      have hfn : (fun j : Fin n => Dinv j.castSucc.succ * A j.castSucc * D j.castSucc.castSucc) =
          (fun j : Fin n => Dinv j.succ.castSucc * A j.castSucc * D j.castSucc.castSucc) := by
        funext j; rw [Fin.castSucc_succ]
      rw [hfn, ih, Fin.castSucc_zero]
      have hcancel : D (Fin.last n).castSucc * Dinv (Fin.last n).castSucc = 1 :=
        hD (Fin.last n).castSucc
      calc
        (Dinv (Fin.last n).succ * A (Fin.last n) * D (Fin.last n).castSucc) *
            (Dinv (Fin.last n).castSucc * matChainProd (fun j : Fin n => A j.castSucc) * D 0)
          = Dinv (Fin.last n).succ * A (Fin.last n) *
              (D (Fin.last n).castSucc * Dinv (Fin.last n).castSucc) *
              matChainProd (fun j : Fin n => A j.castSucc) * D 0 := by
              simp [Matrix.mul_assoc]
        _ = Dinv (Fin.last (n + 1)) * (A (Fin.last n) *
              matChainProd (fun j : Fin n => A j.castSucc)) * D 0 := by
              rw [hcancel, Matrix.mul_one]; simp [Matrix.mul_assoc]

/-- Exact `x = 0` affine-line selection: `0^{|y' - y - s|²} = 1` iff `y' = y + s`. -/
theorem slopeCoupledEntry_zero_selects_affine_line {K : Type*} [Ring K] (y y' s : ℤ) :
    ((0 : K) ^ ((y' - y - s).natAbs ^ 2)) = if y' = y + s then 1 else 0 := by
  split_ifs with h
  · simp [show y' - y - s = 0 by omega]
  · exact zero_pow fun h0 => h (by
      have h1 : (y' - y - s).natAbs = 0 := by nlinarith
      have h2 : y' - y - s = 0 := Int.natAbs_eq_zero.mp h1
      omega)

/-- **Bini Tensor-Power Specialization (Paper 3 (382B) `Lem 5.2`):**
If `r P ≤ r M + Δ log(1 + r d)` holds for every integer power `r ≥ 1` (`Δ ≥ 0, d ≥ 0`),
then `P ≤ M`. -/
theorem bini_polynomial_power_specialization {P M Δ d : ℝ} (hΔ : 0 ≤ Δ) (hd : 0 ≤ d)
    (h : ∀ r : ℕ, 1 ≤ r → (r : ℝ) * P ≤ (r : ℝ) * M + Δ * Real.log (1 + (r : ℝ) * d)) :
    P ≤ M := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := P - M with hε_def
  have hε : 0 < ε := sub_pos.mpr hlt
  have hlog_sqrt : ∀ u : ℝ, 0 < u → Real.log u ≤ 2 * Real.sqrt u := fun u hu => by
    have hsq : Real.log u = 2 * Real.log (Real.sqrt u) := by rw [Real.log_sqrt (le_of_lt hu)]; ring
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)]
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 ((2 * Δ / ε) ^ 2 * (1 + d)))
  have hr1 : 1 ≤ r := by exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_big : (2 * Δ / ε) ^ 2 * (1 + d) < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr
  have hbound := h r hr1
  have hlog_le := hlog_sqrt (1 + (r : ℝ) * d) (by positivity)
  have hrt_le : Real.sqrt (1 + (r : ℝ) * d) ≤ Real.sqrt ((r : ℝ) * (1 + d)) := by
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hεr : (r : ℝ) * ε ≤ 2 * Δ * Real.sqrt ((r : ℝ) * (1 + d)) := by
    have : Δ * Real.log (1 + (r : ℝ) * d) ≤ 2 * Δ * Real.sqrt (1 + (r : ℝ) * d) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hrt_le (by linarith : 0 ≤ 2 * Δ)]
  have hsq_ineq : ((r : ℝ) * ε) ^ 2 ≤ (2 * Δ) ^ 2 * ((r : ℝ) * (1 + d)) := by
    have h1 : ((r : ℝ) * ε) ^ 2 ≤ (2 * Δ * Real.sqrt ((r : ℝ) * (1 + d))) ^ 2 := by
      nlinarith [mul_pos hr_pos hε]
    rw [mul_pow (2 * Δ), Real.sq_sqrt (by positivity : 0 ≤ (r : ℝ) * (1 + d))] at h1
    exact h1
  have hcontra : (r : ℝ) ≤ (2 * Δ / ε) ^ 2 * (1 + d) := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h1 : (r : ℝ) * ε ^ 2 ≤ (2 * Δ) ^ 2 * (1 + d) := le_of_mul_le_mul_left (by nlinarith) hr_pos
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hε2]; linarith
  linarith

end SlopeInterceptLift

/-!
## 4. Finite-Dim Conjugation-Orbit Gauge Recovery (Paper 4 (382A) §2.2 eq:descended)
-/

section ConjugationGaugeRecovery

/-- Conjugation operator `c_g(a) = g a g⁻¹` in `End_K(A)` for a unit `g : Aˣ`. -/
def conjOp {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (g : Aˣ) : Module.End K A where
  toFun a := (g : A) * a * ((g⁻¹ : Aˣ) : A)
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c x := by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

@[simp] lemma conjOp_apply {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (g : Aˣ) (a : A) :
    conjOp (K := K) g a = (g : A) * a * ((g⁻¹ : Aˣ) : A) := rfl

lemma conjOp_one {K A : Type*} [CommRing K] [Ring A] [Algebra K A] :
    conjOp (K := K) (1 : Aˣ) = 1 := by ext a; simp

lemma conjOp_mul {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (g h : Aˣ) :
    conjOp (K := K) (g * h) = conjOp g * conjOp h := by ext a; simp [Module.End.mul_apply, mul_assoc]

/-- The `K`-linear span of `{c_g | g ∈ Γ}` inside `End_K(A)` is a unital `K`-subalgebra. -/
def conjSpanSubalgebra {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (Γ : Subgroup Aˣ) :
    Subalgebra K (Module.End K A) where
  carrier := (Submodule.span K (Set.range (fun g : Γ => conjOp (K := K) g.1)) : Set (Module.End K A))
  zero_mem' := Submodule.zero_mem _
  add_mem' hx hy := Submodule.add_mem _ hx hy
  one_mem' := Submodule.subset_span ⟨⟨1, Γ.one_mem⟩, conjOp_one⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨1, Γ.one_mem⟩, conjOp_one⟩)
  mul_mem' {T₁ T₂} hT₁ hT₂ := by
    refine Submodule.span_induction
      (p := fun (x : Module.End K A) _ => x * T₂ ∈ Submodule.span K _) ?_ ?_ ?_ ?_ hT₁
    · rintro _ ⟨g₁, rfl⟩
      refine Submodule.span_induction
        (p := fun (y : Module.End K A) _ => conjOp (K := K) g₁.1 * y ∈ Submodule.span K _)
        ?_ ?_ ?_ ?_ hT₂
      · rintro _ ⟨g₂, rfl⟩
        exact Submodule.subset_span ⟨⟨g₁.1 * g₂.1, Γ.mul_mem g₁.2 g₂.2⟩, conjOp_mul g₁.1 g₂.1⟩
      · simp
      · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    · simp
    · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- Linear invariance transfer: if every `g ∈ Γ` preserves a subspace `V ≤ A` under conjugation,
then every operator `T ∈ conjSpanSubalgebra Γ` preserves `V`. -/
theorem conjSpanSubalgebra_preserves_subspace {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (Γ : Subgroup Aˣ) (V : Submodule K A)
    (hV : ∀ g ∈ Γ, ∀ v ∈ V, conjOp (K := K) g v ∈ V) :
    ∀ T ∈ conjSpanSubalgebra (K := K) Γ, ∀ v ∈ V, T v ∈ V := by
  intro T hT
  refine Submodule.span_induction (p := fun (S : Module.End K A) _ => ∀ v ∈ V, S v ∈ V)
    ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨g, rfl⟩ v hv; exact hV g.1 g.2 v hv
  · intro v _; simp
  · intro x y _ _ hx hy v hv; simpa using V.add_mem (hx v hv) (hy v hv)
  · intro c x _ hx v hv; simpa using V.smul_mem c (hx v hv)

lemma aeval_mem_subalgebra_of_mem {K E : Type*} [CommRing K] [Ring E] [Algebra K E]
    (S : Subalgebra K E) {x : E} (hx : x ∈ S) (q : Polynomial K) :
    Polynomial.aeval x q ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add]; exact S.add_mem hp hr
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hx n)

/-- **Finite-Dimensional Inverse Closure (Cayley–Hamilton / Integrality, Paper 4 `§2.2`):**
In any finite-dimensional `K`-algebra `E`, a unital subalgebra `S ≤ E` contains the inverse of
every ambient unit `u ∈ Eˣ` belonging to `S`. -/
theorem finiteDim_subalgebra_inv_mem {K E : Type*} [Field K] [Ring E] [Algebra K E]
    [FiniteDimensional K E] (S : Subalgebra K E) (u : Eˣ) (hu : (u : E) ∈ S) :
    ((u⁻¹ : Eˣ) : E) ∈ S := by
  obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := K) (u : E)
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_aeval : Polynomial.aeval (u : E) p = 0 := hp_eval
  clear hp_monic hp_eval
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases h0 : p.coeff 0 = 0
    · obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
      have hq_ne : q ≠ 0 := by intro hq0; rw [hq0, mul_zero] at hq; exact hp_ne hq
      have hq_deg : q.natDegree < d := by
        rw [← hn, hq, Polynomial.natDegree_X_mul hq_ne]; omega
      have hq_eval : Polynomial.aeval (u : E) q = 0 := by
        have hmul : (u : E) * Polynomial.aeval (u : E) q = 0 := by
          have h := hp_aeval
          rw [hq, map_mul, Polynomial.aeval_X] at h
          exact h
        have hleft := congrArg (fun z => ((u⁻¹ : Eˣ) : E) * z) hmul
        simpa [← mul_assoc] using hleft
      exact ih q.natDegree hq_deg q hq_ne hq_eval rfl
    · have hsplit : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
        rw [add_comm]; exact (Polynomial.X_mul_divX_add p).symm
      have heval_split : algebraMap K E (p.coeff 0) + (u : E) * Polynomial.aeval (u : E) p.divX = 0 := by
        have h := hp_aeval
        rw [hsplit, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h
        exact h
      set r : E := Polynomial.aeval (u : E) p.divX
      have hr_mem : r ∈ S := aeval_mem_subalgebra_of_mem S hu p.divX
      have hinv_eq : ((u⁻¹ : Eˣ) : E) = (-(p.coeff 0)⁻¹) • r := by
        have h1 : (u : E) * r = -(algebraMap K E (p.coeff 0)) := eq_neg_of_add_eq_zero_right heval_split
        have h2 : (u : E) * ((-(p.coeff 0)⁻¹) • r) = 1 := by
          rw [Algebra.mul_smul_comm, h1, smul_neg, Algebra.smul_def, ← map_mul,
            neg_mul, inv_mul_cancel₀ h0, map_neg, map_one, neg_neg]
        have h3 := congrArg (fun z => ((u⁻¹ : Eˣ) : E) * z) h2
        simpa [← mul_assoc] using h3.symm
      rw [hinv_eq]
      exact S.smul_mem hr_mem _

/-- **Recovered Gauge Subgroup (`Paper 4 §2.2`):**
For finite-dimensional `A`, ambient subgroup `M ≤ Aˣ`, and unital subalgebra `S ≤ End_K(A)`,
`R = {g ∈ M | c_g ∈ S}` is a genuine subgroup of `Aˣ`. -/
def recoveredGaugeGroup {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (M : Subgroup Aˣ) (S : Subalgebra K (Module.End K A)) :
    Subgroup Aˣ where
  carrier := { g : Aˣ | g ∈ M ∧ conjOp (K := K) g ∈ S }
  one_mem' := ⟨M.one_mem, by rw [conjOp_one]; exact S.one_mem⟩
  mul_mem' := by
    rintro g h ⟨hgM, hgS⟩ ⟨hhM, hhS⟩
    exact ⟨M.mul_mem hgM hhM, by rw [conjOp_mul]; exact S.mul_mem hgS hhS⟩
  inv_mem' := by
    rintro g ⟨hgM, hgS⟩
    refine ⟨M.inv_mem hgM, ?_⟩
    let u : (Module.End K A)ˣ :=
      { val := conjOp (K := K) g
        inv := conjOp (K := K) g⁻¹
        val_inv := by rw [← conjOp_mul, mul_inv_cancel, conjOp_one]
        inv_val := by rw [← conjOp_mul, inv_mul_cancel, conjOp_one] }
    exact finiteDim_subalgebra_inv_mem S u hgS

theorem subgroup_le_recoveredGaugeGroup {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (M Γ : Subgroup Aˣ) (S : Subalgebra K (Module.End K A))
    (hΓM : Γ ≤ M) (hΓS : conjSpanSubalgebra (K := K) Γ ≤ S) :
    Γ ≤ recoveredGaugeGroup (K := K) M S := by
  intro g hg
  refine ⟨hΓM hg, hΓS ?_⟩
  exact Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩

/-- Associative commutator bracket `[x, y] = x y - y x`. -/
def lieBracket {A : Type*} [Ring A] (x y : A) : A := x * y - y * x

lemma lieBracket_jacobi_derivation {A : Type*} [Ring A] (u x y : A) :
    lieBracket u (lieBracket x y) =
      lieBracket (lieBracket u x) y + lieBracket x (lieBracket u y) := by
  unfold lieBracket; noncomm_ring

/-- **Lie-Algebraic Conjugation-Orbit Gauge Recovery (`Paper 4 (382A) §2.2 eq:descended`):**
Under inner derivations on `L_D'` and commutant equality for `L_D = L_D' + Z` inside `L_M`,
the recovered Lie algebra `{u ∈ L_M | [u, L_D'] ⊆ L_D'}` equals `L_D` identically. -/
theorem conjugation_orbit_lie_gauge_recovery {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (L_M L_D L_D' Z : Submodule K A)
    (h_sub1 : L_D' ≤ L_D) (h_sub2 : L_D ≤ L_M)
    (h_norm_D : ∀ u ∈ L_D, ∀ x ∈ L_D', lieBracket u x ∈ L_D')
    (h_Z_cent : ∀ z ∈ Z, ∀ x ∈ L_M, lieBracket x z = 0)
    (h_inner : ∀ u ∈ L_M, (∀ x ∈ L_D', lieBracket u x ∈ L_D') →
      ∃ v ∈ L_D', ∀ x ∈ L_D', lieBracket u x = lieBracket v x)
    (h_comm : ∀ w ∈ L_M, (∀ x ∈ L_D', lieBracket w x = 0) →
      (∀ z ∈ Z, lieBracket w z = 0) → w ∈ L_D) :
    ∀ u : A, (u ∈ L_M ∧ ∀ x ∈ L_D', lieBracket u x ∈ L_D') ↔ u ∈ L_D := by
  intro u
  constructor
  · rintro ⟨huM, hu_norm⟩
    obtain ⟨v, hvD', huv⟩ := h_inner u huM hu_norm
    have hvM : v ∈ L_M := h_sub2 (h_sub1 hvD')
    have hwM : u - v ∈ L_M := L_M.sub_mem huM hvM
    have hwD' : ∀ x ∈ L_D', lieBracket (u - v) x = 0 := by
      intro x hx
      unfold lieBracket
      have h := huv x hx; unfold lieBracket at h
      calc
        (u - v) * x - x * (u - v) = (u * x - x * u) - (v * x - x * v) := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr h
    have hwD : u - v ∈ L_D := h_comm (u - v) hwM hwD' (fun z hz => h_Z_cent z hz (u - v) hwM)
    simpa [sub_add_cancel] using L_D.add_mem hwD (h_sub1 hvD')
  · intro huD
    exact ⟨h_sub2 huD, h_norm_D u huD⟩

/-- Exact centralizer characterization: `a` commutes with `Γ` iff every `g ∈ Γ` fixes `a`. -/
theorem mem_centralizer_iff_conjOp_fixed {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (Γ : Subgroup Aˣ) (a : A) :
    (∀ g ∈ Γ, (g : A) * a = a * (g : A)) ↔ (∀ g ∈ Γ, conjOp (K := K) g a = a) :=
  ⟨fun h g hg => by rw [conjOp_apply, h g hg, mul_assoc, Units.mul_inv, mul_one],
   fun h g hg => by simpa [conjOp_apply, mul_assoc] using congrArg (· * (g : A)) (h g hg)⟩

end ConjugationGaugeRecovery
end FormalMathematics.TensorSpectrum.RepeatedBlockBypassAndLocalSlab
