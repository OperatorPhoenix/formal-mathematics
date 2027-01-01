import Mathlib
import FormalMathematics.TensorSpectrum.EuclideanAsymptoticSpectrum
import FormalMathematics.TensorSpectrum.StrassenComplexityAndBorderRank

/-!
# Two-Error Flattening Rank Stability & All-Leg Joint Planar Convexity

Finite-dimensional, ultrafilter-free, `0 sorry` Lean 4 formalization of the algebraic &
geometric tensor laws from OpenAI Math (Dec 12, 2026) Families 382A & 383
(`[Classical.choice, Quot.sound, propext]` only):
1. Two-error flattening rank stability (`Paper 1 §2, thm:robust-cut-rank`).
2. All-leg joint planar convexity, quadratic-weight copying & two-rank rectangle bound (`Paper 5 §10`).
3. GHZ vs. little Coppersmith–Winograd cut-rank blindness & unbounded spectral gap (`Paper 1 §1.1`).
-/

set_option autoImplicit false

namespace FormalMathematics.TensorSpectrum.TwoErrorFlatteningAndPlanarConvexity

open scoped BigOperators Matrix
open Finset Filter Topology
open FormalMathematics.TensorSpectrum.EuclideanAsymptoticSpectrum
open FormalMathematics.TensorSpectrum.StrassenComplexityAndBorderRank

/-! ## Section 1: Two-Error Flattening Rank Stability (`Paper 1 §2, thm:robust-cut-rank`) -/

section TwoErrorFlatteningRankStability

/-- **Identity-Block Error Averaging (`Paper 1 §2`):** if `m ≥ 1` disjoint `I_r` blocks carry
total squared Frobenius error at most `ε² (m r)`, some block has squared error `≤ ε² r`. -/
theorem exists_identity_block_small_error {m r : ℕ} (hm : 0 < m) (f : Fin m → ℝ)
    {ε : ℝ} (hsum : ∑ k : Fin m, f k ≤ ε ^ 2 * ((m : ℝ) * (r : ℝ))) :
    ∃ k : Fin m, f k ≤ ε ^ 2 * (r : ℝ) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsum' : ∑ k ∈ (Finset.univ : Finset (Fin m)), f k ≤
      ∑ _k ∈ (Finset.univ : Finset (Fin m)), (ε ^ 2 * (r : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; linarith
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum'
  exact ⟨k, hk⟩

/-- **Perturbed Identity Rank Floor (`Paper 1 §2`):** for `‖E₀‖_F² ≤ ε² r` (`0 ≤ ε < 1`),
`(1 - ε²) r ≤ rank(I_r - E₀)` via Bessel's inequality on an orthonormal basis of `ker(I_r - E₀)`. -/
theorem two_error_perturbed_identity_rank_ge {r : ℕ}
    (E₀ : Matrix (Fin r) (Fin r) ℝ) {ε : ℝ} (_hε0 : 0 ≤ ε) (_hε1 : ε < 1)
    (hF : (∑ i : Fin r, ∑ j : Fin r, E₀ i j ^ 2) ≤ ε ^ 2 * (r : ℝ)) :
    (1 - ε ^ 2) * (r : ℝ) ≤ (Matrix.rank ((1 : Matrix (Fin r) (Fin r) ℝ) - E₀) : ℝ) := by
  set B : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) - E₀
  let e := (EuclideanSpace.equiv (Fin r) ℝ).toLinearEquiv
  let f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] (Fin r → ℝ) := B.mulVecLin.comp e.toLinearMap
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := LinearMap.ker f
  let b := stdOrthonormalBasis ℝ K
  let v : Fin (Module.finrank ℝ K) → EuclideanSpace ℝ (Fin r) := fun t => (b t : EuclideanSpace ℝ (Fin r))
  have hv_orth : Orthonormal ℝ v :=
    ⟨fun t => by rw [show ‖v t‖ = ‖b t‖ from (Submodule.coe_norm (b t)).symm]; exact b.orthonormal.1 t,
     fun _ _ h => b.orthonormal.2 h⟩
  have hker_eq : ∀ t : Fin (Module.finrank ℝ K), ∀ i : Fin r,
      ∑ j : Fin r, E₀ i j * (v t).ofLp j = (v t).ofLp i := fun t i => by
    have hzero : B.mulVec (v t).ofLp = 0 := (b t).property
    rw [show B.mulVec (v t).ofLp = (v t).ofLp - E₀.mulVec (v t).ofLp by
      simp [B, Matrix.sub_mulVec, Matrix.one_mulVec]] at hzero
    have hi : (v t).ofLp i - E₀.mulVec (v t).ofLp i = 0 := congr_fun hzero i
    have hmv : E₀.mulVec (v t).ofLp i = (v t).ofLp i := by linarith
    simpa [Matrix.mulVec, dotProduct] using hmv
  have hrow_bessel : ∀ i : Fin r,
      ∑ t : Fin (Module.finrank ℝ K), (v t).ofLp i ^ 2 ≤ ∑ j : Fin r, E₀ i j ^ 2 := fun i => by
    let row_i : EuclideanSpace ℝ (Fin r) := (WithLp.equiv 2 (Fin r → ℝ)).symm (E₀ i)
    have hnorm_sq : ‖row_i‖ ^ 2 = ∑ j : Fin r, E₀ i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => by simp [row_i]
    have hinner : ∀ t, ‖@inner ℝ _ _ (v t) row_i‖ ^ 2 = (v t).ofLp i ^ 2 := fun t => by
      have h1 : @inner ℝ _ _ (v t) row_i = ∑ j : Fin r, E₀ i j * (v t).ofLp j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, row_i]
      rw [h1, hker_eq t i, Real.norm_eq_abs, sq_abs]
    calc ∑ t, (v t).ofLp i ^ 2 = ∑ t, ‖@inner ℝ _ _ (v t) row_i‖ ^ 2 :=
            Finset.sum_congr rfl fun t _ => (hinner t).symm
      _ ≤ ‖row_i‖ ^ 2 := hv_orth.sum_inner_products_le row_i
      _ = ∑ j, E₀ i j ^ 2 := hnorm_sq
  have hsum_rows : (Module.finrank ℝ K : ℝ) ≤ ∑ i : Fin r, ∑ j : Fin r, E₀ i j ^ 2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow_bessel i
    rw [Finset.sum_comm] at h1
    have hunit : ∀ t : Fin (Module.finrank ℝ K), ∑ i : Fin r, (v t).ofLp i ^ 2 = 1 := fun t => by
      have hns := EuclideanSpace.norm_sq_eq (v t); rw [hv_orth.1 t, one_pow] at hns
      simpa [Real.norm_eq_abs, sq_abs] using hns.symm
    have h2 : ∑ t : Fin (Module.finrank ℝ K), ∑ i : Fin r, (v t).ofLp i ^ 2 = (Module.finrank ℝ K : ℝ) := by simp [hunit]
    linarith
  have hrk_null : Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ K = r := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rwa [show Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r by simp [e.finrank_eq]] at h
  have hrange_eq : LinearMap.range f = LinearMap.range B.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, f, LinearMap.comp_apply]
    exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩
  have hrk_real : (Matrix.rank B : ℝ) + (Module.finrank ℝ K : ℝ) = (r : ℝ) := by
    exact_mod_cast (show Matrix.rank B + Module.finrank ℝ K = r by unfold Matrix.rank; rwa [← hrange_eq])
  linarith

private lemma det_add_rows_subset {s : ℕ} (Z G : Matrix (Fin s) (Fin s) ℝ) :
    ∀ (T : Finset (Fin s)) (H : Matrix (Fin s) (Fin s) ℝ),
      (Matrix.of fun i => if i ∈ T then Z i + G i else H i).det =
      ∑ S ∈ T.powerset,
        (Matrix.of fun i => if i ∈ S then Z i else if i ∈ T then G i else H i).det := by
  intro T; induction T using Finset.induction_on with
  | empty => intro H; simp
  | insert a T ha ih =>
    intro H
    have hupd : (Matrix.of fun i => if i ∈ insert a T then Z i + G i else H i) =
        Matrix.updateRow (Matrix.of fun i => if i ∈ T then Z i + G i else H i) a (Z a + G a) := by
      ext i j; by_cases hia : i = a <;> simp [Matrix.updateRow, hia]
    have hZ : Matrix.updateRow (Matrix.of fun i => if i ∈ T then Z i + G i else H i) a (Z a) =
        Matrix.of fun i => if i ∈ T then Z i + G i else Function.update H a (Z a) i := by
      ext i j; by_cases hia : i = a <;> simp [Matrix.updateRow, Function.update, hia, ha]
    have hG : Matrix.updateRow (Matrix.of fun i => if i ∈ T then Z i + G i else H i) a (G a) =
        Matrix.of fun i => if i ∈ T then Z i + G i else Function.update H a (G a) i := by
      ext i j; by_cases hia : i = a <;> simp [Matrix.updateRow, Function.update, hia, ha]
    rw [hupd, Matrix.det_updateRow_add, hZ, hG, ih, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq => by
        have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
        have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using congr_arg (·.erase a) heq),
        add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun S hS => ?_ <;>
        (have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h);
         congr 1; ext i j; by_cases hia : i = a <;> simp [hia, ha, haS, Function.update])
    · rw [Finset.disjoint_left]; rintro U hU1 hU2; rw [Finset.mem_image] at hU2
      rcases hU2 with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a S))

/-- Multilinear row expansion `(Z + G).det = ∑ S, det(rows_S(Z) ∪ rows_{Sᶜ}(G))`. -/
theorem det_add_eq_sum_subsets {s : ℕ} (Z G : Matrix (Fin s) (Fin s) ℝ) :
    (Z + G).det =
      ∑ S : Finset (Fin s), (Matrix.of fun i => if i ∈ S then Z i else G i).det := by
  have h := det_add_rows_subset Z G Finset.univ G
  rw [show (Matrix.of fun i => if i ∈ (Finset.univ : Finset (Fin s)) then Z i + G i else G i) =
      Z + G by ext i j; simp, Finset.powerset_univ] at h
  rw [h]; refine Finset.sum_congr rfl fun S _ => ?_
  congr 1; ext i j; by_cases hi : i ∈ S <;> simp [hi]

private lemma span_rows_eq_range_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule.span ℝ (Set.range fun i : Fin m => A i) = LinearMap.range Aᵀ.mulVecLin := by
  ext v; constructor
  · intro hv
    refine Submodule.span_induction (fun y hy => ?_) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)
      (fun a _ _ ⟨x, hx⟩ => ⟨a • x, by rw [map_smul, hx]⟩) hv
    rcases hy with ⟨i, rfl⟩
    exact ⟨Pi.single i 1, by ext j; simp⟩
  · rintro ⟨x, rfl⟩
    have hcomb : Aᵀ.mulVecLin x = ∑ i : Fin m, x i • A i := by
      ext j; simp [Matrix.vecMul, dotProduct]
    rw [hcomb]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma det_eq_zero_of_rows_agree_rank_lt {s R : ℕ}
    (Z M : Matrix (Fin s) (Fin s) ℝ) (hZrk : Matrix.rank Z ≤ R)
    (S : Finset (Fin s)) (hcard : R < S.card) (hMS : ∀ i ∈ S, M i = Z i) : M.det = 0 := by
  by_contra hdet
  have hlin_all : LinearIndependent ℝ (fun i : Fin s => M i) :=
    Matrix.linearIndependent_cols_of_det_ne_zero (A := Mᵀ) (by simpa using hdet)
  have hcomp : LinearIndependent ℝ (fun i : S => M i.1) :=
    hlin_all.comp (fun i : S => i.1) Subtype.val_injective
  have hlin_S : LinearIndependent ℝ (fun i : S => Z i.1) := by
    have heq : (fun i : S => M i.1) = (fun i : S => Z i.1) := funext fun i => hMS i.1 i.2
    rwa [heq] at hcomp
  have hspan_le : Submodule.span ℝ (Set.range fun i : S => Z i.1) ≤ LinearMap.range Zᵀ.mulVecLin := by
    rw [← span_rows_eq_range_transpose]; exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩)
  have hle_fin := Submodule.finrank_mono hspan_le
  rw [finrank_span_eq_card hlin_S, Fintype.card_coe,
    show Module.finrank ℝ (LinearMap.range Zᵀ.mulVecLin) = Matrix.rank Z by
      simpa [Matrix.rank] using Matrix.rank_transpose Z] at hle_fin; omega

/-- If `rank Z ≤ R < S.card`, any matrix taking its `S`-rows from `Z` has determinant `0`. -/
theorem det_eq_zero_of_subset_rows_rank_lt {s R : ℕ}
    (Z G : Matrix (Fin s) (Fin s) ℝ) (hZrk : Matrix.rank Z ≤ R)
    (S : Finset (Fin s)) (hcard : R < S.card) :
    (Matrix.of fun i => if i ∈ S then Z i else G i).det = 0 :=
  det_eq_zero_of_rows_agree_rank_lt Z _ hZrk S hcard fun i hi => by ext j; simp [hi]

/-- **Two-Error Minor Divisibility Lower Bound (`Paper 1 §2`):** if `Z_sub ∈ 2^{-b} ℤ` has
`rank Z_sub ≤ R ≤ s` and `G_sub ∈ 2^q ℤ`, every nonzero determinant satisfies
`2^{q(s - R) - b R} ≤ |det(Z_sub + G_sub)|`. -/
theorem two_error_minor_divisibility_lower_bound {s R b q : ℕ}
    (Z_sub G_sub : Matrix (Fin s) (Fin s) ℝ) (hR : R ≤ s) (hZrk : Matrix.rank Z_sub ≤ R)
    (hZint : ∃ M : Matrix (Fin s) (Fin s) ℤ, ∀ i j, Z_sub i j = (M i j : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (hGint : ∃ N : Matrix (Fin s) (Fin s) ℤ, ∀ i j, G_sub i j = (N i j : ℝ) * (2 : ℝ) ^ (q : ℤ))
    (hdet : (Z_sub + G_sub).det ≠ 0) :
    (2 : ℝ) ^ ((q : ℤ) * ((s - R : ℕ) : ℤ) - (b : ℤ) * (R : ℤ)) ≤ |(Z_sub + G_sub).det| := by
  rcases hZint with ⟨MZ, hMZ⟩; rcases hGint with ⟨NG, hNG⟩
  set exp₀ : ℤ := (q : ℤ) * ((s - R : ℕ) : ℤ) - (b : ℤ) * (R : ℤ)
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hterm : ∀ S : Finset (Fin s), ∃ kS : ℤ,
      (Matrix.of fun i => if i ∈ S then Z_sub i else G_sub i).det = (kS : ℝ) * (2 : ℝ) ^ exp₀ := by
    intro S; by_cases hSc : S.card ≤ R
    · let intMat : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j => if i ∈ S then MZ i j else NG i j
      let scale : Fin s → ℝ := fun i => if i ∈ S then (2 : ℝ) ^ (-(b : ℤ)) else (2 : ℝ) ^ (q : ℤ)
      have hfac : (Matrix.of fun i => if i ∈ S then Z_sub i else G_sub i) =
          Matrix.diagonal scale * (Int.castRingHom ℝ).mapMatrix intMat := by
        ext i j; by_cases hi : i ∈ S
        · simp [scale, intMat, hi, hMZ, mul_comm]
        · simp [scale, intMat, hi, hNG, mul_comm]
      have hdet_eq : (Matrix.of fun i => if i ∈ S then Z_sub i else G_sub i).det =
          (∏ i : Fin s, scale i) * (intMat.det : ℝ) := by
        rw [hfac, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det (Int.castRingHom ℝ) intMat]; rfl
      have hprod : (∏ i : Fin s, scale i) =
          (2 : ℝ) ^ ((q : ℤ) * ((s - S.card : ℕ) : ℤ) - (b : ℤ) * (S.card : ℤ)) := by
        have hsplit : ∏ i : Fin s, scale i =
            (∏ i ∈ S, (2 : ℝ) ^ (-(b : ℤ))) * (∏ i ∈ Sᶜ, (2 : ℝ) ^ (q : ℤ)) := by
          rw [← Finset.prod_mul_prod_compl S scale]
          exact congrArg₂ (· * ·)
            (Finset.prod_congr rfl fun i hi => by simp [scale, hi])
            (Finset.prod_congr rfl fun i hi => by simp [scale, Finset.mem_compl.mp hi])
        rw [hsplit, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
          ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ h2ne]
        congr 1; ring
      have hgap : (q : ℤ) * ((s - S.card : ℕ) : ℤ) - (b : ℤ) * (S.card : ℤ) =
          exp₀ + (((q + b) * (R - S.card) : ℕ) : ℤ) := by
        dsimp only [exp₀]; push_cast [Nat.cast_sub hR, Nat.cast_sub hSc, Nat.cast_sub (le_trans hSc hR)]; ring
      refine ⟨(2 : ℤ) ^ ((q + b) * (R - S.card)) * intMat.det, ?_⟩
      rw [hdet_eq, hprod, hgap, zpow_add₀ h2ne, zpow_natCast]; push_cast; ring
    · exact ⟨0, by rw [det_eq_zero_of_subset_rows_rank_lt Z_sub G_sub hZrk S (by omega)]; simp⟩
  choose kS hkS using hterm
  have hsum : (Z_sub + G_sub).det = ((∑ S : Finset (Fin s), kS S : ℤ) : ℝ) * (2 : ℝ) ^ exp₀ := by
    rw [det_add_eq_sum_subsets, Finset.sum_congr rfl fun S _ => hkS S, ← Finset.sum_mul]; push_cast; rfl
  set K : ℤ := ∑ S : Finset (Fin s), kS S
  have hK_ne : K ≠ 0 := fun h0 => hdet (by rw [hsum, h0, Int.cast_zero, zero_mul])
  have hK_abs : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK_ne
  rw [hsum, abs_mul, abs_of_pos (zpow_pos h2pos exp₀)]; nlinarith [zpow_pos h2pos exp₀]

/-- **Hadamard–RMS Determinant Upper Bound:** for every `s × s` real matrix `M` (`s ≥ 1`),
`|det M|² ≤ (‖M‖_F² / s)^s` via PSD eigenvalues of `M Mᵀ` and weighted AM-GM. -/
theorem hadamard_frob_det_upper_bound {s : ℕ} (hs : 0 < s) (M : Matrix (Fin s) (Fin s) ℝ) :
    |M.det| ^ 2 ≤ ((∑ i : Fin s, ∑ j : Fin s, M i j ^ 2) / (s : ℝ)) ^ s := by
  set A : Matrix (Fin s) (Fin s) ℝ := M * Mᵀ
  have hpsd : A.PosSemidef := by
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Mᵀ
  have hherm : A.IsHermitian := hpsd.isHermitian
  have heig_nn : ∀ i : Fin s, 0 ≤ hherm.eigenvalues i := hpsd.eigenvalues_nonneg
  have hdet_sq : A.det = |M.det| ^ 2 := by simp [A, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have htr_frob : A.trace = ∑ i : Fin s, ∑ j : Fin s, M i j ^ 2 := by
    simp [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin s => (s : ℝ)⁻¹)
    hherm.eigenvalues (fun _ _ => by positivity) (by simp [ne_of_gt hs_pos]) (fun i _ => heig_nn i)
  have hprod_nn : 0 ≤ ∏ i : Fin s, hherm.eigenvalues i := Finset.prod_nonneg fun i _ => heig_nn i
  have htr_eig : A.trace = ∑ i : Fin s, hherm.eigenvalues i := by simpa using hherm.trace_eq_sum_eigenvalues
  have hdet_eig : A.det = ∏ i : Fin s, hherm.eigenvalues i := by simpa using hherm.det_eq_prod_eigenvalues
  rw [Real.finsetProd_rpow Finset.univ hherm.eigenvalues (fun i _ => heig_nn i) (s : ℝ)⁻¹,
    show ∑ i : Fin s, (s : ℝ)⁻¹ * hherm.eigenvalues i = (∑ i : Fin s, ∑ j : Fin s, M i j ^ 2) / (s : ℝ) by
      rw [← Finset.mul_sum, ← htr_eig, htr_frob, div_eq_inv_mul]] at hamgm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm s
  rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, inv_mul_cancel₀ (ne_of_gt hs_pos), Real.rpow_one,
    ← hdet_eig, hdet_sq] at hpow
  exact hpow

private lemma exists_independent_rows_of_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ rowIdx : Fin (Matrix.rank A) → Fin m,
      Function.Injective rowIdx ∧ LinearIndependent ℝ (fun a => A (rowIdx a)) := by
  set s := Matrix.rank A
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m => A i)) = s := by
    rw [span_rows_eq_range_transpose]; simpa [s, Matrix.rank] using Matrix.rank_transpose A
  obtain ⟨I, hI_sub, hI_span, hI_lin⟩ := exists_linearIndependent ℝ (Set.range fun i : Fin m => A i)
  haveI : Finite I := ((Set.finite_range fun i : Fin m => A i).subset hI_sub).to_subtype
  haveI : Fintype I := Fintype.ofFinite I
  have hI_card : Fintype.card I = s := by
    have h1 := finrank_span_eq_card hI_lin
    rw [Subtype.range_coe, hI_span, hfin] at h1; exact h1.symm
  let eI : Fin s ≃ I := (Equiv.cast (by rw [hI_card])).trans (Fintype.equivFin I).symm
  choose rowIdx hrowIdx using fun a : Fin s => hI_sub (eI a).2
  have hrow_lin : LinearIndependent ℝ (fun a : Fin s => A (rowIdx a)) := by
    rw [show (fun a : Fin s => A (rowIdx a)) = (fun x : I => (x : Fin n → ℝ)) ∘ eI from funext hrowIdx]
    exact hI_lin.comp eI eI.injective
  exact ⟨rowIdx, fun a₁ a₂ h => hrow_lin.injective (congr_arg A h), hrow_lin⟩

/-- Extract an invertible `s × s` minor from any `r × r` matrix of rank `s`. -/
theorem exists_nonzero_minor_of_rank {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    ∃ (rowIdx colIdx : Fin (Matrix.rank B) → Fin r),
      Function.Injective rowIdx ∧ Function.Injective colIdx ∧
      (B.submatrix rowIdx colIdx).det ≠ 0 := by
  set s := Matrix.rank B
  obtain ⟨rowIdx, hrow_inj, hrow_lin⟩ := exists_independent_rows_of_rank B
  set B_row : Matrix (Fin s) (Fin r) ℝ := B.submatrix rowIdx id
  have hrk_Brow : Matrix.rank B_rowᵀ = s := by
    unfold Matrix.rank; rw [← span_rows_eq_range_transpose]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range fun a : Fin s => B (rowIdx a))) = s
    rw [finrank_span_eq_card hrow_lin, Fintype.card_fin]
  obtain ⟨colIdx', hcol_inj', hcol_lin'⟩ := exists_independent_rows_of_rank B_rowᵀ
  let eC : Fin s ≃ Fin (Matrix.rank B_rowᵀ) := Equiv.cast (by rw [hrk_Brow])
  let colIdx : Fin s → Fin r := colIdx' ∘ eC
  have hcol_lin : LinearIndependent ℝ (fun b : Fin s => (B.submatrix rowIdx colIdx)ᵀ b) :=
    hcol_lin'.comp eC eC.injective
  refine ⟨rowIdx, colIdx, hrow_inj, hcol_inj'.comp eC.injective, fun h0 => ?_⟩
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hcomb : ∑ b : Fin s, v b • (B.submatrix rowIdx colIdx)ᵀ b = 0 := by
    ext a; have ha := congr_fun hv_zero a
    simpa [Matrix.mulVec, dotProduct, mul_comm] using ha
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hcol_lin v hcomb))

private lemma rank_submatrix_le {r s : ℕ} (Z : Matrix (Fin r) (Fin r) ℝ)
    (rowIdx colIdx : Fin s → Fin r) :
    Matrix.rank (Z.submatrix rowIdx colIdx) ≤ Matrix.rank Z := by
  let P_r : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun a i => if rowIdx a = i then 1 else 0
  let P_c : Matrix (Fin r) (Fin s) ℝ := Matrix.of fun j b => if j = colIdx b then 1 else 0
  rw [show Z.submatrix rowIdx colIdx = P_r * Z * P_c by ext a b; simp [P_r, P_c, Matrix.mul_apply]]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

private lemma frob_sub_le_sq_add_sqrt {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) :
    ∑ a : Fin s, ∑ c : Fin s, (A - B) a c ^ 2 ≤
      (Real.sqrt (∑ a : Fin s, ∑ c : Fin s, A a c ^ 2) +
       Real.sqrt (∑ a : Fin s, ∑ c : Fin s, B a c ^ 2)) ^ 2 := by
  set SA := ∑ a : Fin s, ∑ c : Fin s, A a c ^ 2
  set SB := ∑ a : Fin s, ∑ c : Fin s, B a c ^ 2
  have hnnA : 0 ≤ SA := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnnB : 0 ≤ SB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ a : Fin s, ∑ c : Fin s, |A a c| * |B a c|) ^ 2 ≤ SA * SB := by
    simpa [SA, SB, Fintype.sum_prod_type, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s × Fin s))
        (fun p => |A p.1 p.2|) (fun p => |B p.1 p.2|)
  have hcs_sqrt : ∑ a : Fin s, ∑ c : Fin s, |A a c| * |B a c| ≤ Real.sqrt SA * Real.sqrt SB := by
    have hnn : 0 ≤ ∑ a : Fin s, ∑ c : Fin s, |A a c| * |B a c| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hsq : (Real.sqrt SA * Real.sqrt SB) ^ 2 = SA * SB := by
      rw [mul_pow, Real.sq_sqrt hnnA, Real.sq_sqrt hnnB]
    have hprod_nn : 0 ≤ Real.sqrt SA * Real.sqrt SB := by positivity
    nlinarith
  have hexp : ∑ a : Fin s, ∑ c : Fin s, (A - B) a c ^ 2 ≤
      SA + 2 * (∑ a : Fin s, ∑ c : Fin s, |A a c| * |B a c|) + SB := by
    have hpt : ∀ a c : Fin s, (A a c - B a c) ^ 2 ≤
        A a c ^ 2 + 2 * (|A a c| * |B a c|) + B a c ^ 2 := fun a c => by
      have : -(A a c * B a c) ≤ |A a c| * |B a c| := by rw [← abs_mul]; exact neg_le_abs _
      nlinarith
    calc
      ∑ a, ∑ c, (A - B) a c ^ 2 ≤ ∑ a, ∑ c, (A a c ^ 2 + 2 * (|A a c| * |B a c|) + B a c ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hpt a c
      _ = SA + 2 * (∑ a, ∑ c, |A a c| * |B a c|) + SB := by simp [SA, SB, Finset.sum_add_distrib, Finset.mul_sum]
  have hFA := Real.sq_sqrt hnnA; have hFB := Real.sq_sqrt hnnB
  nlinarith

/-- **Master Two-Error Flattening Rank Stability Theorem (`Paper 1 §2, thm:robust-cut-rank`):**
If `I_r = Z₀ + G₀ + E₀` with `Z₀ ∈ 2^{-b} ℤ`, `G₀ ∈ 2^q ℤ` (`q ≥ 1`), and `‖E₀‖_F² ≤ ε² r`
(`0 ≤ ε < 1`), then `rank Z₀ ≥ (1 - ε²) r (q - log₂(1 + ε / √(1 - ε²))) / (q + b)`. -/
theorem two_error_flattening_rank_lower_bound {r b q : ℕ} (hq : 1 ≤ q)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (Z₀ G₀ E₀ : Matrix (Fin r) (Fin r) ℝ)
    (hsplit : (1 : Matrix (Fin r) (Fin r) ℝ) = Z₀ + G₀ + E₀)
    (hZint : ∃ M : Matrix (Fin r) (Fin r) ℤ, ∀ i j, Z₀ i j = (M i j : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (hGint : ∃ N : Matrix (Fin r) (Fin r) ℤ, ∀ i j, G₀ i j = (N i j : ℝ) * (2 : ℝ) ^ (q : ℤ))
    (hF : (∑ i : Fin r, ∑ j : Fin r, E₀ i j ^ 2) ≤ ε ^ 2 * (r : ℝ)) :
    (1 - ε ^ 2) * (r : ℝ) *
        (((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / ((q : ℝ) + (b : ℝ))) ≤
      (Matrix.rank Z₀ : ℝ) := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have h1m_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hqb_pos : (0 : ℝ) < (q : ℝ) + (b : ℝ) := by positivity
  set B : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) - E₀
  have hB_eq : B = Z₀ + G₀ := by
    ext i j; have hij := congr_fun (congr_fun hsplit i) j
    simp only [B, Matrix.sub_apply, Matrix.add_apply] at hij ⊢; linarith
  set s : ℕ := Matrix.rank B; set R : ℕ := Matrix.rank Z₀
  have hs_ge : (1 - ε ^ 2) * (r : ℝ) ≤ (s : ℝ) := two_error_perturbed_identity_rank_ge E₀ hε0 hε1 hF
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (mul_pos h1m_pos hr_pos) hs_ge
  have hs_nat_pos : 0 < s := by exact_mod_cast hs_pos
  have hlog_nn : 0 ≤ Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2)) :=
    Real.logb_nonneg (by norm_num) (by linarith [div_nonneg hε0 (Real.sqrt_nonneg (1 - ε ^ 2))])
  by_cases hnum : (q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2)) ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos h1m_pos hr_pos))
      (div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hqb_pos))) (Nat.cast_nonneg R)
  have hnum_pos : 0 < (q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2)) := lt_of_not_ge hnum
  by_cases hRs : s < R
  · have hfrac_le1 : ((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / ((q : ℝ) + (b : ℝ)) ≤ 1 := by
      rw [div_le_one hqb_pos]; linarith [Nat.cast_nonneg (α := ℝ) b]
    have hRs_r : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_of_lt hRs)
    calc
      (1 - ε ^ 2) * (r : ℝ) * (((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / ((q : ℝ) + (b : ℝ)))
          ≤ (1 - ε ^ 2) * (r : ℝ) * 1 := mul_le_mul_of_nonneg_left hfrac_le1 (le_of_lt (mul_pos h1m_pos hr_pos))
      _ ≤ (R : ℝ) := by linarith
  have hRs_le : R ≤ s := le_of_not_gt hRs
  obtain ⟨rowIdx, colIdx, hrow_inj, hcol_inj, hdet_ne⟩ := exists_nonzero_minor_of_rank B
  set Z_sub := Z₀.submatrix rowIdx colIdx; set G_sub := G₀.submatrix rowIdx colIdx
  set I_sub := (1 : Matrix (Fin r) (Fin r) ℝ).submatrix rowIdx colIdx
  set E_sub := E₀.submatrix rowIdx colIdx
  have hsub_eq : Z_sub + G_sub = I_sub - E_sub := by
    ext a c; simpa [Z_sub, G_sub, I_sub, E_sub, B] using (congr_fun (congr_fun hB_eq (rowIdx a)) (colIdx c)).symm
  have hdet_ZG : (Z_sub + G_sub).det ≠ 0 := by
    rwa [show Z_sub + G_sub = B.submatrix rowIdx colIdx by ext a c; exact (congr_fun (congr_fun hB_eq (rowIdx a)) (colIdx c)).symm]
  have hlow := two_error_minor_divisibility_lower_bound Z_sub G_sub hRs_le (rank_submatrix_le Z₀ rowIdx colIdx)
    (let ⟨M, hM⟩ := hZint; ⟨M.submatrix rowIdx colIdx, fun a c => hM (rowIdx a) (colIdx c)⟩)
    (let ⟨N, hN⟩ := hGint; ⟨N.submatrix rowIdx colIdx, fun a c => hN (rowIdx a) (colIdx c)⟩) hdet_ZG
  have hIfrob : ∑ a : Fin s, ∑ c : Fin s, I_sub a c ^ 2 ≤ (s : ℝ) := by
    calc ∑ a : Fin s, ∑ c : Fin s, I_sub a c ^ 2 ≤ ∑ _a : Fin s, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (1 : Matrix (Fin r) (Fin r) ℝ) (rowIdx a) j ^ 2)
            (Finset.subset_univ (Finset.univ.image colIdx)) (fun j _ _ => sq_nonneg _)
          rw [Finset.sum_image (fun x _ y _ hxy => hcol_inj hxy)] at hle
          have h1eq : ∑ j : Fin r, (1 : Matrix (Fin r) (Fin r) ℝ) (rowIdx a) j ^ 2 = 1 := by simp [Matrix.one_apply]
          change ∑ c : Fin s, (1 : Matrix (Fin r) (Fin r) ℝ) (rowIdx a) (colIdx c) ^ 2 ≤ 1; linarith
      _ = (s : ℝ) := by simp
  have hEfrob : ∑ a : Fin s, ∑ c : Fin s, E_sub a c ^ 2 ≤ ε ^ 2 * (r : ℝ) := by
    have h1 : ∑ a : Fin s, ∑ c : Fin s, E_sub a c ^ 2 ≤ ∑ a : Fin s, ∑ j : Fin r, E₀ (rowIdx a) j ^ 2 :=
      Finset.sum_le_sum fun a _ => by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => E₀ (rowIdx a) j ^ 2)
          (Finset.subset_univ (Finset.univ.image colIdx)) (fun j _ _ => sq_nonneg _)
        rwa [Finset.sum_image (fun x _ y _ hxy => hcol_inj hxy)] at hle
    have h2 : ∑ a : Fin s, ∑ j : Fin r, E₀ (rowIdx a) j ^ 2 ≤ ∑ i : Fin r, ∑ j : Fin r, E₀ i j ^ 2 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ∑ j : Fin r, E₀ i j ^ 2)
        (Finset.subset_univ (Finset.univ.image rowIdx)) (fun i _ _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      rwa [Finset.sum_image (fun x _ y _ hxy => hrow_inj hxy)] at hle
    linarith
  have hFE_le : Real.sqrt (∑ a, ∑ c, E_sub a c ^ 2) ≤ ε * Real.sqrt (r : ℝ) :=
    (Real.sqrt_le_sqrt hEfrob).trans_eq (by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0])
  have hdiv_le : (∑ a : Fin s, ∑ c : Fin s, (I_sub - E_sub) a c ^ 2) / (s : ℝ) ≤
      (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) ^ 2 := by
    have htri := frob_sub_le_sq_add_sqrt I_sub E_sub
    have hFI_le : Real.sqrt (∑ a, ∑ c, I_sub a c ^ 2) ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt hIfrob
    have hnum_le : ∑ a, ∑ c, (I_sub - E_sub) a c ^ 2 ≤ (Real.sqrt (s : ℝ) + ε * Real.sqrt (r : ℝ)) ^ 2 := by
      have : 0 ≤ Real.sqrt (∑ a, ∑ c, I_sub a c ^ 2) + Real.sqrt (∑ a, ∑ c, E_sub a c ^ 2) := by positivity
      nlinarith
    have hsq_eq : (Real.sqrt (s : ℝ) + ε * Real.sqrt (r : ℝ)) ^ 2 / (s : ℝ) = (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) ^ 2 := by
      have hsr_ne : Real.sqrt (s : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
      rw [Real.sqrt_div (le_of_lt hr_pos)]; field_simp [hsr_ne]; rw [Real.sq_sqrt (le_of_lt hs_pos)]
    rw [← hsq_eq]; exact div_le_div_of_nonneg_right hnum_le (le_of_lt hs_pos)
  have hup : |(Z_sub + G_sub).det| ≤ (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) ^ s := by
    have hup_sq : |(I_sub - E_sub).det| ^ 2 ≤ ((1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) ^ s) ^ 2 :=
      le_trans (hadamard_frob_det_upper_bound hs_nat_pos (I_sub - E_sub))
        (le_trans (pow_le_pow_left₀ (div_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hs_pos)) hdiv_le s)
          (by rw [← pow_mul, ← pow_mul, mul_comm 2 s]))
    rw [hsub_eq]; have : 0 ≤ (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) ^ s := by positivity
    nlinarith [abs_nonneg (I_sub - E_sub).det]
  have hlog_ineq : (q : ℝ) * ((s : ℝ) - (R : ℝ)) - (b : ℝ) * (R : ℝ) ≤
      (s : ℝ) * Real.logb 2 (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (zpow_pos (by norm_num : (0 : ℝ) < 2) _) (le_trans hlow hup)
    rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at h1
    change (((q : ℤ) * ((s - R : ℕ) : ℤ) - (b : ℤ) * (R : ℤ) : ℤ) : ℝ) ≤
      (s : ℝ) * Real.logb 2 (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) at h1
    push_cast [Nat.cast_sub hRs_le] at h1; linarith
  have hRs_bound : (s : ℝ) * (((q : ℝ) - Real.logb 2 (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ)))) /
      ((q : ℝ) + (b : ℝ))) ≤ (R : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hqb_pos]; linarith
  have hlog_mono : Real.logb 2 (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) ≤
      Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2)) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have hdiv : (r : ℝ) / (s : ℝ) ≤ 1 / (1 - ε ^ 2) := by rw [div_le_div_iff₀ hs_pos h1m_pos]; linarith
    have hsq : Real.sqrt ((r : ℝ) / (s : ℝ)) ≤ 1 / Real.sqrt (1 - ε ^ 2) := by
      simpa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] using Real.sqrt_le_sqrt hdiv
    have hmul := mul_le_mul_of_nonneg_left hsq hε0; rw [mul_one_div] at hmul; linarith
  have hfac_le := div_le_div_of_nonneg_right (by linarith :
    (q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2)) ≤
      (q : ℝ) - Real.logb 2 (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ)))) (le_of_lt hqb_pos)
  calc
    (1 - ε ^ 2) * (r : ℝ) * (((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / ((q : ℝ) + (b : ℝ)))
        ≤ (s : ℝ) * (((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / ((q : ℝ) + (b : ℝ))) :=
          mul_le_mul_of_nonneg_right hs_ge (le_of_lt (div_pos hnum_pos hqb_pos))
    _ ≤ (s : ℝ) * (((q : ℝ) - Real.logb 2 (1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ)))) / ((q : ℝ) + (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hfac_le (le_of_lt hs_pos)
    _ ≤ (R : ℝ) := hRs_bound

end TwoErrorFlatteningRankStability

/-! ## Section 2: All-Leg Joint Planar Convexity, Quadratic Copying & Two-Rank Bound (`Paper 5 §10`) -/

section PlanarJointConvexityAndCopying

/-- **CAR Exterior Degree-Level Binomial Ratios (`Paper 5 Prop 10.1`).** -/
theorem car_degree_binomial_ratios {Q l : ℕ} (hl1 : 1 ≤ l) (hlQ : l < Q) :
    (Nat.choose Q (l + 1) : ℝ) / (Nat.choose Q l : ℝ) = ((Q - l : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) ∧
    (Nat.choose Q (l - 1) : ℝ) / (Nat.choose Q l : ℝ) = (l : ℝ) / ((Q - l + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.choose Q l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hlQ))
  constructor
  · have hmulR : (Nat.choose Q (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) =
        (Nat.choose Q l : ℝ) * ((Q - l : ℕ) : ℝ) := by
      exact_mod_cast (show Nat.choose Q (l + 1) * (l + 1) = Nat.choose Q l * (Q - l) by
        linarith [Nat.choose_succ_right_eq Q l])
    rw [div_eq_div_iff (ne_of_gt hpos) (by positivity)]; linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl1
    rw [Nat.add_sub_cancel, show Q - (k + 1) + 1 = Q - k by omega]
    have hmulR : (Nat.choose Q (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose Q k : ℝ) * ((Q - k : ℕ) : ℝ) := by
      exact_mod_cast (show Nat.choose Q (k + 1) * (k + 1) = Nat.choose Q k * (Q - k) by
        linarith [Nat.choose_succ_right_eq Q k])
    have hden_pos : (0 : ℝ) < ((Q - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_eq_div_iff (ne_of_gt hpos) (ne_of_gt hden_pos)]; linarith

/-- **CAR One-Leg Convexity Balance (`Paper 5 Prop 10.1, (10.2)`):** shift `c = N_a - N_b` balances both CAR relocation branches. -/
theorem car_one_leg_convexity_balance (α Na Nb : ℝ) :
    let c := Na - Nb
    Nb + (1 - α) * c = (1 - α) * Na + α * Nb ∧ Na - α * c = (1 - α) * Na + α * Nb := by constructor <;> ring

/-- **2×2 CAR Dyadic Halving Step (`Paper 5 Prop 10.1`, p. 48):**
setting `c = ((N0a - N0b) + (N1a - N1b)) / 2` halves mixed-placement error `γ → γ / 2` on both
CAR split tables `NU` and `NV`. -/
theorem dyadic_halving_step (α γ N0a N0b N1a N1b : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ α * (1 - α)) :
    let c := ((N0a - N0b) + (N1a - N1b)) / 2
    let F := fun (a0 b0 a1 b1 : ℝ) => (1 - α) * a0 + α * b1 + γ * ((a1 - b1) - (a0 - b0))
    max (F (min N0a (N0b + c)) N0b (min N1a (N1b + c)) N1b)
        (F N0a (min N0b (N0a - c)) N1a (min N1b (N1a - c))) ≤
      (1 - α) * N0a + α * N1b + (γ / 2) * ((N1a - N1b) - (N0a - N0b)) := by
  intro c F
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  apply max_le
  · have hdiff : (min N1a (N1b + c) - N1b) - (min N0a (N0b + c) - N0b) ≤
        ((N1a - N1b) - (N0a - N0b)) / 2 := by
      rcases le_total (N0a - N0b) (N1a - N1b) with h | h
      · rw [min_eq_right (by dsimp [c]; linarith), min_eq_left (by dsimp [c]; linarith)]; dsimp [c]; linarith
      · rw [min_eq_left (by dsimp [c]; linarith), min_eq_right (by dsimp [c]; linarith)]; dsimp [c]; linarith
    dsimp only [F]
    linarith [mul_le_mul_of_nonneg_left (min_le_left N0a (N0b + c)) h1a, mul_le_mul_of_nonneg_left hdiff hγ0]
  · have hdiff : (N1a - min N1b (N1a - c)) - (N0a - min N0b (N0a - c)) ≤
        ((N1a - N1b) - (N0a - N0b)) / 2 := by
      rcases le_total (N0a - N0b) (N1a - N1b) with h | h
      · rw [min_eq_left (by dsimp [c]; linarith), min_eq_right (by dsimp [c]; linarith)]; dsimp [c]; linarith
      · rw [min_eq_right (by dsimp [c]; linarith), min_eq_left (by dsimp [c]; linarith)]; dsimp [c]; linarith
    dsimp only [F]
    linarith [mul_le_mul_of_nonneg_left (min_le_left N1b (N1a - c)) hα0, mul_le_mul_of_nonneg_left hdiff hγ0]

/-- **Dyadic Halving Limit (`γ / 2^n → 0`):** passing `n → ∞` eliminates mixed-placement error. -/
theorem dyadic_halving_limit (V α γ N0a N1b Δ : ℝ)
    (hbound : ∀ n : ℕ, V ≤ (1 - α) * N0a + α * N1b + (γ / (2 : ℝ) ^ n) * Δ) :
    V ≤ (1 - α) * N0a + α * N1b := by
  have htend : Tendsto (fun n : ℕ => (1 - α) * N0a + α * N1b + (γ / (2 : ℝ) ^ n) * Δ)
      atTop (nhds ((1 - α) * N0a + α * N1b)) := by
    have hinv : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div, inv_pow, div_eq_mul_inv] using
      tendsto_const_nhds.add ((tendsto_const_nhds.mul hinv).mul tendsto_const_nhds)
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

/-- **All-Leg Joint Convexity from Dyadic Halving (`Paper 5 Prop 10.1`).** -/
theorem all_leg_joint_convexity_of_halving {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℕ) (P : (Fin h → E) → ℝ)
    (hhalve : ∀ (a b : Fin h → E) (α : ℝ), 0 ≤ α → α ≤ 1 →
      ∃ N0b' N1a' : ℝ,
        P (fun i => (1 - α) • a i + α • b i) ≤
          (1 - α) * P a + α * P b + (α * (1 - α)) * ((N1a' - P b) - (P a - N0b')) ∧
        ∀ γ : ℝ, 0 ≤ γ → γ ≤ α * (1 - α) →
          P (fun i => (1 - α) • a i + α • b i) ≤
            (1 - α) * P a + α * P b + γ * ((N1a' - P b) - (P a - N0b')) →
          P (fun i => (1 - α) • a i + α • b i) ≤
            (1 - α) * P a + α * P b + (γ / 2) * ((N1a' - P b) - (P a - N0b')))
    (a b : Fin h → E) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    P (fun i => (1 - α) • a i + α • b i) ≤ (1 - α) * P a + α * P b := by
  obtain ⟨N0b', N1a', hinit, hstep⟩ := hhalve a b α hα0 hα1
  have hall : ∀ n : ℕ,
      P (fun i => (1 - α) • a i + α • b i) ≤
        (1 - α) * P a + α * P b + ((α * (1 - α)) / (2 : ℝ) ^ n) * ((N1a' - P b) - (P a - N0b')) := by
    intro n; induction n with
    | zero => simpa using hinit
    | succ n ih =>
      have hnn : 0 ≤ α * (1 - α) := mul_nonneg hα0 (sub_nonneg.mpr hα1)
      simpa [pow_succ, div_div] using hstep _ (by positivity) (div_le_self hnn (one_le_pow₀ (by norm_num))) ih
  exact dyadic_halving_limit _ α (α * (1 - α)) (P a) (P b) ((N1a' - P b) - (P a - N0b')) hall

/-- **Quadratic-Weight Copying Algebraic Identity (`Paper 5 Lem 10.2`):**
since `y = j - i` at site `z`, `j = i + y`, and the three local integer weights at sites
`a, z, b` sum identically to `(x - y)²`. -/
theorem quadratic_copy_identity (x y i : ℤ) :
    (x ^ 2 + 2 * x * i) + y ^ 2 + (-2 * x * (i + y)) = (x - y) ^ 2 := by ring

/-- **Sum-of-Squares Exact Copying Selector (`Paper 5 Lem 10.2`):**
across `k` copies with `j_t = i_t + y_t`, zero total weight selects *precisely* `∀ t, x_t = y_t`. -/
theorem quadratic_copy_sum_of_squares_selector {k : ℕ} (x y i : Fin k → ℤ) :
    (∑ t : Fin k, ((x t ^ 2 + 2 * x t * i t) + y t ^ 2 + (-2 * x t * (i t + y t)))) = 0 ↔
      ∀ t : Fin k, x t = y t := by
  rw [Finset.sum_congr rfl fun t _ => quadratic_copy_identity (x t) (y t) (i t),
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (x t - y t))]
  exact ⟨fun h t => sub_eq_zero.mp (sq_eq_zero_iff.mp (h t (Finset.mem_univ t))),
         fun h t _ => by rw [h t, sub_self, zero_pow (by norm_num)]⟩

/-- **Quadratic-Weight Shared-Label Copying Bound (`Paper 5 Lem 10.2`):**
eliminating `O(log(k+1))/k` (`k → ∞`) and `dzb * log 2` (`h → ∞`) gives
`P' ≤ P + (daz + dzb - dab) log M`. -/
theorem quadratic_weight_copying_bound {P P' dab daz dzb logM : ℝ}
    (hpow : ∀ h : ℕ, 1 ≤ h → ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * ((h : ℝ) * P' + dab * ((h : ℝ) * logM)) ≤
        (k : ℝ) * ((h : ℝ) * P + daz * ((h : ℝ) * logM) + dzb * ((h : ℝ) * logM + Real.log 2)) +
          C * Real.log ((k : ℝ) + 1)) :
    P' ≤ P + (daz + dzb - dab) * logM := by
  have hlog_zero : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / (k : ℝ)) atTop (nhds 0) := by
    have hcomp := (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num) :
      Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hratio : Tendsto (fun k : ℕ => (((k : ℝ) + 1) / (k : ℝ))) atTop (nhds 1) := by
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at hadd
      exact hadd.congr' (by filter_upwards [eventually_ge_atTop 1] with k hk
                            have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hk0])
    have hprod := hcomp.mul hratio; rw [zero_mul] at hprod
    exact hprod.congr' (by filter_upwards [eventually_ge_atTop 1] with k hk
                           have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
                           dsimp only [Function.comp_apply]; field_simp [hk1])
  have hper_h : ∀ h : ℕ, 1 ≤ h →
      P' + dab * logM ≤ P + (daz + dzb) * logM + (dzb * Real.log 2) / (h : ℝ) := fun h hh => by
    obtain ⟨C, hC⟩ := hpow h hh
    have hk_bound : ∀ k : ℕ, 1 ≤ k → (h : ℝ) * P' + dab * ((h : ℝ) * logM) ≤
        (h : ℝ) * P + daz * ((h : ℝ) * logM) + dzb * ((h : ℝ) * logM + Real.log 2) +
          C * (Real.log ((k : ℝ) + 1) / (k : ℝ)) := fun k hk => by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hdiv := div_le_div_of_nonneg_right (hC k hk) (le_of_lt hkpos)
      rwa [mul_div_cancel_left₀ _ (ne_of_gt hkpos), add_div, mul_div_cancel_left₀ _ (ne_of_gt hkpos), mul_div_assoc] at hdiv
    have htend := (tendsto_const_nhds (x := (h : ℝ) * P + daz * ((h : ℝ) * logM) +
      dzb * ((h : ℝ) * logM + Real.log 2))).add ((tendsto_const_nhds (x := C)).mul hlog_zero)
    rw [mul_zero, add_zero] at htend
    have hlim := ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop 1] with k hk using hk_bound k hk)
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hdiv := div_le_div_of_nonneg_right hlim (le_of_lt hhpos)
    have hL : ((h : ℝ) * P' + dab * ((h : ℝ) * logM)) / (h : ℝ) = P' + dab * logM := by field_simp [ne_of_gt hhpos]
    have hR : ((h : ℝ) * P + daz * ((h : ℝ) * logM) + dzb * ((h : ℝ) * logM + Real.log 2)) / (h : ℝ) =
        P + (daz + dzb) * logM + (dzb * Real.log 2) / (h : ℝ) := by field_simp [ne_of_gt hhpos]; ring
    linarith
  have hinv_h : Tendsto (fun h : ℕ => P + (daz + dzb) * logM + (dzb * Real.log 2) / (h : ℝ))
      atTop (nhds (P + (daz + dzb) * logM)) := by
    have h0 : Tendsto (fun h : ℕ => (dzb * Real.log 2) * ((1 : ℝ) / (h : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := dzb * Real.log 2)).mul tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv, one_div] using (tendsto_const_nhds (x := P + (daz + dzb) * logM)).add h0
  linarith [ge_of_tendsto hinv_h (by filter_upwards [eventually_ge_atTop 1] with h hh using hper_h h hh)]

/-- **Two-Rank Rectangular Bound (`Paper 5 Cor 10.3`):**
joint midpoint convexity on `[0, ℓ] × [0, t]` yields `P_rect ≤ ℓ log r_h + t log r_v`. -/
theorem two_rank_rectangle_bound (P : (Fin 4 → ℝ × ℝ) → ℝ) (ℓ t rh rv : ℝ)
    (hmid : ∀ a b : Fin 4 → ℝ × ℝ,
      P (fun i => ((a i).1 / 2 + (b i).1 / 2, (a i).2 / 2 + (b i).2 / 2)) ≤
        (1 / 2 : ℝ) * P a + (1 / 2 : ℝ) * P b)
    (hHoriz : P ![((0 : ℝ), (0 : ℝ)), (2 * ℓ, 0), (0, 0), (2 * ℓ, 0)] ≤ 2 * ℓ * Real.log rh)
    (hVert : P ![((0 : ℝ), (0 : ℝ)), (0, 0), (0, 2 * t), (0, 2 * t)] ≤ 2 * t * Real.log rv) :
    P ![((0 : ℝ), (0 : ℝ)), (ℓ, 0), (0, t), (ℓ, t)] ≤ ℓ * Real.log rh + t * Real.log rv := by
  let a : Fin 4 → ℝ × ℝ := ![((0 : ℝ), (0 : ℝ)), (2 * ℓ, 0), (0, 0), (2 * ℓ, 0)]
  let b : Fin 4 → ℝ × ℝ := ![((0 : ℝ), (0 : ℝ)), (0, 0), (0, 2 * t), (0, 2 * t)]
  have hpt : (fun i : Fin 4 => ((a i).1 / 2 + (b i).1 / 2, (a i).2 / 2 + (b i).2 / 2)) =
      ![((0 : ℝ), (0 : ℝ)), (ℓ, 0), (0, t), (ℓ, t)] := by ext i <;> fin_cases i <;> simp [a, b]
  have h := hmid a b; rw [hpt] at h; linarith

end PlanarJointConvexityAndCopying

/-! ## Section 3: GHZ vs. Little Coppersmith–Winograd Cut-Rank Blindness (`Paper 1 §1.1`) -/

section GHZVsLittleCWBlindness

/-- **Little Coppersmith–Winograd 3-Tensor (`Paper 1 §1.1`, L314–316):**
`U = ∑_{j=1}^{d-1} (e_0 ⊗ e_j ⊗ e_j + e_j ⊗ e_0 ⊗ e_j + e_j ⊗ e_j ⊗ e_0)`. -/
def littleCWTensor3 (d : ℕ) : Tensor3 d d d :=
  fun a b c =>
    if (a.val = 0 ∧ b = c ∧ 0 < b.val) ∨
       (b.val = 0 ∧ a = c ∧ 0 < a.val) ∨
       (c.val = 0 ∧ a = b ∧ 0 < a.val) then 1 else 0

theorem littleCWTensor3_symm12 (d : ℕ) (a b c : Fin d) :
    littleCWTensor3 d a b c = littleCWTensor3 d b a c := by
  unfold littleCWTensor3; congr 1; apply propext
  exact ⟨fun h => by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩; exacts [Or.inr (Or.inl ⟨h1, h2, h3⟩), Or.inl ⟨h1, h2, h3⟩, Or.inr (Or.inr ⟨h1, h2.symm, by rwa [← h2]⟩)],
         fun h => by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩; exacts [Or.inr (Or.inl ⟨h1, h2, h3⟩), Or.inl ⟨h1, h2, h3⟩, Or.inr (Or.inr ⟨h1, h2.symm, by rwa [← h2]⟩)]⟩

theorem littleCWTensor3_symm23 (d : ℕ) (a b c : Fin d) :
    littleCWTensor3 d a b c = littleCWTensor3 d a c b := by
  unfold littleCWTensor3; congr 1; apply propext
  exact ⟨fun h => by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩; exacts [Or.inl ⟨h1, h2.symm, by rwa [← h2]⟩, Or.inr (Or.inr ⟨h1, h2, h3⟩), Or.inr (Or.inl ⟨h1, h2, h3⟩)],
         fun h => by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩; exacts [Or.inl ⟨h1, h2.symm, by rwa [← h2]⟩, Or.inr (Or.inr ⟨h1, h2, h3⟩), Or.inr (Or.inl ⟨h1, h2, h3⟩)]⟩

/-- **Exact Cut-Rank Equality (`GHZ_d` and `littleCW_d` both have full mode-1 cut rank `d`):**
both `flattening1 (diagTensor3 d)` and `flattening1 (littleCWTensor3 d)` (`d ≥ 2`) admit right
inverses in `Matrix (Fin d × Fin d) (Fin d) ℝ`, forcing exact cut rank `d` on all 3 cuts. -/
theorem ghz_and_littleCW_flattening1_rank_eq {d : ℕ} (hd : 2 ≤ d) :
    (∃ R : Matrix (Fin d × Fin d) (Fin d) ℝ, flattening1 (diagTensor3 d) * R = 1) ∧
    (∃ R : Matrix (Fin d × Fin d) (Fin d) ℝ, flattening1 (littleCWTensor3 d) * R = 1) := by
  have hd0 : 0 < d := by omega
  let z0 : Fin d := ⟨0, hd0⟩; let z1 : Fin d := ⟨1, by omega⟩
  constructor
  · refine ⟨Matrix.of fun p j => if p = (j, j) then 1 else 0, ?_⟩
    ext i j; simp [Matrix.mul_apply, flattening1, diagTensor3, Matrix.one_apply]
  · let target : Fin d → Fin d × Fin d := fun j => if j.val = 0 then (z1, z1) else (z0, j)
    refine ⟨Matrix.of fun p j => if p = target j then 1 else 0, ?_⟩
    ext i j; simp only [Matrix.mul_apply, flattening1, Matrix.of_apply, Matrix.one_apply]
    have hcollapse : (∑ p : Fin d × Fin d,
        littleCWTensor3 d i p.1 p.2 * (if p = target j then (1 : ℝ) else 0)) =
        littleCWTensor3 d i (target j).1 (target j).2 := by simp
    rw [hcollapse]; unfold littleCWTensor3; dsimp only [target]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = z0 := Fin.ext hj0; subst hj_eq; simp only [z0, z1, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, hd0⟩ := Fin.ext hi0; subst hi_eq; simp
      · have hne : i ≠ ⟨0, hd0⟩ := fun h => hi0 (congr_arg Fin.val h); simp [hi0, hne]
    · simp only [hj0, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [z0, Nat.pos_of_ne_zero hj0]
      · have hne : ¬ ((i.val = 0 ∧ z0 = j ∧ 0 < z0.val) ∨
                      (z0.val = 0 ∧ i = j ∧ 0 < i.val) ∨
                      (False ∧ i = z0 ∧ 0 < i.val)) := by
          rintro (⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
          · simp [z0] at h
          · exact hij h
          · exact h
        rw [if_neg hne, if_neg hij]

private lemma wire_indicator_sum {d : ℕ} (hd : 2 ≤ d) (a b : Fin d) :
    (∑ i : Fin (d - 1), (if a.val = i.val + 1 then (1 : ℝ) else 0) *
      (if b.val = i.val + 1 then 1 else 0)) = if a = b ∧ 0 < a.val then 1 else 0 := by
  by_cases ha : 0 < a.val
  · let i₀ : Fin (d - 1) := ⟨a.val - 1, by omega⟩
    have hpt : ∀ i : Fin (d - 1),
        (if a.val = i.val + 1 then (1 : ℝ) else 0) * (if b.val = i.val + 1 then 1 else 0) =
        if i = i₀ then (if a = b then 1 else 0) else 0 := fun i => by
      by_cases hi : i = i₀
      · subst hi; have ha' : a.val = i₀.val + 1 := by dsimp [i₀]; omega
        by_cases hab : a = b
        · subst hab; simp [ha']
        · have hb' : b.val ≠ i₀.val + 1 := fun h => hab (Fin.ext (by omega)); simp [ha', hb', hab]
      · have ha' : a.val ≠ i.val + 1 := fun h => hi (Fin.ext (by dsimp [i₀]; omega)); simp [hi, ha']
    rw [Finset.sum_congr rfl fun i _ => hpt i]; simp [ha]
  · simp [ha, show ∀ i : Fin (d - 1), a.val ≠ i.val + 1 by intro i; omega]

/-- **3-Wire Decomposition of `littleCWTensor3 d` (`Paper 1 §1.1`, L323–326):**
exact sum of three rank-`(d - 1)` wire tensors (`LocalRestrict3 _ (diagTensor3 (d - 1))`). -/
theorem littleCWTensor3_eq_sum_three_wires {d : ℕ} (hd : 2 ≤ d) :
    let w12 : Tensor3 d d d := fun a b c => if c.val = 0 ∧ a = b ∧ 0 < a.val then 1 else 0
    let w13 : Tensor3 d d d := fun a b c => if b.val = 0 ∧ a = c ∧ 0 < a.val then 1 else 0
    let w23 : Tensor3 d d d := fun a b c => if a.val = 0 ∧ b = c ∧ 0 < b.val then 1 else 0
    (∀ a b c, littleCWTensor3 d a b c = w23 a b c + w13 a b c + w12 a b c) ∧
    LocalRestrict3 w12 (diagTensor3 (d - 1)) ∧
    LocalRestrict3 w13 (diagTensor3 (d - 1)) ∧
    LocalRestrict3 w23 (diagTensor3 (d - 1)) := by
  intro w12 w13 w23
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c; unfold littleCWTensor3; dsimp only [w23, w13, w12]
    by_cases h1 : a.val = 0 ∧ b = c ∧ 0 < b.val
    · have h2 : ¬ (b.val = 0 ∧ a = c ∧ 0 < a.val) := by omega
      have h3 : ¬ (c.val = 0 ∧ a = b ∧ 0 < a.val) := by omega
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, if_neg h3]; norm_num
    · by_cases h2 : b.val = 0 ∧ a = c ∧ 0 < a.val
      · have h3 : ¬ (c.val = 0 ∧ a = b ∧ 0 < a.val) := fun ⟨hc0, _, _⟩ => by
          have : a.val = 0 := by rw [h2.2.1]; exact hc0
          omega
        rw [if_pos (Or.inr (Or.inl h2)), if_neg h1, if_pos h2, if_neg h3]; norm_num
      · by_cases h3 : c.val = 0 ∧ a = b ∧ 0 < a.val
        · rw [if_pos (Or.inr (Or.inr h3)), if_neg h1, if_neg h2, if_pos h3]; norm_num
        · rw [if_neg (by tauto), if_neg h1, if_neg h2, if_neg h3]; norm_num
  · refine ⟨Matrix.of fun a i => if a.val = i.val + 1 then 1 else 0, Matrix.of fun b i => if b.val = i.val + 1 then 1 else 0,
            Matrix.of fun c _ => if c.val = 0 then 1 else 0, ?_⟩
    funext a b c; rw [applyLocal3_diagTensor3]; simp only [w12, Matrix.of_apply]
    by_cases hc : c.val = 0; · simpa [hc] using (wire_indicator_sum hd a b).symm
    · simp [hc]
  · refine ⟨Matrix.of fun a i => if a.val = i.val + 1 then 1 else 0, Matrix.of fun b _ => if b.val = 0 then 1 else 0,
            Matrix.of fun c i => if c.val = i.val + 1 then 1 else 0, ?_⟩
    funext a b c; rw [applyLocal3_diagTensor3]; simp only [w13, Matrix.of_apply]
    by_cases hb : b.val = 0; · simpa [hb] using (wire_indicator_sum hd a c).symm
    · simp [hb]
  · refine ⟨Matrix.of fun a _ => if a.val = 0 then 1 else 0, Matrix.of fun b i => if b.val = i.val + 1 then 1 else 0,
            Matrix.of fun c i => if c.val = i.val + 1 then 1 else 0, ?_⟩
    funext a b c; rw [applyLocal3_diagTensor3]; simp only [w23, Matrix.of_apply]
    by_cases ha : a.val = 0; · simpa [ha] using (wire_indicator_sum hd b c).symm
    · simp [ha]

/-- **Spectral Price Ceiling for `littleCWTensor3 d` on the Unit Equilateral Triangle (`δ = 3/2`).** -/
theorem littleCWTensor3_spectral_price_ceiling {d : ℕ}
    {F_sum : ℝ} (hFsum_pos : 0 < F_sum) (F : Fin 3 → ℝ)
    (hF_pos : ∀ k : Fin 3, 0 < F k)
    (hcap : ∀ k : Fin 3, (3 / 2 : ℝ) * Real.logb 2 (F k) ≤ Real.logb 2 ((d - 1 : ℕ) : ℝ))
    (hsub : F_sum ≤ ∑ k : Fin 3, F k) :
    (3 / 2 : ℝ) * Real.logb 2 F_sum ≤ Real.logb 2 ((d - 1 : ℕ) : ℝ) + (3 / 2 : ℝ) * Real.logb 2 3 := by
  simpa using mib_kraus_sum_price_ceiling (m := 3) (by norm_num) (W := (3 / 2 : ℝ)) (by norm_num)
    hFsum_pos F hF_pos hcap hsub

/-- **GHZ vs. Little Coppersmith–Winograd Spectral Gap (`Paper 1 §1.1`, L327–334).** -/
theorem ghz_vs_littleCW_spectral_gap {d : ℕ} (hd : 2 ≤ d) :
    (3 / 2 : ℝ) * Real.logb 2 (d : ℝ) -
      (Real.logb 2 ((d - 1 : ℕ) : ℝ) + (3 / 2 : ℝ) * Real.logb 2 3) ≥
      (1 / 2 : ℝ) * Real.logb 2 (d : ℝ) - (3 / 2 : ℝ) * Real.logb 2 3 := by
  have hlog : Real.logb 2 ((d - 1 : ℕ) : ℝ) ≤ Real.logb 2 (d : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le d 1)
  linarith

theorem ghz_vs_littleCW_strict_gap_ge_28 {d : ℕ} (hd : 28 ≤ d) :
    (0 : ℝ) < (3 / 2 : ℝ) * Real.logb 2 (d : ℝ) -
      (Real.logb 2 ((d - 1 : ℕ) : ℝ) + (3 / 2 : ℝ) * Real.logb 2 3) := by
  have hgap := ghz_vs_littleCW_spectral_gap (d := d) (by omega)
  have hlog_lt : Real.logb 2 (27 : ℝ) < Real.logb 2 (d : ℝ) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 27 < d by omega))
  rw [show Real.logb 2 (27 : ℝ) = 3 * Real.logb 2 3 by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow]; norm_num] at hlog_lt
  linarith

theorem ghz_vs_littleCW_unbounded_gap (M : ℝ) :
    ∃ d : ℕ, 2 ≤ d ∧ M < (3 / 2 : ℝ) * Real.logb 2 (d : ℝ) -
        (Real.logb 2 ((d - 1 : ℕ) : ℝ) + (3 / 2 : ℝ) * Real.logb 2 3) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M + 3 * Real.logb 2 3 + 1)
  refine ⟨max 2 (2 ^ k), le_max_left _ _, ?_⟩
  set d := max 2 (2 ^ k)
  have hgap := ghz_vs_littleCW_spectral_gap (d := d) (le_max_left _ _)
  have hlog_ge : (k : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast le_max_right 2 (2 ^ k) : (2 : ℝ) ^ k ≤ (d : ℝ))
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  linarith

end GHZVsLittleCWBlindness

end FormalMathematics.TensorSpectrum.TwoErrorFlatteningAndPlanarConvexity
