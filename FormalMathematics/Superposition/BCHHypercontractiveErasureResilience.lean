import Mathlib

/-!
# Constructive BCH 4th-Moment Hypercontractive Erasure Firewall

Machine-checked, `0 sorry` Lean 4 formalization of:
1. **General 4th-Moment Hypercontractive Erasure Resilience** (Paper 5 `(5.3)`):
   For ANY `n × d` real matrix `A` with column orthogonality `Aᵀ A = n I` and 4th-moment
   hypercontractivity `∑_i (A v)_i^4 ≤ C n ‖v‖_2^4`, Cauchy–Schwarz yields:
   - Weighted bound: `∑_i λ_i (A v)_i^2 ≤ √(C c) n ‖v‖_2^2` whenever `∑ λ_i^2 ≤ c n`.
   - Worst-case erasure floor: deleting ANY subset `S` of `|S| ≤ c n` rows preserves
     `∑_{i ∈ Sᶜ} (A v)_i^2 ≥ (1 - √(C c)) n ‖v‖_2^2`.
   - Full column rank & singular-value floor: whenever `C c < 1` and `n > 0`, the erased
     submatrix `A_{Sᶜ}` is injective (`ker = ⊥`) with Rayleigh quotient `≥ (1 - √(C c)) n`.
2. **Exact 4-Wise Independent `{-1, +1}` Fourth-Moment Identity:**
   For ANY `{-1, +1}` matrix `A` with pairwise-orthogonal columns and zero-mean 4-distinct-column
   products, `Aᵀ A = n I` and `∑_i (A v)_i^4 = n (3 ‖v‖_2^4 - 2 ∑_j v_j^4) ≤ 3 n ‖v‖_2^4`.
3. **Constructive Binary BCH Sign Matrix over Finite Characteristic-2 Fields** (Paper 5 `Lem 5.2`):
   *Honest attribution:* Lean 4 mechanization of the deterministic binary BCH 4-wise-independent
   sign matrix construction of Alon–Babai–Itai (1986, Prop. 6.5) as deployed in OpenAI Math
   Dec 12 Paper 5 (`§5 Lem 5.2, (5.3)`).
   Over ANY finite characteristic-`2` field `F` (explicitly instantiated on `GaloisField 2 m`,
   `Q = 2^m`) with any nontrivial additive homomorphism `φ : F →+ ZMod 2` (e.g. `Tr_{F/F₂}`),
   `A_{(u,w), j} = (-1)^{φ(u x_j + w x_j^3)}` (and any `k`-fold replication of size `n = k Q^2`)
   achieves `Aᵀ A = n I`, exact 4th moment `C = 3`, and erasure survival `(1 - √(3 c)) n ‖v‖_2^2`.

Scope note (`SIGNIFICANCE.md`): `law`-extent (`NO DATA`), zero number theory, zero ultrafilters,
standard axioms only (`[Classical.choice, Quot.sound, propext]`).
-/

namespace FormalMathematics.Superposition.BCHHypercontractiveErasureResilience

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset

/-! ## 1. General 4th-Moment Hypercontractive Erasure Firewall -/

section HypercontractiveErasureFirewall

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared Euclidean norm `‖v‖₂² = ∑ j, (v j)²`. -/
def normSq (v : κ → ℝ) : ℝ := ∑ j : κ, (v j) ^ 2

/-- Fourth-power sum `∑ j, (v j)⁴`. -/
def fourthPowSum (v : κ → ℝ) : ℝ := ∑ j : κ, (v j) ^ 4

/-- Total quadratic form `‖A v‖₂² = ∑ i, (A v)_i²`. -/
def quadForm (A : Matrix ι κ ℝ) (v : κ → ℝ) : ℝ := ∑ i : ι, (A.mulVec v i) ^ 2

/-- Restricted quadratic form `‖A_S v‖₂² = ∑_{i ∈ S} (A v)_i²`. -/
def subsetQuadForm (A : Matrix ι κ ℝ) (S : Finset ι) (v : κ → ℝ) : ℝ :=
  ∑ i ∈ S, (A.mulVec v i) ^ 2

lemma normSq_nonneg (v : κ → ℝ) : 0 ≤ normSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq_eq_zero_iff (v : κ → ℝ) : normSq v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext j
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).mp h j (Finset.mem_univ j))
  · rintro rfl; simp [normSq]

lemma normSq_pos_of_ne_zero {v : κ → ℝ} (hv : v ≠ 0) : 0 < normSq v :=
  lt_of_le_of_ne (normSq_nonneg v) (Ne.symm (mt (normSq_eq_zero_iff v).mp hv))

lemma fourthPowSum_nonneg (v : κ → ℝ) : 0 ≤ fourthPowSum v :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Column orthogonality `Aᵀ A = n • 1` implies `‖A v‖₂² = n ‖v‖₂²`. -/
theorem quadForm_eq_of_transpose_mul_self [DecidableEq κ]
    (A : Matrix ι κ ℝ) (n : ℝ) (hGram : Aᵀ * A = n • (1 : Matrix κ κ ℝ)) (v : κ → ℝ) :
    quadForm A v = n * normSq v := by
  have h1 : quadForm A v = dotProduct (A.mulVec v) (A.mulVec v) := by
    simp [quadForm, dotProduct, sq]
  have h2 : dotProduct (A.mulVec v) (A.mulVec v) = dotProduct v ((Aᵀ * A).mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [h1, h2, hGram, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp [normSq, dotProduct, sq]

/-- **Weighted Hypercontractive Cauchy–Schwarz Bound** (Paper 5 `(5.3)` generalized to `C ≥ 0`):
If `∑_i (A v)_i^4 ≤ C n ‖v‖₂⁴` and `∑_i λ_i^2 ≤ c n`, then
`∑_i λ_i (A v)_i^2 ≤ √(C c) n ‖v‖₂²`. -/
theorem weighted_sq_le_sqrt_fourth_moment
    (A : Matrix ι κ ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (v : κ → ℝ)
    (h4 : ∑ i : ι, (A.mulVec v i) ^ 4 ≤ C * (Fintype.card ι : ℝ) * (normSq v) ^ 2)
    (lam : ι → ℝ) (hlam_sq : ∑ i : ι, (lam i) ^ 2 ≤ c * (Fintype.card ι : ℝ)) :
    ∑ i : ι, lam i * (A.mulVec v i) ^ 2 ≤
      Real.sqrt (C * c) * (Fintype.card ι : ℝ) * normSq v := by
  set LHS := ∑ i : ι, lam i * (A.mulVec v i) ^ 2
  set RHS := Real.sqrt (C * c) * (Fintype.card ι : ℝ) * normSq v
  have hRHS_nn : 0 ≤ RHS := by have := normSq_nonneg v; positivity
  have hcs : LHS ^ 2 ≤ (∑ i : ι, (lam i) ^ 2) * (∑ i : ι, ((A.mulVec v i) ^ 2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lam (fun i => (A.mulVec v i) ^ 2)
  have hpow4 : (∑ i : ι, ((A.mulVec v i) ^ 2) ^ 2) = ∑ i : ι, (A.mulVec v i) ^ 4 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hpow4] at hcs
  have h4_nn : 0 ≤ ∑ i : ι, (A.mulVec v i) ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  have hprod : (∑ i : ι, (lam i) ^ 2) * (∑ i : ι, (A.mulVec v i) ^ 4) ≤
      (c * (Fintype.card ι : ℝ)) * (C * (Fintype.card ι : ℝ) * (normSq v) ^ 2) :=
    mul_le_mul hlam_sq h4 h4_nn (by positivity)
  have hRHS_sq : RHS ^ 2 = (c * (Fintype.card ι : ℝ)) *
      (C * (Fintype.card ι : ℝ) * (normSq v) ^ 2) := by
    have hsqrt_sq : (Real.sqrt (C * c)) ^ 2 = C * c := Real.sq_sqrt (mul_nonneg hC hc)
    calc
      RHS ^ 2 = (Real.sqrt (C * c)) ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * (normSq v) ^ 2) := by
        dsimp only [RHS]; ring
      _ = (C * c) * ((Fintype.card ι : ℝ) ^ 2 * (normSq v) ^ 2) := by rw [hsqrt_sq]
      _ = (c * (Fintype.card ι : ℝ)) * (C * (Fintype.card ι : ℝ) * (normSq v) ^ 2) := by ring
  exact le_trans (le_abs_self LHS) (abs_le_of_sq_le_sq (by linarith) hRHS_nn)

/-- **Deleted-Subset Energy Ceiling:** Any subset `S` of `|S| ≤ c n` rows carries at most
`√(C c) n ‖v‖₂²` of the squared energy `‖A v‖₂²`. -/
theorem erasure_subset_quadForm_le [DecidableEq ι]
    (A : Matrix ι κ ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (v : κ → ℝ)
    (h4 : ∑ i : ι, (A.mulVec v i) ^ 4 ≤ C * (Fintype.card ι : ℝ) * (normSq v) ^ 2)
    (S : Finset ι) (hS : (S.card : ℝ) ≤ c * (Fintype.card ι : ℝ)) :
    subsetQuadForm A S v ≤ Real.sqrt (C * c) * (Fintype.card ι : ℝ) * normSq v := by
  let lam : ι → ℝ := fun i => if i ∈ S then 1 else 0
  have hlam_sq : ∑ i : ι, (lam i) ^ 2 ≤ c * (Fintype.card ι : ℝ) := by
    have heq : ∑ i : ι, (lam i) ^ 2 = (S.card : ℝ) := by simp [lam]
    linarith
  have hmain := weighted_sq_le_sqrt_fourth_moment A C c hC hc v h4 lam hlam_sq
  have hsum : ∑ i : ι, lam i * (A.mulVec v i) ^ 2 = subsetQuadForm A S v := by
    simp [lam, subsetQuadForm]
  simpa [hsum] using hmain

/-- **Worst-Case Row-Erasure Quadratic-Form Floor:**
If `‖A v‖₂² = n ‖v‖₂²` and `∑_i (A v)_i^4 ≤ C n ‖v‖₂⁴`, deleting ANY subset `S` of
`|S| ≤ c n` rows leaves at least `(1 - √(C c)) n ‖v‖₂²` energy on `Sᶜ`. -/
theorem erasure_complement_quadForm_ge [DecidableEq ι]
    (A : Matrix ι κ ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (v : κ → ℝ)
    (h2 : quadForm A v = (Fintype.card ι : ℝ) * normSq v)
    (h4 : ∑ i : ι, (A.mulVec v i) ^ 4 ≤ C * (Fintype.card ι : ℝ) * (normSq v) ^ 2)
    (S : Finset ι) (hS : (S.card : ℝ) ≤ c * (Fintype.card ι : ℝ)) :
    (1 - Real.sqrt (C * c)) * (Fintype.card ι : ℝ) * normSq v ≤ subsetQuadForm A Sᶜ v := by
  have hsplit : subsetQuadForm A S v + subsetQuadForm A Sᶜ v = quadForm A v :=
    Finset.sum_add_sum_compl S (fun i => (A.mulVec v i) ^ 2)
  have hsub := erasure_subset_quadForm_le A C c hC hc v h4 S hS
  linarith

/-- **Rayleigh-Quotient / Singular-Value Floor under Arbitrary `c`-Fraction Row Erasure.** -/
theorem erasure_complement_rayleigh_ge [DecidableEq ι]
    (A : Matrix ι κ ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) {v : κ → ℝ} (hv : v ≠ 0)
    (h2 : quadForm A v = (Fintype.card ι : ℝ) * normSq v)
    (h4 : ∑ i : ι, (A.mulVec v i) ^ 4 ≤ C * (Fintype.card ι : ℝ) * (normSq v) ^ 2)
    (S : Finset ι) (hS : (S.card : ℝ) ≤ c * (Fintype.card ι : ℝ)) :
    (1 - Real.sqrt (C * c)) * (Fintype.card ι : ℝ) ≤ subsetQuadForm A Sᶜ v / normSq v := by
  rw [le_div_iff₀ (normSq_pos_of_ne_zero hv)]
  exact erasure_complement_quadForm_ge A C c hC hc v h2 h4 S hS

/-- **Full Column Rank / Injectivity under Arbitrary `c`-Fraction Row Erasure (`C c < 1`).** -/
theorem erasure_complement_injective [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι κ ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (hCc : C * c < 1)
    (h2 : ∀ v, quadForm A v = (Fintype.card ι : ℝ) * normSq v)
    (h4 : ∀ v, ∑ i : ι, (A.mulVec v i) ^ 4 ≤ C * (Fintype.card ι : ℝ) * (normSq v) ^ 2)
    (S : Finset ι) (hS : (S.card : ℝ) ≤ c * (Fintype.card ι : ℝ))
    {v : κ → ℝ} (hzero : ∀ i ∈ Sᶜ, A.mulVec v i = 0) :
    v = 0 := by
  have hfloor := erasure_complement_quadForm_ge A C c hC hc v (h2 v) (h4 v) S hS
  have hcompl0 : subsetQuadForm A Sᶜ v = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [hzero i hi]
  rw [hcompl0] at hfloor
  have hsqrt_lt : Real.sqrt (C * c) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hCc
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcoeff_pos : 0 < (1 - Real.sqrt (C * c)) * (Fintype.card ι : ℝ) :=
    mul_pos (sub_pos.mpr hsqrt_lt) hcard_pos
  have hnorm_le : normSq v ≤ 0 := by nlinarith [normSq_nonneg v]
  exact (normSq_eq_zero_iff v).mp (le_antisymm hnorm_le (normSq_nonneg v))

/-- Linear-map formulation: the erased restriction `v ↦ (A v)|_{Sᶜ}` has trivial kernel. -/
theorem erasure_submatrix_ker_eq_bot [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι κ ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (hCc : C * c < 1)
    (h2 : ∀ v, quadForm A v = (Fintype.card ι : ℝ) * normSq v)
    (h4 : ∀ v, ∑ i : ι, (A.mulVec v i) ^ 4 ≤ C * (Fintype.card ι : ℝ) * (normSq v) ^ 2)
    (S : Finset ι) (hS : (S.card : ℝ) ≤ c * (Fintype.card ι : ℝ)) :
    LinearMap.ker (Matrix.mulVecLin (A.submatrix (fun i : {x // x ∈ Sᶜ} => i.1) id)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  refine erasure_complement_injective A C c hC hc hCc h2 h4 S hS fun i hi => ?_
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congrFun hv ⟨i, hi⟩

end HypercontractiveErasureFirewall

/-! ## 2. Exact 4-Wise Independent `{-1, +1}` Fourth-Moment Law -/

section FourWiseSignMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- Pairwise-orthogonal `{-1, +1}` columns satisfy `Aᵀ A = n • 1`. -/
theorem fourWise_sign_matrix_transpose_mul_self [DecidableEq κ]
    (A : Matrix ι κ ℝ)
    (hsign : ∀ i j, (A i j) ^ 2 = 1)
    (h2 : ∀ j₁ j₂, j₁ ≠ j₂ → ∑ i : ι, A i j₁ * A i j₂ = 0) :
    Aᵀ * A = (Fintype.card ι : ℝ) • (1 : Matrix κ κ ℝ) := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases h : j₁ = j₂
  · subst h
    simp only [ite_true, mul_one]
    calc
      ∑ i : ι, A i j₁ * A i j₁ = ∑ i : ι, (A i j₁) ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hsign i j₁
      _ = (Fintype.card ι : ℝ) := by simp
  · simp only [h, ite_false, mul_zero]; exact h2 j₁ j₂ h

omit [Fintype κ] in
/-- Exact 4-column product sum for any 4-wise orthogonal `{-1, +1}` matrix:
only the three paired partitions `(12|34)`, `(13|24, 1≠2)`, `(14|23, 1≠2)` survive. -/
lemma fourWise_sign_matrix_col_quad_sum [DecidableEq κ]
    (A : Matrix ι κ ℝ)
    (hsign : ∀ i j, (A i j) ^ 2 = 1)
    (h2 : ∀ j₁ j₂, j₁ ≠ j₂ → ∑ i : ι, A i j₁ * A i j₂ = 0)
    (h4 : ∀ j₁ j₂ j₃ j₄, j₁ ≠ j₂ → j₁ ≠ j₃ → j₁ ≠ j₄ → j₂ ≠ j₃ → j₂ ≠ j₄ → j₃ ≠ j₄ →
      ∑ i : ι, A i j₁ * A i j₂ * A i j₃ * A i j₄ = 0)
    (j₁ j₂ j₃ j₄ : κ) :
    ∑ i : ι, A i j₁ * A i j₂ * A i j₃ * A i j₄ =
      (Fintype.card ι : ℝ) * (if j₁ = j₂ ∧ j₃ = j₄ then 1 else 0) +
      (Fintype.card ι : ℝ) * (if j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂ then 1 else 0) +
      (Fintype.card ι : ℝ) * (if j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂ then 1 else 0) := by
  have hsq : ∀ i a, A i a * A i a = 1 := fun i a => by simpa [sq] using hsign i a
  have hpair_card : ∀ a b : κ, ∑ i : ι, (A i a * A i a) * (A i b * A i b) = (Fintype.card ι : ℝ) :=
    fun a b => by
      calc ∑ i : ι, (A i a * A i a) * (A i b * A i b) = ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ => by rw [hsq i a, hsq i b]; norm_num
        _ = (Fintype.card ι : ℝ) := by simp
  have hpair_zero : ∀ a b c : κ, b ≠ c →
      ∑ i : ι, (A i a * A i a) * (A i b * A i c) = 0 := fun a b c hne => by
    calc ∑ i : ι, (A i a * A i a) * (A i b * A i c) = ∑ i : ι, A i b * A i c :=
          Finset.sum_congr rfl fun i _ => by rw [hsq i a, one_mul]
      _ = 0 := h2 b c hne
  by_cases h12 : j₁ = j₂
  · subst h12
    by_cases h34 : j₃ = j₄
    · subst h34
      simp only [true_and, ite_true, mul_one, ne_eq, not_true_eq_false, and_false, ite_false,
        mul_zero, add_zero]
      rw [← hpair_card j₁ j₃]; exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [h34, ite_false, mul_zero, ne_eq, not_true_eq_false, and_false, add_zero]
      rw [← hpair_zero j₁ j₃ j₄ h34]; exact Finset.sum_congr rfl fun _ _ => by ring
  · by_cases h13 : j₁ = j₃
    · subst h13
      by_cases h24 : j₂ = j₄
      · subst h24
        simp only [h12, false_and, ite_false, mul_zero, true_and, ne_eq, not_false_eq_true,
          ite_true, mul_one, zero_add, add_zero]
        rw [← hpair_card j₁ j₂]; exact Finset.sum_congr rfl fun _ _ => by ring
      · have h14_or : ¬(j₁ = j₄ ∧ j₂ = j₁ ∧ j₁ ≠ j₂) := fun ⟨_, h, hne⟩ => hne h.symm
        simp only [h12, false_and, ite_false, mul_zero, true_and, h24, h14_or, add_zero]
        rw [← hpair_zero j₁ j₂ j₄ h24]; exact Finset.sum_congr rfl fun _ _ => by ring
    · by_cases h14 : j₁ = j₄
      · subst h14
        by_cases h23 : j₂ = j₃
        · subst h23
          simp only [h12, false_and, ite_false, mul_zero, true_and, ne_eq,
            not_false_eq_true, ite_true, mul_one, zero_add]
          rw [← hpair_card j₁ j₂]; exact Finset.sum_congr rfl fun _ _ => by ring
        · simp only [h12, false_and, ite_false, mul_zero, h13, true_and, h23, add_zero]
          rw [← hpair_zero j₁ j₂ j₃ h23]; exact Finset.sum_congr rfl fun _ _ => by ring
      · simp only [h12, false_and, ite_false, mul_zero, h13, h14, add_zero]
        by_cases h23 : j₂ = j₃
        · subst h23
          rw [← hpair_zero j₂ j₁ j₄ h14]; exact Finset.sum_congr rfl fun _ _ => by ring
        · by_cases h24 : j₂ = j₄
          · subst h24
            rw [← hpair_zero j₂ j₁ j₃ h13]; exact Finset.sum_congr rfl fun _ _ => by ring
          · by_cases h34 : j₃ = j₄
            · subst h34
              rw [← hpair_zero j₃ j₁ j₂ h12]; exact Finset.sum_congr rfl fun _ _ => by ring
            · exact h4 j₁ j₂ j₃ j₄ h12 h13 h14 h23 h24 h34

/-- **Exact 4-Wise Independent Fourth-Moment Identity:**
For ANY `{-1, +1}` matrix with pairwise-orthogonal columns and zero-mean 4-distinct-column
products, `∑_i (A v)_i^4 = n (3 ‖v‖₂⁴ - 2 ∑_j v_j⁴)`. -/
theorem fourWise_sign_matrix_fourth_moment_eq [DecidableEq κ]
    (A : Matrix ι κ ℝ)
    (hsign : ∀ i j, (A i j) ^ 2 = 1)
    (h2 : ∀ j₁ j₂, j₁ ≠ j₂ → ∑ i : ι, A i j₁ * A i j₂ = 0)
    (h4 : ∀ j₁ j₂ j₃ j₄, j₁ ≠ j₂ → j₁ ≠ j₃ → j₁ ≠ j₄ → j₂ ≠ j₃ → j₂ ≠ j₄ → j₃ ≠ j₄ →
      ∑ i : ι, A i j₁ * A i j₂ * A i j₃ * A i j₄ = 0)
    (v : κ → ℝ) :
    ∑ i : ι, (A.mulVec v i) ^ 4 =
      (Fintype.card ι : ℝ) * (3 * (normSq v) ^ 2 - 2 * fourthPowSum v) := by
  have hexpand : ∀ i : ι, (A.mulVec v i) ^ 4 =
      ∑ j₁ : κ, ∑ j₂ : κ, ∑ j₃ : κ, ∑ j₄ : κ,
        (A i j₁ * A i j₂ * A i j₃ * A i j₄) * (v j₁ * v j₂ * v j₃ * v j₄) := by
    intro i
    have hm : A.mulVec v i = ∑ j : κ, A i j * v j := rfl
    rw [hm, show (∑ j : κ, A i j * v j) ^ 4 =
      (∑ j : κ, A i j * v j) * ((∑ j : κ, A i j * v j) *
        ((∑ j : κ, A i j * v j) * (∑ j : κ, A i j * v j))) by ring]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
      Finset.sum_congr rfl fun j₃ _ => Finset.sum_congr rfl fun j₄ _ => by ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  have hpull :
      ∑ j₁ : κ, ∑ j₂ : κ, ∑ j₃ : κ, ∑ j₄ : κ,
        ∑ i : ι, (A i j₁ * A i j₂ * A i j₃ * A i j₄) * (v j₁ * v j₂ * v j₃ * v j₄) =
      ∑ j₁ : κ, ∑ j₂ : κ, ∑ j₃ : κ, ∑ j₄ : κ,
        (∑ i : ι, A i j₁ * A i j₂ * A i j₃ * A i j₄) * (v j₁ * v j₂ * v j₃ * v j₄) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
  rw [hpull]
  simp_rw [fourWise_sign_matrix_col_quad_sum A hsign h2 h4]
  set n : ℝ := (Fintype.card ι : ℝ)
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hnorm_sum : ∑ j₁ : κ, n * (v j₁) ^ 2 * normSq v = n * (normSq v) ^ 2 := by
    calc ∑ j₁ : κ, n * (v j₁) ^ 2 * normSq v = n * (∑ j₁ : κ, (v j₁) ^ 2) * normSq v := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = n * (normSq v) ^ 2 := by rw [normSq]; ring
  have hS1 : (∑ j₁ : κ, ∑ j₂ : κ, ∑ j₃ : κ, ∑ j₄ : κ,
      n * (if j₁ = j₂ ∧ j₃ = j₄ then 1 else 0) * (v j₁ * v j₂ * v j₃ * v j₄)) =
      n * (normSq v) ^ 2 := by
    have hinner : ∀ j₁ j₂ : κ,
        (∑ j₃ : κ, ∑ j₄ : κ,
          n * (if j₁ = j₂ ∧ j₃ = j₄ then 1 else 0) * (v j₁ * v j₂ * v j₃ * v j₄)) =
        if j₁ = j₂ then n * (v j₁) ^ 2 * normSq v else 0 := by
      intro j₁ j₂; by_cases h12 : j₁ = j₂
      · subst h12; simp only [true_and, ite_true]
        have hstep : ∀ j₃ : κ,
            (∑ j₄ : κ, n * (if j₃ = j₄ then 1 else 0) * (v j₁ * v j₁ * v j₃ * v j₄)) =
            n * (v j₁) ^ 2 * (v j₃) ^ 2 := fun j₃ => by
          rw [Finset.sum_eq_single j₃]
          · simp; ring
          · intro j₄ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ j₃) h
        simp_rw [hstep, ← Finset.mul_sum]; rfl
      · simp [h12]
    simp_rw [hinner]
    have houter : ∀ j₁ : κ,
        (∑ j₂ : κ, if j₁ = j₂ then n * (v j₁) ^ 2 * normSq v else 0) =
        n * (v j₁) ^ 2 * normSq v := fun j₁ => by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp_rw [houter]; exact hnorm_sum
  have hoffdiag : ∑ j₁ : κ, ∑ j₂ : κ, (if j₁ ≠ j₂ then n * (v j₁) ^ 2 * (v j₂) ^ 2 else 0) =
      n * ((normSq v) ^ 2 - fourthPowSum v) := by
    have h1 : ∀ j₁ : κ,
        (∑ j₂ : κ, if j₁ ≠ j₂ then n * (v j₁) ^ 2 * (v j₂) ^ 2 else 0) +
          n * (v j₁) ^ 4 = n * (v j₁) ^ 2 * normSq v := by
      intro j₁
      have hsum := Finset.sum_congr rfl fun j₂ (_ : j₂ ∈ Finset.univ) =>
        show (if j₁ ≠ j₂ then n * (v j₁) ^ 2 * (v j₂) ^ 2 else 0) +
             (if j₁ = j₂ then n * (v j₁) ^ 2 * (v j₂) ^ 2 else 0) =
             n * (v j₁) ^ 2 * (v j₂) ^ 2 by by_cases h : j₁ = j₂ <;> simp [h]
      rw [Finset.sum_add_distrib] at hsum
      have hdiag : (∑ j₂ : κ, if j₁ = j₂ then n * (v j₁) ^ 2 * (v j₂) ^ 2 else 0) =
          n * (v j₁) ^ 4 := by
        rw [Finset.sum_eq_single j₁]
        · simp; ring
        · intro j₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      rw [hdiag, ← Finset.mul_sum] at hsum; exact hsum
    have htot := Finset.sum_congr rfl fun j₁ (_ : j₁ ∈ Finset.univ) => h1 j₁
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    change _ + n * fourthPowSum v = _ at htot
    linarith
  have hS2 : (∑ j₁ : κ, ∑ j₂ : κ, ∑ j₃ : κ, ∑ j₄ : κ,
      n * (if j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂ then 1 else 0) * (v j₁ * v j₂ * v j₃ * v j₄)) =
      n * ((normSq v) ^ 2 - fourthPowSum v) := by
    rw [← hoffdiag]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    by_cases hne : j₁ ≠ j₂
    · rw [if_pos hne, Finset.sum_eq_single j₁]
      · rw [Finset.sum_eq_single j₂]
        · simp [hne]; ring
        · intro j₄ _ h4ne; simp [Ne.symm h4ne]
        · intro h; exact absurd (Finset.mem_univ j₂) h
      · intro j₃ _ h3ne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h3ne]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    · rw [if_neg hne]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
  have hS3 : (∑ j₁ : κ, ∑ j₂ : κ, ∑ j₃ : κ, ∑ j₄ : κ,
      n * (if j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂ then 1 else 0) * (v j₁ * v j₂ * v j₃ * v j₄)) =
      n * ((normSq v) ^ 2 - fourthPowSum v) := by
    rw [← hoffdiag]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    by_cases hne : j₁ ≠ j₂
    · rw [if_pos hne, Finset.sum_eq_single j₂]
      · rw [Finset.sum_eq_single j₁]
        · simp [hne]; ring
        · intro j₄ _ h4ne; simp [Ne.symm h4ne]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      · intro j₃ _ h3ne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h3ne]
      · intro h; exact absurd (Finset.mem_univ j₂) h
    · rw [if_neg hne]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
  rw [hS1, hS2, hS3]; ring

/-- Hypercontractive corollary (`C = 3`) for any 4-wise orthogonal `{-1, +1}` sign matrix. -/
theorem fourWise_sign_matrix_fourth_moment_le [DecidableEq κ]
    (A : Matrix ι κ ℝ)
    (hsign : ∀ i j, (A i j) ^ 2 = 1)
    (h2 : ∀ j₁ j₂, j₁ ≠ j₂ → ∑ i : ι, A i j₁ * A i j₂ = 0)
    (h4 : ∀ j₁ j₂ j₃ j₄, j₁ ≠ j₂ → j₁ ≠ j₃ → j₁ ≠ j₄ → j₂ ≠ j₃ → j₂ ≠ j₄ → j₃ ≠ j₄ →
      ∑ i : ι, A i j₁ * A i j₂ * A i j₃ * A i j₄ = 0)
    (v : κ → ℝ) :
    ∑ i : ι, (A.mulVec v i) ^ 4 ≤ 3 * (Fintype.card ι : ℝ) * (normSq v) ^ 2 := by
  rw [fourWise_sign_matrix_fourth_moment_eq A hsign h2 h4 v]
  have h4nn := fourthPowSum_nonneg v
  have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  nlinarith

end FourWiseSignMatrix

/-! ## 3. Constructive Binary BCH Sign Matrix over Finite Characteristic-2 Fields (Paper 5 `Lem 5.2`) -/

section ConstructiveBCHMatrix

lemma char2_two_eq_zero {F : Type*} [Ring F] [CharP F 2] : (2 : F) = 0 := by
  simpa using (CharP.cast_eq_zero F 2)

lemma char2_add_eq_zero_iff {F : Type*} [Ring F] [CharP F 2] (x y : F) :
    x + y = 0 ↔ x = y := by
  have h2 : ∀ z : F, z + z = 0 := fun z => by rw [← two_mul, char2_two_eq_zero, zero_mul]
  constructor
  · intro h
    calc x = x + 0 := (add_zero x).symm
      _ = x + (x + y) := by rw [h]
      _ = (x + x) + y := (add_assoc x x y).symm
      _ = 0 + y := by rw [h2 x]
      _ = y := zero_add y
  · rintro rfl; exact h2 x

/-- **Characteristic-2 Cubic 4-Term Factorization** (core of Alon–Babai–Itai / Paper 5 `Lem 5.2`):
If `x₁ + x₂ + x₃ + x₄ = 0` in characteristic `2`, then
`x₁³ + x₂³ + x₃³ + x₄³ = (x₁ + x₂)(x₁ + x₃)(x₂ + x₃)`. -/
theorem char2_cubic_four_term_factorization {F : Type*} [CommRing F] [CharP F 2]
    (x₁ x₂ x₃ x₄ : F) (hsum : x₁ + x₂ + x₃ + x₄ = 0) :
    x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 + x₄ ^ 3 = (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) := by
  have hx4 : x₄ = x₁ + x₂ + x₃ := ((char2_add_eq_zero_iff (x₁ + x₂ + x₃) x₄).mp hsum).symm
  rw [hx4]
  have hdiff :
      (x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 + (x₁ + x₂ + x₃) ^ 3) -
        (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) =
      2 * (x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 +
           x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + x₁ ^ 2 * x₃ + x₁ * x₃ ^ 2 +
           x₂ ^ 2 * x₃ + x₂ * x₃ ^ 2 + 2 * x₁ * x₂ * x₃) := by ring
  rw [char2_two_eq_zero, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Additive character `y ↦ (-1)^{φ(y)}` associated with `φ : F →+ ZMod 2`. -/
def char2Sign {F : Type*} [AddCommGroup F] (φ : F →+ ZMod 2) (y : F) : ℝ :=
  if φ y = 0 then 1 else -1

lemma char2Sign_sq {F : Type*} [AddCommGroup F] (φ : F →+ ZMod 2) (y : F) :
    (char2Sign φ y) ^ 2 = 1 := by
  unfold char2Sign; split_ifs <;> norm_num

lemma char2Sign_add {F : Type*} [AddCommGroup F] (φ : F →+ ZMod 2) (y₁ y₂ : F) :
    char2Sign φ (y₁ + y₂) = char2Sign φ y₁ * char2Sign φ y₂ := by
  unfold char2Sign; rw [map_add]
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hcases (φ y₁) with h1 | h1 <;> rcases hcases (φ y₂) with h2 | h2 <;>
    rw [h1, h2] <;> simp [h11, h10]

/-- Character orthogonality over any finite field `F`: for any nontrivial `φ : F →+ ZMod 2`
and any nonzero `a : F`, `∑_{u ∈ F} (-1)^{φ(u a)} = 0`. -/
theorem char2Sign_sum_mul_eq_zero {F : Type*} [Field F] [Fintype F]
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) {a : F} (ha : a ≠ 0) :
    ∑ u : F, char2Sign φ (u * a) = 0 := by
  rcases hφ with ⟨z, hz⟩
  let u₀ : F := z * a⁻¹
  have hu₀ : u₀ * a = z := by simp [u₀, ha]
  have hshift :
      ∑ u : F, char2Sign φ (u * a) = ∑ u : F, char2Sign φ ((u + u₀) * a) :=
    (Fintype.sum_equiv (Equiv.addRight u₀)
      (fun u => char2Sign φ ((u + u₀) * a)) (fun u => char2Sign φ (u * a))
      fun _ => rfl).symm
  have hmul : ∑ u : F, char2Sign φ ((u + u₀) * a) = -(∑ u : F, char2Sign φ (u * a)) := by
    have hterm : ∀ u : F, char2Sign φ ((u + u₀) * a) = -(char2Sign φ (u * a)) := fun u => by
      rw [add_mul, hu₀, char2Sign_add, show char2Sign φ z = -1 by simp [char2Sign, hz]]; ring
    simp_rw [hterm, Finset.sum_neg_distrib]
  linarith

/-- **Explicit Binary BCH Sign Matrix** (Alon–Babai–Itai / Paper 5 `Lem 5.2`):
Rows are `(u, w) ∈ F × F` (`Q²` rows where `Q = |F|`), columns are indexed by `cols : κ ↪ F`,
and entry `((u, w), j)` is `(-1)^{φ(u x_j + w x_j^3)}`. -/
def bchMatrix {F κ : Type*} [Field F] (φ : F →+ ZMod 2) (cols : κ ↪ F) :
    Matrix (F × F) κ ℝ :=
  fun p j => char2Sign φ (p.1 * cols j + p.2 * (cols j) ^ 3)

lemma bchMatrix_sign {F κ : Type*} [Field F] (φ : F →+ ZMod 2) (cols : κ ↪ F)
    (p : F × F) (j : κ) : (bchMatrix φ cols p j) ^ 2 = 1 := char2Sign_sq φ _

/-- Two distinct BCH columns are orthogonal (`∑_{(u,w)} A_{(u,w), j₁} A_{(u,w), j₂} = 0`). -/
theorem bchMatrix_two_wise {F κ : Type*} [Field F] [Fintype F] [CharP F 2]
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F)
    (j₁ j₂ : κ) (hne : j₁ ≠ j₂) :
    ∑ p : F × F, bchMatrix φ cols p j₁ * bchMatrix φ cols p j₂ = 0 := by
  have hfact :
      ∑ p : F × F, bchMatrix φ cols p j₁ * bchMatrix φ cols p j₂ =
      (∑ u : F, char2Sign φ (u * (cols j₁ + cols j₂))) *
      (∑ w : F, char2Sign φ (w * ((cols j₁) ^ 3 + (cols j₂) ^ 3))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [bchMatrix, ← char2Sign_add]; congr 1; ring
  rw [hfact]
  have hxne : cols j₁ + cols j₂ ≠ 0 := fun h0 =>
    hne (cols.injective ((char2_add_eq_zero_iff (cols j₁) (cols j₂)).mp h0))
  rw [char2Sign_sum_mul_eq_zero φ hφ hxne, zero_mul]

/-- Four pairwise-distinct BCH columns have zero 4-fold product sum. -/
theorem bchMatrix_four_wise {F κ : Type*} [Field F] [Fintype F] [CharP F 2]
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F)
    (j₁ j₂ j₃ j₄ : κ)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (_h14 : j₁ ≠ j₄)
    (h23 : j₂ ≠ j₃) (_h24 : j₂ ≠ j₄) (_h34 : j₃ ≠ j₄) :
    ∑ p : F × F,
      bchMatrix φ cols p j₁ * bchMatrix φ cols p j₂ *
      bchMatrix φ cols p j₃ * bchMatrix φ cols p j₄ = 0 := by
  set x₁ := cols j₁; set x₂ := cols j₂; set x₃ := cols j₃; set x₄ := cols j₄
  have hfact :
      ∑ p : F × F,
        bchMatrix φ cols p j₁ * bchMatrix φ cols p j₂ *
        bchMatrix φ cols p j₃ * bchMatrix φ cols p j₄ =
      (∑ u : F, char2Sign φ (u * (x₁ + x₂ + x₃ + x₄))) *
      (∑ w : F, char2Sign φ (w * (x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 + x₄ ^ 3))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [bchMatrix, x₁, x₂, x₃, x₄, ← char2Sign_add]; congr 1; ring
  rw [hfact]
  by_cases hsum : x₁ + x₂ + x₃ + x₄ = 0
  · have hx12 : x₁ + x₂ ≠ 0 := fun h => h12 (cols.injective ((char2_add_eq_zero_iff x₁ x₂).mp h))
    have hx13 : x₁ + x₃ ≠ 0 := fun h => h13 (cols.injective ((char2_add_eq_zero_iff x₁ x₃).mp h))
    have hx23 : x₂ + x₃ ≠ 0 := fun h => h23 (cols.injective ((char2_add_eq_zero_iff x₂ x₃).mp h))
    have hcub_ne : x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 + x₄ ^ 3 ≠ 0 := by
      rw [char2_cubic_four_term_factorization x₁ x₂ x₃ x₄ hsum]
      exact mul_ne_zero (mul_ne_zero hx12 hx13) hx23
    rw [char2Sign_sum_mul_eq_zero φ hφ hcub_ne, mul_zero]
  · rw [char2Sign_sum_mul_eq_zero φ hφ hsum, zero_mul]

/-- BCH Gram identity: `(bchMatrix φ cols)ᵀ * (bchMatrix φ cols) = Q² • 1`. -/
theorem bchMatrix_transpose_mul_self {F κ : Type*} [Field F] [Fintype F] [CharP F 2]
    [Fintype κ] [DecidableEq κ]
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F) :
    (bchMatrix φ cols)ᵀ * bchMatrix φ cols = ((Fintype.card F : ℝ) ^ 2) • (1 : Matrix κ κ ℝ) := by
  have h := fourWise_sign_matrix_transpose_mul_self (bchMatrix φ cols)
    (bchMatrix_sign φ cols) (bchMatrix_two_wise φ hφ cols)
  simpa [Fintype.card_prod, sq] using h

/-- BCH exact fourth-moment formula: `∑ (A v)_p^4 = Q² (3 ‖v‖₂⁴ - 2 ∑ v_j⁴)`. -/
theorem bchMatrix_exact_fourth_moment {F κ : Type*} [Field F] [Fintype F] [CharP F 2]
    [Fintype κ] [DecidableEq κ]
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F) (v : κ → ℝ) :
    ∑ p : F × F, ((bchMatrix φ cols).mulVec v p) ^ 4 =
      ((Fintype.card F : ℝ) ^ 2) * (3 * (normSq v) ^ 2 - 2 * fourthPowSum v) := by
  have h := fourWise_sign_matrix_fourth_moment_eq (bchMatrix φ cols)
    (bchMatrix_sign φ cols) (bchMatrix_two_wise φ hφ cols) (bchMatrix_four_wise φ hφ cols) v
  simpa [Fintype.card_prod, sq] using h

/-- **End-to-End BCH Erasure Resilience Floor (`C = 3`):**
Deleting ANY subset `S ⊆ F × F` with `|S| ≤ c Q²` preserves
`∑_{p ∈ Sᶜ} (A v)_p² ≥ (1 - √(3 c)) Q² ‖v‖₂²`. -/
theorem bchMatrix_erasure_quadForm_ge {F κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype κ] [DecidableEq κ]
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F)
    (c : ℝ) (hc : 0 ≤ c) (S : Finset (F × F))
    (hS : (S.card : ℝ) ≤ c * (Fintype.card F : ℝ) ^ 2) (v : κ → ℝ) :
    (1 - Real.sqrt (3 * c)) * (Fintype.card F : ℝ) ^ 2 * normSq v ≤
      subsetQuadForm (bchMatrix φ cols) Sᶜ v := by
  have hcard : (Fintype.card (F × F) : ℝ) = (Fintype.card F : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have h2 : quadForm (bchMatrix φ cols) v = (Fintype.card (F × F) : ℝ) * normSq v := by
    rw [hcard]; exact quadForm_eq_of_transpose_mul_self _ _ (bchMatrix_transpose_mul_self φ hφ cols) v
  have h4 : ∑ p : F × F, ((bchMatrix φ cols).mulVec v p) ^ 4 ≤
      3 * (Fintype.card (F × F) : ℝ) * (normSq v) ^ 2 :=
    fourWise_sign_matrix_fourth_moment_le (bchMatrix φ cols)
      (bchMatrix_sign φ cols) (bchMatrix_two_wise φ hφ cols) (bchMatrix_four_wise φ hφ cols) v
  have hfloor := erasure_complement_quadForm_ge (bchMatrix φ cols) 3 c (by norm_num) hc v h2 h4 S
    (by rw [hcard]; exact hS)
  rwa [hcard] at hfloor

/-- **End-to-End BCH Full Column Rank under `< 1/3` Row Erasure:**
Whenever `3 c < 1`, deleting ANY `≤ c Q²` rows of `bchMatrix φ cols` leaves an injective matrix. -/
theorem bchMatrix_erasure_injective {F κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype κ] [DecidableEq κ]
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F)
    (c : ℝ) (hc : 0 ≤ c) (hc3 : 3 * c < 1) (S : Finset (F × F))
    (hS : (S.card : ℝ) ≤ c * (Fintype.card F : ℝ) ^ 2)
    {v : κ → ℝ} (hzero : ∀ p ∈ Sᶜ, (bchMatrix φ cols).mulVec v p = 0) :
    v = 0 := by
  have hcard : (Fintype.card (F × F) : ℝ) = (Fintype.card F : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  exact erasure_complement_injective (bchMatrix φ cols) 3 c (by norm_num) hc hc3
    (fun w => by
      rw [hcard]; exact quadForm_eq_of_transpose_mul_self _ _ (bchMatrix_transpose_mul_self φ hφ cols) w)
    (fun w => fourWise_sign_matrix_fourth_moment_le (bchMatrix φ cols)
      (bchMatrix_sign φ cols) (bchMatrix_two_wise φ hφ cols) (bchMatrix_four_wise φ hφ cols) w)
    S (by rw [hcard]; exact hS) hzero

/-- `k`-fold row replication of `bchMatrix`, achieving arbitrary row count `n = k * Q²`. -/
def bchMatrixRep {F κ : Type*} [Field F] (k : ℕ) (φ : F →+ ZMod 2) (cols : κ ↪ F) :
    Matrix (Fin k × (F × F)) κ ℝ :=
  fun p j => bchMatrix φ cols p.2 j

lemma bchMatrixRep_two_wise {F κ : Type*} [Field F] [Fintype F] [CharP F 2] (k : ℕ)
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F) (j₁ j₂ : κ) (hne : j₁ ≠ j₂) :
    ∑ p : Fin k × (F × F), bchMatrixRep k φ cols p j₁ * bchMatrixRep k φ cols p j₂ = 0 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun _ _ => bchMatrix_two_wise φ hφ cols j₁ j₂ hne

lemma bchMatrixRep_four_wise {F κ : Type*} [Field F] [Fintype F] [CharP F 2] (k : ℕ)
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F) (j₁ j₂ j₃ j₄ : κ)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h14 : j₁ ≠ j₄)
    (h23 : j₂ ≠ j₃) (h24 : j₂ ≠ j₄) (h34 : j₃ ≠ j₄) :
    ∑ p : Fin k × (F × F),
      bchMatrixRep k φ cols p j₁ * bchMatrixRep k φ cols p j₂ *
      bchMatrixRep k φ cols p j₃ * bchMatrixRep k φ cols p j₄ = 0 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun _ _ =>
    bchMatrix_four_wise φ hφ cols j₁ j₂ j₃ j₄ h12 h13 h14 h23 h24 h34

theorem bchMatrixRep_transpose_mul_self {F κ : Type*} [Field F] [Fintype F] [CharP F 2]
    [Fintype κ] [DecidableEq κ] (k : ℕ)
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F) :
    (bchMatrixRep k φ cols)ᵀ * bchMatrixRep k φ cols =
      ((k : ℝ) * (Fintype.card F : ℝ) ^ 2) • (1 : Matrix κ κ ℝ) := by
  have h := fourWise_sign_matrix_transpose_mul_self (bchMatrixRep k φ cols)
    (fun p j => bchMatrix_sign φ cols p.2 j) (bchMatrixRep_two_wise k φ hφ cols)
  simpa [Fintype.card_prod, sq, mul_assoc] using h

theorem bchMatrixRep_fourth_moment_le {F κ : Type*} [Field F] [Fintype F] [CharP F 2]
    [Fintype κ] [DecidableEq κ] (k : ℕ)
    (φ : F →+ ZMod 2) (hφ : ∃ z : F, φ z ≠ 0) (cols : κ ↪ F) (v : κ → ℝ) :
    ∑ p : Fin k × (F × F), ((bchMatrixRep k φ cols).mulVec v p) ^ 4 ≤
      3 * ((k : ℝ) * (Fintype.card F : ℝ) ^ 2) * (normSq v) ^ 2 := by
  have h := fourWise_sign_matrix_fourth_moment_le (bchMatrixRep k φ cols)
    (fun p j => bchMatrix_sign φ cols p.2 j)
    (bchMatrixRep_two_wise k φ hφ cols) (bchMatrixRep_four_wise k φ hφ cols) v
  simpa [Fintype.card_prod, sq, mul_assoc] using h

/-- Every characteristic-2 field admits a nontrivial additive homomorphism `φ : F →+ ZMod 2`. -/
theorem exists_nontrivial_addHom_zmod2 (F : Type*) [Field F] [CharP F 2] :
    ∃ φ : F →+ ZMod 2, ∃ z : F, φ z ≠ 0 := by
  letI : Algebra (ZMod 2) F := ZMod.algebra F 2
  let b := Module.Basis.ofVectorSpace (ZMod 2) F
  have hne : b.repr (1 : F) ≠ 0 := fun h0 => one_ne_zero (b.repr.map_eq_zero_iff.mp h0)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨(b.coord i).toAddMonoidHom, 1, by simpa using hi⟩

/-- **Unconditional `GaloisField 2 m` Existence Witness (Paper 5 `Lem 5.2`):**
For EVERY `m ≥ 1`, `d ≤ 2^m`, and `k ≥ 1`, there exists an explicit `{-1, +1}` matrix of size
`(k * 4^m) × d` satisfying `Aᵀ A = (k * 4^m) • 1` and exact 4th moment
`∑_i (A v)_i^4 = n (3 ‖v‖₂⁴ - 2 ∑_j v_j⁴) ≤ 3 n ‖v‖₂⁴`. -/
theorem exists_bch_erasure_firewall_galoisField (m : ℕ) [NeZero m] (d : ℕ) (hd : d ≤ 2 ^ m)
    (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Matrix ι (Fin d) ℝ),
      Fintype.card ι = k * (2 ^ m) ^ 2 ∧
      (∀ i j, (A i j) ^ 2 = 1) ∧
      Aᵀ * A = (Fintype.card ι : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (∀ v : Fin d → ℝ,
        ∑ i : ι, (A.mulVec v i) ^ 4 =
          (Fintype.card ι : ℝ) * (3 * (normSq v) ^ 2 - 2 * fourthPowSum v)) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  have hcardF : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m (NeZero.ne m)
  obtain ⟨φ, hφ⟩ := exists_nontrivial_addHom_zmod2 (GaloisField 2 m)
  have hle : Fintype.card (Fin d) ≤ Fintype.card (GaloisField 2 m) := by simp [hcardF, hd]
  obtain ⟨cols⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨Fin k × (GaloisField 2 m × GaloisField 2 m), inferInstance, inferInstance,
    bchMatrixRep k φ cols, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.card_prod, hcardF, sq]
  · intro p j; exact bchMatrix_sign φ cols p.2 j
  · have hgram := bchMatrixRep_transpose_mul_self k φ hφ cols
    simpa [Fintype.card_prod, sq, mul_assoc] using hgram
  · intro v
    exact fourWise_sign_matrix_fourth_moment_eq (bchMatrixRep k φ cols)
      (fun p j => bchMatrix_sign φ cols p.2 j)
      (bchMatrixRep_two_wise k φ hφ cols) (bchMatrixRep_four_wise k φ hφ cols) v

end ConstructiveBCHMatrix

end FormalMathematics.Superposition.BCHHypercontractiveErasureResilience
