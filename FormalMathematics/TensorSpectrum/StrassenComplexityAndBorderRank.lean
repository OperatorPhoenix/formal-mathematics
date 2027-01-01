import Mathlib
import FormalMathematics.TensorSpectrum.EuclideanAsymptoticSpectrum

/-!
# Strassen Semiring Complexity, Border-Rank Orbit Gap & Sub-Cubic Matrix Multiplication

Machine-checked, `0 sorry` formalization extending
`FormalMathematics.TensorSpectrum.EuclideanAsymptoticSpectrum` from finite-dimensional site geometry into
Strassen's 3-tensor algebraic complexity semiring, asymptotic spectrum lower-bound duality,
orbit-closure border-rank separation, and sub-cubic matrix multiplication (`[Classical.choice,
Quot.sound, propext]` only):

1. **Strassen 3-Tensor Semiring Operations (`directSum3`, `kronecker3`, `tensorPow3`):**
   - `applyLocal3_diagTensor3`: collapses triple sums against `diagTensor3 r` to a single rank-`r` sum.
   - Exact diagonal identities `directSum3_diagTensor3` (`Δ_3(r) ⊕ Δ_3(s) = Δ_3(r + s)`) and
     `kronecker3_diagTensor3` (`Δ_3(r) boxtimes Δ_3(s) = Δ_3(r * s)`).
   - `localRestrict3_directSum3`, `localRestrict3_kronecker3`, rank subadditivity
     (`directSum3_rank_subadditive`), rank submultiplicativity
     (`kronecker3_rank_submultiplicative`), and iterated Kronecker power bounds (`tensorPow3_rank_pow`).
2. **Concrete Strassen Spectral Points & Flattening Rank Lower Bounds:**
   - `StrassenSpectralPoint` interface (`mono`, `map_directSum`, `map_kronecker`, `map_diag`) and
     universal asymptotic rank lower-bound duality (`pow_le_of_tensorPow_rank`,
     `le_rpow_of_tensorPow_rank`).
   - Mode-1 flattening `flattening1`, exact factorization `flattening1_factor_of_diag_restrict`,
     and surjective submatrix rank floor `rank_lower_bound_of_flattening1_rightInv`.
3. **The `W`-Tensor (`wTensor3`): Exact Rank `3` vs. Border Rank `2` Orbit-Closure Separation:**
   - `wTensor3_rank_le_three`: `LocalRestrict3 wTensor3 (diagTensor3 3)`.
   - `wTensor3_not_rank_two`: `¬ LocalRestrict3 wTensor3 (diagTensor3 2)` (exact polynomial slice
     obstruction proving single-copy tensor rank is strictly `3`).
   - `wBorderApprox` & `wTensor3_border_rank2_degeneration`: explicit `ε ≠ 0` rank-2 family
     converging entrywise to `wTensor3` as `ε → 0`, proving tensor-rank orbits are not closed in
     the Euclidean topology (`borderRank = 2 < 3 = rank`, the foundational phenomenon behind
     Geometric Complexity Theory orbit closures).
4. **`2 × 2` Matrix Multiplication Tensor (`matMulTensor2`) & Strassen's Rank-7 Theorem:**
   - `matMulTensor2_computes_mul`: exact bilinear contraction reproducing `2 × 2` matrix product.
   - `matMulTensor2_rank_ge_four` & `matMulTensor2_not_rank_three`: flattening identity-submatrix
     lower bound `4 ≤ r` for every `LocalRestrict3 matMulTensor2 (diagTensor3 r)`.
   - `strassen_matMul2_rank_le_seven`: explicit 7-product Strassen (1969) decomposition
     `LocalRestrict3 matMulTensor2 (diagTensor3 7)`.
   - `strassen_subcubic_power_law`: all-scales Kronecker power bound
     `LocalRestrict3 (tensorPow3 matMulTensor2 k) (diagTensor3 (7 ^ k))` with strict sub-cubic
     separation `7 ^ k < 8 ^ k` (`ω ≤ log₂ 7 < 3`).

Literature: Strassen (*Numer. Math.* 1969; *J. Reine Angew. Math.* 1987, 1988); Bini, Capovani,
Romaldi & Lotti (*Inform. Process. Lett.* 1979, border rank); Landsberg (*Tensors: Geometry and
Applications*, AMS 2012).
-/

set_option autoImplicit false

namespace FormalMathematics.TensorSpectrum.StrassenComplexityAndBorderRank

open scoped BigOperators Matrix
open Finset Filter Topology
open FormalMathematics.TensorSpectrum.EuclideanAsymptoticSpectrum

/-! ## Section 1: Strassen 3-Tensor Semiring (`directSum3`, `kronecker3`, `tensorPow3`) -/

section TensorSemiring

/-- Evaluating `applyLocal3 A B C` on the rank-`r` unit diagonal tensor `diagTensor3 r` collapses
the triple sum to the single rank-`r` CP sum `∑ i : Fin r, A a i * B b i * C c i`. -/
theorem applyLocal3_diagTensor3 {m₁ m₂ m₃ r : ℕ}
    (A : Matrix (Fin m₁) (Fin r) ℝ) (B : Matrix (Fin m₂) (Fin r) ℝ)
    (C : Matrix (Fin m₃) (Fin r) ℝ) (a : Fin m₁) (b : Fin m₂) (c : Fin m₃) :
    applyLocal3 A B C (diagTensor3 r) a b c = ∑ i : Fin r, A a i * B b i * C c i := by
  unfold applyLocal3 diagTensor3
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj :
      (∑ j : Fin r, ∑ k : Fin r, A a i * B b j * C c k * (if i = j ∧ j = k then 1 else 0)) =
      ∑ j : Fin r, if i = j then A a i * B b j * C c j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have hk : (∑ k : Fin r, A a i * B b i * C c k * (if i = i ∧ i = k then 1 else 0)) =
          ∑ k : Fin r, if i = k then A a i * B b i * C c k else 0 :=
        Finset.sum_congr rfl fun k _ => by by_cases hik : i = k <;> simp [hik]
      rw [hk, Finset.sum_ite_eq]
      simp
    · simp [hij]
  rw [hj, Finset.sum_ite_eq]
  simp

/-- Direct sum `X ⊕ Y` of 3-mode real tensors along `finSumFinEquiv`. -/
noncomputable def directSum3 {d₁ d₂ d₃ m₁ m₂ m₃ : ℕ}
    (X : Tensor3 d₁ d₂ d₃) (Y : Tensor3 m₁ m₂ m₃) :
    Tensor3 (d₁ + m₁) (d₂ + m₂) (d₃ + m₃) :=
  fun a b c =>
    match finSumFinEquiv.symm a, finSumFinEquiv.symm b, finSumFinEquiv.symm c with
    | Sum.inl i₁, Sum.inl j₁, Sum.inl k₁ => X i₁ j₁ k₁
    | Sum.inr i₂, Sum.inr j₂, Sum.inr k₂ => Y i₂ j₂ k₂
    | _, _, _ => 0

/-- Kronecker (tensor) product `X boxtimes Y` of 3-mode real tensors along `finProdFinEquiv`. -/
def kronecker3 {d₁ d₂ d₃ m₁ m₂ m₃ : ℕ}
    (X : Tensor3 d₁ d₂ d₃) (Y : Tensor3 m₁ m₂ m₃) :
    Tensor3 (d₁ * m₁) (d₂ * m₂) (d₃ * m₃) :=
  fun a b c =>
    let a' := finProdFinEquiv.symm a
    let b' := finProdFinEquiv.symm b
    let c' := finProdFinEquiv.symm c
    X a'.1 b'.1 c'.1 * Y a'.2 b'.2 c'.2

/-- Iterated Kronecker power `T^{boxtimes k}` (`k = 0` gives the unit tensor `diagTensor3 1`). -/
def tensorPow3 {d₁ d₂ d₃ : ℕ} (T : Tensor3 d₁ d₂ d₃) :
    (k : ℕ) → Tensor3 (d₁ ^ k) (d₂ ^ k) (d₃ ^ k)
  | 0 => diagTensor3 1
  | k + 1 => kronecker3 (tensorPow3 T k) T

/-- **Exact Diagonal Direct-Sum Law:** `Δ_3(r) ⊕ Δ_3(s) = Δ_3(r + s)` identically. -/
theorem directSum3_diagTensor3 (r s : ℕ) :
    directSum3 (diagTensor3 r) (diagTensor3 s) = diagTensor3 (r + s) := by
  funext a b c
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  simp only [directSum3, diagTensor3, finSumFinEquiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq]
  rcases a with i₁ | i₂ <;> rcases b with j₁ | j₂ <;> rcases c with k₁ | k₂ <;> simp

/-- **Exact Diagonal Kronecker Law:** `Δ_3(r) boxtimes Δ_3(s) = Δ_3(r * s)` identically. -/
theorem kronecker3_diagTensor3 (r s : ℕ) :
    kronecker3 (diagTensor3 r) (diagTensor3 s) = diagTensor3 (r * s) := by
  funext a b c
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [kronecker3, diagTensor3, finProdFinEquiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : a₁ = b₁
  · subst h1
    by_cases h2 : a₁ = c₁
    · subst h2
      by_cases h3 : a₂ = b₂
      · subst h3
        by_cases h4 : a₂ = c₂ <;> simp [h4]
      · simp [h3]
    · simp [h2]
  · simp [h1]

/-- Block-diagonal matrix `A₁ ⊕ A₂` indexed via `finSumFinEquiv`. -/
noncomputable def blockSumMat {m₁ d₁ m₂ d₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin d₁) ℝ) (A₂ : Matrix (Fin m₂) (Fin d₂) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin (d₁ + d₂)) ℝ :=
  Matrix.of fun u v =>
    match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
    | Sum.inl i, Sum.inl j => A₁ i j
    | Sum.inr i, Sum.inr j => A₂ i j
    | _, _ => 0

/-- Kronecker matrix `A₁ ⊗ A₂` indexed via `finProdFinEquiv`. -/
def kronMat {m₁ d₁ m₂ d₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin d₁) ℝ) (A₂ : Matrix (Fin m₂) (Fin d₂) ℝ) :
    Matrix (Fin (m₁ * m₂)) (Fin (d₁ * d₂)) ℝ :=
  Matrix.of fun u v =>
    A₁ (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1 *
      A₂ (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm v).2

/-- Compatibility of `applyLocal3` with `directSum3` under `blockSumMat`. -/
theorem applyLocal3_directSum3 {d₁ d₂ d₃ m₁ m₂ m₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (A₁ : Matrix (Fin p₁) (Fin d₁) ℝ) (B₁ : Matrix (Fin p₂) (Fin d₂) ℝ)
    (C₁ : Matrix (Fin p₃) (Fin d₃) ℝ)
    (A₂ : Matrix (Fin q₁) (Fin m₁) ℝ) (B₂ : Matrix (Fin q₂) (Fin m₂) ℝ)
    (C₂ : Matrix (Fin q₃) (Fin m₃) ℝ)
    (X : Tensor3 d₁ d₂ d₃) (Y : Tensor3 m₁ m₂ m₃) :
    applyLocal3 (blockSumMat A₁ A₂) (blockSumMat B₁ B₂) (blockSumMat C₁ C₂) (directSum3 X Y) =
      directSum3 (applyLocal3 A₁ B₁ C₁ X) (applyLocal3 A₂ B₂ C₂ Y) := by
  funext a b c
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  unfold applyLocal3
  have hsum :
      (∑ i : Fin (d₁ + m₁), ∑ j : Fin (d₂ + m₂), ∑ k : Fin (d₃ + m₃),
        blockSumMat A₁ A₂ (finSumFinEquiv a) i * blockSumMat B₁ B₂ (finSumFinEquiv b) j *
          blockSumMat C₁ C₂ (finSumFinEquiv c) k * directSum3 X Y i j k) =
      ∑ i : Fin d₁ ⊕ Fin m₁, ∑ j : Fin d₂ ⊕ Fin m₂, ∑ k : Fin d₃ ⊕ Fin m₃,
        blockSumMat A₁ A₂ (finSumFinEquiv a) (finSumFinEquiv i) *
          blockSumMat B₁ B₂ (finSumFinEquiv b) (finSumFinEquiv j) *
          blockSumMat C₁ C₂ (finSumFinEquiv c) (finSumFinEquiv k) *
          directSum3 X Y (finSumFinEquiv i) (finSumFinEquiv j) (finSumFinEquiv k) := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
  rw [hsum]
  rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;> rcases c with c₁ | c₂ <;>
    simp [Fintype.sum_sum_type, blockSumMat, directSum3, finSumFinEquiv.symm_apply_apply]

/-- Compatibility of `LocalRestrict3` with `directSum3`. -/
theorem localRestrict3_directSum3 {d₁ d₂ d₃ m₁ m₂ m₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    {X₁ : Tensor3 p₁ p₂ p₃} {Y₁ : Tensor3 d₁ d₂ d₃}
    {X₂ : Tensor3 q₁ q₂ q₃} {Y₂ : Tensor3 m₁ m₂ m₃}
    (h1 : LocalRestrict3 X₁ Y₁) (h2 : LocalRestrict3 X₂ Y₂) :
    LocalRestrict3 (directSum3 X₁ X₂) (directSum3 Y₁ Y₂) := by
  rcases h1 with ⟨A₁, B₁, C₁, rfl⟩
  rcases h2 with ⟨A₂, B₂, C₂, rfl⟩
  exact ⟨blockSumMat A₁ A₂, blockSumMat B₁ B₂, blockSumMat C₁ C₂,
    (applyLocal3_directSum3 A₁ B₁ C₁ A₂ B₂ C₂ Y₁ Y₂).symm⟩

/-- **3-Tensor Rank Subadditivity (`rank(X ⊕ Y) ≤ rank(X) + rank(Y)`):** -/
theorem directSum3_rank_subadditive {d₁ d₂ d₃ m₁ m₂ m₃ r s : ℕ}
    (X : Tensor3 d₁ d₂ d₃) (Y : Tensor3 m₁ m₂ m₃)
    (hX : LocalRestrict3 X (diagTensor3 r)) (hY : LocalRestrict3 Y (diagTensor3 s)) :
    LocalRestrict3 (directSum3 X Y) (diagTensor3 (r + s)) := by
  rw [← directSum3_diagTensor3]
  exact localRestrict3_directSum3 hX hY

/-- Compatibility of `applyLocal3` with `kronecker3` under `kronMat`. -/
theorem applyLocal3_kronecker3 {d₁ d₂ d₃ m₁ m₂ m₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (A₁ : Matrix (Fin p₁) (Fin d₁) ℝ) (B₁ : Matrix (Fin p₂) (Fin d₂) ℝ)
    (C₁ : Matrix (Fin p₃) (Fin d₃) ℝ)
    (A₂ : Matrix (Fin q₁) (Fin m₁) ℝ) (B₂ : Matrix (Fin q₂) (Fin m₂) ℝ)
    (C₂ : Matrix (Fin q₃) (Fin m₃) ℝ)
    (X : Tensor3 d₁ d₂ d₃) (Y : Tensor3 m₁ m₂ m₃) :
    applyLocal3 (kronMat A₁ A₂) (kronMat B₁ B₂) (kronMat C₁ C₂) (kronecker3 X Y) =
      kronecker3 (applyLocal3 A₁ B₁ C₁ X) (applyLocal3 A₂ B₂ C₂ Y) := by
  funext a b c
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective c
  unfold applyLocal3 kronecker3 kronMat
  simp only [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  have hstep :
      (∑ i : Fin d₁ × Fin m₁, ∑ j : Fin (d₂ * m₂), ∑ k : Fin (d₃ * m₃),
        (A₁ a₁ (finProdFinEquiv.symm (finProdFinEquiv i)).1 *
            A₂ a₂ (finProdFinEquiv.symm (finProdFinEquiv i)).2) *
          (B₁ b₁ (finProdFinEquiv.symm j).1 * B₂ b₂ (finProdFinEquiv.symm j).2) *
          (C₁ c₁ (finProdFinEquiv.symm k).1 * C₂ c₂ (finProdFinEquiv.symm k).2) *
          (X (finProdFinEquiv.symm (finProdFinEquiv i)).1 (finProdFinEquiv.symm j).1
              (finProdFinEquiv.symm k).1 *
            Y (finProdFinEquiv.symm (finProdFinEquiv i)).2 (finProdFinEquiv.symm j).2
              (finProdFinEquiv.symm k).2)) =
      ∑ i : Fin d₁ × Fin m₁, ∑ j : Fin d₂ × Fin m₂, ∑ k : Fin d₃ × Fin m₃,
        (A₁ a₁ i.1 * A₂ a₂ i.2) * (B₁ b₁ j.1 * B₂ b₂ j.2) * (C₁ c₁ k.1 * C₂ c₂ k.2) *
          (X i.1 j.1 k.1 * Y i.2 j.2 k.2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [finProdFinEquiv.symm_apply_apply]
  rw [hstep]
  simp only [Fintype.sum_prod_type]
  trans (∑ i₁ : Fin d₁, ∑ i₂ : Fin m₁, ∑ j₁ : Fin d₂, ∑ k₁ : Fin d₃, ∑ j₂ : Fin m₂, ∑ k₂ : Fin m₃,
      (A₁ a₁ i₁ * B₁ b₁ j₁ * C₁ c₁ k₁ * X i₁ j₁ k₁) *
        (A₂ a₂ i₂ * B₂ b₂ j₂ * C₂ c₂ k₂ * Y i₂ j₂ k₂))
  · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun j₂ _ =>
      Finset.sum_congr rfl fun k₂ _ => by ring
  · trans (∑ i₁ : Fin d₁, ∑ j₁ : Fin d₂, ∑ k₁ : Fin d₃,
        (A₁ a₁ i₁ * B₁ b₁ j₁ * C₁ c₁ k₁ * X i₁ j₁ k₁) *
          (∑ i₂ : Fin m₁, ∑ j₂ : Fin m₂, ∑ k₂ : Fin m₃,
            A₂ a₂ i₂ * B₂ b₂ j₂ * C₂ c₂ k₂ * Y i₂ j₂ k₂))
    · refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      simp only [Finset.mul_sum]
    · simp only [← Finset.sum_mul]

/-- Compatibility of `LocalRestrict3` with `kronecker3`. -/
theorem localRestrict3_kronecker3 {d₁ d₂ d₃ m₁ m₂ m₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    {X₁ : Tensor3 p₁ p₂ p₃} {Y₁ : Tensor3 d₁ d₂ d₃}
    {X₂ : Tensor3 q₁ q₂ q₃} {Y₂ : Tensor3 m₁ m₂ m₃}
    (h1 : LocalRestrict3 X₁ Y₁) (h2 : LocalRestrict3 X₂ Y₂) :
    LocalRestrict3 (kronecker3 X₁ X₂) (kronecker3 Y₁ Y₂) := by
  rcases h1 with ⟨A₁, B₁, C₁, rfl⟩
  rcases h2 with ⟨A₂, B₂, C₂, rfl⟩
  exact ⟨kronMat A₁ A₂, kronMat B₁ B₂, kronMat C₁ C₂,
    (applyLocal3_kronecker3 A₁ B₁ C₁ A₂ B₂ C₂ Y₁ Y₂).symm⟩

/-- **3-Tensor Rank Submultiplicativity (`ST1`: `rank(X boxtimes Y) ≤ rank(X) * rank(Y)`):** -/
theorem kronecker3_rank_submultiplicative {d₁ d₂ d₃ m₁ m₂ m₃ r s : ℕ}
    (X : Tensor3 d₁ d₂ d₃) (Y : Tensor3 m₁ m₂ m₃)
    (hX : LocalRestrict3 X (diagTensor3 r)) (hY : LocalRestrict3 Y (diagTensor3 s)) :
    LocalRestrict3 (kronecker3 X Y) (diagTensor3 (r * s)) := by
  rw [← kronecker3_diagTensor3]
  exact localRestrict3_kronecker3 hX hY

/-- **Iterated Kronecker Power Rank Bound:** `rank(T) ≤ r → rank(T^{boxtimes k}) ≤ r^k`. -/
theorem tensorPow3_rank_pow {d₁ d₂ d₃ r : ℕ} (T : Tensor3 d₁ d₂ d₃)
    (hT : LocalRestrict3 T (diagTensor3 r)) :
    ∀ k : ℕ, LocalRestrict3 (tensorPow3 T k) (diagTensor3 (r ^ k))
  | 0 => localRestrict3_refl (diagTensor3 1)
  | k + 1 => kronecker3_rank_submultiplicative (tensorPow3 T k) T
      (tensorPow3_rank_pow T hT k) hT

end TensorSemiring

/-! ## Section 2: Concrete Strassen Spectral Points & Flattening Rank Lower Bounds -/

section StrassenSpectrumAndFlattenings

/-- Concrete point of Strassen's asymptotic spectrum of 3-tensors: a `LocalRestrict3`-monotone
semiring homomorphism into `ℝ≥0` normalized on diagonal unit tensors `Δ_3(r)`. -/
structure StrassenSpectralPoint where
  eval : ∀ {d₁ d₂ d₃ : ℕ}, Tensor3 d₁ d₂ d₃ → ℝ
  nonneg : ∀ {d₁ d₂ d₃ : ℕ} (T : Tensor3 d₁ d₂ d₃), 0 ≤ eval T
  mono : ∀ {d₁ d₂ d₃ m₁ m₂ m₃ : ℕ} {X : Tensor3 m₁ m₂ m₃} {Y : Tensor3 d₁ d₂ d₃},
    LocalRestrict3 X Y → eval X ≤ eval Y
  map_directSum : ∀ {d₁ d₂ d₃ m₁ m₂ m₃ : ℕ} (X : Tensor3 d₁ d₂ d₃) (Y : Tensor3 m₁ m₂ m₃),
    eval (directSum3 X Y) = eval X + eval Y
  map_kronecker : ∀ {d₁ d₂ d₃ m₁ m₂ m₃ : ℕ} (X : Tensor3 d₁ d₂ d₃) (Y : Tensor3 m₁ m₂ m₃),
    eval (kronecker3 X Y) = eval X * eval Y
  map_diag : ∀ r : ℕ, eval (diagTensor3 r) = (r : ℝ)

theorem StrassenSpectralPoint.map_tensorPow3 (φ : StrassenSpectralPoint)
    {d₁ d₂ d₃ : ℕ} (T : Tensor3 d₁ d₂ d₃) :
    ∀ k : ℕ, φ.eval (tensorPow3 T k) = (φ.eval T) ^ k
  | 0 => by
      change φ.eval (diagTensor3 1) = (φ.eval T) ^ 0
      rw [pow_zero, φ.map_diag 1]
      norm_num
  | k + 1 => by
      change φ.eval (kronecker3 (tensorPow3 T k) T) = (φ.eval T) ^ (k + 1)
      rw [φ.map_kronecker, φ.map_tensorPow3 T k, pow_succ]

/-- Every Strassen spectral point lower-bounds exact 3-tensor rank. -/
theorem StrassenSpectralPoint.le_of_rank (φ : StrassenSpectralPoint)
    {d₁ d₂ d₃ r : ℕ} {T : Tensor3 d₁ d₂ d₃}
    (h : LocalRestrict3 T (diagTensor3 r)) :
    φ.eval T ≤ (r : ℝ) :=
  (φ.mono h).trans_eq (φ.map_diag r)

/-- **Strassen Asymptotic Power Lower-Bound Duality:** if `T^{boxtimes k} ≤ Δ_3(R)`, then
`φ(T)^k ≤ R` for EVERY point `φ` of the asymptotic spectrum. -/
theorem StrassenSpectralPoint.pow_le_of_tensorPow_rank (φ : StrassenSpectralPoint)
    {d₁ d₂ d₃ k R : ℕ} {T : Tensor3 d₁ d₂ d₃}
    (h : LocalRestrict3 (tensorPow3 T k) (diagTensor3 R)) :
    (φ.eval T) ^ k ≤ (R : ℝ) := by
  rw [← φ.map_tensorPow3 T k]
  exact φ.le_of_rank h

/-- Root-extracted form: for `k ≥ 1`, `T^{boxtimes k} ≤ Δ_3(R)` implies `φ(T) ≤ R^(1 / k)`. -/
theorem StrassenSpectralPoint.le_rpow_of_tensorPow_rank (φ : StrassenSpectralPoint)
    {d₁ d₂ d₃ k R : ℕ} (hk : 1 ≤ k) {T : Tensor3 d₁ d₂ d₃}
    (h : LocalRestrict3 (tensorPow3 T k) (diagTensor3 R)) :
    φ.eval T ≤ (R : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow := φ.pow_le_of_tensorPow_rank h
  have hnn : 0 ≤ φ.eval T := φ.nonneg T
  have hrpow : ((φ.eval T) ^ k) ^ ((1 : ℝ) / (k : ℝ)) ≤ (R : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hnn k) hpow (by positivity)
  rwa [← Real.rpow_natCast (φ.eval T) k, ← Real.rpow_mul hnn,
    mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one] at hrpow

/-- Mode-1 matricization `T_{(1)} : ℝ^{d₁ × (d₂ × d₃)}`. -/
def flattening1 {d₁ d₂ d₃ : ℕ} (T : Tensor3 d₁ d₂ d₃) :
    Matrix (Fin d₁) (Fin d₂ × Fin d₃) ℝ :=
  Matrix.of fun a bc => T a bc.1 bc.2

/-- Exact rank-`r` matrix factorization of `flattening1 T` whenever `LocalRestrict3 T (diagTensor3 r)`. -/
theorem flattening1_factor_of_diag_restrict {d₁ d₂ d₃ r : ℕ}
    {T : Tensor3 d₁ d₂ d₃} (h : LocalRestrict3 T (diagTensor3 r)) :
    ∃ (A : Matrix (Fin d₁) (Fin r) ℝ) (M : Matrix (Fin r) (Fin d₂ × Fin d₃) ℝ),
      flattening1 T = A * M := by
  rcases h with ⟨A, B, C, rfl⟩
  refine ⟨A, Matrix.of (fun i bc => B bc.1 i * C bc.2 i), ?_⟩
  ext a ⟨b, c⟩
  simp only [flattening1, Matrix.of_apply, Matrix.mul_apply, applyLocal3_diagTensor3]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Surjective Submatrix Rank Floor:** if `flattening1 T` admits a `d₁`-column selection `cols`
forming a right-invertible matrix (`S * R_inv = 1`), then `LocalRestrict3 T (diagTensor3 r)` forces
`d₁ ≤ r`. -/
theorem rank_lower_bound_of_flattening1_rightInv {d₁ d₂ d₃ r : ℕ}
    {T : Tensor3 d₁ d₂ d₃} (cols : Fin d₁ → Fin d₂ × Fin d₃)
    (R_inv : Matrix (Fin d₁) (Fin d₁) ℝ)
    (hinv : (Matrix.of fun a p => flattening1 T a (cols p)) * R_inv = 1)
    (h : LocalRestrict3 T (diagTensor3 r)) :
    d₁ ≤ r := by
  obtain ⟨A, M, hfact⟩ := flattening1_factor_of_diag_restrict h
  let M_sub : Matrix (Fin r) (Fin d₁) ℝ := Matrix.of fun i p => M i (cols p)
  have hsub : (Matrix.of fun a p => flattening1 T a (cols p)) = A * M_sub := by
    ext a p
    have h1 := congrFun (congrFun hfact a) (cols p)
    simpa [M_sub, Matrix.mul_apply] using h1
  rw [hsub, Matrix.mul_assoc] at hinv
  let B : Matrix (Fin r) (Fin d₁) ℝ := M_sub * R_inv
  have hsurj : Function.Surjective (Matrix.mulVecLin A) := by
    intro y
    refine ⟨Matrix.mulVecLin B y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, show A * B = 1 from hinv,
      Matrix.one_mulVec]
  have hle := LinearMap.finrank_range_le (Matrix.mulVecLin A)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hle
  exact hle

end StrassenSpectrumAndFlattenings

/-! ## Section 3: The `W`-Tensor (`wTensor3`) — Exact Rank `3` vs. Border Rank `2` -/

section WTensorBorderRankGap

/-- Canonical 3-qubit `W`-tensor / dual-number multiplication tensor
`W = e₀⊗e₀⊗e₁ + e₀⊗e₁⊗e₀ + e₁⊗e₀⊗e₀ ∈ ℝ^{2 × 2 × 2}`. -/
def wTensor3 : Tensor3 2 2 2 :=
  fun i j k => if i.val + j.val + k.val = 1 then 1 else 0

/-- **Exact Upper Bound (`rank(W) ≤ 3`):** explicit 3-term decomposition of `wTensor3`. -/
theorem wTensor3_rank_le_three : LocalRestrict3 wTensor3 (diagTensor3 3) := by
  refine ⟨!![0, 1, 1; 1, 0, 0], !![1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1], ?_⟩
  funext i j k
  rw [applyLocal3_diagTensor3]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [wTensor3, Fin.sum_univ_three]

/-- **Exact Lower Bound (`ST2`: `rank(W) > 2`, so `rank(W) = 3`):**
`wTensor3` is NOT a local restriction of `diagTensor3 2` over `ℝ`. -/
theorem wTensor3_not_rank_two : ¬ LocalRestrict3 wTensor3 (diagTensor3 2) := by
  rintro ⟨A, B, C, hEq⟩
  have hentry : ∀ i j k : Fin 2,
      wTensor3 i j k = A i 0 * B j 0 * C k 0 + A i 1 * B j 1 * C k 1 := by
    intro i j k
    have h := congrFun (congrFun (congrFun hEq i) j) k
    rw [applyLocal3_diagTensor3, Fin.sum_univ_two] at h
    exact h
  have h000 : A 0 0 * B 0 0 * C 0 0 + A 0 1 * B 0 1 * C 0 1 = 0 := by
    simpa [wTensor3] using (hentry 0 0 0).symm
  have h010 : A 0 0 * B 1 0 * C 0 0 + A 0 1 * B 1 1 * C 0 1 = 1 := by
    simpa [wTensor3] using (hentry 0 1 0).symm
  have h100 : A 1 0 * B 0 0 * C 0 0 + A 1 1 * B 0 1 * C 0 1 = 1 := by
    simpa [wTensor3] using (hentry 1 0 0).symm
  have h110 : A 1 0 * B 1 0 * C 0 0 + A 1 1 * B 1 1 * C 0 1 = 0 := by
    simpa [wTensor3] using (hentry 1 1 0).symm
  have h001 : A 0 0 * B 0 0 * C 1 0 + A 0 1 * B 0 1 * C 1 1 = 1 := by
    simpa [wTensor3] using (hentry 0 0 1).symm
  have h011 : A 0 0 * B 1 0 * C 1 0 + A 0 1 * B 1 1 * C 1 1 = 0 := by
    simpa [wTensor3] using (hentry 0 1 1).symm
  have h101 : A 1 0 * B 0 0 * C 1 0 + A 1 1 * B 0 1 * C 1 1 = 0 := by
    simpa [wTensor3] using (hentry 1 0 1).symm
  have h111 : A 1 0 * B 1 0 * C 1 0 + A 1 1 * B 1 1 * C 1 1 = 0 := by
    simpa [wTensor3] using (hentry 1 1 1).symm
  -- Slice-0 2×2 determinant factorization: det(A) * det(B) * C₀₀ * C₀₁ = -1.
  have hdet0 :
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) * C 0 0 * C 0 1 = -1 := by
    have hid :
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) * C 0 0 * C 0 1 =
        (A 0 0 * B 0 0 * C 0 0 + A 0 1 * B 0 1 * C 0 1) *
          (A 1 0 * B 1 0 * C 0 0 + A 1 1 * B 1 1 * C 0 1) -
        (A 0 0 * B 1 0 * C 0 0 + A 0 1 * B 1 1 * C 0 1) *
          (A 1 0 * B 0 0 * C 0 0 + A 1 1 * B 0 1 * C 0 1) := by ring
    rw [h000, h110, h010, h100] at hid
    linarith
  -- Slice-1 2×2 determinant factorization: det(A) * det(B) * C₁₀ * C₁₁ = 0.
  have hdet1 :
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) * C 1 0 * C 1 1 = 0 := by
    have hid :
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) * C 1 0 * C 1 1 =
        (A 0 0 * B 0 0 * C 1 0 + A 0 1 * B 0 1 * C 1 1) *
          (A 1 0 * B 1 0 * C 1 0 + A 1 1 * B 1 1 * C 1 1) -
        (A 0 0 * B 1 0 * C 1 0 + A 0 1 * B 1 1 * C 1 1) *
          (A 1 0 * B 0 0 * C 1 0 + A 1 1 * B 0 1 * C 1 1) := by ring
    rw [h001, h111, h011, h101] at hid
    linarith
  have hab_ne : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) ≠ 0 := by
    intro hz
    rw [hz] at hdet0
    norm_num at hdet0
  have hc1_zero : C 1 0 * C 1 1 = 0 := by
    have hmul : ((A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0)) *
        (C 1 0 * C 1 1) = 0 := by linear_combination hdet1
    exact (mul_eq_zero.mp hmul).resolve_left hab_ne
  rcases mul_eq_zero.mp hc1_zero with hc10 | hc11
  · -- Case C 1 0 = 0:
    rw [hc10] at h001 h011 h101
    simp only [mul_zero, zero_add] at h001 h011 h101
    have ha01_ne : A 0 1 ≠ 0 := fun h => by rw [h] at h001; norm_num at h001
    have hb01_ne : B 0 1 ≠ 0 := fun h => by rw [h] at h001; norm_num at h001
    have hc11_ne : C 1 1 ≠ 0 := fun h => by rw [h] at h001; norm_num at h001
    have hb11_zero : B 1 1 = 0 := by
      have h : (A 0 1 * C 1 1) * B 1 1 = 0 := by linear_combination h011
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha01_ne hc11_ne)
    have ha11_zero : A 1 1 = 0 := by
      have h : (B 0 1 * C 1 1) * A 1 1 = 0 := by linear_combination h101
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hb01_ne hc11_ne)
    have h010' : A 0 0 * B 1 0 * C 0 0 = 1 := by linear_combination h010 - A 0 1 * C 0 1 * hb11_zero
    have h100' : A 1 0 * B 0 0 * C 0 0 = 1 := by linear_combination h100 - B 0 1 * C 0 1 * ha11_zero
    have h110' : A 1 0 * B 1 0 * C 0 0 = 0 := by linear_combination h110 - B 1 1 * C 0 1 * ha11_zero
    have hcontra : (A 0 0 * B 1 0 * C 0 0) * (A 1 0 * B 0 0 * C 0 0) =
        (A 1 0 * B 1 0 * C 0 0) * (A 0 0 * B 0 0 * C 0 0) := by ring
    rw [h010', h100', h110'] at hcontra
    norm_num at hcontra
  · -- Case C 1 1 = 0:
    rw [hc11] at h001 h011 h101
    simp only [mul_zero, add_zero] at h001 h011 h101
    have ha00_ne : A 0 0 ≠ 0 := fun h => by rw [h] at h001; norm_num at h001
    have hb00_ne : B 0 0 ≠ 0 := fun h => by rw [h] at h001; norm_num at h001
    have hc10_ne : C 1 0 ≠ 0 := fun h => by rw [h] at h001; norm_num at h001
    have hb10_zero : B 1 0 = 0 := by
      have h : (A 0 0 * C 1 0) * B 1 0 = 0 := by linear_combination h011
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha00_ne hc10_ne)
    have ha10_zero : A 1 0 = 0 := by
      have h : (B 0 0 * C 1 0) * A 1 0 = 0 := by linear_combination h101
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hb00_ne hc10_ne)
    have h010' : A 0 1 * B 1 1 * C 0 1 = 1 := by linear_combination h010 - A 0 0 * C 0 0 * hb10_zero
    have h100' : A 1 1 * B 0 1 * C 0 1 = 1 := by linear_combination h100 - B 0 0 * C 0 0 * ha10_zero
    have h110' : A 1 1 * B 1 1 * C 0 1 = 0 := by linear_combination h110 - B 1 0 * C 0 0 * ha10_zero
    have hcontra : (A 0 1 * B 1 1 * C 0 1) * (A 1 1 * B 0 1 * C 0 1) =
        (A 1 1 * B 1 1 * C 0 1) * (A 0 1 * B 0 1 * C 0 1) := by ring
    rw [h010', h100', h110'] at hcontra
    norm_num at hcontra

/-- Explicit rank-2 border-rank approximation to `wTensor3`:
`(1, ε) ⊗ (1, ε) ⊗ (ε⁻¹, 1) + (1, 0) ⊗ (1, 0) ⊗ (-ε⁻¹, 0)`. -/
noncomputable def wBorderApprox (ε : ℝ) : Tensor3 2 2 2 :=
  applyLocal3 !![1, 1; ε, 0] !![1, 1; ε, 0] !![ε⁻¹, -ε⁻¹; 1, 0] (diagTensor3 2)

/-- For EVERY `ε`, `wBorderApprox ε` has exact tensor rank `≤ 2`. -/
theorem wBorderApprox_rank_le_two (ε : ℝ) :
    LocalRestrict3 (wBorderApprox ε) (diagTensor3 2) :=
  ⟨!![1, 1; ε, 0], !![1, 1; ε, 0], !![ε⁻¹, -ε⁻¹; 1, 0], rfl⟩

/-- **Border-Rank `2` vs. Exact-Rank `3` Degeneration Theorem (`ST3`):**
there exists a family `W_eps : ℝ → Tensor3 2 2 2` such that EVERY `ε ≠ 0` satisfies
`LocalRestrict3 (W_eps ε) (diagTensor3 2)` while `W_eps ε → wTensor3` entrywise as `ε → 0, ε ≠ 0`
(even though `¬ LocalRestrict3 wTensor3 (diagTensor3 2)` at the limit `ε = 0`!). -/
theorem wTensor3_border_rank2_degeneration :
    ∃ W_eps : ℝ → Tensor3 2 2 2,
      (∀ ε : ℝ, ε ≠ 0 → LocalRestrict3 (W_eps ε) (diagTensor3 2)) ∧
      (∀ i j k : Fin 2,
        Tendsto (fun ε : ℝ => W_eps ε i j k) (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
          (nhds (wTensor3 i j k))) := by
  refine ⟨wBorderApprox, fun ε _ => wBorderApprox_rank_le_two ε, fun i j k => ?_⟩
  have hlin : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun ε : ℝ => ε * ε) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 0) := by
    simpa using hlin.mul hlin
  fin_cases i <;> fin_cases j <;> fin_cases k
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [wBorderApprox, wTensor3, applyLocal3_diagTensor3, Fin.sum_univ_two]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [wBorderApprox, wTensor3, applyLocal3_diagTensor3, Fin.sum_univ_two]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := hε
    simp [wBorderApprox, wTensor3, applyLocal3_diagTensor3, Fin.sum_univ_two, mul_inv_cancel₀ hne]
  · refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [wBorderApprox, applyLocal3_diagTensor3, Fin.sum_univ_two]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := hε
    simp [wBorderApprox, wTensor3, applyLocal3_diagTensor3, Fin.sum_univ_two, mul_inv_cancel₀ hne]
  · refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [wBorderApprox, applyLocal3_diagTensor3, Fin.sum_univ_two]
  · refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := hε
    simp [wBorderApprox, applyLocal3_diagTensor3, Fin.sum_univ_two, mul_assoc, mul_inv_cancel₀ hne]
  · refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [wBorderApprox, applyLocal3_diagTensor3, Fin.sum_univ_two]

end WTensorBorderRankGap

/-! ## Section 4: `2 × 2` Matrix Multiplication (`matMulTensor2`) & Strassen's Rank-7 Law -/

section StrassenMatrixMultiplication

/-- Row-major `2 × 2` matrix multiplication tensor `⟨2, 2, 2⟩ ∈ ℝ^{4 × 4 × 4}`:
indices `0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)` satisfy `(X * Y)_{i₃, k₃} = ∑_{a,b} T_{a,b,c} X_a Y_b`. -/
def matMulTensor2 : Tensor3 4 4 4 :=
  fun a b c =>
    let i1 := a.val / 2
    let j1 := a.val % 2
    let j2 := b.val / 2
    let k2 := b.val % 2
    let i3 := c.val / 2
    let k3 := c.val % 2
    if i1 = i3 ∧ j1 = j2 ∧ k2 = k3 then 1 else 0

/-- Contracting `matMulTensor2` against row-major `2 × 2` matrices `X, Y` computes `X * Y`. -/
theorem matMulTensor2_computes_mul (X Y : Matrix (Fin 2) (Fin 2) ℝ) (i k : Fin 2) :
    let c : Fin 4 := ⟨2 * i.val + k.val, by omega⟩
    (∑ a : Fin 4, ∑ b : Fin 4,
      matMulTensor2 a b c * X ⟨a.val / 2, by omega⟩ ⟨a.val % 2, by omega⟩ *
        Y ⟨b.val / 2, by omega⟩ ⟨b.val % 2, by omega⟩) =
      (X * Y) i k := by
  intro c
  fin_cases i <;> fin_cases k <;>
    (simp only [c, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, matMulTensor2]; norm_num)

/-- **Flattening Lower Bound (`4 ≤ rank(⟨2, 2, 2⟩)`):**
`flattening1 matMulTensor2` contains the `4 × 4` identity submatrix on columns
`![(0, 0), (2, 0), (0, 2), (2, 2)]`, forcing `4 ≤ r` for every `LocalRestrict3 matMulTensor2 (diagTensor3 r)`. -/
theorem matMulTensor2_rank_ge_four {r : ℕ}
    (h : LocalRestrict3 matMulTensor2 (diagTensor3 r)) :
    4 ≤ r := by
  let cols : Fin 4 → Fin 4 × Fin 4 := ![(0, 0), (2, 0), (0, 2), (2, 2)]
  refine rank_lower_bound_of_flattening1_rightInv cols 1 ?_ h
  rw [Matrix.mul_one]
  ext a p
  fin_cases a <;> fin_cases p <;>
    simp [cols, flattening1, matMulTensor2]

theorem matMulTensor2_not_rank_three :
    ¬ LocalRestrict3 matMulTensor2 (diagTensor3 3) := by
  intro h
  have hge := matMulTensor2_rank_ge_four h
  omega

/-- Strassen left factor `strassenA : ℝ^{4 × 7}` encoding linear combinations of `X`. -/
def strassenA : Matrix (Fin 4) (Fin 7) ℝ :=
  !![1, 0, 1, 0, 1, -1, 0;
     0, 0, 0, 0, 1, 0, 1;
     0, 1, 0, 0, 0, 1, 0;
     1, 1, 0, 1, 0, 0, -1]

/-- Strassen right factor `strassenB : ℝ^{4 × 7}` encoding linear combinations of `Y`. -/
def strassenB : Matrix (Fin 4) (Fin 7) ℝ :=
  !![1, 1, 0, -1, 0, 1, 0;
     0, 0, 1, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 1;
     1, 0, -1, 0, 1, 0, 1]

/-- Strassen readout factor `strassenC : ℝ^{4 × 7}` assembling `C_0, C_1, C_2, C_3`. -/
def strassenC : Matrix (Fin 4) (Fin 7) ℝ :=
  !![1, 0, 0, 1, -1, 0, 1;
     0, 0, 1, 0, 1, 0, 0;
     0, 1, 0, 1, 0, 0, 0;
     1, -1, 1, 0, 0, 1, 0]

/-- **Strassen's Rank-7 Matrix Multiplication Theorem (1969):**
`matMulTensor2` (`⟨2, 2, 2⟩`) is a local restriction of `diagTensor3 7` via `(strassenA, strassenB, strassenC)`. -/
theorem strassen_matMul2_rank_le_seven :
    LocalRestrict3 matMulTensor2 (diagTensor3 7) := by
  refine ⟨strassenA, strassenB, strassenC, ?_⟩
  funext a b c
  rw [applyLocal3_diagTensor3]
  revert a b c
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, matMulTensor2, strassenA, strassenB, strassenC]

/-- Combined `ST4` sandwich (`4 ≤ rank ≤ 7`, strict separation from `3`). -/
theorem strassen_2x2_rank7_and_flattening_lower_bound :
    LocalRestrict3 matMulTensor2 (diagTensor3 7) ∧
      ¬ LocalRestrict3 matMulTensor2 (diagTensor3 3) :=
  ⟨strassen_matMul2_rank_le_seven, matMulTensor2_not_rank_three⟩

/-- **All-Scales Sub-Cubic Matrix Multiplication Power Law (`7^k < 8^k`, `ω ≤ log₂ 7 < 3`):**
for EVERY recursion depth `k ≥ 1`, the `2^k × 2^k` Kronecker power `tensorPow3 matMulTensor2 k`
has rank at most `7^k < 8^k`, and every `StrassenSpectralPoint` obeys `φ(matMulTensor2) ≤ 7`. -/
theorem strassen_subcubic_power_law {k : ℕ} (hk : 1 ≤ k) :
    LocalRestrict3 (tensorPow3 matMulTensor2 k) (diagTensor3 (7 ^ k)) ∧
      7 ^ k < 8 ^ k ∧
      ∀ φ : StrassenSpectralPoint, φ.eval matMulTensor2 ≤ 7 := by
  refine ⟨tensorPow3_rank_pow matMulTensor2 strassen_matMul2_rank_le_seven k,
    Nat.pow_lt_pow_left (by norm_num) (by omega),
    fun φ => φ.le_of_rank strassen_matMul2_rank_le_seven⟩

end StrassenMatrixMultiplication

end FormalMathematics.TensorSpectrum.StrassenComplexityAndBorderRank
