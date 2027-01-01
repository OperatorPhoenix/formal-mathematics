import Mathlib

/-!
# Boolean Sylvester–Hadamard Discrepancy, Monochromatic Cover, Halfspace Margin & Low-Rank Attention Walls

Machine-checked, `0 sorry` formalization (`[Classical.choice, Quot.sound, propext]` only, pure
`NO DATA` / `law` extent) establishing four foundational exponential complexity walls on the
Boolean Inner-Product-Mod-2 / Sylvester–Hadamard sign matrix
`hadamardMat n x y = (-1)^(∑ i : Fin n, (x i).val * (y i).val)` over `BoolCube n := Fin n → Fin 2`:

1. **Exact Character Orthogonality & Quadratic Parseval Identity (`HAD1`):**
   - `hadamardMat_orthogonality`: `(hadamardMat n)ᵀ * hadamardMat n = (2 : ℝ) ^ n • 1` proved via
     coordinate bit-flip character involution (`flipCoord`).
   - `hadamardMat_quad_norm_eq`: `∑ x, (∑ y, H_n(x, y) w(y))² = 2^n ∑ y, w(y)²` for every `w`.
2. **Lindsey's Combinatorial Rectangle Discrepancy Lemma (`HAD2`):**
   - `lindsey_hadamard_rectangle_discrepancy`: for EVERY combinatorial rectangle `S × T ⊆ {0, 1}^n × {0, 1}^n`,
     `(∑_{x ∈ S} ∑_{y ∈ T} H_n(x, y))² ≤ 2^n |S| |T|` (and `|∑_{S × T} H_n| ≤ √(2^n |S| |T|)`).
3. **Exponential Monochromatic Communication / RDT Rectangle Cover Lower Bound (`HAD3`):**
   - `monochromatic_rectangle_area_le`: every `±1`-monochromatic rectangle `S × T` has `|S| * |T| ≤ 2^n`.
   - `monochromatic_rectangle_cover_lower_bound`: ANY cover (not even necessarily disjoint!) of
     `{0, 1}^n × {0, 1}^n` by `m` monochromatic rectangles `S_k × T_k` forces `2 ^ n ≤ m`
     (hence deterministic and monochromatic-cover communication complexity `≥ n` bits).
4. **Forster–Krause Universal Dimension-Free Halfspace Margin Wall (`HAD4`):**
   - `forster_hadamard_margin_ceiling`: for ANY Hilbert/Euclidean dimension `d : ℕ` (`d` arbitrary!)
     and ANY unit-norm embeddings `u, v : {0, 1}^n → ℝ^d` (`∑_j u(x)_j² ≤ 1`, `∑_j v(y)_j² ≤ 1`)
     achieving signed margin `∀ x y, γ ≤ H_n(x, y) ⟨u(x), v(y)⟩` (`γ ≥ 0`), necessarily
     `γ ^ 2 ≤ 1 / 2 ^ n` (`γ ≤ 2^{-n/2}`).
   - `forster_hadamard_margin_tight`: exact attainment `γ ^ 2 = 1 / 2 ^ n` in dimension `d = 2 ^ n`.
5. **Exact Low-Rank Attention `Q Kᵀ` Frobenius Error Floor (`HAD5`):**
   - `hadamard_low_rank_attention_frobenius_floor`: for EVERY head dimension `d_k : ℕ` and EVERY
     pair of query/key matrices `Q, K ∈ ℝ^{2^n × d_k}`,
     `2^n (2^n - d_k) ≤ ∑_{x, y} (H_n(x, y) - (Q Kᵀ)_{x, y})²`, proved directly from finite-
     dimensional orthogonal-complement Bessel's inequality without invoking singular-value
     decomposition.

Literature: Sylvester (1867); Lindsey (1964); Chor & Goldreich (*SIAM J. Comput.* 1988); Kushilevitz
& Nisan (*Communication Complexity*, Cambridge 1997); Forster (*JCSS* 2002, linear-arrangement /
halfspace margin lower bound); Alman & Song (*NeurIPS* 2023, fast attention hardness).
-/

set_option autoImplicit false

namespace FormalMathematics.RDT.BooleanHadamardDiscrepancyAndMarginWalls

open scoped BigOperators Matrix
open Finset Matrix

/-- The `n`-bit Boolean hypercube `{0, 1}^n` of cardinality `2^n`. -/
abbrev BoolCube (n : ℕ) : Type := Fin n → Fin 2

theorem card_boolCube (n : ℕ) : Fintype.card (BoolCube n) = 2 ^ n := by
  simp [BoolCube]

/-- Sylvester–Hadamard / Boolean Inner-Product-Mod-2 matrix `H_n ∈ {±1}^{2^n × 2^n}`:
`H_n(x, y) = (-1)^(∑ i : Fin n, x_i * y_i)`. -/
def hadamardMat (n : ℕ) : Matrix (BoolCube n) (BoolCube n) ℝ :=
  Matrix.of fun x y => (-1 : ℝ) ^ (∑ i : Fin n, (x i).val * (y i).val)

@[simp] theorem hadamardMat_apply (n : ℕ) (x y : BoolCube n) :
    hadamardMat n x y = (-1 : ℝ) ^ (∑ i : Fin n, (x i).val * (y i).val) := rfl

theorem hadamardMat_symm (n : ℕ) (x y : BoolCube n) :
    hadamardMat n x y = hadamardMat n y x := by
  simp only [hadamardMat_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

theorem hadamardMat_transpose (n : ℕ) : (hadamardMat n)ᵀ = hadamardMat n := by
  ext x y
  exact hadamardMat_symm n y x

theorem hadamardMat_entry_sq (n : ℕ) (x y : BoolCube n) :
    (hadamardMat n x y) ^ 2 = 1 := by
  simp only [hadamardMat_apply]
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-! ## Section 1: Character Involution & Exact Hadamard Orthogonality (`HAD1`) -/

section Orthogonality

/-- Bit-flip involution at coordinate `i₀ : Fin n` on `BoolCube n`. -/
def flipCoord {n : ℕ} (i₀ : Fin n) (x : BoolCube n) : BoolCube n :=
  Function.update x i₀ ⟨1 - (x i₀).val, by omega⟩

private lemma flipCoord_involutive {n : ℕ} (i₀ : Fin n) :
    Function.Involutive (flipCoord i₀) := by
  intro x
  funext i
  by_cases hi : i = i₀
  · subst hi
    simp only [flipCoord, Function.update_self]
    ext
    dsimp
    omega
  · simp [flipCoord, hi]

private lemma fin2_ne_val_add_eq_one {a b : Fin 2} (hne : a ≠ b) :
    a.val + b.val = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma hadamard_prod_flip_neg {n : ℕ} {y z : BoolCube n} {i₀ : Fin n}
    (hyz : y i₀ ≠ z i₀) (x : BoolCube n) :
    hadamardMat n (flipCoord i₀ x) y * hadamardMat n (flipCoord i₀ x) z =
      -(hadamardMat n x y * hadamardMat n x z) := by
  simp only [hadamardMat_apply, ← pow_add]
  have hsum_eq :
      ∀ w : BoolCube n,
        (∑ i : Fin n, (w i).val * (y i).val) + (∑ i : Fin n, (w i).val * (z i).val) =
        ((w i₀).val * ((y i₀).val + (z i₀).val)) +
          ∑ i ∈ Finset.univ.erase i₀, (w i).val * ((y i).val + (z i).val) := by
    intro w
    rw [← Finset.sum_add_distrib]
    have hcongr :
        (∑ i : Fin n, ((w i).val * (y i).val + (w i).val * (z i).val)) =
        ∑ i : Fin n, (w i).val * ((y i).val + (z i).val) :=
      Finset.sum_congr rfl fun i _ => (Nat.mul_add _ _ _).symm
    rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  rw [hsum_eq (flipCoord i₀ x), hsum_eq x]
  have herase :
      (∑ i ∈ Finset.univ.erase i₀, (flipCoord i₀ x i).val * ((y i).val + (z i).val)) =
      ∑ i ∈ Finset.univ.erase i₀, (x i).val * ((y i).val + (z i).val) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [flipCoord, hne]
  rw [herase]
  set R := ∑ i ∈ Finset.univ.erase i₀, (x i).val * ((y i).val + (z i).val)
  have hyz1 : (y i₀).val + (z i₀).val = 1 := fin2_ne_val_add_eq_one hyz
  rw [hyz1, Nat.mul_one, Nat.mul_one]
  simp only [flipCoord, Function.update_self]
  rcases hxi : x i₀ with ⟨b, hb⟩
  have hb_cases : b = 0 ∨ b = 1 := by omega
  rcases hb_cases with rfl | rfl
  · simp [pow_add]
  · simp [pow_add]

/-- **Exact Sylvester–Hadamard Orthogonality (`HAD1`):**
`(hadamardMat n)ᵀ * hadamardMat n = (2 : ℝ) ^ n • 1` for every `n : ℕ`. -/
theorem hadamardMat_orthogonality (n : ℕ) :
    (hadamardMat n)ᵀ * hadamardMat n =
      ((2 : ℝ) ^ n) • (1 : Matrix (BoolCube n) (BoolCube n) ℝ) := by
  ext y z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hyz : y = z
  · subst hyz
    have h1 : (∑ x : BoolCube n, hadamardMat n x y * hadamardMat n x y) =
        ∑ _x : BoolCube n, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sq, hadamardMat_entry_sq]
    rw [h1, Finset.sum_const, Finset.card_univ, card_boolCube]
    simp
  · simp only [hyz, ↓reduceIte, mul_zero]
    have hex : ∃ i₀ : Fin n, y i₀ ≠ z i₀ := by
      by_contra hall
      apply hyz
      funext i
      exact by_contra fun hi => hall ⟨i, hi⟩
    rcases hex with ⟨i₀, hi₀⟩
    set S := ∑ x : BoolCube n, hadamardMat n x y * hadamardMat n x z
    let perm : Equiv.Perm (BoolCube n) := (flipCoord_involutive i₀).toPerm
    have hperm : (∑ x : BoolCube n, hadamardMat n (perm x) y * hadamardMat n (perm x) z) = S :=
      Equiv.sum_comp perm (fun x => hadamardMat n x y * hadamardMat n x z)
    have hneg : (∑ x : BoolCube n, hadamardMat n (perm x) y * hadamardMat n (perm x) z) = -S := by
      change (∑ x : BoolCube n, hadamardMat n (flipCoord i₀ x) y *
          hadamardMat n (flipCoord i₀ x) z) = -S
      have hcongr :
          (∑ x : BoolCube n, hadamardMat n (flipCoord i₀ x) y * hadamardMat n (flipCoord i₀ x) z) =
          ∑ x : BoolCube n, -(hadamardMat n x y * hadamardMat n x z) :=
        Finset.sum_congr rfl fun x _ => hadamard_prod_flip_neg hi₀ x
      rw [hcongr, Finset.sum_neg_distrib]
    linarith

/-- **Quadratic Parseval Identity for `hadamardMat n`:**
`∑ x, (∑ y, H_n(x, y) w(y))² = 2^n ∑ y, w(y)²` for every `w : BoolCube n → ℝ`. -/
theorem hadamardMat_quad_norm_eq (n : ℕ) (w : BoolCube n → ℝ) :
    (∑ x : BoolCube n, (∑ y : BoolCube n, hadamardMat n x y * w y) ^ 2) =
      (2 : ℝ) ^ n * ∑ y : BoolCube n, (w y) ^ 2 := by
  have hexp :
      (∑ x : BoolCube n, (∑ y : BoolCube n, hadamardMat n x y * w y) ^ 2) =
      ∑ y : BoolCube n, ∑ z : BoolCube n,
        ((hadamardMat n)ᵀ * hadamardMat n) y z * (w y * w z) := by
    trans (∑ x : BoolCube n, ∑ y : BoolCube n, ∑ z : BoolCube n,
        (hadamardMat n x y * hadamardMat n x z) * (w y * w z))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hexp, hadamardMat_orthogonality, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hz :
      (∑ z : BoolCube n, (((2 : ℝ) ^ n) • (1 : Matrix (BoolCube n) (BoolCube n) ℝ)) y z * (w y * w z)) =
      ∑ z : BoolCube n, if y = z then (2 : ℝ) ^ n * (w y) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hyz : y = z
    · subst hyz; simp [sq]
    · simp [hyz]
  rw [hz, Finset.sum_ite_eq]
  simp

end Orthogonality

/-! ## Section 2: Lindsey's Combinatorial Rectangle Discrepancy Lemma (`HAD2`) -/

section LindseyDiscrepancy

/-- **Lindsey's Combinatorial Rectangle Discrepancy Lemma (`HAD2`):**
for EVERY combinatorial rectangle `S × T ⊆ BoolCube n × BoolCube n`,
`(∑_{x ∈ S} ∑_{y ∈ T} H_n(x, y))² ≤ 2^n * |S| * |T|`. -/
theorem lindsey_hadamard_rectangle_discrepancy (n : ℕ) (S T : Finset (BoolCube n)) :
    (∑ x ∈ S, ∑ y ∈ T, hadamardMat n x y) ^ 2 ≤
      (2 : ℝ) ^ n * (S.card : ℝ) * (T.card : ℝ) := by
  let w : BoolCube n → ℝ := fun y => if y ∈ T then 1 else 0
  let g : BoolCube n → ℝ := fun x => ∑ y ∈ T, hadamardMat n x y
  have hg_eq : ∀ x : BoolCube n, g x = ∑ y : BoolCube n, hadamardMat n x y * w y := by
    intro x
    simp only [g, w, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) g
  have h1 : (∑ _x ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
  have hsub : (∑ x ∈ S, (g x) ^ 2) ≤ ∑ x : BoolCube n, (g x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  have hparseval : (∑ x : BoolCube n, (g x) ^ 2) = (2 : ℝ) ^ n * (T.card : ℝ) := by
    simp_rw [hg_eq]
    rw [hadamardMat_quad_norm_eq]
    congr 1
    have hw_sq : (∑ y : BoolCube n, (w y) ^ 2) = ∑ y ∈ T, (1 : ℝ) := by
      have hcongr : (∑ y : BoolCube n, (w y) ^ 2) = ∑ y : BoolCube n, if y ∈ T then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ T <;> simp [w, hy]
      rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hw_sq, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc (∑ x ∈ S, ∑ y ∈ T, hadamardMat n x y) ^ 2
      = (∑ x ∈ S, 1 * g x) ^ 2 := by simp [g]
    _ ≤ (S.card : ℝ) * ∑ x ∈ S, (g x) ^ 2 := by simpa only [h1] using hcs
    _ ≤ (S.card : ℝ) * ((2 : ℝ) ^ n * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsub.trans_eq hparseval) (Nat.cast_nonneg S.card)
    _ = (2 : ℝ) ^ n * (S.card : ℝ) * (T.card : ℝ) := by ring

/-- Square-root discrepancy bound: `|∑_{x ∈ S} ∑_{y ∈ T} H_n(x, y)| ≤ √(2^n |S| |T|)`. -/
theorem lindsey_hadamard_abs_le_sqrt (n : ℕ) (S T : Finset (BoolCube n)) :
    |∑ x ∈ S, ∑ y ∈ T, hadamardMat n x y| ≤
      Real.sqrt ((2 : ℝ) ^ n * (S.card : ℝ) * (T.card : ℝ)) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (lindsey_hadamard_rectangle_discrepancy n S T)

end LindseyDiscrepancy

/-! ## Section 3: Monochromatic Communication / RDT Rectangle Cover Lower Bound (`HAD3`) -/

section MonochromaticRectangleWall

/-- Every `±1`-monochromatic rectangle `S × T` of `hadamardMat n` has area `|S| * |T| ≤ 2^n`. -/
theorem monochromatic_rectangle_area_le {n : ℕ} (S T : Finset (BoolCube n))
    {σ : ℝ} (hsign : σ = 1 ∨ σ = -1)
    (hmono : ∀ x ∈ S, ∀ y ∈ T, hadamardMat n x y = σ) :
    S.card * T.card ≤ 2 ^ n := by
  by_cases hzero : S.card * T.card = 0
  · rw [hzero]
    exact Nat.zero_le (2 ^ n)
  · have hpos_nat : 0 < S.card * T.card := Nat.pos_of_ne_zero hzero
    have hpos : (0 : ℝ) < (S.card : ℝ) * (T.card : ℝ) := by exact_mod_cast hpos_nat
    have hsum : (∑ x ∈ S, ∑ y ∈ T, hadamardMat n x y) = (S.card : ℝ) * (T.card : ℝ) * σ := by
      have h1 : (∑ x ∈ S, ∑ y ∈ T, hadamardMat n x y) = ∑ _x ∈ S, ∑ _y ∈ T, σ :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hmono x hx y hy
      rw [h1]
      simp [nsmul_eq_mul, mul_assoc]
    have hσ_sq : σ ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
    have hlind := lindsey_hadamard_rectangle_discrepancy n S T
    rw [hsum] at hlind
    have hsq_lhs : ((S.card : ℝ) * (T.card : ℝ) * σ) ^ 2 =
        ((S.card : ℝ) * (T.card : ℝ)) * ((S.card : ℝ) * (T.card : ℝ)) := by
      calc ((S.card : ℝ) * (T.card : ℝ) * σ) ^ 2
          = ((S.card : ℝ) * (T.card : ℝ)) ^ 2 * σ ^ 2 := by ring
        _ = ((S.card : ℝ) * (T.card : ℝ)) * ((S.card : ℝ) * (T.card : ℝ)) := by
            rw [hσ_sq]; ring
    rw [hsq_lhs] at hlind
    have hle_real : (S.card : ℝ) * (T.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have hrhs : (2 : ℝ) ^ n * (S.card : ℝ) * (T.card : ℝ) =
          (2 : ℝ) ^ n * ((S.card : ℝ) * (T.card : ℝ)) := by ring
      rw [hrhs] at hlind
      exact le_of_mul_le_mul_right hlind hpos
    exact_mod_cast hle_real

/-- **Exponential Monochromatic Communication / RDT Cover Lower Bound (`HAD3`):**
if `m` monochromatic rectangles `S_k × T_k` cover `BoolCube n × BoolCube n` (disjointness NOT even
required!), then `2 ^ n ≤ m`. -/
theorem monochromatic_rectangle_cover_lower_bound {n m : ℕ}
    (S T : Fin m → Finset (BoolCube n)) (σ : Fin m → ℝ)
    (hsign : ∀ k : Fin m, σ k = 1 ∨ σ k = -1)
    (hmono : ∀ (k : Fin m) (x y : BoolCube n), x ∈ S k → y ∈ T k → hadamardMat n x y = σ k)
    (hcover : ∀ x y : BoolCube n, ∃ k : Fin m, x ∈ S k ∧ y ∈ T k) :
    2 ^ n ≤ m := by
  have hsub : (Finset.univ : Finset (BoolCube n × BoolCube n)) ⊆
      Finset.univ.biUnion (fun k : Fin m => S k ×ˢ T k) := by
    intro ⟨x, y⟩ _
    rcases hcover x y with ⟨k, hx, hy⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_product.mpr ⟨hx, hy⟩⟩
  have hcard_univ : (Finset.univ : Finset (BoolCube n × BoolCube n)).card = 2 ^ n * 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_prod, card_boolCube]
  have hle_sum : 2 ^ n * 2 ^ n ≤ ∑ k : Fin m, (S k).card * (T k).card := by
    calc 2 ^ n * 2 ^ n
        = (Finset.univ : Finset (BoolCube n × BoolCube n)).card := hcard_univ.symm
      _ ≤ (Finset.univ.biUnion (fun k : Fin m => S k ×ˢ T k)).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.univ, (S k ×ˢ T k).card := Finset.card_biUnion_le
      _ = ∑ k : Fin m, (S k).card * (T k).card :=
          Finset.sum_congr rfl fun k _ => Finset.card_product (S k) (T k)
  have harea : ∑ k : Fin m, (S k).card * (T k).card ≤ m * 2 ^ n := by
    calc ∑ k : Fin m, (S k).card * (T k).card
        ≤ ∑ _k : Fin m, 2 ^ n :=
          Finset.sum_le_sum fun k _ =>
            monochromatic_rectangle_area_le (S k) (T k) (hsign k) (fun x hx y hy => hmono k x y hx hy)
      _ = m * 2 ^ n := by simp
  have htot : 2 ^ n * 2 ^ n ≤ m * 2 ^ n := hle_sum.trans harea
  exact Nat.le_of_mul_le_mul_right htot (Nat.pos_of_ne_zero (by positivity))

end MonochromaticRectangleWall

/-! ## Section 4: Forster–Krause Universal Dimension-Free Halfspace Margin Wall (`HAD4`) -/

section ForsterMarginWall

/-- **Forster's Universal Dimension-Free Halfspace Margin Ceiling (`HAD4`):**
in ANY embedding dimension `d : ℕ`, unit-ball vectors `u, v : BoolCube n → Fin d → ℝ` satisfying
`∀ x y, γ ≤ H_n(x, y) ⟨u x, v y⟩` (`γ ≥ 0`) MUST obey `γ ^ 2 ≤ 1 / 2 ^ n` (`γ ≤ 2^{-n/2}`). -/
theorem forster_hadamard_margin_ceiling {n d : ℕ}
    (u v : BoolCube n → Fin d → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hu : ∀ x : BoolCube n, ∑ j : Fin d, (u x j) ^ 2 ≤ 1)
    (hv : ∀ y : BoolCube n, ∑ j : Fin d, (v y j) ^ 2 ≤ 1)
    (hmargin : ∀ x y : BoolCube n, γ ≤ hadamardMat n x y * ∑ j : Fin d, u x j * v y j) :
    γ ^ 2 ≤ 1 / (2 : ℝ) ^ n := by
  set N : ℝ := (2 : ℝ) ^ n
  have hN_pos : 0 < N := by positivity
  -- Sum the margin inequality over all `4^n` pairs `(x, y)`
  have hsum_lb : (N * N) * γ ≤
      ∑ x : BoolCube n, ∑ y : BoolCube n, hadamardMat n x y * ∑ j : Fin d, u x j * v y j := by
    have hconst : (∑ _x : BoolCube n, ∑ _y : BoolCube n, γ) = (N * N) * γ := by
      simp [N, nsmul_eq_mul, mul_assoc]
    rw [← hconst]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hmargin x y
  -- Rearrange triple sum as inner product on `BoolCube n × Fin d`
  let g : BoolCube n × Fin d → ℝ := fun xj => ∑ y : BoolCube n, hadamardMat n xj.1 y * v y xj.2
  have hrearr :
      (∑ x : BoolCube n, ∑ y : BoolCube n, hadamardMat n x y * ∑ j : Fin d, u x j * v y j) =
      ∑ xj : BoolCube n × Fin d, u xj.1 xj.2 * g xj := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    trans (∑ y : BoolCube n, ∑ j : Fin d, u x j * (hadamardMat n x y * v y j))
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g, ← Finset.mul_sum]
  rw [hrearr] at hsum_lb
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BoolCube n × Fin d))
    (fun xj => u xj.1 xj.2) g
  have hu_tot : (∑ xj : BoolCube n × Fin d, (u xj.1 xj.2) ^ 2) ≤ N := by
    rw [Fintype.sum_prod_type]
    calc (∑ x : BoolCube n, ∑ j : Fin d, (u x j) ^ 2)
        ≤ ∑ _x : BoolCube n, (1 : ℝ) := Finset.sum_le_sum fun x _ => hu x
      _ = N := by simp [N]
  have hg_tot : (∑ xj : BoolCube n × Fin d, (g xj) ^ 2) ≤ N * N := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hparse :
        (∑ j : Fin d, ∑ x : BoolCube n, (g (x, j)) ^ 2) =
        ∑ j : Fin d, N * ∑ y : BoolCube n, (v y j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => hadamardMat_quad_norm_eq n (fun y => v y j)
    rw [hparse, ← Finset.mul_sum, Finset.sum_comm]
    calc N * ∑ y : BoolCube n, ∑ j : Fin d, (v y j) ^ 2
        ≤ N * ∑ _y : BoolCube n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hv y) hN_pos.le
      _ = N * N := by simp [N]
  have hsq_chain : ((N * N) * γ) ^ 2 ≤ N * (N * N) := by
    have hlhs_nn : 0 ≤ (N * N) * γ := by positivity
    have h1 : ((N * N) * γ) ^ 2 ≤ (∑ xj : BoolCube n × Fin d, u xj.1 xj.2 * g xj) ^ 2 :=
      pow_le_pow_left₀ hlhs_nn hsum_lb 2
    have h2 : (∑ xj : BoolCube n × Fin d, u xj.1 xj.2 * g xj) ^ 2 ≤ N * (N * N) :=
      hcs.trans (mul_le_mul hu_tot hg_tot (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le)
    exact h1.trans h2
  have hN4_pos : 0 < N ^ 4 := by positivity
  rw [le_div_iff₀ hN_pos]
  have hfinal : N ^ 3 * (γ ^ 2 * N) ≤ N ^ 3 * 1 := by
    calc N ^ 3 * (γ ^ 2 * N) = ((N * N) * γ) ^ 2 := by ring
      _ ≤ N * (N * N) := hsq_chain
      _ = N ^ 3 * 1 := by ring
  exact le_of_mul_le_mul_left hfinal (by positivity)

/-- **Exact Tightness of Forster's Margin Bound:**
in dimension `BoolCube n` (`d = 2^n`), unit embeddings `u x z = H_n(x, z) / √(2^n)` and
`v y z = δ_{y, z}` attain `H_n(x, y) ⟨u x, v y⟩ = 1 / √(2^n)` (`γ ^ 2 = 1 / 2^n`) for ALL `x, y`. -/
theorem forster_hadamard_margin_tight (n : ℕ) [DecidableEq (BoolCube n)] :
    ∃ (u v : BoolCube n → BoolCube n → ℝ) (γ : ℝ),
      0 < γ ∧
      γ ^ 2 = 1 / (2 : ℝ) ^ n ∧
      (∀ x : BoolCube n, ∑ z : BoolCube n, (u x z) ^ 2 = 1) ∧
      (∀ y : BoolCube n, ∑ z : BoolCube n, (v y z) ^ 2 = 1) ∧
      (∀ x y : BoolCube n, hadamardMat n x y * (∑ z : BoolCube n, u x z * v y z) = γ) := by
  let s : ℝ := Real.sqrt ((2 : ℝ) ^ n)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  refine ⟨fun x z => hadamardMat n x z / s,
    fun y z => if z = y then 1 else 0,
    1 / s, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, one_pow, hs_sq]
  · intro x
    have h1 : (∑ z : BoolCube n, (hadamardMat n x z / s) ^ 2) =
        ∑ _z : BoolCube n, 1 / (2 : ℝ) ^ n := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [div_pow, hadamardMat_entry_sq, hs_sq]
    rw [h1, Finset.sum_const, Finset.card_univ, card_boolCube, nsmul_eq_mul]
    push_cast
    field_simp
  · intro y
    have h1 : (∑ z : BoolCube n, (if z = y then (1 : ℝ) else 0) ^ 2) =
        ∑ z : BoolCube n, if z = y then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun z _ => by by_cases hz : z = y <;> simp [hz]
    rw [h1, Finset.sum_ite_eq']
    simp
  · intro x y
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsq := hadamardMat_entry_sq n x y
    calc hadamardMat n x y * (hadamardMat n x y / s)
        = (hadamardMat n x y) ^ 2 / s := by ring
      _ = 1 / s := by rw [hsq]

end ForsterMarginWall

/-! ## Section 5: Exact Low-Rank Attention `Q Kᵀ` Frobenius Error Floor (`HAD5`) -/

section LowRankAttentionFloor

/-- Finite-dimensional Bessel's inequality for an `Orthonormal ℝ` family `e : Fin m → E`. -/
private lemma orthonormal_sum_inner_sq_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    {e : Fin m → E} (horth : Orthonormal ℝ e) (c : E) :
    (∑ r : Fin m, (inner ℝ (e r) c) ^ 2) ≤ ‖c‖ ^ 2 := by
  let proj : E := ∑ r : Fin m, inner ℝ (e r) c • e r
  have hnonneg : 0 ≤ ‖c - proj‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq] at hnonneg
  have hcp : inner ℝ c proj = ∑ r : Fin m, (inner ℝ (e r) c) ^ 2 := by
    simp only [proj, inner_sum, inner_smul_right, real_inner_comm c]
    exact Finset.sum_congr rfl fun r _ => (sq _).symm
  have hpc : inner ℝ proj c = ∑ r : Fin m, (inner ℝ (e r) c) ^ 2 := by
    rw [real_inner_comm]; exact hcp
  have hpp : inner ℝ proj proj = ∑ r : Fin m, (inner ℝ (e r) c) ^ 2 := by
    simp only [proj, inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner :
        (∑ s : Fin m, inner ℝ (e s) c * inner ℝ (e s) (e r)) = inner ℝ (e r) c := by
      have hite :
          (∑ s : Fin m, inner ℝ (e s) c * inner ℝ (e s) (e r)) =
          ∑ s : Fin m, if s = r then inner ℝ (e r) c else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hsr : s = r
        · subst hsr
          have hrr : inner ℝ (e s) (e s) = 1 := by
            rw [real_inner_self_eq_norm_sq, horth.1 s, one_pow]
          rw [if_pos rfl, hrr, mul_one]
        · rw [if_neg hsr, horth.2 hsr, mul_zero]
      rw [hite, Finset.sum_ite_eq']
      simp
    rw [hinner, sq]
  linarith

/-- **Exact Low-Rank Attention Logit Frobenius Floor (`HAD5`):**
for EVERY `n, d_k : ℕ` and EVERY query/key pair `Q, K : Matrix (BoolCube n) (Fin d_k) ℝ`,
`(2 : ℝ) ^ n * ((2 : ℝ) ^ n - (d_k : ℝ)) ≤ ∑ x, ∑ y, (H_n(x, y) - (Q * Kᵀ) x y) ^ 2`. -/
theorem hadamard_low_rank_attention_frobenius_floor (n d_k : ℕ)
    (Q K : Matrix (BoolCube n) (Fin d_k) ℝ) :
    (2 : ℝ) ^ n * ((2 : ℝ) ^ n - (d_k : ℝ)) ≤
      ∑ x : BoolCube n, ∑ y : BoolCube n, (hadamardMat n x y - (Q * Kᵀ) x y) ^ 2 := by
  have hreal_norm_sq : ∀ z : ℝ, ‖z‖ ^ 2 = z ^ 2 := fun z => by rw [Real.norm_eq_abs, sq_abs]
  let qMap : (Fin d_k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (BoolCube n) :=
    { toFun := fun z => WithLp.toLp 2 (Q *ᵥ z)
      map_add' := fun z₁ z₂ => by
        ext x
        simp [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun r z => by
        ext x
        simp [Matrix.mulVec_smul, Pi.smul_apply] }
  let W : Submodule ℝ (EuclideanSpace ℝ (BoolCube n)) := LinearMap.range qMap
  have hdim_W : Module.finrank ℝ W ≤ d_k := by
    have hle := LinearMap.finrank_range_le qMap
    simpa [Module.finrank_fin_fun] using hle
  have hdim_sum : Module.finrank ℝ W + Module.finrank ℝ (Wᗮ) = 2 ^ n := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace, card_boolCube] at h
    exact h
  set m := Module.finrank ℝ (Wᗮ)
  let b := stdOrthonormalBasis ℝ (Wᗮ)
  let e : Fin m → EuclideanSpace ℝ (BoolCube n) := fun r => (b r : EuclideanSpace ℝ (BoolCube n))
  have he_orth : Orthonormal ℝ e := by
    refine ⟨fun r => ?_, fun {r s} hrs => ?_⟩
    · exact b.orthonormal.1 r
    · exact b.orthonormal.2 hrs
  let colDiff (y : BoolCube n) : EuclideanSpace ℝ (BoolCube n) :=
    WithLp.toLp 2 (fun x => hadamardMat n x y - (Q * Kᵀ) x y)
  have hinner_col : ∀ (r : Fin m) (y : BoolCube n),
      inner ℝ (e r) (colDiff y) = ∑ x : BoolCube n, hadamardMat n y x * (e r).ofLp x := by
    intro r y
    let qCol : EuclideanSpace ℝ (BoolCube n) := qMap (fun j => K y j)
    have hqCol_mem : qCol ∈ W := ⟨fun j => K y j, rfl⟩
    have horth_zero : inner ℝ (e r) qCol = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W (b r : EuclideanSpace ℝ (BoolCube n))).mp (b r).2 qCol hqCol_mem
    have hsplit : colDiff y = WithLp.toLp 2 (fun x => hadamardMat n x y) - qCol := by
      ext x
      simp [colDiff, qCol, qMap, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct]
    rw [hsplit, inner_sub_right, horth_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hadamardMat_symm n x y]
  have hbessel_sum :
      (∑ y : BoolCube n, ∑ r : Fin m, (inner ℝ (e r) (colDiff y)) ^ 2) ≤
      ∑ y : BoolCube n, ‖colDiff y‖ ^ 2 :=
    Finset.sum_le_sum fun y _ => orthonormal_sum_inner_sq_le he_orth (colDiff y)
  have hlhs_eval :
      (∑ y : BoolCube n, ∑ r : Fin m, (inner ℝ (e r) (colDiff y)) ^ 2) =
      (2 : ℝ) ^ n * (m : ℝ) := by
    rw [Finset.sum_comm]
    have hper_r :
        (∑ r : Fin m, ∑ y : BoolCube n, (inner ℝ (e r) (colDiff y)) ^ 2) =
        ∑ _r : Fin m, (2 : ℝ) ^ n := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [hinner_col r]
      rw [hadamardMat_quad_norm_eq n (fun x => (e r).ofLp x)]
      have hnorm1 : (∑ x : BoolCube n, ((e r).ofLp x) ^ 2) = 1 := by
        have hn := he_orth.1 r
        have hsq : ‖e r‖ ^ 2 = 1 := by rw [hn, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa only [hreal_norm_sq] using hsq
      simp [hnorm1]
    rw [hper_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hrhs_eval :
      (∑ y : BoolCube n, ‖colDiff y‖ ^ 2) =
      ∑ x : BoolCube n, ∑ y : BoolCube n, (hadamardMat n x y - (Q * Kᵀ) x y) ^ 2 := by
    have hcol :
        (∑ y : BoolCube n, ‖colDiff y‖ ^ 2) =
        ∑ y : BoolCube n, ∑ x : BoolCube n, (hadamardMat n x y - (Q * Kᵀ) x y) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun x _ => hreal_norm_sq _
    rw [hcol, Finset.sum_comm]
  rw [hlhs_eval, hrhs_eval] at hbessel_sum
  have hm_ge : (2 : ℝ) ^ n - (d_k : ℝ) ≤ (m : ℝ) := by
    have hnat : 2 ^ n ≤ d_k + m := by omega
    have hcast : ((2 ^ n : ℕ) : ℝ) ≤ ((d_k + m : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  exact (mul_le_mul_of_nonneg_left hm_ge (by positivity)).trans hbessel_sum

end LowRankAttentionFloor

end FormalMathematics.RDT.BooleanHadamardDiscrepancyAndMarginWalls
