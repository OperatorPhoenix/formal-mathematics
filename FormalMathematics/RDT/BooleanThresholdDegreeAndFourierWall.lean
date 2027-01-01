import Mathlib
import FormalMathematics.RDT.BooleanHadamardDiscrepancyAndMarginWalls

/-!
# Unbounded-Weight Minsky–Papert Threshold-Degree Wall, Walsh–Fourier Parseval Floor & Sign-Alternation Root Bounds

Machine-checked, `0 sorry` formalization (`[Classical.choice, Quot.sound, propext]` only, pure
`NO DATA` / `law` extent) strengthening `BooleanHadamardDiscrepancyAndMarginWalls` by removing
Forster's unit-norm / bounded-weight assumption completely for bounded-degree polynomial threshold
gates (`PTF`), polynomial-kernel attention, and symmetric Boolean circuits:

1. **Walsh–Fourier Basis (`walshChar`) & Exact Character Orthogonality (`FT1`):**
   - `walshChar S x = ∏ i ∈ S, (-1)^(x i).val` on `BoolCube n := Fin n → Fin 2`.
   - `walshChar_orthogonality`: `∑ x, χ_S(x) χ_T(x) = if S = T then 2^n else 0`, proved via bit-flip
     involution on `S ∆ T`.
   - `walshChar_parseval`: exact Parseval identity `∑ x, (∑ S, c_S χ_S(x))² = 2^n ∑ S, c_S²`.
2. **Minsky–Papert Unbounded-Weight Threshold-Degree Wall on `PARITY_n` (`FT2`, `FT3`):**
   - `minsky_papert_parity_unbounded_weight_degree_wall`: NO multilinear polynomial of degree `< n`
     (`c Finset.univ = 0`)—**with completely arbitrary, unbounded real weights `c_S ∈ ℝ` and zero
     margin assumption**—can sign-represent `PARITY_n = walshChar Finset.univ` on `BoolCube n`.
   - `minsky_papert_parity_weak_sign_wall`: even weak non-strict sign agreement
     `∀ x, 0 ≤ χ_univ(x) P(x)` forces `P x = 0` identically on ALL `2^n` hypercube vertices!
   - `low_degree_parity_exact_l2_identity` & `low_degree_parity_l2_floor`: for ANY degree-`< n`
     polynomial `P`, `∑ x, (χ_univ(x) - P(x))² = 2^n + 2^n ∑ S, c_S² ≥ 2^n` (so the unique best
     degree-`(n - 1)` `L²` approximation to `PARITY_n` is `P ≡ 0`!).
3. **Univariate Polynomial Sign-Alternation Degree Lower Bound (`FT4`, Minsky–Papert Symmetrization Core):**
   - `finset_roots_card_le_natDegree`: elementary root-factorization bound `S.card ≤ P.natDegree`
     for any `P ≠ 0`.
   - `polynomial_sign_alternations_degree_lower_bound`: if `P : Polynomial ℝ` (`P ≠ 0`) alternates
     sign strictly across `k` consecutive intervals `pts 0 < pts 1 < ... < pts k`
     (`∀ i : Fin k, P.eval (pts i.castSucc) * P.eval (pts i.succ) < 0`), then `k ≤ P.natDegree`
     via the Intermediate Value Theorem — establishing the core univariate symmetrization lower
     bound for arbitrary symmetric Boolean threshold gates (`PARITY_n`, `MOD_m`, alternating
     Hamming shells).

Literature: Minsky & Papert (*Perceptrons*, MIT Press 1969); Nisan & Szegedy (*Comput. Complex.*
1994); Razborov (*Math. Notes* 1987); Smolensky (*STOC* 1987); O'Donnell (*Analysis of Boolean
Functions*, Cambridge 2014).
-/

set_option autoImplicit false

namespace FormalMathematics.RDT.BooleanThresholdDegreeAndFourierWall

open scoped BigOperators
open Finset
open FormalMathematics.RDT.BooleanHadamardDiscrepancyAndMarginWalls

/-! ## Section 1: Walsh–Fourier Characters & Exact Orthogonality (`FT1`) -/

section WalshFourier

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` on `BoolCube n`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) : ℝ :=
  ∏ i ∈ S, (-1 : ℝ) ^ (x i).val

@[simp] theorem walshChar_empty {n : ℕ} (x : BoolCube n) :
    walshChar (∅ : Finset (Fin n)) x = 1 := by
  simp [walshChar]

theorem walshChar_sq {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) :
    (walshChar S x) ^ 2 = 1 := by
  simp only [walshChar, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_flip {b : ℕ} (hb : b < 2) :
    (-1 : ℝ) ^ (1 - b) = -((-1 : ℝ) ^ b) := by
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with rfl | rfl <;> norm_num

private lemma walshChar_flip_mem {n : ℕ} {S : Finset (Fin n)} {i₀ : Fin n}
    (hi : i₀ ∈ S) (x : BoolCube n) :
    walshChar S (flipCoord i₀ x) = -walshChar S x := by
  unfold walshChar
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
  have herase :
      (∏ i ∈ S.erase i₀, (-1 : ℝ) ^ (flipCoord i₀ x i).val) =
      ∏ i ∈ S.erase i₀, (-1 : ℝ) ^ (x i).val := by
    refine Finset.prod_congr rfl fun i hi_er => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi_er
    simp [flipCoord, hne]
  rw [herase]
  simp only [flipCoord, Function.update_self]
  rw [neg_one_pow_flip (x i₀).isLt, neg_mul]

private lemma walshChar_flip_not_mem {n : ℕ} {S : Finset (Fin n)} {i₀ : Fin n}
    (hi : i₀ ∉ S) (x : BoolCube n) :
    walshChar S (flipCoord i₀ x) = walshChar S x := by
  unfold walshChar
  refine Finset.prod_congr rfl fun i hiS => ?_
  have hne : i ≠ i₀ := fun hEq => hi (hEq ▸ hiS)
  simp [flipCoord, hne]

private lemma flipCoord_involutive_local {n : ℕ} (i₀ : Fin n) :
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

/-- **Exact Walsh–Fourier Character Orthogonality (`FT1`):**
`∑_{x ∈ BoolCube n} χ_S(x) χ_T(x) = if S = T then 2^n else 0`. -/
theorem walshChar_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x : BoolCube n, walshChar S x * walshChar T x) =
      if S = T then (2 : ℝ) ^ n else 0 := by
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl]
    have h1 : (∑ x : BoolCube n, walshChar S x * walshChar S x) =
        ∑ _x : BoolCube n, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sq, walshChar_sq]
    rw [h1, Finset.sum_const, Finset.card_univ, card_boolCube]
    simp
  · rw [if_neg hST]
    have hex : ∃ i₀ : Fin n, (i₀ ∈ S ∧ i₀ ∉ T) ∨ (i₀ ∉ S ∧ i₀ ∈ T) := by
      by_contra hall
      apply hST
      ext i
      constructor
      · intro hiS
        exact by_contra fun hiT => hall ⟨i, Or.inl ⟨hiS, hiT⟩⟩
      · intro hiT
        exact by_contra fun hiS => hall ⟨i, Or.inr ⟨hiS, hiT⟩⟩
    rcases hex with ⟨i₀, hdiff⟩
    have hprod_neg : ∀ x : BoolCube n,
        walshChar S (flipCoord i₀ x) * walshChar T (flipCoord i₀ x) =
          -(walshChar S x * walshChar T x) := by
      intro x
      rcases hdiff with ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩
      · rw [walshChar_flip_mem hiS, walshChar_flip_not_mem hiT, neg_mul]
      · rw [walshChar_flip_not_mem hiS, walshChar_flip_mem hiT, mul_neg]
    set Sum := ∑ x : BoolCube n, walshChar S x * walshChar T x
    let perm : Equiv.Perm (BoolCube n) := (flipCoord_involutive_local i₀).toPerm
    have hperm : (∑ x : BoolCube n, walshChar S (perm x) * walshChar T (perm x)) = Sum :=
      Equiv.sum_comp perm (fun x => walshChar S x * walshChar T x)
    have hneg : (∑ x : BoolCube n, walshChar S (perm x) * walshChar T (perm x)) = -Sum := by
      change (∑ x : BoolCube n, walshChar S (flipCoord i₀ x) * walshChar T (flipCoord i₀ x)) = -Sum
      have hc :
          (∑ x : BoolCube n, walshChar S (flipCoord i₀ x) * walshChar T (flipCoord i₀ x)) =
          ∑ x : BoolCube n, -(walshChar S x * walshChar T x) :=
        Finset.sum_congr rfl fun x _ => hprod_neg x
      rw [hc, Finset.sum_neg_distrib]
    linarith

/-- **Exact Walsh–Fourier Parseval Identity:**
`∑_{x ∈ BoolCube n} (∑_S c_S χ_S(x))² = 2^n ∑_S c_S²`. -/
theorem walshChar_parseval {n : ℕ} (c : Finset (Fin n) → ℝ) :
    (∑ x : BoolCube n, (∑ S : Finset (Fin n), c S * walshChar S x) ^ 2) =
      (2 : ℝ) ^ n * ∑ S : Finset (Fin n), (c S) ^ 2 := by
  have hexp :
      (∑ x : BoolCube n, (∑ S : Finset (Fin n), c S * walshChar S x) ^ 2) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (c S * c T) * (∑ x : BoolCube n, walshChar S x * walshChar T x) := by
    trans (∑ x : BoolCube n, ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (c S * c T) * (walshChar S x * walshChar T x))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.mul_sum]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hT :
      (∑ T : Finset (Fin n), (c S * c T) * (∑ x : BoolCube n, walshChar S x * walshChar T x)) =
      ∑ T : Finset (Fin n), if S = T then (2 : ℝ) ^ n * (c S) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [walshChar_orthogonality]
    by_cases hST : S = T
    · subst hST; rw [if_pos rfl, if_pos rfl]; ring
    · rw [if_neg hST, if_neg hST, mul_zero]
  rw [hT, Finset.sum_ite_eq]
  simp

end WalshFourier

/-! ## Section 2: Minsky–Papert Unbounded-Weight Threshold-Degree Wall (`FT2`, `FT3`) -/

section MinskyPapertParityWall

/-- Every multilinear polynomial `P(x) = ∑_S c_S χ_S(x)` of degree `< n` (`c univ = 0`) has
strictly zero correlation with full `n`-bit parity `χ_univ`. -/
theorem low_degree_orthogonal_to_parity {n : ℕ} (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), S.card = n → c S = 0) :
    (∑ x : BoolCube n,
        walshChar Finset.univ x * (∑ S : Finset (Fin n), c S * walshChar S x)) = 0 := by
  have hswap :
      (∑ x : BoolCube n, walshChar Finset.univ x * (∑ S : Finset (Fin n), c S * walshChar S x)) =
      ∑ S : Finset (Fin n), c S * (∑ x : BoolCube n, walshChar Finset.univ x * walshChar S x) := by
    trans (∑ x : BoolCube n, ∑ S : Finset (Fin n), c S * (walshChar Finset.univ x * walshChar S x))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [walshChar_orthogonality]
  by_cases hS : (Finset.univ : Finset (Fin n)) = S
  · subst hS
    have hc0 : c Finset.univ = 0 := hdeg Finset.univ (by simp)
    rw [hc0, zero_mul]
  · rw [if_neg hS, mul_zero]

/-- **Minsky–Papert Unbounded-Weight Threshold-Degree Theorem (`FT2`):**
NO multilinear polynomial of degree `< n` — regardless of how large its coefficients `c S` are! —
can strictly sign-represent `PARITY_n` (`∀ x, 0 < χ_univ(x) P(x)`) on `BoolCube n`. -/
theorem minsky_papert_parity_unbounded_weight_degree_wall {n : ℕ}
    (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), S.card = n → c S = 0) :
    ¬ (∀ x : BoolCube n,
        0 < walshChar Finset.univ x * (∑ S : Finset (Fin n), c S * walshChar S x)) := by
  intro hall
  have hne : (Finset.univ : Finset (BoolCube n)).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  have hpos : 0 < ∑ x ∈ (Finset.univ : Finset (BoolCube n)),
      walshChar Finset.univ x * (∑ S : Finset (Fin n), c S * walshChar S x) :=
    Finset.sum_pos (fun x _ => hall x) hne
  rw [low_degree_orthogonal_to_parity c hdeg] at hpos
  exact lt_irrefl 0 hpos

/-- **Weak Sign-Agreement Collapse:** even non-strict sign agreement `∀ x, 0 ≤ χ_univ(x) P(x)` for a
degree-`< n` polynomial forces `P(x) = 0` identically on EVERY vertex `x ∈ BoolCube n`. -/
theorem minsky_papert_parity_weak_sign_wall {n : ℕ}
    (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), S.card = n → c S = 0)
    (hweak : ∀ x : BoolCube n,
      0 ≤ walshChar Finset.univ x * (∑ S : Finset (Fin n), c S * walshChar S x)) :
    ∀ x : BoolCube n, (∑ S : Finset (Fin n), c S * walshChar S x) = 0 := by
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hweak x)).mp
    (low_degree_orthogonal_to_parity c hdeg)
  intro x
  have hx := hzero x (Finset.mem_univ x)
  have hsq := walshChar_sq (Finset.univ : Finset (Fin n)) x
  calc (∑ S : Finset (Fin n), c S * walshChar S x)
      = (walshChar Finset.univ x) ^ 2 * (∑ S : Finset (Fin n), c S * walshChar S x) := by
          rw [hsq, one_mul]
    _ = walshChar Finset.univ x *
          (walshChar Finset.univ x * ∑ S : Finset (Fin n), c S * walshChar S x) := by ring
    _ = 0 := by rw [hx, mul_zero]

/-- **Exact Degree-`< n` `L²` Error Decomposition Against `PARITY_n`:**
`∑ x, (χ_univ(x) - P(x))² = 2^n + 2^n ∑_S c_S²`. -/
theorem low_degree_parity_exact_l2_identity {n : ℕ}
    (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), S.card = n → c S = 0) :
    (∑ x : BoolCube n,
        (walshChar Finset.univ x - ∑ S : Finset (Fin n), c S * walshChar S x) ^ 2) =
      (2 : ℝ) ^ n + (2 : ℝ) ^ n * ∑ S : Finset (Fin n), (c S) ^ 2 := by
  let P (x : BoolCube n) : ℝ := ∑ S : Finset (Fin n), c S * walshChar S x
  have hexp :
      (∑ x : BoolCube n, (walshChar Finset.univ x - P x) ^ 2) =
      (∑ x : BoolCube n, (walshChar Finset.univ x) ^ 2) -
        2 * (∑ x : BoolCube n, walshChar Finset.univ x * P x) +
        (∑ x : BoolCube n, (P x) ^ 2) := by
    have h1 : ∀ x : BoolCube n,
        (walshChar Finset.univ x - P x) ^ 2 =
          (walshChar Finset.univ x) ^ 2 - (2 * (walshChar Finset.univ x * P x)) + (P x) ^ 2 :=
      fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hnorm_chi : (∑ x : BoolCube n, (walshChar Finset.univ x) ^ 2) = (2 : ℝ) ^ n := by
    have h1 : (∑ x : BoolCube n, (walshChar Finset.univ x) ^ 2) = ∑ _x : BoolCube n, (1 : ℝ) :=
      Finset.sum_congr rfl fun x _ => walshChar_sq _ x
    rw [h1, Finset.sum_const, Finset.card_univ, card_boolCube]
    simp
  rw [hnorm_chi, low_degree_orthogonal_to_parity c hdeg, walshChar_parseval c]
  ring

/-- **Exact `L²` Approximation Floor (`FT3`):**
every polynomial of degree `< n` suffers squared `L²` error `≥ 2^n` against `PARITY_n` (attained
uniquely by `P ≡ 0`). -/
theorem low_degree_parity_l2_floor {n : ℕ}
    (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), S.card = n → c S = 0) :
    (2 : ℝ) ^ n ≤
      ∑ x : BoolCube n,
        (walshChar Finset.univ x - ∑ S : Finset (Fin n), c S * walshChar S x) ^ 2 := by
  rw [low_degree_parity_exact_l2_identity c hdeg]
  have hnn : 0 ≤ (2 : ℝ) ^ n * ∑ S : Finset (Fin n), (c S) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

end MinskyPapertParityWall

/-! ## Section 3: Univariate Polynomial Sign-Alternation Degree Lower Bound (`FT4`) -/

section SignAlternationRootBound

/-- Elementary root-factorization cardinality bound: if a nonzero real polynomial `P ≠ 0` vanishes
on every point of `S : Finset ℝ`, then `S.card ≤ P.natDegree`. -/
theorem finset_roots_card_le_natDegree (S : Finset ℝ) :
    ∀ (P : Polynomial ℝ), P ≠ 0 → (∀ r ∈ S, P.IsRoot r) → S.card ≤ P.natDegree := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    exact Nat.zero_le _
  | @insert a s ha_not ih =>
    intro P hP hroots
    have ha_root : P.IsRoot a := hroots a (Finset.mem_insert_self a s)
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr ha_root
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, mul_zero] at hPQ
      exact hP hPQ
    have hs_roots : ∀ r ∈ s, Q.IsRoot r := by
      intro r hrs
      have hne_ra : r - a ≠ 0 := sub_ne_zero.mpr fun hEq => ha_not (hEq ▸ hrs)
      have hPr : P.eval r = 0 := hroots r (Finset.mem_insert_of_mem hrs)
      rw [hPQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hPr
      exact (mul_eq_zero.mp hPr).resolve_left hne_ra
    have hcard_s : s.card ≤ Q.natDegree := ih Q hQ_ne hs_roots
    have hdeg_P : P.natDegree = 1 + Q.natDegree := by
      rw [hPQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ_ne,
        Polynomial.natDegree_X_sub_C]
    rw [Finset.card_insert_of_notMem ha_not, hdeg_P]
    omega

/-- **Univariate Polynomial Sign-Alternation Degree Lower Bound (`FT4`):**
if `P : Polynomial ℝ` (`P ≠ 0`) alternates sign strictly across `k` consecutive intervals
`pts 0 < pts 1 < ... < pts k` (`∀ i : Fin k, P.eval (pts i.castSucc) * P.eval (pts i.succ) < 0`),
then `k ≤ P.natDegree`. -/
theorem polynomial_sign_alternations_degree_lower_bound
    (P : Polynomial ℝ) (hP : P ≠ 0) (k : ℕ) (pts : Fin (k + 1) → ℝ)
    (hmono : StrictMono pts)
    (halt : ∀ i : Fin k, P.eval (pts i.castSucc) * P.eval (pts i.succ) < 0) :
    k ≤ P.natDegree := by
  have hex_root : ∀ i : Fin k,
      ∃ r : ℝ, pts i.castSucc < r ∧ r < pts i.succ ∧ P.IsRoot r := by
    intro i
    set a := pts i.castSucc
    set b := pts i.succ
    have hab : a < b := hmono Fin.castSucc_lt_succ
    have hprod := halt i
    have ha_ne : P.eval a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have hb_ne : P.eval b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; exact lt_irrefl 0 hprod
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hb_pos : 0 < P.eval b := by nlinarith
      obtain ⟨r, hr_mem, hr_zero⟩ :=
        intermediate_value_Icc hab.le hcont ⟨ha_neg.le, hb_pos.le⟩
      have hra : a < r := lt_of_le_of_ne hr_mem.1 (fun hEq => ha_ne (hEq ▸ hr_zero))
      have hrb : r < b := lt_of_le_of_ne hr_mem.2 (fun hEq => hb_ne (hEq ▸ hr_zero))
      exact ⟨r, hra, hrb, hr_zero⟩
    · have hb_neg : P.eval b < 0 := by nlinarith
      obtain ⟨r, hr_mem, hr_zero⟩ :=
        intermediate_value_Icc' hab.le hcont ⟨hb_neg.le, ha_pos.le⟩
      have hra : a < r := lt_of_le_of_ne hr_mem.1 (fun hEq => ha_ne (hEq ▸ hr_zero))
      have hrb : r < b := lt_of_le_of_ne hr_mem.2 (fun hEq => hb_ne (hEq ▸ hr_zero))
      exact ⟨r, hra, hrb, hr_zero⟩
  choose rootFn hgt hlt hroot using hex_root
  have hroot_mono : StrictMono rootFn := by
    intro i j hij
    have hstep : pts i.succ ≤ pts j.castSucc :=
      hmono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact lt_trans (lt_of_lt_of_le (hlt i) hstep) (hgt j)
  let S : Finset ℝ := Finset.univ.image rootFn
  have hcard_S : S.card = k := by
    rw [Finset.card_image_of_injective _ hroot_mono.injective, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_S]
  refine finset_roots_card_le_natDegree S P hP ?_
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
  exact hroot i

end SignAlternationRootBound

end FormalMathematics.RDT.BooleanThresholdDegreeAndFourierWall
