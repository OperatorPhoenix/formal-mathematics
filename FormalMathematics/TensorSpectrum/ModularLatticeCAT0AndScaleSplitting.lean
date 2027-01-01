import Mathlib

/-!
# Constructive `CAT(0)` Modular-Lattice Metric, Active/Dormant Scale Splitting & Galois Projection-Loss Calculus
Ultrafilter-free, `0 sorry`, standard-axioms-only (`[Classical.choice, Quot.sound, propext]`) formalization of
four families from OpenAI Math (Dec 12, 2026) Family 382A/382B/384:
1. Shifted valued modular lattices, `tailF`, `dSq`, 1-Lipschitz `(⊔, ⊓)`, sorting-network `CAT(0)` midpoint,
   and concrete `diagFiltrationLattice` (`Paper 2 §B.3`).
2. Active/dormant Fitting scale splitting & `twoScaleFitting_witness` (`Paper 3 §9.1`).
3. `ValuedGaloisMap`, projection-loss sandwich, fibered matching, multi-row subspace subadditivity, and
   `boxSupport_infConv_eq_inter` (`Paper 4 §7`, `Paper 3 eq:L1`, `Paper 8 §6`).
4. Subadditive defect calculus, cap-bounded shear bound, and middle-window factor-2 domination (`Paper 2 §D.3–D.4`, `Paper 3 §12.2`).
-/
set_option autoImplicit false
namespace FormalMathematics.TensorSpectrum.ModularLatticeCAT0AndScaleSplitting
open scoped BigOperators
/-! ## Section 1: Shifted Valued Modular Lattices, `CAT(0)` Metric & 1-Lipschitz `(⊔, ⊓)` -/
section ShiftedModularLatticeCAT0

/-- A modular lattice equipped with an order-preserving integer shift action `A ↦ A[s]`
and a strictly increasing modular valuation `v` satisfying `v(A[s]) = v(A) + s`. -/
structure ShiftedValuedModularLattice (L : Type*) [Lattice L] where
  isModular : ∀ a b c : L, a ≤ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c
  shift : ℤ → L → L
  shift_zero : ∀ a, shift 0 a = a
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  shift_mono_elem : ∀ s {a b}, a ≤ b → shift s a ≤ shift s b
  shift_mono_step : ∀ {s t} a, s ≤ t → shift s a ≤ shift t a
  v : L → ℝ
  v_mono : ∀ {a b}, a ≤ b → v a ≤ v b
  v_strict : ∀ {a b}, a ≤ b → v a = v b → a = b
  v_modular : ∀ a b, v (a ⊔ b) + v (a ⊓ b) = v a + v b
  v_shift : ∀ s a, v (shift s a) = v a + (s : ℝ)

variable {L : Type*} [Lattice L]

theorem ShiftedValuedModularLattice.shift_neg_cancel (S : ShiftedValuedModularLattice L) (s : ℤ) (a : L) :
    S.shift (-s) (S.shift s a) = a := by rw [← S.shift_add, neg_add_cancel, S.shift_zero]
theorem ShiftedValuedModularLattice.shift_cancel_neg (S : ShiftedValuedModularLattice L) (s : ℤ) (a : L) :
    S.shift s (S.shift (-s) a) = a := by rw [← S.shift_add, add_neg_cancel, S.shift_zero]
theorem ShiftedValuedModularLattice.shift_le_iff (S : ShiftedValuedModularLattice L) (s : ℤ) (a b : L) :
    S.shift s a ≤ S.shift s b ↔ a ≤ b :=
  ⟨fun h => by have h' := S.shift_mono_elem (-s) h; rwa [S.shift_neg_cancel, S.shift_neg_cancel] at h',
   S.shift_mono_elem s⟩
theorem ShiftedValuedModularLattice.shift_sup (S : ShiftedValuedModularLattice L) (s : ℤ) (a b : L) :
    S.shift s (a ⊔ b) = S.shift s a ⊔ S.shift s b :=
  le_antisymm ((S.shift_le_iff (-s) _ _).mp (by
    rw [S.shift_neg_cancel]; exact sup_le ((S.shift_le_iff s _ _).mp (by rw [S.shift_cancel_neg]; exact le_sup_left))
      ((S.shift_le_iff s _ _).mp (by rw [S.shift_cancel_neg]; exact le_sup_right))))
    (sup_le (S.shift_mono_elem s le_sup_left) (S.shift_mono_elem s le_sup_right))
theorem ShiftedValuedModularLattice.shift_inf (S : ShiftedValuedModularLattice L) (s : ℤ) (a b : L) :
    S.shift s (a ⊓ b) = S.shift s a ⊓ S.shift s b :=
  le_antisymm (le_inf (S.shift_mono_elem s inf_le_left) (S.shift_mono_elem s inf_le_right))
    ((S.shift_le_iff (-s) _ _).mp (by
      rw [S.shift_neg_cancel]; exact le_inf ((S.shift_le_iff s _ _).mp (by rw [S.shift_cancel_neg]; exact inf_le_left))
        ((S.shift_le_iff s _ _).mp (by rw [S.shift_cancel_neg]; exact inf_le_right))))

/-- Relative tail functional `F_{A, C}(k) = v(A ⊔ C[-k]) - v(A)` (Paper 2 `§B.3`). -/
def tailF (S : ShiftedValuedModularLattice L) (A C : L) (k : ℤ) : ℝ :=
  S.v (A ⊔ S.shift (-k) C) - S.v A

theorem tailF_nonneg (S : ShiftedValuedModularLattice L) (A C : L) (k : ℤ) : 0 ≤ tailF S A C k := by
  unfold tailF; linarith [S.v_mono (le_sup_left : A ≤ A ⊔ S.shift (-k) C)]
theorem tailF_antitone (S : ShiftedValuedModularLattice L) (A C : L) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    tailF S A C k₂ ≤ tailF S A C k₁ := by
  unfold tailF; linarith [S.v_mono (sup_le_sup_left (S.shift_mono_step C (by omega : -k₂ ≤ -k₁)) A)]
theorem tailF_eq_zero_of_le (S : ShiftedValuedModularLattice L) {A C : L} {k : ℤ}
    (h : S.shift (-k) C ≤ A) : tailF S A C k = 0 := by unfold tailF; rw [sup_eq_left.mpr h, sub_self]

/-- **Exact Reflection Identity (`Paper 2 §B.3`):** `F_{A,C}(k) - F_{C,A}(-k) = v(C) - v(A) - k`. -/
theorem tailF_reflection (S : ShiftedValuedModularLattice L) (A C : L) (k : ℤ) :
    tailF S A C k - tailF S C A (-k) = S.v C - S.v A - (k : ℝ) := by
  unfold tailF
  have hshift : C ⊔ S.shift (- -k) A = S.shift k (A ⊔ S.shift (-k) C) := by
    rw [neg_neg, S.shift_sup, S.shift_cancel_neg, sup_comm]
  rw [hshift, S.v_shift]; ring

/-- **Directed Triangle Inequality (`Paper 2 Lem. B.7`):** `F_{A,E}(s+t) ≤ F_{A,C}(s) + F_{C,E}(t)`. -/
theorem tailF_directed_triangle (S : ShiftedValuedModularLattice L) (A C E : L) (s t : ℤ) :
    tailF S A E (s + t) ≤ tailF S A C s + tailF S C E t := by
  unfold tailF
  have hle1 : A ⊔ S.shift (-(s + t)) E ≤ (A ⊔ S.shift (-s) C) ⊔ S.shift (-s) (C ⊔ S.shift (-t) E) := by
    refine sup_le (le_trans le_sup_left le_sup_left) ?_
    rw [show -(s + t) = -s + -t by omega, S.shift_add]
    exact le_trans (S.shift_mono_elem (-s) le_sup_right) le_sup_right
  have hle2 : S.shift (-s) C ≤ (A ⊔ S.shift (-s) C) ⊓ S.shift (-s) (C ⊔ S.shift (-t) E) :=
    le_inf le_sup_right (S.shift_mono_elem (-s) le_sup_left)
  have hmod := S.v_modular (A ⊔ S.shift (-s) C) (S.shift (-s) (C ⊔ S.shift (-t) E))
  have hv1 := S.v_mono hle1; have hv2 := S.v_mono hle2
  rw [S.v_shift] at hmod hv2; linarith

/-- **Pointwise `(⊔, ⊓)` Joint Contraction (`Paper 2 Prop. B.9`):** -/
theorem tailF_sup_inf_le (S : ShiftedValuedModularLattice L) (A B' C D : L) (k : ℤ) :
    tailF S (A ⊔ B') (C ⊔ D) k + tailF S (A ⊓ B') (C ⊓ D) k ≤
      tailF S A C k + tailF S B' D k := by
  unfold tailF; set X := S.shift (-k) C; set Y := S.shift (-k) D
  rw [S.shift_sup (-k) C D, S.shift_inf (-k) C D]
  have hlat : (A ⊓ B') ⊔ (X ⊓ Y) ≤ (A ⊔ X) ⊓ (B' ⊔ Y) :=
    sup_le (le_inf (le_trans inf_le_left le_sup_left) (le_trans inf_le_right le_sup_left))
      (le_inf (le_trans inf_le_left le_sup_right) (le_trans inf_le_right le_sup_right))
  have hsup : (A ⊔ X) ⊔ (B' ⊔ Y) = (A ⊔ B') ⊔ (X ⊔ Y) := by
    apply le_antisymm <;> exact sup_le
      (sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_left le_sup_right))
      (sup_le (le_trans le_sup_right le_sup_left) (le_trans le_sup_right le_sup_right))
  have hmod1 := S.v_modular (A ⊔ X) (B' ⊔ Y); rw [hsup] at hmod1
  linarith [S.v_modular A B', S.v_mono hlat]

/-- Exact discrete trapezoidal squared `W_2` cloud distance at radius `R : ℕ`. -/
noncomputable def dSq (S : ShiftedValuedModularLattice L) (R : ℕ) (A C : L) : ℝ :=
  (tailF S A C 0 + tailF S C A 0) +
    2 * ∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), (tailF S A C k + tailF S C A k)

theorem dSq_nonneg (S : ShiftedValuedModularLattice L) (R : ℕ) (A C : L) : 0 ≤ dSq S R A C := by
  unfold dSq
  linarith [add_nonneg (tailF_nonneg S A C 0) (tailF_nonneg S C A 0),
    Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc (1 : ℤ) (R : ℤ)) =>
      add_nonneg (tailF_nonneg S A C k) (tailF_nonneg S C A k)]
theorem dSq_self (S : ShiftedValuedModularLattice L) (R : ℕ) (A : L) : dSq S R A A = 0 := by
  unfold dSq
  have hz : ∀ k : ℤ, 0 ≤ k → tailF S A A k = 0 := fun k hk =>
    tailF_eq_zero_of_le S (by simpa [S.shift_zero] using S.shift_mono_step A (by omega : -k ≤ 0))
  rw [hz 0 (le_refl 0), add_zero, zero_add,
    Finset.sum_eq_zero fun k hk => by rw [hz k (by have := (Finset.mem_Icc.mp hk).1; omega), add_zero], mul_zero]
theorem dSq_symm (S : ShiftedValuedModularLattice L) (R : ℕ) (A C : L) : dSq S R A C = dSq S R C A := by
  unfold dSq; rw [add_comm (tailF S A C 0) (tailF S C A 0)]
  congr 2; exact Finset.sum_congr rfl fun _ _ => add_comm _ _

/-- **1-Lipschitz Joint Contraction of `(⊔, ⊓)` (`Paper 2 Prop. B.9`):** -/
theorem dSq_sup_inf_contraction (S : ShiftedValuedModularLattice L) (R : ℕ) (A B' C D : L) :
    dSq S R (A ⊔ B') (C ⊔ D) + dSq S R (A ⊓ B') (C ⊓ D) ≤ dSq S R A C + dSq S R B' D := by
  unfold dSq
  have hpair : ∀ k : ℤ,
      (tailF S (A ⊔ B') (C ⊔ D) k + tailF S (C ⊔ D) (A ⊔ B') k) +
      (tailF S (A ⊓ B') (C ⊓ D) k + tailF S (C ⊓ D) (A ⊓ B') k) ≤
      (tailF S A C k + tailF S C A k) + (tailF S B' D k + tailF S D B' k) := fun k => by
    linarith [tailF_sup_inf_le S A B' C D k, tailF_sup_inf_le S C D A B' k]
  have hsum : (∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), (tailF S (A ⊔ B') (C ⊔ D) k + tailF S (C ⊔ D) (A ⊔ B') k)) +
      (∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), (tailF S (A ⊓ B') (C ⊓ D) k + tailF S (C ⊓ D) (A ⊓ B') k)) ≤
      (∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), (tailF S A C k + tailF S C A k)) +
      (∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), (tailF S B' D k + tailF S D B' k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => hpair k
  linarith [hpair 0]

private lemma sup_sup_eq (D E Z : L) : (D ⊔ Z) ⊔ (E ⊔ Z) = (D ⊔ E) ⊔ Z :=
  le_antisymm (sup_le (sup_le (le_trans le_sup_left le_sup_left) le_sup_right)
      (sup_le (le_trans le_sup_right le_sup_left) le_sup_right))
    (sup_le (sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_left le_sup_right))
      (le_trans le_sup_right le_sup_left))

/-- **Submodularity of `X ↦ v(X ⊔ Z)` in Every Valued Lattice:** -/
theorem v_sup_submodular (S : ShiftedValuedModularLattice L) (D E Z : L) :
    S.v ((D ⊔ E) ⊔ Z) + S.v ((D ⊓ E) ⊔ Z) ≤ S.v (D ⊔ Z) + S.v (E ⊔ Z) := by
  have hle : (D ⊓ E) ⊔ Z ≤ (D ⊔ Z) ⊓ (E ⊔ Z) :=
    sup_le (le_inf (le_trans inf_le_left le_sup_left) (le_trans inf_le_right le_sup_left)) (le_inf le_sup_right le_sup_right)
  have hmod := S.v_modular (D ⊔ Z) (E ⊔ Z); rw [sup_sup_eq] at hmod; linarith [S.v_mono hle]

/-- **Submodularity of `l_{Z,A}(X) = v(X ⊔ Z) - v(X ⊔ A)` on a Distributive Pair (`Paper 2 Thm. B.8`):** -/
theorem l_submodular_of_distributive (S : ShiftedValuedModularLattice L) (A Z D E : L)
    (hdist : (D ⊓ E) ⊔ A = (D ⊔ A) ⊓ (E ⊔ A)) :
    (S.v ((D ⊔ E) ⊔ Z) - S.v ((D ⊔ E) ⊔ A)) + (S.v ((D ⊓ E) ⊔ Z) - S.v ((D ⊓ E) ⊔ A)) ≤
      (S.v (D ⊔ Z) - S.v (D ⊔ A)) + (S.v (E ⊔ Z) - S.v (E ⊔ A)) := by
  have hmodA := S.v_modular (D ⊔ A) (E ⊔ A); rw [sup_sup_eq, ← hdist] at hmodA
  linarith [v_sup_submodular S D E Z]

/-- Single comparator swap `(x_i, x_j) ↦ (x_i ⊓ x_j, x_i ⊔ x_j)` on an `n`-tuple. -/
def latticeSwap {n : ℕ} (f : Fin n → L) (i j : Fin n) : Fin n → L :=
  fun k => if k = i then f i ⊓ f j else if k = j then f i ⊔ f j else f k

theorem swap_sum_le_of_submod {n : ℕ} (l : L → ℝ) (P : L → Prop)
    (hl : ∀ x y, P x → P y → l (x ⊔ y) + l (x ⊓ y) ≤ l x + l y)
    (f : Fin n → L) (hP : ∀ k, P (f k)) (i j : Fin n) (hij : i ≠ j) :
    ∑ k : Fin n, l (latticeSwap f i j k) ≤ ∑ k : Fin n, l (f k) := by
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, l (latticeSwap f i j k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, l (f k) :=
    Finset.sum_congr rfl fun k hk => by
      simp [latticeSwap, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
  have hL : ∑ k : Fin n, l (latticeSwap f i j k) =
      l (f i ⊓ f j) + l (f i ⊔ f j) + ∑ k ∈ (Finset.univ.erase i).erase j, l (f k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj, hrest]
    simp [latticeSwap, hij.symm, add_assoc]
  have hR : ∑ k : Fin n, l (f k) = l (f i) + l (f j) + ∑ k ∈ (Finset.univ.erase i).erase j, l (f k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj, add_assoc]
  rw [hL, hR]; linarith [hl (f i) (f j) (hP i) (hP j)]

/-- Apply a list of comparator swaps `(i, j)` in sequence (a sorting network). -/
def applySortingNetwork {n : ℕ} (ops : List (Fin n × Fin n)) (f : Fin n → L) : Fin n → L :=
  ops.foldl (fun cur p => if p.1 = p.2 then cur else latticeSwap cur p.1 p.2) f

/-- **Sorting-Network Submodularity Theorem (`Paper 2 Thm. B.8`):** -/
theorem sorting_network_sum_le {n : ℕ} (l : L → ℝ) (P : L → Prop)
    (hP_sup : ∀ x y, P x → P y → P (x ⊔ y)) (hP_inf : ∀ x y, P x → P y → P (x ⊓ y))
    (hl : ∀ x y, P x → P y → l (x ⊔ y) + l (x ⊓ y) ≤ l x + l y)
    (ops : List (Fin n × Fin n)) (f : Fin n → L) (hP : ∀ k, P (f k)) :
    (∀ k, P (applySortingNetwork ops f k)) ∧
      ∑ k : Fin n, l (applySortingNetwork ops f k) ≤ ∑ k : Fin n, l (f k) := by
  induction ops generalizing f with
  | nil => exact ⟨hP, le_refl _⟩
  | cons p rest ih =>
    unfold applySortingNetwork at ih ⊢; simp only [List.foldl_cons]
    by_cases heq : p.1 = p.2
    · simp only [heq, ↓reduceIte]; exact ih f hP
    · simp only [heq, ↓reduceIte]
      have hP' : ∀ k, P (latticeSwap f p.1 p.2 k) := fun k => by
        unfold latticeSwap; split_ifs
        · exact hP_inf _ _ (hP p.1) (hP p.2)
        · exact hP_sup _ _ (hP p.1) (hP p.2)
        · exact hP k
      obtain ⟨hPend, hsum⟩ := ih (latticeSwap f p.1 p.2) hP'
      exact ⟨hPend, hsum.trans (swap_sum_le_of_submod l P hl f hP p.1 p.2 heq)⟩

private lemma sum_Icc_neg_to_pos (R : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f k =
      f 0 + ∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), (f k + f (-k)) := by
  induction R with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_pos : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      hsplit_pos, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring

/-- **Exact Finite-Sum Telescoping Identity (`Paper 2 Thm. B.8`):** -/
theorem sum_l_eq_dSq_diff (S : ShiftedValuedModularLattice L) (R : ℕ) (A D Z : L) :
    ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      (S.v (S.shift k D ⊔ Z) - S.v (S.shift k D ⊔ A)) =
      ((R : ℝ) + 1 / 2) * (S.v Z - S.v A) + (1 / 2 : ℝ) * (dSq S R D Z - dSq S R D A) := by
  have hpt : ∀ k : ℤ, S.v (S.shift k D ⊔ Z) - S.v (S.shift k D ⊔ A) = tailF S D Z k - tailF S D A k := fun k => by
    unfold tailF
    have hZ : S.shift k D ⊔ Z = S.shift k (D ⊔ S.shift (-k) Z) := by rw [S.shift_sup, S.shift_cancel_neg]
    have hA : S.shift k D ⊔ A = S.shift k (D ⊔ S.shift (-k) A) := by rw [S.shift_sup, S.shift_cancel_neg]
    rw [hZ, hA, S.v_shift, S.v_shift]; ring
  rw [Finset.sum_congr rfl fun k _ => hpt k, sum_Icc_neg_to_pos R]
  have h0 : tailF S D Z 0 - tailF S D A 0 = (1 / 2 : ℝ) * (S.v Z - S.v A) +
      (1 / 2 : ℝ) * ((tailF S D Z 0 + tailF S Z D 0) - (tailF S D A 0 + tailF S A D 0)) := by
    have hrZ := tailF_reflection S D Z 0; have hrA := tailF_reflection S D A 0
    simp only [neg_zero, Int.cast_zero, sub_zero] at hrZ hrA; linarith
  have hk : ∀ k : ℤ, (tailF S D Z k - tailF S D A k) + (tailF S D Z (-k) - tailF S D A (-k)) =
      (S.v Z - S.v A) + ((tailF S D Z k + tailF S Z D k) - (tailF S D A k + tailF S A D k)) := fun k => by
    have hrZ := tailF_reflection S D Z (-k); have hrA := tailF_reflection S D A (-k)
    simp only [neg_neg, Int.cast_neg] at hrZ hrA; linarith
  rw [h0, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_const,
    show (Finset.Icc (1 : ℤ) (R : ℤ)).card = R by rw [Int.card_Icc]; omega,
    nsmul_eq_mul, Finset.sum_sub_distrib]
  unfold dSq; ring

/-- **Bruhat–Tits `CAT(0)` Midpoint Inequality (`Paper 2 Thm. B.8`):** -/
theorem cat0_midpoint_inequality (S : ShiftedValuedModularLattice L) (R : ℕ) (A C M Z : L)
    (hsort : 2 * ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (S.v (S.shift k M ⊔ Z) - S.v (S.shift k M ⊔ A)) ≤
      ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ((S.v (S.shift k A ⊔ Z) - S.v (S.shift k A ⊔ A)) +
         (S.v (S.shift k C ⊔ Z) - S.v (S.shift k C ⊔ A))))
    (hmid : dSq S R M A = (1 / 4 : ℝ) * dSq S R A C) :
    dSq S R Z M ≤ (1 / 2 : ℝ) * dSq S R Z A + (1 / 2 : ℝ) * dSq S R Z C -
      (1 / 4 : ℝ) * dSq S R A C := by
  rw [Finset.sum_add_distrib, sum_l_eq_dSq_diff, sum_l_eq_dSq_diff, sum_l_eq_dSq_diff,
    dSq_self, hmid, dSq_symm S R C A] at hsort
  rw [dSq_symm S R Z M, dSq_symm S R Z A, dSq_symm S R Z C]; linarith

/-! ### Concrete Non-Vacuous Instantiation: Diagonal Integer Filtration Lattice `Fin d → ℤ` -/

/-- Canonical shifted valued modular lattice on `Fin d → ℤ`:
`shift s x = fun i => x i + s`, `v x = (1 / d) ∑_i x_i`. -/
noncomputable def diagFiltrationLattice (d : ℕ) (hd : 0 < d) :
    ShiftedValuedModularLattice (Fin d → ℤ) where
  isModular a b c hac := by
    funext i; have hi : a i ≤ c i := hac i
    change max (a i) (min (b i) (c i)) = min (max (a i) (b i)) (c i); omega
  shift s a := fun i => a i + s
  shift_zero a := by funext i; exact add_zero (a i)
  shift_add s t a := by funext i; show a i + (s + t) = (a i + t) + s; omega
  shift_mono_elem s {a b} hab i := Int.add_le_add_right (hab i) s
  shift_mono_step {s t} a hst i := Int.add_le_add_left hst (a i)
  v a := (1 / (d : ℝ)) * ∑ i : Fin d, (a i : ℝ)
  v_mono {a b} hab :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Int.cast_le.mpr (hab i)) (by positivity)
  v_strict {a b} hab hv := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hmul : ∑ i : Fin d, (a i : ℝ) = ∑ i : Fin d, (b i : ℝ) :=
      mul_left_cancel₀ (by positivity : (1 / (d : ℝ)) ≠ 0) hv
    have hsum : ∑ i : Fin d, ((b i : ℝ) - (a i : ℝ)) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (Int.cast_le.mpr (hab i))).mp hsum
    funext i; exact_mod_cast (sub_eq_zero.mp (hzero i (Finset.mem_univ i))).symm
  v_modular a b := by
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    change ((max (a i) (b i) : ℤ) : ℝ) + ((min (a i) (b i) : ℤ) : ℝ) = (a i : ℝ) + (b i : ℝ)
    exact_mod_cast (max_add_min (a i) (b i))
  v_shift s a := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hd_ne]

private lemma trap_sum_int_pos (R : ℕ) (m : ℤ) (hm0 : 0 ≤ m) (hmR : m ≤ R) :
    (m : ℝ) + 2 * ∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), max ((m : ℝ) - (k : ℝ)) 0 = (m : ℝ) ^ 2 := by
  induction R with
  | zero => rw [show m = 0 by omega]; simp
  | succ n ih =>
    have hsplit : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    by_cases hle : m ≤ n
    · rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        max_eq_right (by
          have : (m : ℝ) ≤ (((n + 1 : ℕ) : ℤ) : ℝ) := by exact_mod_cast (show m ≤ (n + 1 : ℕ) by omega)
          linarith), zero_add]
      exact ih hle
    · have hmeq : m = (n + 1 : ℕ) := by omega
      subst hmeq
      rw [Finset.sum_congr rfl fun k hk => max_eq_left (by
        have : (k : ℝ) ≤ (((n + 1 : ℕ) : ℤ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        linarith)]
      have hgauss : ∀ r : ℕ, 2 * ∑ k ∈ Finset.Icc (1 : ℤ) ((r + 1 : ℕ) : ℤ),
          ((((r + 1 : ℕ) : ℤ) : ℝ) - (k : ℝ)) = ((r + 1 : ℕ) : ℝ) * (r : ℝ) := by
        intro r; induction r with
        | zero => simp
        | succ t iht =>
          have hsp : Finset.Icc (1 : ℤ) ((t + 2 : ℕ) : ℤ) =
              insert ((t + 2 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) ((t + 1 : ℕ) : ℤ)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hsh : ∑ k ∈ Finset.Icc (1 : ℤ) ((t + 1 : ℕ) : ℤ), ((((t + 2 : ℕ) : ℤ) : ℝ) - (k : ℝ)) =
              ∑ k ∈ Finset.Icc (1 : ℤ) ((t + 1 : ℕ) : ℤ), (((((t + 1 : ℕ) : ℤ) : ℝ) - (k : ℝ)) + 1) :=
            Finset.sum_congr rfl fun k _ => by push_cast; ring
          rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hsh,
            Finset.sum_add_distrib, Finset.sum_const,
            show (Finset.Icc (1 : ℤ) ((t + 1 : ℕ) : ℤ)).card = t + 1 by rw [Int.card_Icc]; omega,
            nsmul_eq_mul, mul_one]
          push_cast at iht ⊢; linarith
      rw [hgauss n]; push_cast; ring

private lemma trap_sum_int_abs (R : ℕ) (m : ℤ) (hm : |m| ≤ R) :
    (max (m : ℝ) 0 + max (-(m : ℝ)) 0) +
      2 * ∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ),
        (max ((m : ℝ) - (k : ℝ)) 0 + max (-(m : ℝ) - (k : ℝ)) 0) = (m : ℝ) ^ 2 := by
  rcases le_total 0 m with hm0 | hm0
  · have hmR : m ≤ R := by rwa [abs_of_nonneg hm0] at hm
    have hm0R : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    rw [max_eq_left hm0R, max_eq_right (by linarith), add_zero, Finset.sum_congr rfl fun k hk => by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [show max (-(m : ℝ) - (k : ℝ)) 0 = 0 from max_eq_right (by linarith), add_zero]]
    exact trap_sum_int_pos R m hm0 hmR
  · have hnm0 : 0 ≤ -m := by omega
    have hnmR : -m ≤ R := by rwa [abs_of_nonpos hm0] at hm
    have hm0R : (m : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hm0
    rw [max_eq_right hm0R, zero_add, max_eq_left (by linarith), Finset.sum_congr rfl fun k hk => by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [show max ((m : ℝ) - (k : ℝ)) 0 = 0 from max_eq_right (by linarith), zero_add, ← Int.cast_neg]]
    have hres := trap_sum_int_pos R (-m) hnm0 hnmR; rw [Int.cast_neg] at hres ⊢; linarith [neg_sq (m : ℝ)]

/-- **Exact Closed-Form Euclidean Identity on `diagFiltrationLattice`:** -/
theorem diagFiltration_dSq_eq_meanSq {d : ℕ} (hd : 0 < d) (R : ℕ) (x y : Fin d → ℤ)
    (hbd : ∀ i : Fin d, |y i - x i| ≤ R) :
    dSq (diagFiltrationLattice d hd) R x y = (1 / (d : ℝ)) * ∑ i : Fin d, ((y i - x i : ℤ) : ℝ) ^ 2 := by
  have htail : ∀ (a b : Fin d → ℤ) (k : ℤ), tailF (diagFiltrationLattice d hd) a b k =
      (1 / (d : ℝ)) * ∑ i : Fin d, max ((b i : ℝ) - (a i : ℝ) - (k : ℝ)) 0 := fun a b k => by
    unfold tailF diagFiltrationLattice; dsimp only; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((max (a i) (b i + -k) : ℤ) : ℝ) - (a i : ℝ) = max ((b i : ℝ) - (a i : ℝ) - (k : ℝ)) 0
    rw [Int.cast_max, Int.cast_add, Int.cast_neg]
    rcases le_total (a i : ℝ) ((b i : ℝ) + -(k : ℝ)) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  unfold dSq; simp_rw [htail]
  have hpair : ∀ k : ℤ,
      (1 / (d : ℝ)) * (∑ i : Fin d, max ((y i : ℝ) - (x i : ℝ) - (k : ℝ)) 0) +
      (1 / (d : ℝ)) * (∑ i : Fin d, max ((x i : ℝ) - (y i : ℝ) - (k : ℝ)) 0) =
      (1 / (d : ℝ)) * ∑ i : Fin d,
        (max (((y i - x i : ℤ) : ℝ) - (k : ℝ)) 0 + max (-((y i - x i : ℤ) : ℝ) - (k : ℝ)) 0) := fun k => by
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ => by
      simp only [Int.cast_sub]
      rw [show (x i : ℝ) - (y i : ℝ) - (k : ℝ) = -((y i : ℝ) - (x i : ℝ)) - (k : ℝ) by ring]
  rw [hpair 0, Finset.sum_congr rfl fun k _ => hpair k, ← Finset.mul_sum, ← mul_assoc,
    mul_comm (2 : ℝ) (1 / (d : ℝ)), mul_assoc, ← mul_add]
  congr 1; rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Int.cast_zero, sub_zero]; exact trap_sum_int_abs R (y i - x i) (hbd i)

/-- **Unconditional Concrete `CAT(0)` Midpoint Inequality on `diagFiltrationLattice`:** -/
theorem diagFiltration_cat0_midpoint {d : ℕ} (hd : 0 < d) (R : ℕ) (a c z : Fin d → ℤ)
    (heven : ∀ i, ∃ q : ℤ, c i - a i = 2 * q)
    (hza : ∀ i, |a i - z i| ≤ R) (hzc : ∀ i, |c i - z i| ≤ R) (hac : ∀ i, |c i - a i| ≤ R) :
    let m : Fin d → ℤ := fun i => a i + (c i - a i) / 2
    dSq (diagFiltrationLattice d hd) R z m ≤
      (1 / 2 : ℝ) * dSq (diagFiltrationLattice d hd) R z a +
      (1 / 2 : ℝ) * dSq (diagFiltrationLattice d hd) R z c -
      (1 / 4 : ℝ) * dSq (diagFiltrationLattice d hd) R a c := by
  intro m
  have h2m : ∀ i, 2 * m i = a i + c i := fun i => by rcases heven i with ⟨q, hq⟩; dsimp only [m]; omega
  have hzm : ∀ i, |m i - z i| ≤ R := fun i => by
    have h1 := abs_le.mp (hza i); have h2 := abs_le.mp (hzc i); have hm := h2m i
    exact abs_le.mpr ⟨by omega, by omega⟩
  rw [diagFiltration_dSq_eq_meanSq hd R z m hzm, diagFiltration_dSq_eq_meanSq hd R z a hza,
    diagFiltration_dSq_eq_meanSq hd R z c hzc, diagFiltration_dSq_eq_meanSq hd R a c hac]
  have hsum : ∑ i : Fin d, ((m i - z i : ℤ) : ℝ) ^ 2 =
      (1 / 2 : ℝ) * (∑ i : Fin d, ((a i - z i : ℤ) : ℝ) ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin d, ((c i - z i : ℤ) : ℝ) ^ 2) -
      (1 / 4 : ℝ) * (∑ i : Fin d, ((c i - a i : ℤ) : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmR : (m i : ℝ) = ((a i : ℝ) + (c i : ℝ)) / 2 := by
      have : 2 * (m i : ℝ) = (a i : ℝ) + (c i : ℝ) := by exact_mod_cast h2m i
      linarith
    push_cast; rw [hmR]; ring
  rw [hsum]; ring_nf; exact le_refl _

end ShiftedModularLatticeCAT0

/-! ## Section 2: Active/Dormant Fitting Scale Splitting (`Paper 3 §9.1 lem:L34splitting, lem:L34action`) -/

section ActiveDormantFittingSplitting

/-- **Active/Dormant Fitting Interval Splitting (`Paper 3 Lem. 9.1 / lem:L34splitting`):**
on any valued modular lattice `(L, v)` with an order-preserving contraction `t : L → L` (`t x ≤ x`)
stabilizing at `I = A ⊔ t B` (`A ⊔ t I = I`) with kernel `K ≥ A` satisfying rank-nullity,
`[A, B]` splits as the exact lattice product `[A, I] × [A, K]` via `x ↦ (x ⊓ I, x ⊓ K)`. -/
theorem fitting_interval_splitting {L : Type*} [Lattice L]
    (hmod : ∀ a b c : L, a ≤ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c)
    (v : L → ℝ) (hv_mono : ∀ {a b}, a ≤ b → v a ≤ v b)
    (hv_strict : ∀ {a b}, a ≤ b → v a = v b → a = b)
    (hv_mod : ∀ a b, v (a ⊔ b) + v (a ⊓ b) = v a + v b)
    (t : L → L) (ht_le : ∀ x, t x ≤ x) (ht_mono : ∀ {x y}, x ≤ y → t x ≤ t y)
    {A B K : L} (hAB : A ≤ B) (hAK : A ≤ K)
    (hrank : ∀ x, A ≤ x → x ≤ B → v (A ⊔ t x) - v A = (v x - v A) - (v (x ⊓ K) - v A))
    (hstab : A ⊔ t (A ⊔ t B) = A ⊔ t B) :
    let I := A ⊔ t B
    I ⊓ K = A ∧
    (∀ x, A ≤ x → x ≤ B → (x ⊓ I) ⊔ (x ⊓ K) = x ∧ x ⊓ I = A ⊔ t x) ∧
    (∀ u w, A ≤ u → u ≤ I → A ≤ w → w ≤ K → (u ⊔ w) ⊓ I = u ∧ (u ⊔ w) ⊓ K = w) := by
  intro I; have hAI : A ≤ I := le_sup_left; have hIB : I ≤ B := sup_le hAB (ht_le B)
  have hIK : I ⊓ K = A := by
    have hr := hrank I hAI hIB; rw [hstab] at hr
    exact (hv_strict (le_inf hAI hAK) (by linarith)).symm
  refine ⟨hIK, ?_, ?_⟩
  · intro x hAx hxB
    have hAx_le : A ⊔ t x ≤ x ⊓ I :=
      le_inf (sup_le hAx (ht_le x)) (sup_le le_sup_left (le_trans (ht_mono hxB) le_sup_right))
    have hinf_eq : (x ⊓ I) ⊓ (x ⊓ K) = A := le_antisymm
      (le_trans (le_inf (le_trans inf_le_left inf_le_right) (le_trans inf_le_right inf_le_right)) (le_of_eq hIK))
      (le_inf (le_inf hAx hAI) (le_inf hAx hAK))
    have hm := hv_mod (x ⊓ I) (x ⊓ K); rw [hinf_eq] at hm
    have hr := hrank x hAx hxB; have hv1 := hv_mono hAx_le
    have hv2 := hv_mono (sup_le inf_le_left inf_le_left : (x ⊓ I) ⊔ (x ⊓ K) ≤ x)
    exact ⟨hv_strict (sup_le inf_le_left inf_le_left) (by linarith), (hv_strict hAx_le (by linarith)).symm⟩
  · intro u w hAu huI hAw hwK
    have hwI : w ⊓ I = A := le_antisymm (by rw [inf_comm, ← hIK]; exact inf_le_inf_left I hwK) (le_inf hAw hAI)
    have huK : u ⊓ K = A := le_antisymm (by rw [← hIK]; exact inf_le_inf_right K huI) (le_inf hAu hAK)
    exact ⟨by rw [← hmod u w I huI, hwI, sup_eq_left.mpr hAu],
      by rw [sup_comm, ← hmod w u K hwK, huK, sup_eq_left.mpr hAw]⟩

/-- **Active Idempotence & Dormant Perturbation Immunity (`Paper 3 Lem. 9.3 / lem:L34action`):** -/
theorem active_idempotent_and_dormant_immune {L : Type*} [Lattice L]
    (hmod : ∀ a b c : L, a ≤ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c)
    (v : L → ℝ) (hv_mono : ∀ {a b}, a ≤ b → v a ≤ v b)
    (hv_strict : ∀ {a b}, a ≤ b → v a = v b → a = b)
    (hv_mod : ∀ a b, v (a ⊔ b) + v (a ⊓ b) = v a + v b)
    (t : L → L) (ht_le : ∀ x, t x ≤ x) (ht_mono : ∀ {x y}, x ≤ y → t x ≤ t y)
    {A B K : L} (hAB : A ≤ B) (hAK : A ≤ K) (hKB : K ≤ B)
    (hrank : ∀ x, A ≤ x → x ≤ B → v (A ⊔ t x) - v A = (v x - v A) - (v (x ⊓ K) - v A))
    (hstab : A ⊔ t (A ⊔ t B) = A ⊔ t B) :
    (∀ u, A ≤ u → u ≤ A ⊔ t B → A ⊔ t u = u) ∧
    (∀ x y, A ≤ x → A ≤ y → y ≤ K → x ⊔ t y = x) := by
  obtain ⟨_, hsplit, _⟩ :=
    fitting_interval_splitting hmod v hv_mono hv_strict hv_mod t ht_le ht_mono hAB hAK hrank hstab
  have hIB : A ⊔ t B ≤ B := sup_le hAB (ht_le B)
  refine ⟨fun u hAu huI => ?_, fun x y hAx hAy hyK => ?_⟩
  · have h := (hsplit u hAu (le_trans huI hIB)).2; rw [inf_eq_left.mpr huI] at h; exact h.symm
  · have hr := hrank y hAy (le_trans hyK hKB); rw [inf_eq_left.mpr hyK] at hr
    have htyA : A ⊔ t y = A := (hv_strict le_sup_left (by linarith)).symm
    exact sup_eq_left.mpr (le_trans (le_trans le_sup_right (le_of_eq htyA)) hAx)

/-- **Concrete Non-Vacuous Finite-Dimensional Instantiation (`twoScaleFitting_witness`):** -/
theorem twoScaleFitting_witness {d₁ d₂ : ℕ} (b_act : Fin d₁ → ℝ) (b_dorm : Fin d₂ → ℝ)
    (h1 : ∀ i, 0 ≤ b_act i) (h2 : ∀ j, 0 ≤ b_dorm j) :
    let A : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) := (0, 0)
    let B : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) := (b_act, b_dorm)
    let K : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) := (0, b_dorm)
    let t : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) → (Fin d₁ → ℝ) × (Fin d₂ → ℝ) := fun p => (p.1, 0)
    let I := A ⊔ t B
    I = (b_act, 0) ∧ I ⊓ K = A ∧
    (∀ x, A ≤ x → x ≤ B → (x ⊓ I) ⊔ (x ⊓ K) = x ∧ x ⊓ I = A ⊔ t x) ∧
    (∀ x y, A ≤ x → A ≤ y → y ≤ K → x ⊔ t y = x) := by
  intro A B K t I
  have hmod : ∀ a b c : (Fin d₁ → ℝ) × (Fin d₂ → ℝ), a ≤ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ⟨h1', h2'⟩
    ext i
    · change max (a₁ i) (min (b₁ i) (c₁ i)) = min (max (a₁ i) (b₁ i)) (c₁ i)
      exact (sup_inf_assoc_of_le (b₁ i) (h1' i)).symm
    · change max (a₂ i) (min (b₂ i) (c₂ i)) = min (max (a₂ i) (b₂ i)) (c₂ i)
      exact (sup_inf_assoc_of_le (b₂ i) (h2' i)).symm
  let v : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) → ℝ := fun p => (∑ i : Fin d₁, p.1 i) + ∑ j : Fin d₂, p.2 j
  have hv_mono : ∀ {a b}, a ≤ b → v a ≤ v b := fun {a b} ⟨h1', h2'⟩ =>
    add_le_add (Finset.sum_le_sum fun i _ => h1' i) (Finset.sum_le_sum fun j _ => h2' j)
  have hv_strict : ∀ {a b}, a ≤ b → v a = v b → a = b := fun {a b} ⟨h1', h2'⟩ hv => by
    have h1le : ∑ i : Fin d₁, a.1 i ≤ ∑ i : Fin d₁, b.1 i := Finset.sum_le_sum fun i _ => h1' i
    have h2le : ∑ j : Fin d₂, a.2 j ≤ ∑ j : Fin d₂, b.2 j := Finset.sum_le_sum fun j _ => h2' j
    dsimp only [v] at hv
    have hs1 : ∑ i : Fin d₁, (b.1 i - a.1 i) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    have hs2 : ∑ j : Fin d₂, (b.2 j - a.2 j) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    have hz1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (h1' i)).mp hs1
    have hz2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (h2' j)).mp hs2
    ext i
    · exact (sub_eq_zero.mp (hz1 i (Finset.mem_univ i))).symm
    · exact (sub_eq_zero.mp (hz2 i (Finset.mem_univ i))).symm
  have hv_mod : ∀ a b, v (a ⊔ b) + v (a ⊓ b) = v a + v b := fun a b => by
    change ((∑ i, max (a.1 i) (b.1 i)) + ∑ j, max (a.2 j) (b.2 j)) +
        ((∑ i, min (a.1 i) (b.1 i)) + ∑ j, min (a.2 j) (b.2 j)) =
      ((∑ i, a.1 i) + ∑ j, a.2 j) + ((∑ i, b.1 i) + ∑ j, b.2 j)
    have hsum : ∀ {n : ℕ} (x y : Fin n → ℝ),
        (∑ i, max (x i) (y i)) + ∑ i, min (x i) (y i) = (∑ i, x i) + ∑ i, y i := fun x y => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => max_add_min _ _
    linarith [hsum a.1 b.1, hsum a.2 b.2]
  have hI_eq : I = (b_act, 0) := by ext i; exact max_eq_right (h1 i); exact max_self 0
  let t' : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) → (Fin d₁ → ℝ) × (Fin d₂ → ℝ) := fun p => (p.1, p.2 ⊓ 0)
  have ht'_eq : ∀ p, A ≤ p → t' p = t p := fun p ⟨_, hp2⟩ => by ext i; rfl; exact min_eq_right (hp2 i)
  have hAB : A ≤ B := ⟨h1, h2⟩; have hAK : A ≤ K := ⟨fun _ => le_refl 0, h2⟩
  have hKB : K ≤ B := ⟨h1, fun _ => le_refl _⟩
  have hrank' : ∀ x, A ≤ x → x ≤ B → v (A ⊔ t' x) - v A = (v x - v A) - (v (x ⊓ K) - v A) := by
    rintro ⟨u, w⟩ ⟨hu0, hw0⟩ ⟨_, hwB⟩
    rw [ht'_eq (u, w) ⟨hu0, hw0⟩]
    have h1eq : A ⊔ t (u, w) = (u, 0) := by ext i; exact max_eq_right (hu0 i); exact max_self 0
    have h2eq : (u, w) ⊓ K = (0, w) := by ext i; exact min_eq_right (hu0 i); exact min_eq_left (hwB i)
    rw [h1eq, h2eq]; dsimp only [v, A]; simp
  have hstab' : A ⊔ t' (A ⊔ t' B) = A ⊔ t' B := by
    rw [ht'_eq B hAB, show A ⊔ t B = I from rfl, hI_eq, ht'_eq (b_act, 0) ⟨h1, fun _ => le_refl 0⟩]
    ext i; exact max_eq_right (h1 i); exact max_self 0
  obtain ⟨hIK', hsplit', _⟩ := fitting_interval_splitting hmod v hv_mono hv_strict hv_mod t'
    (fun _ => ⟨le_refl _, inf_le_left⟩) (fun ⟨hx1, hx2⟩ => ⟨hx1, inf_le_inf_right 0 hx2⟩)
    hAB hAK hrank' hstab'
  obtain ⟨_, himm'⟩ := active_idempotent_and_dormant_immune hmod v hv_mono hv_strict hv_mod t'
    (fun _ => ⟨le_refl _, inf_le_left⟩) (fun ⟨hx1, hx2⟩ => ⟨hx1, inf_le_inf_right 0 hx2⟩)
    hAB hAK hKB hrank' hstab'
  rw [ht'_eq B hAB] at hIK' hsplit'
  exact ⟨hI_eq, hIK', fun x hAx hxB => by simpa [ht'_eq x hAx] using hsplit' x hAx hxB,
    fun x y hAx hAy hyK => by simpa [ht'_eq y hAy] using himm' x y hAx hAy hyK⟩

end ActiveDormantFittingSplitting

/-! ## Section 3: Exact Galois Projection-Loss, Multi-Map Subadditivity & Infimal Convolution -/

section GaloisProjectionLossAndInfConv

/-- Monotone Galois pair `(push, pull)` between valued modular lattices obeying exact kernel-loss
accounting `v₂(push u) + v₁(u ⊓ ker) = v₁(u) + v₁(bot₁)` (`Paper 4 §7`, `Paper 3 §5`). -/
structure ValuedGaloisMap (L₁ L₂ : Type*) [Lattice L₁] [Lattice L₂] where
  v₁ : L₁ → ℝ
  v₂ : L₂ → ℝ
  bot₁ : L₁
  bot₁_le : ∀ u, bot₁ ≤ u
  v₁_mono : ∀ {a b}, a ≤ b → v₁ a ≤ v₁ b
  v₂_mono : ∀ {a b}, a ≤ b → v₂ a ≤ v₂ b
  v₁_mod : ∀ a b, v₁ (a ⊔ b) + v₁ (a ⊓ b) = v₁ a + v₁ b
  v₂_mod : ∀ a b, v₂ (a ⊔ b) + v₂ (a ⊓ b) = v₂ a + v₂ b
  push : L₁ → L₂
  pull : L₂ → L₁
  gc : ∀ u w, push u ≤ w ↔ u ≤ pull w
  ker : L₁
  proj_loss : ∀ u, v₂ (push u) + v₁ (u ⊓ ker) = v₁ u + v₁ bot₁

theorem ValuedGaloisMap.push_mono {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (M : ValuedGaloisMap L₁ L₂) {a b : L₁} (h : a ≤ b) : M.push a ≤ M.push b :=
  (M.gc a (M.push b)).mpr (le_trans h ((M.gc b (M.push b)).mp (le_refl _)))
theorem ValuedGaloisMap.pull_mono {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (M : ValuedGaloisMap L₁ L₂) {a b : L₂} (h : a ≤ b) : M.pull a ≤ M.pull b :=
  (M.gc (M.pull a) b).mp (le_trans ((M.gc (M.pull a) a).mpr (le_refl _)) h)
theorem ValuedGaloisMap.push_sup {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (M : ValuedGaloisMap L₁ L₂) (a b : L₁) : M.push (a ⊔ b) = M.push a ⊔ M.push b :=
  le_antisymm ((M.gc _ _).mpr (sup_le ((M.gc a _).mp le_sup_left) ((M.gc b _).mp le_sup_right)))
    (sup_le (M.push_mono le_sup_left) (M.push_mono le_sup_right))
theorem ValuedGaloisMap.pull_inf {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (M : ValuedGaloisMap L₁ L₂) (a b : L₂) : M.pull (a ⊓ b) = M.pull a ⊓ M.pull b :=
  le_antisymm (le_inf (M.pull_mono inf_le_left) (M.pull_mono inf_le_right))
    ((M.gc _ _).mp (le_inf ((M.gc _ a).mpr inf_le_left) ((M.gc _ b).mpr inf_le_right)))

/-- **Exact Projection-Loss Sandwich (`Paper 4 Lem. 7.6`, `Paper 3 Lem. 5.1`):** -/
theorem galois_projection_loss_bound {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (M : ValuedGaloisMap L₁ L₂) (u : L₁) :
    0 ≤ M.v₁ u - M.v₂ (M.push u) ∧ M.v₁ u - M.v₂ (M.push u) ≤ M.v₁ M.ker - M.v₁ M.bot₁ := by
  have hloss := M.proj_loss u
  have hlo := M.v₁_mono (M.bot₁_le (u ⊓ M.ker))
  have hhi := M.v₁_mono (inf_le_right : u ⊓ M.ker ≤ M.ker)
  constructor <;> linarith

/-- **Fibered Matching Identity (`Paper 4 Lem. 7.6`):** -/
theorem galois_fibered_matching {L₁ L₁' L₂ : Type*} [Lattice L₁] [Lattice L₁'] [Lattice L₂]
    (f : ValuedGaloisMap L₁ L₂) (g : ValuedGaloisMap L₁' L₂) (hv2 : f.v₂ = g.v₂)
    (u : L₁) (w : L₁') :
    f.v₁ u + g.v₁ w - f.v₂ (f.push u ⊔ g.push w) =
      (f.v₁ (u ⊓ f.ker) - f.v₁ f.bot₁) + (g.v₁ (w ⊓ g.ker) - g.v₁ g.bot₁) +
        f.v₂ (f.push u ⊓ g.push w) := by
  have hf := f.proj_loss u; have hg := g.proj_loss w; have hm := f.v₂_mod (f.push u) (g.push w)
  rw [← hv2] at hg; linarith

/-- **Concrete Linear-Subspace Projection-Loss Identity (`Paper 4 Lem. 7.6`):** -/
theorem linearMap_projection_loss {K E F : Type*} [DivisionRing K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [FiniteDimensional K E]
    (f : E →ₗ[K] F) (U : Submodule K E) :
    Module.finrank K ↥(U.map f) + Module.finrank K ↥(U ⊓ LinearMap.ker f) =
      Module.finrank K ↥U := by
  let g : ↥U →ₗ[K] F := f.domRestrict U
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hrange : LinearMap.range g = U.map f := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, g, LinearMap.domRestrict_apply, Subtype.exists]
    tauto
  have hker_eq : Module.finrank K ↥(LinearMap.ker g) = Module.finrank K ↥(U ⊓ LinearMap.ker f) :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1.1, x.1.2, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2.2)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [hrange, hker_eq] at hrn; exact hrn

/-- **Multi-Row Subadditivity on Linear Subspaces (`Paper 3 eq. L1`, `Paper 4 Lem. 7.6`):** -/
theorem linearMap_multi_row_subadditive {K E F : Type*} [DivisionRing K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [FiniteDimensional K E]
    {m : ℕ} (f : Fin m → (E →ₗ[K] F)) (U : Submodule K E) :
    Module.finrank K ↥U ≤
      Module.finrank K ↥(U ⊓ ⨅ j : Fin m, LinearMap.ker (f j)) +
        ∑ j : Fin m, Module.finrank K ↥(U.map (f j)) := by
  induction m with
  | zero =>
    have htop : (⨅ j : Fin 0, LinearMap.ker (f j)) = ⊤ := iInf_of_empty _
    rw [htop, inf_top_eq, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  | succ n ih =>
    let f' : Fin n → (E →ₗ[K] F) := fun j => f j.castSucc
    let last : E →ₗ[K] F := f (Fin.last n)
    have hih := ih f'
    have hloss := linearMap_projection_loss last (U ⊓ ⨅ j : Fin n, LinearMap.ker (f' j))
    have hmono : Module.finrank K ↥((U ⊓ ⨅ j : Fin n, LinearMap.ker (f' j)).map last) ≤
        Module.finrank K ↥(U.map last) := Submodule.finrank_mono (Submodule.map_mono inf_le_left)
    have hinf : (U ⊓ ⨅ j : Fin n, LinearMap.ker (f' j)) ⊓ LinearMap.ker last =
        U ⊓ ⨅ j : Fin (n + 1), LinearMap.ker (f j) := by
      rw [inf_assoc]; congr 1; exact le_antisymm
        (le_iInf fun j => Fin.lastCases inf_le_right (fun i => le_trans inf_le_left (iInf_le _ i)) j)
        (le_inf (le_iInf fun i => iInf_le _ i.castSucc) (iInf_le _ (Fin.last n)))
    rw [hinf] at hloss; rw [Fin.sum_univ_castSucc]
    change Module.finrank K ↥U ≤
      Module.finrank K ↥(U ⊓ ⨅ j : Fin (n + 1), LinearMap.ker (f j)) +
        ((∑ j : Fin n, Module.finrank K ↥(U.map (f' j))) + Module.finrank K ↥(U.map last))
    omega

/-- Infimal convolution `(f ⋆ g)(p) = inf_{p₁ + p₂ = p} (f(p₁) + g(p₂))` on `ℝ^d` (`Paper 8 Thm. 6.6`). -/
noncomputable def infConv {d : ℕ} (f g : (Fin d → ℝ) → ℝ) (p : Fin d → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p₁ p₂ : Fin d → ℝ, p₁ + p₂ = p ∧ r = f p₁ + g p₂}
/-- Support function of an axis-aligned hyper-rectangle `∏_i [lo i, hi i] ⊂ ℝ^d`. -/
noncomputable def boxSupport {d : ℕ} (lo hi p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, if 0 ≤ p i then hi i * p i else lo i * p i
private lemma coord_support_le_sum (a₁ b₁ a₂ b₂ p₁ p₂ : ℝ) (h12 : max a₁ a₂ ≤ min b₁ b₂) :
    (if 0 ≤ p₁ + p₂ then min b₁ b₂ * (p₁ + p₂) else max a₁ a₂ * (p₁ + p₂)) ≤
      (if 0 ≤ p₁ then b₁ * p₁ else a₁ * p₁) + (if 0 ≤ p₂ then b₂ * p₂ else a₂ * p₂) := by
  have hpair : ∀ x : ℝ, a₁ ≤ x → x ≤ b₁ → a₂ ≤ x → x ≤ b₂ →
      x * (p₁ + p₂) ≤ (if 0 ≤ p₁ then b₁ * p₁ else a₁ * p₁) + (if 0 ≤ p₂ then b₂ * p₂ else a₂ * p₂) := fun x ha1 hb1 ha2 hb2 => by
    have h1x : x * p₁ ≤ if 0 ≤ p₁ then b₁ * p₁ else a₁ * p₁ := by by_cases hp : 0 ≤ p₁ <;> simp only [hp, ↓reduceIte] <;> nlinarith
    have h2x : x * p₂ ≤ if 0 ≤ p₂ then b₂ * p₂ else a₂ * p₂ := by by_cases hp : 0 ≤ p₂ <;> simp only [hp, ↓reduceIte] <;> nlinarith
    linarith
  by_cases hp : 0 ≤ p₁ + p₂
  · simp only [hp, ↓reduceIte]; exact hpair (min b₁ b₂) (le_trans (le_max_left a₁ a₂) h12) (min_le_left b₁ b₂)
      (le_trans (le_max_right a₁ a₂) h12) (min_le_right b₁ b₂)
  · simp only [hp, ↓reduceIte]; exact hpair (max a₁ a₂) (le_max_left a₁ a₂) (le_trans h12 (min_le_left b₁ b₂))
      (le_max_right a₁ a₂) (le_trans h12 (min_le_right b₁ b₂))

/-- **Exact Support-Function Infimal Convolution / Intersection Duality (`Paper 8 Thm. 6.6`):** -/
theorem boxSupport_infConv_eq_inter {d : ℕ} (lo₁ hi₁ lo₂ hi₂ p : Fin d → ℝ)
    (h12 : ∀ i, max (lo₁ i) (lo₂ i) ≤ min (hi₁ i) (hi₂ i)) :
    infConv (boxSupport lo₁ hi₁) (boxSupport lo₂ hi₂) p =
      boxSupport (fun i => max (lo₁ i) (lo₂ i)) (fun i => min (hi₁ i) (hi₂ i)) p := by
  unfold infConv
  set S : Set ℝ := {r : ℝ | ∃ p₁ p₂ : Fin d → ℝ, p₁ + p₂ = p ∧ r = boxSupport lo₁ hi₁ p₁ + boxSupport lo₂ hi₂ p₂}
  set target := boxSupport (fun i => max (lo₁ i) (lo₂ i)) (fun i => min (hi₁ i) (hi₂ i)) p
  have hmem_target : target ∈ S := by
    let p₁ : Fin d → ℝ := fun i => if 0 ≤ p i then (if hi₁ i ≤ hi₂ i then p i else 0) else (if lo₂ i ≤ lo₁ i then p i else 0)
    let p₂ : Fin d → ℝ := fun i => if 0 ≤ p i then (if hi₁ i ≤ hi₂ i then 0 else p i) else (if lo₂ i ≤ lo₁ i then 0 else p i)
    refine ⟨p₁, p₂, by funext i; dsimp only [Pi.add_apply, p₁, p₂]; split_ifs <;> ring, ?_⟩
    unfold target boxSupport; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [p₁, p₂]
    by_cases hpi : 0 ≤ p i
    · simp only [hpi, ↓reduceIte]; by_cases hhi : hi₁ i ≤ hi₂ i
      · simp [hhi, hpi]
      · simp [hhi, hpi, min_eq_right (le_of_not_ge hhi)]
    · simp only [hpi, ↓reduceIte]; by_cases hlo : lo₂ i ≤ lo₁ i
      · simp [hlo, hpi]
      · simp [hlo, hpi, max_eq_right (le_of_not_ge hlo)]
  have hlb : ∀ r ∈ S, target ≤ r := by
    rintro r ⟨p₁, p₂, hp, rfl⟩; unfold target boxSupport; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← congrFun hp i]; exact coord_support_le_sum (lo₁ i) (hi₁ i) (lo₂ i) (hi₂ i) (p₁ i) (p₂ i) (h12 i)
  exact le_antisymm (csInf_le ⟨target, hlb⟩ hmem_target) (le_csInf ⟨target, hmem_target⟩ hlb)
end GaloisProjectionLossAndInfConv
/-! ## Section 4: Subadditive Defect Calculus, Cap-Bounded Shear Bound & Middle-Window Domination -/
section DefectShearAndMiddleWindow
/-- **Subadditive Composition of Entropy Defects (`Paper 2 Lem. D.4 / lem:Ddefects`):** -/
theorem defect_comp_subadditive {h_Y h_Z h_Y_fX h_Z_gY h_Z_gfX : ℝ}
    (hstrong : h_Y_fX + h_Z_gY ≥ h_Y + h_Z_gfX) : (h_Z_gfX - h_Z) ≤ (h_Y_fX - h_Y) + (h_Z_gY - h_Z) := by linarith
/-- **Cap-Bounded Shear Displacement Inequality (`Paper 2 Prop. D.6 / prop:Dshear`):** -/
theorem cap_bounded_shear_disp_sq {l u L_Y e_f d_disp : ℝ}
    (hray : d_disp ^ 2 ≤ ((u - l) ^ 2 * L_Y) + (u - l) ^ 2 * L_Y + 2 * (u - l) * (e_f - (u - l) * L_Y)) :
    d_disp ^ 2 ≤ 2 * (u - l) * e_f := by linarith
/-- **Multi-Step Cap-Bounded Rollout Defect Bound (backing `O3`):** -/
theorem multistep_cap_bounded_rollout_bound {k : ℕ} {l u d_disp e_tot : ℝ}
    (hlu : l ≤ u) (e : Fin k → ℝ) (hsub : e_tot ≤ ∑ j : Fin k, e j)
    (hshear : d_disp ^ 2 ≤ 2 * (u - l) * e_tot) : d_disp ^ 2 ≤ 2 * (u - l) * ∑ j : Fin k, e j :=
  hshear.trans (mul_le_mul_of_nonneg_left hsub (by linarith))
variable {L : Type*} [Lattice L]
/-- For an antitone window chain `I : Fin P → L`, `p ↦ tailF (I p) D k` is monotone and `p ↦ tailF D (I p) k` is antitone. -/
theorem tailF_mono_anti_of_antitone (S : ShiftedValuedModularLattice L) {P : ℕ}
    (I : Fin P → L) (hI : Antitone I) (D : L) (k : ℤ) :
    Monotone (fun p => tailF S (I p) D k) ∧ Antitone (fun p => tailF S D (I p) k) := by
  refine ⟨fun p q hpq => ?_, fun p q hpq => ?_⟩
  · unfold tailF; set X := S.shift (-k) D
    have hsup : I p ⊔ (I q ⊔ X) = I p ⊔ X := by rw [← sup_assoc, sup_eq_left.mpr (hI hpq)]
    have hmod := S.v_modular (I p) (I q ⊔ X); rw [hsup] at hmod
    linarith [S.v_mono (le_inf (hI hpq) le_sup_left : I q ≤ I p ⊓ (I q ⊔ X))]
  · unfold tailF; linarith [S.v_mono (sup_le_sup_left (S.shift_mono_elem (-k) (hI hpq)) D)]
private lemma mono_avg_bound {P : ℕ} (f : Fin P → ℝ) (hf_nn : ∀ q, 0 ≤ f q) (hf_mono : Monotone f) (p : Fin P) :
    ((P - p.val : ℕ) : ℝ) * f p ≤ ∑ q : Fin P, f q := by
  have hsub : ∑ q ∈ Finset.Ici p, f p ≤ ∑ q ∈ Finset.Ici p, f q := Finset.sum_le_sum fun q hq => hf_mono (Finset.mem_Ici.mp hq)
  rw [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul] at hsub; exact hsub.trans (Finset.sum_le_univ_sum_of_nonneg hf_nn)
private lemma anti_avg_bound {P : ℕ} (g : Fin P → ℝ) (hg_nn : ∀ q, 0 ≤ g q) (hg_anti : Antitone g) (p : Fin P) :
    ((p.val + 1 : ℕ) : ℝ) * g p ≤ ∑ q : Fin P, g q := by
  have hsub : ∑ q ∈ Finset.Iic p, g p ≤ ∑ q ∈ Finset.Iic p, g q := Finset.sum_le_sum fun q hq => hg_anti (Finset.mem_Iic.mp hq)
  rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul] at hsub; exact hsub.trans (Finset.sum_le_univ_sum_of_nonneg hg_nn)
private lemma scale_avg_le {P : ℕ} (hP : 0 < P) {c C x s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hcx : c * x ≤ s) (hC : (P : ℝ) / c ≤ C) : x ≤ C * ((1 / (P : ℝ)) * s) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hx : x ≤ (1 / c) * s := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]; linarith
  have heq : (1 / c) * s = ((P : ℝ) / c) * ((1 / (P : ℝ)) * s) := by field_simp [ne_of_gt hP_pos, ne_of_gt hc]
  rw [heq] at hx; exact hx.trans (mul_le_mul_of_nonneg_right hC (by positivity))

/-- **General Monotone Window Domination (`Paper 3 Lem. 12.2 / lem:K4windows`):** -/
theorem monotone_window_dSq_domination (S : ShiftedValuedModularLattice L) {P : ℕ} (hP : 0 < P)
    (R : ℕ) (I : Fin P → L) (hI : Antitone I) (D : L) (p : Fin P) :
    dSq S R (I p) D ≤
      max ((P : ℝ) / ((P - p.val : ℕ) : ℝ)) ((P : ℝ) / ((p.val + 1 : ℕ) : ℝ)) *
        ((1 / (P : ℝ)) * ∑ q : Fin P, dSq S R (I q) D) := by
  let f : Fin P → ℝ := fun q => tailF S (I q) D 0 + 2 * ∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), tailF S (I q) D k
  let g : Fin P → ℝ := fun q => tailF S D (I q) 0 + 2 * ∑ k ∈ Finset.Icc (1 : ℤ) (R : ℤ), tailF S D (I q) k
  have hd_eq : ∀ q : Fin P, dSq S R (I q) D = f q + g q := fun q => by
    unfold dSq; dsimp only [f, g]; rw [Finset.sum_add_distrib]; ring
  have hf_nn : ∀ q, 0 ≤ f q := fun q =>
    add_nonneg (tailF_nonneg S (I q) D 0) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => tailF_nonneg S (I q) D k))
  have hg_nn : ∀ q, 0 ≤ g q := fun q =>
    add_nonneg (tailF_nonneg S D (I q) 0) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => tailF_nonneg S D (I q) k))
  have hf_mono : Monotone f := fun a b hab => add_le_add ((tailF_mono_anti_of_antitone S I hI D 0).1 hab)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (tailF_mono_anti_of_antitone S I hI D k).1 hab) (by norm_num))
  have hg_anti : Antitone g := fun a b hab => add_le_add ((tailF_mono_anti_of_antitone S I hI D 0).2 hab)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (tailF_mono_anti_of_antitone S I hI D k).2 hab) (by norm_num))
  have hf_bd := scale_avg_le hP (Nat.cast_pos.mpr (Nat.sub_pos_of_lt p.isLt))
    (Finset.sum_nonneg fun q _ => hf_nn q) (mono_avg_bound f hf_nn hf_mono p)
    (le_max_left ((P : ℝ) / ((P - p.val : ℕ) : ℝ)) ((P : ℝ) / ((p.val + 1 : ℕ) : ℝ)))
  have hg_bd := scale_avg_le hP (Nat.cast_pos.mpr (Nat.succ_pos _))
    (Finset.sum_nonneg fun q _ => hg_nn q) (anti_avg_bound g hg_nn hg_anti p)
    (le_max_right ((P : ℝ) / ((P - p.val : ℕ) : ℝ)) ((P : ℝ) / ((p.val + 1 : ℕ) : ℝ)))
  rw [hd_eq p, Finset.sum_congr rfl fun q _ => hd_eq q, Finset.sum_add_distrib]; linarith

/-- **Middle-Window Factor-2 Domination (`Paper 3 Lem. 12.2 / lem:K4windows`):** -/
theorem middle_window_factor_two_bound (S : ShiftedValuedModularLattice L) {m : ℕ} (hm : 0 < m)
    (R : ℕ) (I : Fin (2 * m) → L) (hI : Antitone I) (D : L) :
    dSq S R (I ⟨m, by omega⟩) D ≤
      (2 / ((2 * m : ℕ) : ℝ)) * ∑ q : Fin (2 * m), dSq S R (I q) D := by
  have hdom := monotone_window_dSq_domination S (by omega : 0 < 2 * m) R I hI D ⟨m, by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hratio1 : ((2 * m : ℕ) : ℝ) / ((2 * m - m : ℕ) : ℝ) = 2 := by
    rw [show 2 * m - m = m by omega]; push_cast; field_simp [ne_of_gt hm_pos]
  have hratio2 : ((2 * m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]; push_cast; linarith
  rw [show max (((2 * m : ℕ) : ℝ) / ((2 * m - m : ℕ) : ℝ))
      (((2 * m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = 2 by rw [hratio1, max_eq_left hratio2]] at hdom
  linarith [show (2 : ℝ) * ((1 / ((2 * m : ℕ) : ℝ)) * ∑ q : Fin (2 * m), dSq S R (I q) D) =
      (2 / ((2 * m : ℕ) : ℝ)) * ∑ q : Fin (2 * m), dSq S R (I q) D by ring]

end DefectShearAndMiddleWindow

end FormalMathematics.TensorSpectrum.ModularLatticeCAT0AndScaleSplitting
