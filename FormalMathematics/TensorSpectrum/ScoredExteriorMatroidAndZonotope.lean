import Mathlib

/-!
# Common-Zonotope Min-Convexification, Subgroup Code Cut-Rank & Matroid-Span Redundancy

Machine-checked, `0 sorry` Lean 4 formalization of the finite-dimensional algebraic and
convex-geometric cores of OpenAI Math Dec 12 Paper 1 (`Arithmetic-tensor-geometry`,
`App. A–B`: `thm:code-cut`, `lem:exterior-lists`, `cor:scalar-lift`):
1. **Common-Zonotope Min-Convexification (`cor:scalar-lift`):** Both segment-sum
   `h_Q^{seg}(y) = ∑_{i < j} max (f_i y) (f_j y)` and symmetric `h_Q^{sym}(y) = ∑_{i < j} |f_i y - f_j y| / 2`
   convexify `y ↦ min_{i ∈ S} (h_Q(y) + f_i y)` for every nonempty `S ⊆ Fin m` (plus inner-product
   specialization and raw-`min` nonconvexity witness).
2. **Abelian Subgroup Code Exact Cut-Rank & Submodularity (`thm:code-cut`):**
   `|π₁(C)| * |π₂(C)| = |C| * |C / (K₁ × K₂)|`, characteristic-free flattening matrix rank
   `(codeIndicatorMatrix 𝔽 C).rank = |C / (K₁ × K₂)|` over EVERY field `𝔽`, and multi-coordinate
   projection submodularity `|π_{S ∪ T}(C)| * |π_{S ∩ T}(C)| ≤ |π_S(C)| * |π_T(C)|`.
3. **Matroid-Span Redundancy, Gram Collapse & Edmonds Greedy (`lem:exterior-lists`):**
   Span-redundant / collinear / zero vectors give strictly zero gain to `maxIndepScore`; linear
   dependence forces `det G = 0` (vs. `1` for orthonormal frames); `finrank (span ·)` is
   submodular; Edmonds' greedy set attains `maxIndepScore` for nonincreasing nonnegative scores.

Scope note (`SIGNIFICANCE.md`): `law`-extent (`NO DATA`), zero number theory, zero ultrafilters,
standard axioms only (`[Classical.choice, Quot.sound, propext]`).
-/

namespace FormalMathematics.TensorSpectrum.ScoredExteriorMatroidAndZonotope

set_option autoImplicit false
open scoped BigOperators Matrix
open Finset

/-! ## 1. Common-Zonotope Min-Convexification (Paper 1 `cor:scalar-lift`) -/

section CommonZonotopeMinConvexification

def pairFilter (m : ℕ) : Finset (Fin m × Fin m) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m => p.1 < p.2
/-- Support function of the exact segment-sum zonotope `Q = ∑_{i < j} [b_i, b_j]`. -/
def segZonotopeSupport {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (y : E) : ℝ := ∑ p ∈ pairFilter m, max (f p.1 y) (f p.2 y)
/-- Support function of the centered symmetric zonotope `∑_{i < j} [-(b_i-b_j)/2, (b_i-b_j)/2]`. -/
noncomputable def symZonotopeSupport {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (y : E) : ℝ := ∑ p ∈ pairFilter m, |f p.1 y - f p.2 y| / 2
noncomputable def pairMidpointLinear {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) : E →ₗ[ℝ] ℝ :=
  ∑ p ∈ pairFilter m, ((1 / 2 : ℝ) • f p.1 + (1 / 2 : ℝ) • f p.2)

lemma segZonotopeSupport_eq_symZonotopeSupport_add_linear
    {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} (f : Fin m → (E →ₗ[ℝ] ℝ)) (y : E) :
    segZonotopeSupport f y = symZonotopeSupport f y + pairMidpointLinear f y := by
  unfold segZonotopeSupport symZonotopeSupport pairMidpointLinear
  rw [LinearMap.sum_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases le_total (f p.1 y) (f p.2 y) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
/-- Nondecreasing rearrangement weights `1, 1, 2, 3, ..., l - 1` on `Fin l` (Paper 1 L7848). -/
def zonotopeWeight (l : ℕ) (k : Fin l) : ℝ := if k.1 = 0 then 1 else (k.1 : ℝ)
lemma zonotopeWeight_monotone (l : ℕ) : Monotone (zonotopeWeight l) := by
  intro i j hij; unfold zonotopeWeight; by_cases hi : i.1 = 0
  · rw [if_pos hi]; by_cases hj : j.1 = 0
    · rw [if_pos hj]
    · rw [if_neg hj]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  · rw [if_neg hi, if_neg (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi) hij))]; exact_mod_cast hij
lemma sum_pairFilter_subset_eq_equiv {m l : ℕ} (S : Finset (Fin m)) (σ : Fin l ≃ S) (g : Fin m → ℝ) :
    ∑ q ∈ (pairFilter m).filter (fun q => q.1 ∈ S ∧ q.2 ∈ S), max (g q.1) (g q.2) =
      ∑ p ∈ pairFilter l, max (g (σ p.1).1) (g (σ p.2).1) := by
  refine Finset.sum_bij'
    (fun q hq => let i := σ.symm ⟨q.1, (Finset.mem_filter.mp hq).2.1⟩
      let j := σ.symm ⟨q.2, (Finset.mem_filter.mp hq).2.2⟩; if i < j then (i, j) else (j, i))
    (fun p _ => if (σ p.1).1 < (σ p.2).1 then ((σ p.1).1, (σ p.2).1) else ((σ p.2).1, (σ p.1).1))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq_pair, hq1, hq2⟩
    have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq_pair).2
    have hne : σ.symm ⟨q.1, hq1⟩ ≠ σ.symm ⟨q.2, hq2⟩ := fun heq => by
      have := congrArg (fun x => (σ x).1) heq; simp at this; exact ne_of_lt hlt this
    simp only [pairFilter, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
  · intro p hp; have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : (σ p.1).1 ≠ (σ p.2).1 := fun heq => ne_of_lt hlt (σ.injective (Subtype.ext heq))
    simp only [pairFilter, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    split_ifs with h
    · exact ⟨h, (σ p.1).2, (σ p.2).2⟩
    · exact ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne), (σ p.2).2, (σ p.1).2⟩
  · intro q hq; have hlt : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    rcases Finset.mem_filter.mp hq with ⟨_, hq1, hq2⟩
    by_cases h1 : σ.symm ⟨q.1, hq1⟩ < σ.symm ⟨q.2, hq2⟩ <;> simp [h1, hlt, not_lt.mpr (le_of_lt hlt)]
  · intro p hp; have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    by_cases h1 : (σ p.1).1 < (σ p.2).1 <;> simp [h1, hlt, not_lt.mpr (le_of_lt hlt)]
  · intro q _; dsimp only; split_ifs <;> simp [max_comm]
lemma sum_pairFilter_max_add_zero_of_monotone {l : ℕ} (hl : 0 < l) {a : Fin l → ℝ} (ha : Monotone a) :
    (∑ p ∈ pairFilter l, max (a p.1) (a p.2)) + a ⟨0, hl⟩ = ∑ k : Fin l, zonotopeWeight l k * a k := by
  have h1 : ∑ p ∈ pairFilter l, max (a p.1) (a p.2) = ∑ p ∈ pairFilter l, a p.2 :=
    Finset.sum_congr rfl fun p hp => max_eq_right (ha (le_of_lt (Finset.mem_filter.mp hp).2))
  have hpair : ∑ p ∈ pairFilter l, max (a p.1) (a p.2) = ∑ k : Fin l, (k.1 : ℝ) * a k := by
    rw [h1, show ∑ p ∈ pairFilter l, a p.2 = ∑ r : Fin l, ∑ k : Fin l, if r < k then a k else 0 by
      unfold pairFilter; rw [Finset.sum_filter, Finset.sum_product], Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Fin l)).filter (· < k)).card = k.1 := by
      rw [show (Finset.univ : Finset (Fin l)).filter (· < k) = Finset.Iio k by ext r; simp, Fin.card_Iio]
    congr 1; exact_mod_cast hcard
  rw [hpair]
  have hdiff : ∀ k : Fin l, zonotopeWeight l k * a k = (k.1 : ℝ) * a k + if k = ⟨0, hl⟩ then a ⟨0, hl⟩ else 0 :=
    fun k => by
      unfold zonotopeWeight; by_cases hk : k = ⟨0, hl⟩
      · subst hk; simp
      · simp [hk, show k.1 ≠ 0 from fun h => hk (Fin.ext h)]
  simp_rw [hdiff, Finset.sum_add_distrib]; simp

/-- **Core Polytope Representation (`cor:scalar-lift`, Paper 1 L7842–7852):**
For any nonempty `S ⊆ Fin m`, internal-pair zonotope sum plus `min_{i ∈ S} f_i(y)` equals the
finite max over bijections `τ : Fin S.card ≃ S` of `∑ k, zonotopeWeight S.card k * f (τ k) y`. -/
theorem subset_internal_zonotope_add_min_eq_sup_linear
    {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (S : Finset (Fin m)) (hS : S.Nonempty) (y : E) :
    (∑ q ∈ (pairFilter m).filter (fun q => q.1 ∈ S ∧ q.2 ∈ S), max (f q.1 y) (f q.2 y)) +
      S.inf' hS (fun i => f i y) =
    (Finset.univ : Finset (Fin S.card ≃ S)).sup'
      (by haveI : Nonempty (Fin S.card ≃ S) := ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm⟩
          exact Finset.univ_nonempty)
      (fun τ => ∑ k : Fin S.card, zonotopeWeight S.card k * f (τ k).1 y) := by
  set l := S.card; have hl : 0 < l := hS.card_pos
  let e0 : Fin l ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let baseVals : Fin l → ℝ := fun k => f (e0 k).1 y
  let σ : Fin l ≃ S := (Tuple.sort baseVals).trans e0
  let a : Fin l → ℝ := fun k => f (σ k).1 y
  have ha_mono : Monotone a := Tuple.monotone_sort baseVals
  have hmin : S.inf' hS (fun i => f i y) = a ⟨0, hl⟩ := by
    apply le_antisymm (Finset.inf'_le (fun i => f i y) (σ ⟨0, hl⟩).2)
    rw [Finset.le_inf'_iff]; intro i hi
    rw [show f i y = a (σ.symm ⟨i, hi⟩) by simp [a]]
    exact ha_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [sum_pairFilter_subset_eq_equiv S σ (fun i => f i y), hmin,
    sum_pairFilter_max_add_zero_of_monotone hl ha_mono]
  apply le_antisymm
    (Finset.le_sup' (f := fun τ : Fin l ≃ S => ∑ k : Fin l, zonotopeWeight l k * f (τ k).1 y) (Finset.mem_univ σ))
  rw [Finset.sup'_le_iff]; intro τ _
  let π : Equiv.Perm (Fin l) := τ.trans σ.symm
  simp_rw [show ∀ k : Fin l, f (τ k).1 y = a (π k) from fun k => by simp [a, π]]
  simpa [Function.comp] using
    ((zonotopeWeight_monotone l).monovary ha_mono).sum_mul_comp_perm_le_sum_mul (σ := π)

lemma convexOn_sup'_linearMap {E α : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Finset α) (hT : T.Nonempty) (L : α → (E →ₗ[ℝ] ℝ)) :
    ConvexOn ℝ Set.univ (fun y : E => T.sup' hT fun a => L a y) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  rw [Finset.sup'_le_iff]; intro t ht
  have hx := Finset.le_sup' (fun s => L s x) ht; have hy := Finset.le_sup' (fun s => L s y) ht
  simp only [map_add, map_smul, smul_eq_mul]; nlinarith
lemma convexOn_finset_sum {E α : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Finset α) (g : α → E → ℝ) (hg : ∀ t ∈ T, ConvexOn ℝ Set.univ (g t)) :
    ConvexOn ℝ Set.univ (fun y : E => ∑ t ∈ T, g t y) := by
  classical
  induction T using Finset.induction with
  | empty => simpa using (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E)))
  | insert a s ha ih =>
    rw [show (fun y : E => ∑ t ∈ insert a s, g t y) = (fun y : E => g a y + ∑ t ∈ s, g t y) by
      ext y; exact Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun t ht => hg t (Finset.mem_insert_of_mem ht))
lemma inf'_add_const_left {α : Type*} (S : Finset α) (hS : S.Nonempty) (c : ℝ) (g : α → ℝ) :
    S.inf' hS (fun i => c + g i) = c + S.inf' hS g := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hS g
    rw [hmin]; exact Finset.inf'_le (fun i => c + g i) hi₀
  · rw [Finset.le_inf'_iff]; intro i hi; linarith [Finset.inf'_le g hi]
/-- **Common-Zonotope Min-Convexification (Segment Form, Paper 1 `cor:scalar-lift`):**
`y ↦ min_{i ∈ S} (h_Q^{seg}(y) + f_i(y))` is convex on `E` for every nonempty `S ⊆ Fin m`. -/
theorem segZonotope_add_min_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (S : Finset (Fin m)) (hS : S.Nonempty) :
    ConvexOn ℝ Set.univ (fun y : E => S.inf' hS (fun i => segZonotopeSupport f y + f i y)) := by
  rw [show (fun y : E => S.inf' hS (fun i => segZonotopeSupport f y + f i y)) =
      (fun y : E =>
        (∑ q ∈ (pairFilter m).filter (fun q => ¬(q.1 ∈ S ∧ q.2 ∈ S)), max (f q.1 y) (f q.2 y)) +
        ((∑ q ∈ (pairFilter m).filter (fun q => q.1 ∈ S ∧ q.2 ∈ S), max (f q.1 y) (f q.2 y)) +
          S.inf' hS (fun i => f i y))) by
    ext y; rw [inf'_add_const_left]; unfold segZonotopeSupport
    have hpart := Finset.sum_filter_add_sum_filter_not (pairFilter m)
      (fun q : Fin m × Fin m => q.1 ∈ S ∧ q.2 ∈ S) (fun q => max (f q.1 y) (f q.2 y))
    linarith]
  refine (convexOn_finset_sum _ _ fun q _ => ?_).add ?_
  · rw [show (fun y : E => max (f q.1 y) (f q.2 y)) =
      (fun y : E => ({true, false} : Finset Bool).sup' (by simp)
        (fun b => (if b then f q.1 else f q.2) y)) by ext y; simp]
    exact convexOn_sup'_linearMap {true, false} (by simp) (fun b => if b then f q.1 else f q.2)
  · rw [show (fun y : E =>
          (∑ q ∈ (pairFilter m).filter (fun q => q.1 ∈ S ∧ q.2 ∈ S), max (f q.1 y) (f q.2 y)) +
            S.inf' hS (fun i => f i y)) =
        (fun y : E =>
          (Finset.univ : Finset (Fin S.card ≃ S)).sup'
            (by haveI : Nonempty (Fin S.card ≃ S) := ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm⟩
                exact Finset.univ_nonempty)
            (fun τ => (∑ k : Fin S.card, zonotopeWeight S.card k • f (τ k).1) y)) by
      ext y; rw [subset_internal_zonotope_add_min_eq_sup_linear f S hS y]
      congr 1; ext τ; simp [LinearMap.sum_apply]]
    exact convexOn_sup'_linearMap _ _ _
/-- **Common-Zonotope Min-Convexification (Symmetric Zonotope Form, Paper 1 `cor:scalar-lift`):**
`y ↦ min_{i ∈ S} (∑_{p < q} |f_p(y) - f_q(y)| / 2 + f_i(y))` is convex on `E`. -/
theorem symZonotope_add_min_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (S : Finset (Fin m)) (hS : S.Nonempty) :
    ConvexOn ℝ Set.univ (fun y : E => S.inf' hS (fun i => symZonotopeSupport f y + f i y)) := by
  rw [show (fun y : E => S.inf' hS (fun i => symZonotopeSupport f y + f i y)) =
      (fun y : E => S.inf' hS (fun i => segZonotopeSupport f y + f i y) + (-pairMidpointLinear f) y) by
    ext y; rw [inf'_add_const_left, inf'_add_const_left, segZonotopeSupport_eq_symZonotopeSupport_add_linear]
    simp only [LinearMap.neg_apply]; ring]
  exact (segZonotope_add_min_convexOn f S hS).add ((-pairMidpointLinear f).convexOn convex_univ)
/-- Inner-product specialization: `h_Q(y) = ∑_{i < j} |⟨b_i - b_j, y⟩| / 2` convexifies
`y ↦ min_{i ∈ S} (h_Q(y) + ⟨b_i, y⟩)` on any real inner-product space `E`. -/
theorem symZonotope_inner_min_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (b : Fin m → E) (S : Finset (Fin m)) (hS : S.Nonempty) :
    ConvexOn ℝ Set.univ (fun y : E =>
      S.inf' hS (fun i => (∑ p ∈ pairFilter m, |@inner ℝ E _ (b p.1 - b p.2) y| / 2) + @inner ℝ E _ (b i) y)) := by
  let f : Fin m → (E →ₗ[ℝ] ℝ) := fun i => (innerSL ℝ (b i)).toLinearMap
  rw [show (fun y : E =>
        S.inf' hS (fun i => (∑ p ∈ pairFilter m, |@inner ℝ E _ (b p.1 - b p.2) y| / 2) + @inner ℝ E _ (b i) y)) =
      (fun y : E => S.inf' hS (fun i => symZonotopeSupport f y + f i y)) by
    ext y; refine Finset.inf'_congr hS rfl fun i _ => ?_
    simp only [symZonotopeSupport, f, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left]]
  exact symZonotope_add_min_convexOn f S hS
/-- Non-vacuity witness: raw `y ↦ min y (-y) = -|y|` is NOT convex on `ℝ`. -/
theorem raw_min_not_convexOn_witness : ¬ ConvexOn ℝ Set.univ (fun y : ℝ => min y (-y)) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hmid
end CommonZonotopeMinConvexification

/-! ## 2. Abelian Subgroup Code Exact Cut-Rank & Projection Submodularity (Paper 1 `thm:code-cut`) -/

section AbelianSubgroupCodeCutRank

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]

def codeProj₁ (C : AddSubgroup (G₁ × G₂)) : AddSubgroup G₁ := C.map (AddMonoidHom.fst G₁ G₂)
def codeProj₂ (C : AddSubgroup (G₁ × G₂)) : AddSubgroup G₂ := C.map (AddMonoidHom.snd G₁ G₂)
def codeSliceKer₁ (C : AddSubgroup (G₁ × G₂)) : AddSubgroup G₁ := C.comap (AddMonoidHom.inl G₁ G₂)
def codeSliceKer₂ (C : AddSubgroup (G₁ × G₂)) : AddSubgroup G₂ := C.comap (AddMonoidHom.inr G₁ G₂)

/-- Cut state-space quotient `C / (K₁ × K₂)` (Forney–Trott / Paper 1 `thm:code-cut`). -/
abbrev CodeCutQuotient (C : AddSubgroup (G₁ × G₂)) : Type _ :=
  C ⧸ ((codeSliceKer₁ C).prod (codeSliceKer₂ C)).addSubgroupOf C

lemma card_map_mul_card_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (C : AddSubgroup A) (g : A →+ B) :
    Nat.card (C.map g) * Nat.card (g.comp C.subtype).ker = Nat.card C := by
  let f : C →+ C.map g := (g.comp C.subtype).codRestrict _ fun c => ⟨c.1, c.2, rfl⟩
  have hquot := QuotientAddGroup.quotientKerEquivOfSurjective f fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩
  have hfker : f.ker = (g.comp C.subtype).ker := by ext c; simp [f, AddMonoidHom.mem_ker]
  have hlag := AddSubgroup.card_mul_index f.ker; rw [AddSubgroup.index_eq_card] at hlag
  rw [← Nat.card_congr hquot.toEquiv, ← hfker, mul_comm]; exact hlag

lemma card_codeProj₁_mul_card_sliceKer₂ (C : AddSubgroup (G₁ × G₂)) :
    Nat.card (codeProj₁ C) * Nat.card (codeSliceKer₂ C) = Nat.card C := by
  have hker : ((AddMonoidHom.fst G₁ G₂).comp C.subtype).ker ≃ codeSliceKer₂ C :=
    { toFun := fun c => ⟨c.1.1.2, by
        have h0 : c.1.1.1 = 0 := AddMonoidHom.mem_ker.mp c.2
        change ((0 : G₁), c.1.1.2) ∈ C; rw [← h0]; exact c.1.2⟩
      invFun := fun g₂ => ⟨⟨(0, g₂.1), g₂.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨g₁, _⟩, _⟩, hk⟩ => by
        have h0 : g₁ = 0 := AddMonoidHom.mem_ker.mp hk; subst h0; rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr hker]; exact card_map_mul_card_ker C (AddMonoidHom.fst G₁ G₂)

lemma card_codeProj₂_mul_card_sliceKer₁ (C : AddSubgroup (G₁ × G₂)) :
    Nat.card (codeProj₂ C) * Nat.card (codeSliceKer₁ C) = Nat.card C := by
  have hker : ((AddMonoidHom.snd G₁ G₂).comp C.subtype).ker ≃ codeSliceKer₁ C :=
    { toFun := fun c => ⟨c.1.1.1, by
        have h0 : c.1.1.2 = 0 := AddMonoidHom.mem_ker.mp c.2
        change (c.1.1.1, (0 : G₂)) ∈ C; rw [← h0]; exact c.1.2⟩
      invFun := fun g₁ => ⟨⟨(g₁.1, 0), g₁.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨_, g₂⟩, _⟩, hk⟩ => by
        have h0 : g₂ = 0 := AddMonoidHom.mem_ker.mp hk; subst h0; rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr hker]; exact card_map_mul_card_ker C (AddMonoidHom.snd G₁ G₂)

/-- **Abelian Subgroup Code Exact Cut-Rank Identity** (Paper 1 `App. A thm:code-cut`):
`|π₁(C)| * |π₂(C)| = |C| * |C / (K₁ × K₂)|`. -/
theorem abelianSubgroupCode_cutRank_exact [Fintype G₁] [Fintype G₂]
    (C : AddSubgroup (G₁ × G₂)) :
    Nat.card (codeProj₁ C) * Nat.card (codeProj₂ C) = Nat.card C * Nat.card (CodeCutQuotient C) := by
  let K_in_C : AddSubgroup C := ((codeSliceKer₁ C).prod (codeSliceKer₂ C)).addSubgroupOf C
  have hK_card : Nat.card K_in_C = Nat.card (codeSliceKer₁ C) * Nat.card (codeSliceKer₂ C) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun x => (⟨x.1.1.1, x.2.1⟩, ⟨x.1.1.2, x.2.2⟩)
        invFun := fun p => ⟨⟨(p.1.1, p.2.1), by simpa using C.add_mem p.1.2 p.2.2⟩, ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hlag : Nat.card K_in_C * Nat.card (CodeCutQuotient C) = Nat.card C := by
    have h := AddSubgroup.card_mul_index K_in_C; rwa [AddSubgroup.index_eq_card] at h
  have h1 := card_codeProj₁_mul_card_sliceKer₂ C; have h2 := card_codeProj₂_mul_card_sliceKer₁ C
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.card_pos (α := codeSliceKer₁ C)) (Nat.card_pos (α := codeSliceKer₂ C))) ?_
  calc (Nat.card (codeProj₁ C) * Nat.card (codeProj₂ C)) *
        (Nat.card (codeSliceKer₁ C) * Nat.card (codeSliceKer₂ C))
      = (Nat.card (codeProj₁ C) * Nat.card (codeSliceKer₂ C)) *
        (Nat.card (codeProj₂ C) * Nat.card (codeSliceKer₁ C)) := by ring
    _ = Nat.card C * Nat.card C := by rw [h1, h2]
    _ = Nat.card C * (Nat.card K_in_C * Nat.card (CodeCutQuotient C)) := by rw [hlag]
    _ = (Nat.card C * Nat.card (CodeCutQuotient C)) *
        (Nat.card (codeSliceKer₁ C) * Nat.card (codeSliceKer₂ C)) := by rw [hK_card]; ring

/-- Real ratio form: `|C / (K₁ × K₂)| = |π₁(C)| * |π₂(C)| / |C|`. -/
theorem abelianSubgroupCode_cutRank_div_eq [Fintype G₁] [Fintype G₂]
    (C : AddSubgroup (G₁ × G₂)) :
    (Nat.card (CodeCutQuotient C) : ℝ) =
      (Nat.card (codeProj₁ C) : ℝ) * (Nat.card (codeProj₂ C) : ℝ) / (Nat.card C : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.card C : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [eq_div_iff (ne_of_gt hpos), mul_comm]; exact_mod_cast (abelianSubgroupCode_cutRank_exact C).symm

/-- Bipartite indicator matrix `M_C(g₁, g₂) = 1_{(g₁, g₂) ∈ C}` over any semiring `𝔽`. -/
noncomputable def codeIndicatorMatrix (𝔽 : Type*) [Semiring 𝔽]
    (C : AddSubgroup (G₁ × G₂)) : Matrix G₁ G₂ 𝔽 := by
  classical exact fun g₁ g₂ => if (g₁, g₂) ∈ C then 1 else 0

lemma rank_ge_of_submatrix_eq_one {α β γ 𝔽 : Type*} [Field 𝔽] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : Matrix α β 𝔽) (r : γ → α) (c : γ → β) (h : M.submatrix r c = 1) :
    Fintype.card γ ≤ M.rank := by
  let P : Matrix γ α 𝔽 := fun i a => if r i = a then 1 else 0
  let E : Matrix β γ 𝔽 := fun b j => if c j = b then 1 else 0
  have hmul : P * M * E = 1 := by
    ext i j; simp only [Matrix.mul_apply, P, E]
    have hPM : ∀ b : β, (∑ a : α, (if r i = a then (1 : 𝔽) else 0) * M a b) = M (r i) b := fun b => by
      rw [Finset.sum_eq_single (r i)]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ (r i)) hm
    simp_rw [hPM]; rw [Finset.sum_eq_single (c j)]
    · simpa [Matrix.submatrix_apply] using congrFun (congrFun h i) j
    · intro b _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ (c j)) hm
  have h1 : (1 : Matrix γ γ 𝔽).rank = Fintype.card γ := by
    unfold Matrix.rank; rw [Matrix.mulVecLin_one, LinearMap.range_id, finrank_top, Module.finrank_pi 𝔽]
  rw [← h1, ← hmul]; exact le_trans (Matrix.rank_mul_le_left (P * M) E) (Matrix.rank_mul_le_right P M)

/-- **Characteristic-Free Matrix Flattening Rank Theorem** (Paper 1 `eq:unsigned-cut-rank`):
Over EVERY field `𝔽`, `M_C` has exact rank `|C / (K₁ × K₂)| = |π₁(C)| * |π₂(C)| / |C|`. -/
theorem codeIndicatorMatrix_rank_eq_cutRank (𝔽 : Type*) [Field 𝔽] [Fintype G₁] [Fintype G₂]
    (C : AddSubgroup (G₁ × G₂)) :
    (codeIndicatorMatrix 𝔽 C).rank = Nat.card (CodeCutQuotient C) := by
  classical
  let K_in_C : AddSubgroup C := ((codeSliceKer₁ C).prod (codeSliceKer₂ C)).addSubgroupOf C
  let Q := CodeCutQuotient C; letI : Fintype Q := Fintype.ofFinite Q
  let q₁ : C →+ codeProj₁ C ⧸ (codeSliceKer₁ C).addSubgroupOf (codeProj₁ C) :=
    (QuotientAddGroup.mk' _).comp
      (((AddMonoidHom.fst G₁ G₂).comp C.subtype).codRestrict (codeProj₁ C) fun c => ⟨c.1, c.2, rfl⟩)
  let q₂ : C →+ codeProj₂ C ⧸ (codeSliceKer₂ C).addSubgroupOf (codeProj₂ C) :=
    (QuotientAddGroup.mk' _).comp
      (((AddMonoidHom.snd G₁ G₂).comp C.subtype).codRestrict (codeProj₂ C) fun c => ⟨c.1, c.2, rfl⟩)
  have hq₁_ker : q₁.ker = K_in_C := by
    ext ⟨⟨g₁, g₂⟩, hc⟩
    change QuotientAddGroup.mk (⟨g₁, ⟨(g₁, g₂), hc, rfl⟩⟩ : codeProj₁ C) = 0 ↔
      (g₁, (0 : G₂)) ∈ C ∧ ((0 : G₁), g₂) ∈ C
    rw [QuotientAddGroup.eq_zero_iff]; exact ⟨fun h1 => ⟨h1, by simpa using C.sub_mem hc h1⟩, fun h => h.1⟩
  have hq₂_ker : q₂.ker = K_in_C := by
    ext ⟨⟨g₁, g₂⟩, hc⟩
    change QuotientAddGroup.mk (⟨g₂, ⟨(g₁, g₂), hc, rfl⟩⟩ : codeProj₂ C) = 0 ↔
      (g₁, (0 : G₂)) ∈ C ∧ ((0 : G₁), g₂) ∈ C
    rw [QuotientAddGroup.eq_zero_iff]; exact ⟨fun h2 => ⟨by simpa using C.sub_mem hc h2, h2⟩, fun h => h.2⟩
  let e₁ : Q ≃+ (codeProj₁ C ⧸ (codeSliceKer₁ C).addSubgroupOf (codeProj₁ C)) :=
    (QuotientAddGroup.quotientAddEquivOfEq hq₁_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q₁ fun y => by
        obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ y; exact ⟨⟨x, hx⟩, rfl⟩)
  let e₂ : Q ≃+ (codeProj₂ C ⧸ (codeSliceKer₂ C).addSubgroupOf (codeProj₂ C)) :=
    (QuotientAddGroup.quotientAddEquivOfEq hq₂_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q₂ fun y => by
        obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ y; exact ⟨⟨x, hx⟩, rfl⟩)
  let U : Matrix G₁ Q 𝔽 := fun g₁ q =>
    if ∃ h₁ : g₁ ∈ codeProj₁ C, e₁ q = QuotientAddGroup.mk ⟨g₁, h₁⟩ then 1 else 0
  let V : Matrix Q G₂ 𝔽 := fun q g₂ =>
    if ∃ h₂ : g₂ ∈ codeProj₂ C, e₂ q = QuotientAddGroup.mk ⟨g₂, h₂⟩ then 1 else 0
  have he₁ : ∀ (c : C) (h₁ : c.1.1 ∈ codeProj₁ C),
      e₁ (QuotientAddGroup.mk c) = QuotientAddGroup.mk ⟨c.1.1, h₁⟩ := fun _ _ => rfl
  have he₂ : ∀ (c : C) (h₂ : c.1.2 ∈ codeProj₂ C),
      e₂ (QuotientAddGroup.mk c) = QuotientAddGroup.mk ⟨c.1.2, h₂⟩ := fun _ _ => rfl
  have hfactor : codeIndicatorMatrix 𝔽 C = U * V := by
    ext g₁ g₂; simp only [codeIndicatorMatrix, Matrix.mul_apply]
    by_cases hmem : (g₁, g₂) ∈ C
    · rw [if_pos hmem]; let q₀ : Q := QuotientAddGroup.mk ⟨(g₁, g₂), hmem⟩
      rw [Finset.sum_eq_single q₀]
      · rw [show U g₁ q₀ = 1 from if_pos ⟨⟨(g₁, g₂), hmem, rfl⟩, rfl⟩,
            show V q₀ g₂ = 1 from if_pos ⟨⟨(g₁, g₂), hmem, rfl⟩, rfl⟩, mul_one]
      · intro q _ hne
        rw [show U g₁ q = 0 from if_neg fun ⟨h₁, heq⟩ =>
          hne (e₁.injective (heq.trans (he₁ ⟨(g₁, g₂), hmem⟩ h₁).symm)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ q₀) h
    · rw [if_neg hmem]; symm; refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hU : ∃ h₁ : g₁ ∈ codeProj₁ C, e₁ q = QuotientAddGroup.mk ⟨g₁, h₁⟩
      · rcases hU with ⟨h₁, he₁q⟩
        have hV0 : V q g₂ = 0 := if_neg fun ⟨h₂, he₂q⟩ => hmem <| by
          obtain ⟨⟨⟨x₁, x₂⟩, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
          have hk1 : (x₁ - g₁, (0 : G₂)) ∈ C := by
            have h := (he₁ ⟨(x₁, x₂), hx⟩ ⟨(x₁, x₂), hx, rfl⟩).symm.trans he₁q
            rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at h; exact h
          have hk2 : ((0 : G₁), x₂ - g₂) ∈ C := by
            have h := (he₂ ⟨(x₁, x₂), hx⟩ ⟨(x₁, x₂), hx, rfl⟩).symm.trans he₂q
            rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at h; exact h
          simpa using C.sub_mem (C.sub_mem hx hk1) hk2
        rw [hV0, mul_zero]
      · rw [show U g₁ q = 0 from if_neg hU, zero_mul]
  have hle : (codeIndicatorMatrix 𝔽 C).rank ≤ Fintype.card Q := by
    rw [hfactor]; refine le_trans (Matrix.rank_mul_le_left U V) ?_
    unfold Matrix.rank; exact le_trans (LinearMap.finrank_range_le U.mulVecLin) (by rw [Module.finrank_pi 𝔽])
  have hge : Fintype.card Q ≤ (codeIndicatorMatrix 𝔽 C).rank := by
    let rowMap : Q → G₁ := fun q => (Quotient.out q).1.1; let colMap : Q → G₂ := fun q => (Quotient.out q).1.2
    refine rank_ge_of_submatrix_eq_one (codeIndicatorMatrix 𝔽 C) rowMap colMap ?_
    ext q₁ q₂; simp only [Matrix.submatrix_apply, hfactor, Matrix.mul_apply, Matrix.one_apply]
    have hU_eq : ∀ q : Q, U (rowMap q₁) q = if q = q₁ then 1 else 0 := fun q => by
      have hq₁_out : QuotientAddGroup.mk (Quotient.out q₁) = q₁ := Quotient.out_eq q₁
      by_cases hqq : q = q₁
      · subst hqq; have hm1 : rowMap q ∈ codeProj₁ C := ⟨(Quotient.out q).1, (Quotient.out q).2, rfl⟩
        have hgoal := he₁ (Quotient.out q) hm1; rw [hq₁_out] at hgoal; rw [if_pos rfl]; exact if_pos ⟨hm1, hgoal⟩
      · rw [if_neg hqq]; refine if_neg fun ⟨h₁, heq⟩ => hqq (e₁.injective ?_)
        have hgoal := he₁ (Quotient.out q₁) h₁; rw [hq₁_out] at hgoal; exact heq.trans hgoal.symm
    have hV_eq : ∀ q : Q, V q (colMap q₂) = if q = q₂ then 1 else 0 := fun q => by
      have hq₂_out : QuotientAddGroup.mk (Quotient.out q₂) = q₂ := Quotient.out_eq q₂
      by_cases hqq : q = q₂
      · subst hqq; have hm2 : colMap q ∈ codeProj₂ C := ⟨(Quotient.out q).1, (Quotient.out q).2, rfl⟩
        have hgoal := he₂ (Quotient.out q) hm2; rw [hq₂_out] at hgoal; rw [if_pos rfl]; exact if_pos ⟨hm2, hgoal⟩
      · rw [if_neg hqq]; refine if_neg fun ⟨h₂, heq⟩ => hqq (e₂.injective ?_)
        have hgoal := he₂ (Quotient.out q₂) h₂; rw [hq₂_out] at hgoal; exact heq.trans hgoal.symm
    simp_rw [hU_eq, hV_eq]; rw [Finset.sum_eq_single q₁]
    · by_cases h12 : q₁ = q₂ <;> simp [h12]
    · intro q _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ q₁) h
  rw [Nat.card_eq_fintype_card]; exact le_antisymm hle hge
end AbelianSubgroupCodeCutRank
section SubgroupCodeSubmodularity
def coordProj {J : Type*} {A : J → Type*} [∀ j, AddCommGroup (A j)] (S : Finset J) :
    (∀ j : J, A j) →+ (∀ j : S, A j) := AddMonoidHom.pi fun j : S => Pi.evalAddMonoidHom A j.1
lemma addSubgroup_card_mul_eq_sup_mul_inf {G : Type*} [AddCommGroup G] [Finite G] (H K : AddSubgroup G) :
    Nat.card H * Nat.card K = Nat.card (H ⊔ K : AddSubgroup G) * Nat.card (H ⊓ K : AddSubgroup G) := by
  let φ : H × K →+ (H ⊔ K : AddSubgroup G) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, AddSubgroup.add_mem_sup p.1.2 p.2.2⟩
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp [add_left_comm, add_assoc] }
  have hquot := QuotientAddGroup.quotientKerEquivOfSurjective φ fun ⟨_, hx⟩ => by
    rcases AddSubgroup.mem_sup.mp hx with ⟨h, hh, k, hk, rfl⟩; exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
  have hker : φ.ker ≃+ (H ⊓ K : AddSubgroup G) :=
    { toFun := fun p => ⟨p.1.1.1, p.1.1.2, by
        have h0 : p.1.1.1 + p.1.2.1 = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp p.2)
        rw [eq_neg_of_add_eq_zero_left h0]; exact K.neg_mem p.1.2.2⟩
      invFun := fun x => ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, K.neg_mem x.2.2⟩), by rw [AddMonoidHom.mem_ker]; ext; simp [φ]⟩
      left_inv := fun ⟨⟨⟨h, _⟩, ⟨k, _⟩⟩, hk⟩ => by
        have : k = -h := eq_neg_of_add_eq_zero_right (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hk))
        subst this; rfl
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  have hlag := AddSubgroup.card_mul_index φ.ker; rw [AddSubgroup.index_eq_card] at hlag
  rw [← Nat.card_prod, ← hlag, mul_comm, Nat.card_congr hquot.toEquiv, Nat.card_congr hker.toEquiv]
/-- **Exact Multiplicative Submodularity of Subgroup Code Projections:**
`|π_{S ∪ T}(C)| * |π_{S ∩ T}(C)| ≤ |π_S(C)| * |π_T(C)|`. -/
theorem subgroupCode_projCard_submodular {J : Type*} [DecidableEq J] [Fintype J]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Fintype (A j)]
    (C : AddSubgroup (∀ j : J, A j)) (S T : Finset J) :
    Nat.card (C.map (coordProj (A := A) (S ∪ T))) * Nat.card (C.map (coordProj (A := A) (S ∩ T))) ≤
      Nat.card (C.map (coordProj (A := A) S)) * Nat.card (C.map (coordProj (A := A) T)) := by
  let kerU : Finset J → AddSubgroup C := fun U => ((coordProj (A := A) U).comp C.subtype).ker
  have hcard : ∀ U, Nat.card (C.map (coordProj (A := A) U)) * Nat.card (kerU U) = Nat.card C :=
    fun U => card_map_mul_card_ker C (coordProj (A := A) U)
  have hinf : kerU (S ∪ T) = kerU S ⊓ kerU T := by
    ext c; simp only [kerU, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      AddSubgroup.mem_inf, coordProj, funext_iff, AddMonoidHom.pi_apply, Pi.evalAddMonoidHom_apply,
      Pi.zero_apply, Subtype.forall, Finset.mem_union]
    exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩,
      fun ⟨h1, h2⟩ j hj => hj.elim (h1 j) (h2 j)⟩
  have hsup : kerU S ⊔ kerU T ≤ kerU (S ∩ T) := by
    rw [sup_le_iff]; constructor <;> intro c hc <;>
    · simp only [kerU, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        coordProj, funext_iff, AddMonoidHom.pi_apply, Pi.evalAddMonoidHom_apply, Pi.zero_apply,
        Subtype.forall, Finset.mem_inter] at hc ⊢
      first | exact fun j hj => hc j hj.1 | exact fun j hj => hc j hj.2
  have hker_ineq : Nat.card (kerU S) * Nat.card (kerU T) ≤ Nat.card (kerU (S ∩ T)) * Nat.card (kerU (S ∪ T)) := by
    rw [addSubgroup_card_mul_eq_sup_mul_inf (kerU S) (kerU T), hinf]
    exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hsup))
  refine Nat.le_of_mul_le_mul_right ?_
    (Nat.mul_pos (Nat.card_pos (α := kerU (S ∪ T))) (Nat.card_pos (α := kerU (S ∩ T))))
  calc Nat.card (C.map (coordProj (A := A) (S ∪ T))) * Nat.card (C.map (coordProj (A := A) (S ∩ T))) *
        (Nat.card (kerU (S ∪ T)) * Nat.card (kerU (S ∩ T)))
      = (Nat.card (C.map (coordProj (A := A) (S ∪ T))) * Nat.card (kerU (S ∪ T))) *
        (Nat.card (C.map (coordProj (A := A) (S ∩ T))) * Nat.card (kerU (S ∩ T))) := by ring
    _ = Nat.card C * Nat.card C := by rw [hcard (S ∪ T), hcard (S ∩ T)]
    _ = (Nat.card (C.map (coordProj (A := A) S)) * Nat.card (kerU S)) *
        (Nat.card (C.map (coordProj (A := A) T)) * Nat.card (kerU T)) := by rw [hcard S, hcard T]
    _ = (Nat.card (C.map (coordProj (A := A) S)) * Nat.card (C.map (coordProj (A := A) T))) *
        (Nat.card (kerU S) * Nat.card (kerU T)) := by ring
    _ ≤ (Nat.card (C.map (coordProj (A := A) S)) * Nat.card (C.map (coordProj (A := A) T))) *
        (Nat.card (kerU (S ∪ T)) * Nat.card (kerU (S ∩ T))) := by
      rw [mul_comm (Nat.card (kerU (S ∪ T)))]; exact Nat.mul_le_mul_left _ hker_ineq
/-- Logarithmic submodularity of `S ↦ log |π_S(C)|` (Paper 1 `App. A` L7220). -/
theorem subgroupCode_projLog_submodular {J : Type*} [DecidableEq J] [Fintype J]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Fintype (A j)]
    (C : AddSubgroup (∀ j : J, A j)) (S T : Finset J) :
    Real.log (Nat.card (C.map (coordProj (A := A) (S ∪ T))) : ℝ) +
      Real.log (Nat.card (C.map (coordProj (A := A) (S ∩ T))) : ℝ) ≤
    Real.log (Nat.card (C.map (coordProj (A := A) S)) : ℝ) +
      Real.log (Nat.card (C.map (coordProj (A := A) T)) : ℝ) := by
  have h1 : (0 : ℝ) < Nat.card (C.map (coordProj (A := A) (S ∪ T))) := Nat.cast_pos.mpr Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (C.map (coordProj (A := A) (S ∩ T))) := Nat.cast_pos.mpr Nat.card_pos
  have h3 : (0 : ℝ) < Nat.card (C.map (coordProj (A := A) S)) := Nat.cast_pos.mpr Nat.card_pos
  have h4 : (0 : ℝ) < Nat.card (C.map (coordProj (A := A) T)) := Nat.cast_pos.mpr Nat.card_pos
  rw [← Real.log_mul (ne_of_gt h1) (ne_of_gt h2), ← Real.log_mul (ne_of_gt h3) (ne_of_gt h4)]
  exact Real.log_le_log (mul_pos h1 h2) (by exact_mod_cast subgroupCode_projCard_submodular C S T)
end SubgroupCodeSubmodularity

/-! ## 3. Matroid-Span / Exterior Redundancy, Gram Volume Collapse & Edmonds Greedy Law -/

section MatroidSpanAndGramCollapse
noncomputable def indepSubsets {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (v : Fin m → V) (S : Finset (Fin m)) : Finset (Finset (Fin m)) := by
  classical exact S.powerset.filter fun B => LinearIndependent K (fun i : B => v i.1)
lemma indepSubsets_nonempty {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (v : Fin m → V) (S : Finset (Fin m)) : (indepSubsets (K := K) v S).Nonempty := by
  classical
  exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), linearIndependent_empty_type⟩⟩
/-- Maximum total score over all linearly independent subsets `B ⊆ S`. -/
noncomputable def maxIndepScore {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (v : Fin m → V) (w : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (indepSubsets (K := K) v S).sup' (indepSubsets_nonempty v S) fun B => ∑ i ∈ B, w i
/-- **Matroid-Span Exchange Lemma** (core of Paper 1 `lem:exterior-lists`). -/
theorem matroid_span_exchange_of_mem_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (v : Fin m → V) (w : Fin m → ℝ) (S A : Finset (Fin m)) (k : Fin m)
    (hAS : A ⊆ S) (_hk_not : k ∉ S) (hspan : v k ∈ Submodule.span K (v '' (A : Set (Fin m))))
    (hw : ∀ a ∈ A, w k ≤ w a) (B : Finset (Fin m)) (hBsub : B ⊆ insert k S)
    (hBind : LinearIndependent K (fun i : B => v i.1)) :
    ∃ B' : Finset (Fin m), B' ⊆ S ∧ LinearIndependent K (fun i : B' => v i.1) ∧ ∑ i ∈ B, w i ≤ ∑ i ∈ B', w i := by
  classical
  by_cases hkB : k ∈ B
  · let B0 : Finset (Fin m) := B.erase k
    have hB0_sub : B0 ⊆ S := fun x hx =>
      (Finset.mem_insert.mp (hBsub (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
    have hB0_ind : LinearIndependent K (fun i : B0 => v i.1) :=
      hBind.comp (fun i : B0 => ⟨i.1, Finset.mem_of_mem_erase i.2⟩)
        (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hvk_not_span : v k ∉ Submodule.span K (v '' (B0 : Set (Fin m))) := by
      intro hmem
      have hrange : (v '' (B0 : Set (Fin m))) = (fun i : B => v i.1) '' (Set.univ \ {⟨k, hkB⟩}) := by
        ext y; simp only [Set.mem_image, Finset.mem_coe, B0, Finset.mem_erase, Set.mem_sdiff,
          Set.mem_univ, Set.mem_singleton_iff, true_and, Subtype.exists, ne_eq, Subtype.mk.injEq]
        exact ⟨fun ⟨x, ⟨hne, hxB⟩, h⟩ => ⟨x, hxB, hne, h⟩, fun ⟨x, hxB, hne, h⟩ => ⟨x, ⟨hne, hxB⟩, h⟩⟩
      rw [hrange] at hmem; exact (linearIndependent_iff_notMem_span.mp hBind ⟨k, hkB⟩) hmem
    have hex_a : ∃ a ∈ A, v a ∉ Submodule.span K (v '' (B0 : Set (Fin m))) := by
      by_contra hall; push Not at hall
      have hsub : Submodule.span K (v '' (A : Set (Fin m))) ≤ Submodule.span K (v '' (B0 : Set (Fin m))) :=
        Submodule.span_le.mpr (by rintro _ ⟨a, ha, rfl⟩; exact hall a ha)
      exact hvk_not_span (hsub hspan)
    rcases hex_a with ⟨a, haA, hva_not⟩
    have ha_not_B0 : a ∉ B0 := fun h => hva_not (Submodule.subset_span (Set.mem_image_of_mem v h))
    refine ⟨insert a B0, Finset.insert_subset_iff.mpr ⟨hAS haA, hB0_sub⟩, ?_, ?_⟩
    · have hins : LinearIndepOn K v (insert a (B0 : Set (Fin m))) :=
        LinearIndepOn.insert (s := (B0 : Set (Fin m))) (x := a) hB0_ind hva_not
      exact hins.comp (fun i : ↥(insert a B0) => ⟨i.1, (Finset.coe_insert a B0) ▸ i.2⟩)
        (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    · have hB_eq : ∑ i ∈ B, w i = w k + ∑ i ∈ B0, w i := (Finset.add_sum_erase B w hkB).symm
      have hB'_eq : ∑ i ∈ insert a B0, w i = w a + ∑ i ∈ B0, w i := Finset.sum_insert ha_not_B0
      linarith [hw a haA]
  · exact ⟨B, fun x hx => (Finset.mem_insert.mp (hBsub hx)).resolve_left (fun h => hkB (h ▸ hx)), hBind, le_rfl⟩
/-- **Span-Redundant Zero-Gain Law (`lem:exterior-lists`):**
Adding `v_k ∈ span {v_a : a ∈ A}` (`A ⊆ S`, `∀ a ∈ A, w_k ≤ w_a`) gives strictly zero gain. -/
theorem maxIndepScore_insert_redundant_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (v : Fin m → V) (w : Fin m → ℝ) (S A : Finset (Fin m)) (k : Fin m)
    (hAS : A ⊆ S) (hk_not : k ∉ S) (hspan : v k ∈ Submodule.span K (v '' (A : Set (Fin m))))
    (hw : ∀ a ∈ A, w k ≤ w a) : maxIndepScore (K := K) v w (insert k S) = maxIndepScore (K := K) v w S := by
  classical
  apply le_antisymm
  · unfold maxIndepScore; rw [Finset.sup'_le_iff]; intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBpow, hBind⟩
    obtain ⟨B', hB'sub, hB'ind, hle⟩ :=
      matroid_span_exchange_of_mem_span v w S A k hAS hk_not hspan hw B (Finset.mem_powerset.mp hBpow) hBind
    exact le_trans hle (Finset.le_sup' (fun X => ∑ i ∈ X, w i)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'sub, hB'ind⟩))
  · unfold maxIndepScore; rw [Finset.sup'_le_iff]; intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBpow, hBind⟩
    exact Finset.le_sup' (fun X => ∑ i ∈ X, w i)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.Subset.trans (Finset.mem_powerset.mp hBpow) (Finset.subset_insert k S)), hBind⟩)
/-- **Collinear Duplicate Zero-Gain Corollary:** Adding `v_k = c • v_a` (`a ∈ S`, `w_k ≤ w_a`). -/
theorem maxIndepScore_insert_collinear_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (v : Fin m → V) (w : Fin m → ℝ) (S : Finset (Fin m)) (a k : Fin m)
    (ha : a ∈ S) (hk_not : k ∉ S) (c : K) (hcol : v k = c • v a) (hw : w k ≤ w a) :
    maxIndepScore (K := K) v w (insert k S) = maxIndepScore (K := K) v w S :=
  maxIndepScore_insert_redundant_eq v w S {a} k (Finset.singleton_subset_iff.mpr ha) hk_not
    (by rw [hcol]; exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))) (by simp [hw])
/-- **Zero-Vector Zero-Gain Corollary:** Adding `v_k = 0` gives strictly zero gain for ANY score. -/
theorem maxIndepScore_insert_zero_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (v : Fin m → V) (w : Fin m → ℝ) (S : Finset (Fin m)) (k : Fin m)
    (hk_not : k ∉ S) (hzero : v k = 0) : maxIndepScore (K := K) v w (insert k S) = maxIndepScore (K := K) v w S :=
  maxIndepScore_insert_redundant_eq v w S ∅ k (Finset.empty_subset S) hk_not
    (by rw [hzero]; exact Submodule.zero_mem _) (by simp)
def gramMatrix {r d : ℕ} (v : Fin r → (Fin d → ℝ)) : Matrix (Fin r) (Fin r) ℝ := fun i j => dotProduct (v i) (v j)
/-- **Gram Volume Collapse under Linear Dependence:** `¬ LinearIndependent ℝ v → det G = 0`. -/
theorem gramMatrix_det_eq_zero_of_not_linearIndependent {r d : ℕ}
    (v : Fin r → (Fin d → ℝ)) (hdep : ¬ LinearIndependent ℝ v) : (gramMatrix v).det = 0 := by
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  rcases hdep with ⟨c, hsum, i₀, hci₀⟩
  have hmul : (gramMatrix v).mulVec c = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, gramMatrix, Pi.zero_apply]
    have hcoord : ∀ a : Fin d, ∑ j : Fin r, c j * v j a = 0 := fun a => by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum a
    calc ∑ j : Fin r, (∑ a : Fin d, v i a * v j a) * c j
        = ∑ a : Fin d, v i a * (∑ j : Fin r, c j * v j a) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a : Fin d, v i a * 0 := Finset.sum_congr rfl fun a _ => by rw [hcoord a]
      _ = 0 := by simp
  by_contra hdet; exact hci₀ (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) i₀)
/-- Orthonormal vector families achieve unit Gram determinant `det G = 1`. -/
theorem gramMatrix_det_eq_one_of_orthonormal {r d : ℕ} (v : Fin r → (Fin d → ℝ))
    (horth : ∀ i j, dotProduct (v i) (v j) = if i = j then 1 else 0) : (gramMatrix v).det = 1 := by
  rw [show gramMatrix v = 1 by ext i j; simp [gramMatrix, horth, Matrix.one_apply], Matrix.det_one]
/-- **Linear-Span Rank Submodularity:**
`finrank (span (A ∪ B)) + finrank (span (A ∩ B)) ≤ finrank (span A) + finrank (span B)`. -/
theorem finrank_span_submodular {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : Set V) :
    Module.finrank K (Submodule.span K (A ∪ B)) + Module.finrank K (Submodule.span K (A ∩ B)) ≤
      Module.finrank K (Submodule.span K A) + Module.finrank K (Submodule.span K B) := by
  have hle : Module.finrank K (Submodule.span K (A ∩ B)) ≤
      Module.finrank K (Submodule.span K A ⊓ Submodule.span K B : Submodule K V) :=
    Submodule.finrank_mono (le_inf (Submodule.span_mono Set.inter_subset_left) (Submodule.span_mono Set.inter_subset_right))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K A) (Submodule.span K B)
  rw [Submodule.span_union]; omega
/-- Greedy independent subset `G = {i | v_i ∉ span {v_j | j < i}}`. -/
noncomputable def greedyIndepSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (v : Fin m → V) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i : Fin m => v i ∉ Submodule.span K (v '' {j : Fin m | j < i})
lemma greedyIndepSet_linearIndependent {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (v : Fin m → V) : LinearIndependent K (fun i : greedyIndepSet (K := K) v => v i.1) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum; by_contra hall; push Not at hall
  let supp := s.filter fun i => g i ≠ 0
  have hsupp_ne : supp.Nonempty := by rcases hall with ⟨i, hi, hgi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  let imax := supp.max' hsupp_ne; have himax_mem : imax ∈ supp := Finset.max'_mem supp hsupp_ne
  have hgmax_ne : g imax ≠ 0 := (Finset.mem_filter.mp himax_mem).2
  have hsum_supp : ∑ i ∈ supp, g i • v i.1 = 0 := by
    rw [← hsum]; refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    rw [show g i = 0 by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩), zero_smul]
  have hsplit : g imax • v imax.1 + ∑ i ∈ supp.erase imax, g i • v i.1 = 0 := by
    rw [Finset.add_sum_erase supp (fun i => g i • v i.1) himax_mem, hsum_supp]
  apply (Finset.mem_filter.mp imax.2).2
  rw [show v imax.1 = (-(g imax)⁻¹) • ∑ i ∈ supp.erase imax, g i • v i.1 by
    have h1 := eq_neg_of_add_eq_zero_left hsplit
    calc v imax.1 = (g imax)⁻¹ • (g imax • v imax.1) := by rw [inv_smul_smul₀ hgmax_ne]
      _ = (g imax)⁻¹ • (-∑ i ∈ supp.erase imax, g i • v i.1) := by rw [h1]
      _ = (-(g imax)⁻¹) • ∑ i ∈ supp.erase imax, g i • v i.1 := by rw [smul_neg, neg_smul]]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
  have hi_lt : i.1 < imax.1 :=
    lt_of_le_of_ne (Finset.le_max' supp i (Finset.mem_of_mem_erase hi))
      fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
  exact Submodule.subset_span ⟨i.1, hi_lt, rfl⟩

lemma greedyIndepSet_prefix_span_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (v : Fin m → V) (k : Fin m) :
    Submodule.span K (v '' ↑((greedyIndepSet (K := K) v).filter (· ≤ k))) =
      Submodule.span K (v '' {j : Fin m | j ≤ k}) := by
  have hsub_set : (((greedyIndepSet (K := K) v).filter (· ≤ k) : Finset (Fin m)) : Set (Fin m)) ⊆
      {j : Fin m | j ≤ k} := fun j hj => (Finset.mem_filter.mp hj).2
  apply le_antisymm (Submodule.span_mono (Set.image_mono hsub_set))
  rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
  have haux : ∀ n : ℕ, ∀ j : Fin m, j.1 = n → j ≤ k →
      v j ∈ Submodule.span K (v '' ↑((greedyIndepSet (K := K) v).filter (· ≤ k))) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hjn hjk; by_cases hmem : v j ∈ Submodule.span K (v '' {r : Fin m | r < j})
      · have hsub : Submodule.span K (v '' {r : Fin m | r < j}) ≤
            Submodule.span K (v '' ↑((greedyIndepSet (K := K) v).filter (· ≤ k))) :=
          Submodule.span_le.mpr (by
            rintro _ ⟨r, hrlt, rfl⟩; exact ih r.1 (hjn ▸ hrlt) r rfl (le_trans (le_of_lt hrlt) hjk))
        exact hsub hmem
      · have hjG : j ∈ greedyIndepSet (K := K) v := by
          unfold greedyIndepSet; classical exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩
        exact Submodule.subset_span (Set.mem_image_of_mem v (Finset.mem_filter.mpr ⟨hjG, hjk⟩))
  exact haux j.1 j rfl hj
/-- **Edmonds Matroid-Greedy Optimality (Paper 1 `cor:scalar-lift` L7910–7915):**
For nonincreasing nonnegative scores `w 0 ≥ w 1 ≥ ... ≥ w (m-1) ≥ 0`, the greedy independent
set achieves `maxIndepScore v w univ`. -/
theorem edmonds_greedy_optimal {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m : ℕ} (v : Fin m → V) (w : Fin m → ℝ)
    (hw_anti : Antitone w) (hw_nn : ∀ i, 0 ≤ w i) :
    ∑ i ∈ greedyIndepSet (K := K) v, w i = maxIndepScore (K := K) v w Finset.univ := by
  let G := greedyIndepSet (K := K) v
  apply le_antisymm
    (Finset.le_sup' (fun B => ∑ i ∈ B, w i) (by
      unfold indepSubsets; classical
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ G),
        greedyIndepSet_linearIndependent v⟩))
  rw [Finset.sup'_le_iff]; intro B hB
  have hBind : LinearIndependent K (fun i : B => v i.1) := by
    unfold indepSubsets at hB; classical exact (Finset.mem_filter.mp hB).2
  have hpref : ∀ k : Fin m, (B.filter (· ≤ k)).card ≤ (G.filter (· ≤ k)).card := fun k => by
    let B_k := B.filter (· ≤ k); let G_k := G.filter (· ≤ k)
    have hBk_ind : LinearIndependent K (fun i : B_k => v i.1) :=
      hBind.comp (fun i : B_k => ⟨i.1, (Finset.mem_filter.mp i.2).1⟩)
        (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hGk_ind : LinearIndependent K (fun i : G_k => v i.1) :=
      (greedyIndepSet_linearIndependent v).comp (fun i : G_k => ⟨i.1, (Finset.mem_filter.mp i.2).1⟩)
        (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hBk_le : B_k.card ≤ Module.finrank K (Submodule.span K (v '' {j : Fin m | j ≤ k})) := by
      rw [← Fintype.card_coe B_k, ← finrank_span_eq_card hBk_ind]
      exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨i, h⟩ => ⟨i.1, (Finset.mem_filter.mp i.2).2, h⟩)
    have hGk_eq : G_k.card = Module.finrank K (Submodule.span K (v '' {j : Fin m | j ≤ k})) := by
      rw [← greedyIndepSet_prefix_span_eq v k,
        show (v '' (G_k : Set (Fin m))) = Set.range (fun i : G_k => v i.1) by ext y; simp,
        finrank_span_eq_card hGk_ind, Fintype.card_coe]
    dsimp only [B_k, G_k] at hBk_le hGk_eq; omega
  let Δ : Fin m → ℝ := fun k => if h : k.1 + 1 < m then w k - w ⟨k.1 + 1, h⟩ else w k
  have hΔ_nn : ∀ k : Fin m, 0 ≤ Δ k := fun k => by
    dsimp only [Δ]; split_ifs with h
    · exact sub_nonneg.mpr (hw_anti (Fin.mk_le_mk.mpr (Nat.le_succ k.1)))
    · exact hw_nn k
  have htelescope : ∀ i : Fin m, w i = ∑ k ∈ Finset.univ.filter (i ≤ ·), Δ k := fun i => by
    induction h : m - 1 - i.1 generalizing i with
    | zero =>
      have hi_last : ¬ (i.1 + 1 < m) := by omega
      rw [show Finset.univ.filter (i ≤ ·) = {i} by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hle => Fin.ext (by omega), fun heq => heq ▸ le_rfl⟩, Finset.sum_singleton]
      simp [Δ, hi_last]
    | succ d ih =>
      have hi_lt : i.1 + 1 < m := by omega
      let i' : Fin m := ⟨i.1 + 1, hi_lt⟩
      rw [show Finset.univ.filter (i ≤ ·) = insert i (Finset.univ.filter (i' ≤ ·)) by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i', Fin.le_def]
        exact ⟨fun hle => if heq : k.1 = i.1 then Or.inl (Fin.ext heq) else Or.inr (by omega),
          fun h => h.elim (fun h => h ▸ le_rfl) (by omega)⟩,
        Finset.sum_insert (by simp [i', Fin.le_def]), ← ih i' (by dsimp [i']; omega)]
      simp [Δ, hi_lt, i']
  have hsum_parts : ∀ X : Finset (Fin m), ∑ i ∈ X, w i = ∑ k : Fin m, Δ k * ((X.filter (· ≤ k)).card : ℝ) :=
    fun X => by
      calc ∑ i ∈ X, w i = ∑ i ∈ X, ∑ k ∈ Finset.univ.filter (i ≤ ·), Δ k := Finset.sum_congr rfl fun i _ => htelescope i
        _ = ∑ i ∈ X, ∑ k : Fin m, if i ≤ k then Δ k else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ k : Fin m, ∑ i ∈ X, if i ≤ k then Δ k else 0 := Finset.sum_comm
        _ = ∑ k : Fin m, Δ k * ((X.filter (· ≤ k)).card : ℝ) := Finset.sum_congr rfl fun k _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_parts B, hsum_parts G]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hpref k) (hΔ_nn k)

end MatroidSpanAndGramCollapse
end FormalMathematics.TensorSpectrum.ScoredExteriorMatroidAndZonotope
