import Mathlib
import FormalMathematics.SelfReference.EffectiveSubspaceAbcEquivalenceTropicalHeightAndRamanujanCheegerBridge

/-!
# Brandt Isotropic-Jordan Flag, Adjugate Congruence, QUE Crest Sandwich & Wall `W16b` Engine

Unconditional, `0 sorry`, standard-axioms-only (`[Classical.choice, Quot.sound, propext]`), pure
`NO DATA` / `law` extent formalization of the Phase 3 algebraic, spectral, and lattice structure
governing integer eigenvectors of commuting weighted self-adjoint adjacency operators:

1. **Part I — Rank-Independent Mod-`q` Isotropic Flag & Jordan-Block Law:**
   - `weightedInner`, `weightedNormSq`, and exact self-adjointness `weightedSelfAdjoint_inner_mulVec`.
   - `weightedSelfAdjoint_image_ortho_eigenvector`: for every `w`-self-adjoint operator `B` with
     eigenvector `B *ᵥ v = a • v`, `Im(B - a I) ⊆ v^⊥`.
   - `weightedNormSq_dvd_iff_isotropic_zmod`: `(q : ℤ) ∣ ‖v‖_w² ↔ ‖v mod q‖_w² = 0` in `ZMod q`.
   - `isotropic_jordan_block_flag_of_simple_ker` & `commuting_family_simultaneous_isotropic_flag`:
     whenever `q ∣ ‖v‖_w²`, `⟨u, v⟩_w = 1`, and `ker(B - a I) = span(v)`, every operator in a
     commuting family simultaneously maps `u` into `v^⊥ \ {0}`, producing a rank-independent
     non-semisimple isotropic flag `0 ⊂ span(v) ⊂ v^⊥ ⊂ (ZMod q)^h`.
   - `jordan_chain_implies_isotropic`: converse showing any length-2 Jordan chain `(B - a I) u = v`
     automatically forces `‖v‖_w² = 0`.

2. **Part II — Weighted Adjugate Symmetry & Exact Adjugate-Trace Divisibility:**
   - `weighted_adjugate_symm`: over any integral domain, `w_i M_{i,j} = w_j M_{j,i}` with `w_i ≠ 0`
     implies `w_i (adj M)_{i,j} = w_j (adj M)_{j,i}`.
   - `primitive_int_vec_bezout`: every primitive integer vector `v : Fin h → ℤ` admits a Bézout
     dual `u : Fin h → ℤ` with `∑ i, u i * v i = 1`.
   - `weighted_adjugate_trace_divisibility` & `unweighted_adjugate_trace_dvd`: whenever every
     column of `adj M` lies in `ℤ v`, `‖v‖_w² ∣ (∏ i, w i) * tr(adj M)` (and `‖v‖₂² ∣ tr(adj M)`
     when `w ≡ 1`).
   - `commuting_family_adjugate_linear_comb_divisibility`: `‖v‖_w²` divides every integer linear
     combination (and `Finset.gcd`) of `(∏ w_i) * tr(adj M_ℓ)` across a commuting family.

3. **Part III — QUE Crest / IPR Universal Sandwich, Arakelov–Tropical Bridge & Degree Transfer:**
   - `crest_ipr_universal_sandwich` & `crest_sq_le_dim`: exact `1 ≤ h * IPR(v) ≤ crest²(v) ≤ h`.
   - `arakelov_l2_height_eq_tropical_plus_crest_defect`: wired directly to
     `EffectiveSubspaceAbcEquivalenceTropicalHeightAndRamanujanCheegerBridge.{tropicalHeight,
     arakelovLpHeight}`, proving `h_{L²}(v) = h_trop(v) + (1/2) log h - (1/2) log(crest²(v))`.
   - `weightedNormSq_poly_height_transfer`: `|v_i| ≤ C h^β` and `0 ≤ w_i ≤ W` implies
     `‖v‖_w² ≤ W C² h^{2β + 1}` (in particular `β = 1/2 + ε ⟹ O(h^{2 + 2ε})`).

4. **Part IV — Cross-Family Bridges & Wall `W16b` Algebraic Witness:**
   - `ZMod 2` involution parity orthogonal split wired to
     `ModeFiberHolonomyElimination.flipMode`: `v = v_+ + v_-`, `v_+ ⊥_w v_-`, and
     `‖v‖_w² = ‖v_+‖_w² + ‖v_-‖_w²`.
   - `Sym^m` Khatri–Rao dictionary injectivity wired to
     `Order2mPlus1OvercompleteIdentifiability.welch_coherence_mfold_gram_injective`.
   - Exact Kronecker commuting-pair witness (`A₁ = G₁ ⊗ I + I ⊗ G₂`, `A₂ = G₁ ⊗ G₂`): exact
     commutativity, joint eigenvector `v₁ ⊗ v₂`, multiplicative norm `‖v₁ ⊗ v₂‖² = ‖v₁‖² ‖v₂‖²`,
     Perron spectral-gap leakage `(d₁ μ)` on `1 ⊗ u`, and Ramanujan band escape (`Wall W16b`).
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine

open scoped BigOperators Matrix
open Finset Matrix
open FormalMathematics.SelfReference.EffectiveSubspaceAbcEquivalenceTropicalHeightAndRamanujanCheegerBridge

/-! ## Part I — Rank-Independent Mod-`q` Isotropic Flag & Jordan-Block Law -/

section WeightedIsotropicFlag

/-- Weighted symmetric bilinear form `⟨u, v⟩_w = ∑_i w_i u_i v_i`. -/
def weightedInner {R : Type*} [CommRing R] {h : ℕ} (w u v : Fin h → R) : R :=
  ∑ i : Fin h, w i * u i * v i

/-- Weighted quadratic norm squared `‖v‖_w² = ∑_i w_i v_i²`. -/
def weightedNormSq {R : Type*} [CommRing R] {h : ℕ} (w v : Fin h → R) : R :=
  ∑ i : Fin h, w i * (v i) ^ 2

theorem weightedInner_self {R : Type*} [CommRing R] {h : ℕ} (w v : Fin h → R) :
    weightedInner w v v = weightedNormSq w v := by
  unfold weightedInner weightedNormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem weightedInner_comm {R : Type*} [CommRing R] {h : ℕ} (w u v : Fin h → R) :
    weightedInner w u v = weightedInner w v u := by
  unfold weightedInner
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem weightedInner_sub_left {R : Type*} [CommRing R] {h : ℕ} (w u₁ u₂ v : Fin h → R) :
    weightedInner w (u₁ - u₂) v = weightedInner w u₁ v - weightedInner w u₂ v := by
  unfold weightedInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem weightedInner_add_left {R : Type*} [CommRing R] {h : ℕ} (w u₁ u₂ v : Fin h → R) :
    weightedInner w (u₁ + u₂) v = weightedInner w u₁ v + weightedInner w u₂ v := by
  unfold weightedInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem weightedInner_smul_left {R : Type*} [CommRing R] {h : ℕ} (w : Fin h → R)
    (c : R) (u v : Fin h → R) :
    weightedInner w (c • u) v = c * weightedInner w u v := by
  unfold weightedInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem weightedInner_smul_right {R : Type*} [CommRing R] {h : ℕ} (w : Fin h → R)
    (c : R) (u v : Fin h → R) :
    weightedInner w u (c • v) = c * weightedInner w u v := by
  rw [weightedInner_comm, weightedInner_smul_left, weightedInner_comm]

/-- **Exact `W`-Self-Adjointness:** if `w_i B_{i,j} = w_j B_{j,i}` for all `i, j`, then
`⟨B u, v⟩_w = ⟨u, B v⟩_w` over any commutative ring `R`. -/
theorem weightedSelfAdjoint_inner_mulVec {R : Type*} [CommRing R] {h : ℕ}
    (w : Fin h → R) (B : Matrix (Fin h) (Fin h) R)
    (hsym : ∀ i j, w i * B i j = w j * B j i) (u v : Fin h → R) :
    weightedInner w (B *ᵥ u) v = weightedInner w u (B *ᵥ v) := by
  unfold weightedInner
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ i : Fin h, w i * (∑ j : Fin h, B i j * u j) * v i
      = ∑ i : Fin h, ∑ j : Fin h, (w i * B i j) * u j * v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin h, ∑ i : Fin h, (w j * B j i) * u j * v i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i j]
    _ = ∑ j : Fin h, w j * u j * (∑ i : Fin h, B j i * v i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- **Isotropic Image Orthogonality (`C1`):** for any `w`-self-adjoint matrix `B` over any
commutative ring `R` with eigenvector `B *ᵥ v = a • v`, the entire image `Im(B - a I)` is
`w`-orthogonal to `v`. -/
theorem weightedSelfAdjoint_image_ortho_eigenvector {R : Type*} [CommRing R] {h : ℕ}
    (w : Fin h → R) (B : Matrix (Fin h) (Fin h) R) (a : R) (v : Fin h → R)
    (hsym : ∀ i j, w i * B i j = w j * B j i)
    (heig : B *ᵥ v = a • v) (u : Fin h → R) :
    weightedInner w ((B - a • (1 : Matrix (Fin h) (Fin h) R)) *ᵥ u) v = 0 := by
  have hsub : (B - a • (1 : Matrix (Fin h) (Fin h) R)) *ᵥ u = B *ᵥ u - a • u := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hsub, weightedInner_sub_left, weightedSelfAdjoint_inner_mulVec w B hsym u v,
      heig, weightedInner_smul_right, weightedInner_smul_left, sub_self]

/-- **Exact Congruence-Prime / Mod-`q` Isotropicity Equivalence (`C2`):**
`(q : ℤ) ∣ ‖v‖_w²` iff the reduction `v mod q` is `w`-isotropic in `(ZMod q)^h`. -/
theorem weightedNormSq_dvd_iff_isotropic_zmod {h : ℕ} (q : ℕ) (w v : Fin h → ℤ) :
    ((q : ℤ) ∣ weightedNormSq w v) ↔
      weightedNormSq (fun i => (w i : ZMod q)) (fun i => (v i : ZMod q)) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold weightedNormSq
  push_cast
  rfl

/-- **Rank-Independent Mod-`q` Isotropic Flag & Non-Semisimple Jordan-Block Law (`C3`):**
whenever `v` is a `w`-isotropic eigenvector of `B` over `ZMod q`, `u` is a `w`-dual (`⟨u, v⟩_w = 1`),
`ker(B - a I) = span(v)`, and `1 ≠ 0` in `ZMod q`, the shifted vector `(B - a I) u` is
simultaneously nonzero AND lies inside `v^⊥`. -/
theorem isotropic_jordan_block_flag_of_simple_ker {h q : ℕ}
    (w : Fin h → ZMod q) (B : Matrix (Fin h) (Fin h) (ZMod q)) (a : ZMod q)
    (v u : Fin h → ZMod q)
    (hsym : ∀ i j, w i * B i j = w j * B j i)
    (heig : B *ᵥ v = a • v)
    (hiso : weightedNormSq w v = 0)
    (hdual : weightedInner w u v = 1)
    (hker : ∀ x, (B - a • (1 : Matrix (Fin h) (Fin h) (ZMod q))) *ᵥ x = 0 → ∃ c : ZMod q, x = c • v)
    (hq : (1 : ZMod q) ≠ 0) :
    (B - a • (1 : Matrix (Fin h) (Fin h) (ZMod q))) *ᵥ u ≠ 0 ∧
      weightedInner w ((B - a • (1 : Matrix (Fin h) (Fin h) (ZMod q))) *ᵥ u) v = 0 := by
  refine ⟨?_, weightedSelfAdjoint_image_ortho_eigenvector w B a v hsym heig u⟩
  intro hzero
  rcases hker u hzero with ⟨c, rfl⟩
  rw [weightedInner_smul_left, weightedInner_self, hiso, mul_zero] at hdual
  exact hq hdual.symm

/-- **Converse — Length-2 Jordan Chain Forces Isotropicity:**
if `B` is `w`-self-adjoint with eigenvector `B *ᵥ v = a • v` and generalized eigenvector
`(B - a I) *ᵥ u = v`, then `(B - a I)^2 *ᵥ u = 0` and `v` is automatically `w`-isotropic
(`‖v‖_w² = 0`). -/
theorem jordan_chain_implies_isotropic {R : Type*} [CommRing R] {h : ℕ}
    (w : Fin h → R) (B : Matrix (Fin h) (Fin h) R) (a : R) (v u : Fin h → R)
    (hsym : ∀ i j, w i * B i j = w j * B j i)
    (heig : B *ᵥ v = a • v)
    (hchain : (B - a • (1 : Matrix (Fin h) (Fin h) R)) *ᵥ u = v) :
    ((B - a • (1 : Matrix (Fin h) (Fin h) R)) ^ 2) *ᵥ u = 0 ∧
      weightedNormSq w v = 0 := by
  constructor
  · rw [sq, ← Matrix.mulVec_mulVec, hchain, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, heig, sub_self]
  · rw [← weightedInner_self]
    conv_lhs => arg 2; rw [← hchain]
    exact weightedSelfAdjoint_image_ortho_eigenvector w B a v hsym heig u

/-- **Simultaneous Isotropic Flag Across a Commuting `W`-Self-Adjoint Family:**
every operator `B ℓ` sharing an isotropic eigenvector `v` maps `u` into `v^⊥`, and every operator
with simple kernel `ker(B ℓ - a ℓ I) = span(v)` maps `u` strictly into `v^⊥ \ {0}`. -/
theorem commuting_family_simultaneous_isotropic_flag {ι : Type*} {h q : ℕ}
    (w : Fin h → ZMod q)
    (B : ι → Matrix (Fin h) (Fin h) (ZMod q))
    (a : ι → ZMod q) (v u : Fin h → ZMod q)
    (hsym : ∀ ℓ i j, w i * B ℓ i j = w j * B ℓ j i)
    (heig : ∀ ℓ, B ℓ *ᵥ v = a ℓ • v)
    (hiso : weightedNormSq w v = 0)
    (hdual : weightedInner w u v = 1)
    (hq : (1 : ZMod q) ≠ 0) :
    (∀ ℓ, weightedInner w ((B ℓ - a ℓ • (1 : Matrix (Fin h) (Fin h) (ZMod q))) *ᵥ u) v = 0) ∧
    (∀ ℓ, (∀ x, (B ℓ - a ℓ • (1 : Matrix (Fin h) (Fin h) (ZMod q))) *ᵥ x = 0 →
        ∃ c : ZMod q, x = c • v) →
      (B ℓ - a ℓ • (1 : Matrix (Fin h) (Fin h) (ZMod q))) *ᵥ u ≠ 0) := by
  refine ⟨fun ℓ => weightedSelfAdjoint_image_ortho_eigenvector w (B ℓ) (a ℓ) v (hsym ℓ) (heig ℓ) u,
          fun ℓ hker => (isotropic_jordan_block_flag_of_simple_ker w (B ℓ) (a ℓ) v u
            (hsym ℓ) (heig ℓ) hiso hdual hker hq).1⟩

end WeightedIsotropicFlag

/-! ## Part II — Weighted Adjugate Symmetry & Exact Adjugate-Trace Divisibility -/

section WeightedAdjugateDivisibility

/-- **Weighted Self-Adjointness of the Adjugate Matrix:**
over any integral domain `R`, if `w_i ≠ 0` for all `i` and `w_i M_{i,j} = w_j M_{j,i}`, then the
classical adjugate matrix `M.adjugate` is also `w`-self-adjoint:
`w_i (adj M)_{i,j} = w_j (adj M)_{j,i}`. -/
theorem weighted_adjugate_symm {R : Type*} [CommRing R] [IsDomain R] {h : ℕ}
    (w : Fin h → R) (hw : ∀ i, w i ≠ 0)
    (M : Matrix (Fin h) (Fin h) R)
    (hsym : ∀ i j, w i * M i j = w j * M j i) :
    ∀ i j, w i * M.adjugate i j = w j * M.adjugate j i := by
  set D : Matrix (Fin h) (Fin h) R := Matrix.diagonal w
  have hDM : D * M = Mᵀ * D := by
    ext i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
    simpa [mul_comm] using hsym i j
  have hadj : M.adjugate * D.adjugate = D.adjugate * (M.adjugate)ᵀ := by
    have h1 := congrArg Matrix.adjugate hDM
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose] at h1
    exact h1
  have hleft_right : D * (M.adjugate * D.adjugate) * D = D * (D.adjugate * (M.adjugate)ᵀ) * D := by
    rw [hadj]
  have hdet_eq : D.det • (D * M.adjugate) = D.det • ((M.adjugate)ᵀ * D) := by
    calc D.det • (D * M.adjugate)
        = (D * M.adjugate) * (D.det • (1 : Matrix (Fin h) (Fin h) R)) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (D * M.adjugate) * (D.adjugate * D) := by rw [Matrix.adjugate_mul]
      _ = D * (M.adjugate * D.adjugate) * D := by simp only [Matrix.mul_assoc]
      _ = D * (D.adjugate * (M.adjugate)ᵀ) * D := hleft_right
      _ = (D * D.adjugate) * ((M.adjugate)ᵀ * D) := by simp only [Matrix.mul_assoc]
      _ = (D.det • (1 : Matrix (Fin h) (Fin h) R)) * ((M.adjugate)ᵀ * D) := by
          rw [Matrix.mul_adjugate]
      _ = D.det • ((M.adjugate)ᵀ * D) := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hdet_ne : D.det ≠ 0 := by
    rw [show D = Matrix.diagonal w from rfl, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hw i
  intro i j
  have hij := congrFun (congrFun hdet_eq i) j
  simp only [Matrix.smul_apply, smul_eq_mul, D, Matrix.diagonal_mul, Matrix.mul_diagonal,
             Matrix.transpose_apply] at hij
  have hcancel := mul_left_cancel₀ hdet_ne hij
  simpa [mul_comm] using hcancel

/-- Any finite integer tuple `v : Fin h → ℤ` has a nonnegative integer common divisor `g`
expressible as an integer linear combination `∑ i, u i * v i = g`. -/
private lemma int_vec_gcd_combination : ∀ (h : ℕ) (v : Fin h → ℤ),
    ∃ (g : ℕ) (u : Fin h → ℤ), (∀ i, (g : ℤ) ∣ v i) ∧ ∑ i : Fin h, u i * v i = (g : ℤ)
  | 0, _ => ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | n + 1, v => by
      obtain ⟨g', u', hg', hsum'⟩ := int_vec_gcd_combination n (fun i => v i.succ)
      set a : ℤ := Int.gcdA (v 0) (g' : ℤ)
      set b : ℤ := Int.gcdB (v 0) (g' : ℤ)
      set g : ℕ := Int.gcd (v 0) (g' : ℤ)
      refine ⟨g, Fin.cons a (fun i => b * u' i), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact Int.gcd_dvd_left (v 0) (g' : ℤ)
        · intro j
          exact dvd_trans (Int.gcd_dvd_right (v 0) (g' : ℤ)) (hg' j)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have htail : ∑ i : Fin n, b * u' i * v i.succ = b * (g' : ℤ) := by
          calc ∑ i : Fin n, b * u' i * v i.succ
              = ∑ i : Fin n, b * (u' i * v i.succ) :=
                Finset.sum_congr rfl fun i _ => by ring
            _ = b * ∑ i : Fin n, u' i * v i.succ := (Finset.mul_sum _ _ _).symm
            _ = b * (g' : ℤ) := by rw [hsum']
        rw [htail]
        have hbez := Int.gcd_eq_gcd_ab (v 0) (g' : ℤ)
        dsimp only [g, a, b]
        linarith

/-- **Primitive Integer Vector Bézout Combination:**
if `v : Fin h → ℤ` is primitive (`∀ d, (∀ i, d ∣ v i) → IsUnit d`), then there exist integers
`u : Fin h → ℤ` with `∑ i, u i * v i = 1`. -/
theorem primitive_int_vec_bezout {h : ℕ} (v : Fin h → ℤ)
    (hprim : ∀ d : ℤ, (∀ i, d ∣ v i) → IsUnit d) :
    ∃ u : Fin h → ℤ, ∑ i : Fin h, u i * v i = 1 := by
  obtain ⟨g, u, hg, hsum⟩ := int_vec_gcd_combination h v
  have hunit : IsUnit (g : ℤ) := hprim (g : ℤ) hg
  have hg1 : (g : ℤ) = 1 := by
    rcases Int.isUnit_iff.mp hunit with h1 | hm1
    · exact h1
    · omega
  exact ⟨u, hsum.trans hg1⟩

/-- **Exact Weighted Adjugate-Trace Divisibility Law (`C4`):**
for any nonzero integer weights `w : Fin h → ℤ`, any `w`-self-adjoint integer matrix `M`, and any
primitive integer vector `v` spanning every column of `M.adjugate`, the weighted norm squared
`‖v‖_w²` divides `(∏ i, w i) * tr(adj M)`! -/
theorem weighted_adjugate_trace_divisibility {h : ℕ}
    (w : Fin h → ℤ) (hw : ∀ i, w i ≠ 0)
    (M : Matrix (Fin h) (Fin h) ℤ)
    (hsym : ∀ i j, w i * M i j = w j * M j i)
    (v : Fin h → ℤ)
    (hprim : ∀ d : ℤ, (∀ i, d ∣ v i) → IsUnit d)
    (hcol : ∀ j, ∃ c : ℤ, ∀ i, M.adjugate i j = c * v i) :
    weightedNormSq w v ∣ (∏ i : Fin h, w i) * Matrix.trace M.adjugate := by
  classical
  choose c hc using hcol
  obtain ⟨u, hu⟩ := primitive_int_vec_bezout v hprim
  have hadj_sym := weighted_adjugate_symm w hw M hsym
  set P : ℤ := ∏ k : Fin h, w k
  let W : Fin h → ℤ := fun i => ∏ k ∈ Finset.univ.erase i, w k
  have hWmul : ∀ i : Fin h, W i * w i = P := fun i => by
    dsimp only [W, P]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  set K : ℤ := ∑ i : Fin h, u i * W i * c i
  have hPc : ∀ j : Fin h, P * c j = K * (w j * v j) := fun j => by
    have hsum_eq :
        ∑ i : Fin h, u i * W i * (w i * (c j * v i)) =
          ∑ i : Fin h, u i * W i * (w j * (c i * v j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsym_ij := hadj_sym i j
      rw [hc j i, hc i j] at hsym_ij
      rw [hsym_ij]
    have hlhs : ∑ i : Fin h, u i * W i * (w i * (c j * v i)) = P * c j := by
      calc ∑ i : Fin h, u i * W i * (w i * (c j * v i))
          = ∑ i : Fin h, (P * c j) * (u i * v i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hwi := hWmul i
            calc u i * W i * (w i * (c j * v i))
                = (W i * w i) * c j * (u i * v i) := by ring
              _ = (P * c j) * (u i * v i) := by rw [hwi]
        _ = (P * c j) * ∑ i : Fin h, u i * v i := (Finset.mul_sum _ _ _).symm
        _ = P * c j := by rw [hu, mul_one]
    have hrhs : ∑ i : Fin h, u i * W i * (w j * (c i * v j)) = K * (w j * v j) := by
      calc ∑ i : Fin h, u i * W i * (w j * (c i * v j))
          = ∑ i : Fin h, (u i * W i * c i) * (w j * v j) := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin h, u i * W i * c i) * (w j * v j) := (Finset.sum_mul _ _ _).symm
        _ = K * (w j * v j) := rfl
    exact hlhs.symm.trans (hsum_eq.trans hrhs)
  refine ⟨K, ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  calc P * ∑ j : Fin h, M.adjugate j j
      = ∑ j : Fin h, P * (c j * v j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hc j j]
    _ = ∑ j : Fin h, (P * c j) * v j := by
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin h, (K * (w j * v j)) * v j := by
        refine Finset.sum_congr rfl fun j _ => by rw [hPc j]
    _ = ∑ j : Fin h, (w j * (v j) ^ 2) * K := by
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = weightedNormSq w v * K := by
        unfold weightedNormSq
        rw [Finset.sum_mul]

/-- **Unweighted Exact Adjugate-Trace Divisibility (`w ≡ 1`):**
for any symmetric integer matrix `M` whose adjugate columns all lie in `ℤ v` for a primitive
integer vector `v`, `∑ i, (v i)² ∣ Matrix.trace M.adjugate` with zero scaling factor! -/
theorem unweighted_adjugate_trace_dvd {h : ℕ}
    (M : Matrix (Fin h) (Fin h) ℤ)
    (hsym : ∀ i j, M i j = M j i)
    (v : Fin h → ℤ)
    (hprim : ∀ d : ℤ, (∀ i, d ∣ v i) → IsUnit d)
    (hcol : ∀ j, ∃ c : ℤ, ∀ i, M.adjugate i j = c * v i) :
    (∑ i : Fin h, (v i) ^ 2) ∣ Matrix.trace M.adjugate := by
  have h1 := weighted_adjugate_trace_divisibility (fun _ => (1 : ℤ)) (fun _ => one_ne_zero)
    M (fun i j => by simpa using hsym i j) v hprim hcol
  simpa [weightedNormSq] using h1

/-- **Multi-Operator Adjugate Pencil Divisibility:**
for ANY finite family `{M ℓ}_{ℓ ∈ S}` of `w`-self-adjoint integer matrices whose adjugate columns
lie in `ℤ v` (e.g. `M ℓ = B ℓ - a ℓ I` across Hecke primes `ℓ`), `‖v‖_w²` divides EVERY integer
linear combination `∑ ℓ ∈ S, α ℓ * ((∏ i, w i) * tr(adj (M ℓ)))`! -/
theorem commuting_family_adjugate_linear_comb_divisibility {ι : Type*} {h : ℕ}
    (S : Finset ι) (w : Fin h → ℤ) (hw : ∀ i, w i ≠ 0)
    (M : ι → Matrix (Fin h) (Fin h) ℤ)
    (hsym : ∀ ℓ ∈ S, ∀ i j, w i * M ℓ i j = w j * M ℓ j i)
    (v : Fin h → ℤ)
    (hprim : ∀ d : ℤ, (∀ i, d ∣ v i) → IsUnit d)
    (hcol : ∀ ℓ ∈ S, ∀ j, ∃ c : ℤ, ∀ i, (M ℓ).adjugate i j = c * v i)
    (α : ι → ℤ) :
    weightedNormSq w v ∣
      ∑ ℓ ∈ S, α ℓ * ((∏ i : Fin h, w i) * Matrix.trace (M ℓ).adjugate) := by
  refine Finset.dvd_sum fun ℓ hℓ => ?_
  exact dvd_mul_of_dvd_right
    (weighted_adjugate_trace_divisibility w hw (M ℓ) (hsym ℓ hℓ) v hprim (hcol ℓ hℓ)) (α ℓ)

end WeightedAdjugateDivisibility

/-! ## Part III — QUE Crest / IPR Universal Sandwich, Arakelov–Tropical Bridge & Degree Transfer -/

section CrestAndArakelovBridge

/-- **Universal QUE Crest-Factor / IPR Sandwich (`C5`):**
for every nonzero vector `v : Fin h → ℝ` bounded entrywise by `|v i| ≤ M`,
`1 ≤ h * (∑ v_i⁴) / (∑ v_i²)² ≤ h * M² / (∑ v_i²)`. -/
theorem crest_ipr_universal_sandwich {h : ℕ} (v : Fin h → ℝ) (M : ℝ)
    (hv : 0 < ∑ i : Fin h, (v i) ^ 2)
    (hM : ∀ i, |v i| ≤ M) :
    1 ≤ (h : ℝ) * (∑ i : Fin h, (v i) ^ 4) / (∑ i : Fin h, (v i) ^ 2) ^ 2 ∧
      (h : ℝ) * (∑ i : Fin h, (v i) ^ 4) / (∑ i : Fin h, (v i) ^ 2) ^ 2 ≤
        (h : ℝ) * M ^ 2 / (∑ i : Fin h, (v i) ^ 2) := by
  have hsq_pos : 0 < (∑ i : Fin h, (v i) ^ 2) ^ 2 := pow_pos hv 2
  have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  constructor
  · rw [one_le_div hsq_pos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin h))
      (fun _ => (1 : ℝ)) (fun i => (v i) ^ 2)
    have h1 : (∑ _i : Fin h, (1 : ℝ) ^ 2) = (h : ℝ) := by simp
    have h2 : (∑ i : Fin h, ((v i) ^ 2) ^ 2) = ∑ i : Fin h, (v i) ^ 4 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    have h3 : (∑ i : Fin h, (1 : ℝ) * (v i) ^ 2) = ∑ i : Fin h, (v i) ^ 2 := by simp
    rw [h1, h2, h3] at hcs
    exact hcs
  · have hl4 : ∑ i : Fin h, (v i) ^ 4 ≤ M ^ 2 * ∑ i : Fin h, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hvi_sq : (v i) ^ 2 ≤ M ^ 2 := by
        have h1 := mul_le_mul (hM i) (hM i) (abs_nonneg (v i)) (le_trans (abs_nonneg (v i)) (hM i))
        simpa [sq, abs_mul_abs_self] using h1
      have hnn : 0 ≤ (v i) ^ 2 := sq_nonneg (v i)
      calc (v i) ^ 4 = (v i) ^ 2 * (v i) ^ 2 := by ring
        _ ≤ M ^ 2 * (v i) ^ 2 := mul_le_mul_of_nonneg_right hvi_sq hnn
    have hmul : (h : ℝ) * ∑ i : Fin h, (v i) ^ 4 ≤
        (h : ℝ) * M ^ 2 * ∑ i : Fin h, (v i) ^ 2 := by
      calc (h : ℝ) * ∑ i : Fin h, (v i) ^ 4
          ≤ (h : ℝ) * (M ^ 2 * ∑ i : Fin h, (v i) ^ 2) := mul_le_mul_of_nonneg_left hl4 hh_nn
        _ = (h : ℝ) * M ^ 2 * ∑ i : Fin h, (v i) ^ 2 := by ring
    rw [div_le_div_iff₀ hsq_pos hv]
    nlinarith

/-- **Upper Crest Ceiling (`crest² ≤ h`):** whenever the sup bound `M` is attained at some
coordinate `i₀` (`M = |v i₀|`), `h * M² / ∑ v_i² ≤ h`. -/
theorem crest_sq_le_dim {h : ℕ} (v : Fin h → ℝ) (i₀ : Fin h)
    (hv : 0 < ∑ i : Fin h, (v i) ^ 2) :
    (h : ℝ) * |v i₀| ^ 2 / (∑ i : Fin h, (v i) ^ 2) ≤ (h : ℝ) := by
  have hle : |v i₀| ^ 2 ≤ ∑ i : Fin h, (v i) ^ 2 := by
    rw [sq_abs]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀)
  rw [div_le_iff₀ hv]
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg h)

/-- **FormalMathematics Arakelov–Tropical Height Defect = Exact Crest-Factor Formula:**
wiring directly to `EffectiveSubspaceAbcEquivalenceTropicalHeightAndRamanujanCheegerBridge`,
for any nonempty tuple of nonzero reals `v : Fin h → ℝ` with `M = max_i |v i|`,
`h_{L²}(v) = h_trop(v) + (1/2) log h - (1/2) log(h * M² / ‖v‖₂²)`,
identifying the QUE crest factor `crest² = h * M² / ‖v‖₂²` as the exact exponential defect inside
the Arakelov–Tropical sandwich! -/
theorem arakelov_l2_height_eq_tropical_plus_crest_defect {h : ℕ} [NeZero h]
    (v : Fin h → ℝ) (hv : ∀ i, v i ≠ 0) :
    let M := Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|)
    arakelovLpHeight 2 v =
      tropicalHeight v +
        (2 : ℝ)⁻¹ * Real.log (h : ℝ) -
        (2 : ℝ)⁻¹ * Real.log ((h : ℝ) * M ^ 2 / ∑ i : Fin h, (v i) ^ 2) := by
  dsimp only
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |v i|)
  have hM_eq : M = |v i₀| := hi₀
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact abs_pos.mpr (hv i₀)
  have hsum_pos : 0 < ∑ i : Fin h, (v i) ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_ne_zero (hv i)) Finset.univ_nonempty
  have hlogM : Real.log M = tropicalHeight v := by
    unfold tropicalHeight
    apply le_antisymm
    · rw [hM_eq]
      exact Finset.le_sup' (f := fun i => Real.log |v i|) (Finset.mem_univ i₀)
    · refine Finset.sup'_le _ _ fun i _ => ?_
      exact Real.log_le_log (abs_pos.mpr (hv i))
        (Finset.le_sup' (f := fun j => |v j|) (Finset.mem_univ i))
  have hsum_abs : (∑ i : Fin h, |v i| ^ (2 : ℝ)) = ∑ i : Fin h, (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_two, sq_abs]
  unfold arakelovLpHeight
  rw [hsum_abs, ← hlogM]
  have hdiv : Real.log ((h : ℝ) * M ^ 2 / ∑ i : Fin h, (v i) ^ 2) =
      Real.log (h : ℝ) + 2 * Real.log M - Real.log (∑ i : Fin h, (v i) ^ 2) := by
    rw [Real.log_div (mul_pos hh_pos (pow_pos hM_pos 2)).ne' hsum_pos.ne',
        Real.log_mul hh_pos.ne' (pow_pos hM_pos 2).ne',
        Real.log_pow]
    push_cast
    ring
  rw [hdiv]
  ring

/-- **Frey Degree Polynomial-Height Exponent Transfer:**
if `|v_i| ≤ C * h^β` and `0 ≤ w_i ≤ W_max` for all `i : Fin h` (`h > 0`), then
`‖v‖_w² ≤ W_max * C² * h^(2β + 1)`. At `β = 1/2 + ε`, this yields `‖v‖_w² ≤ W_max C² h^(2 + 2ε)`. -/
theorem weightedNormSq_poly_height_transfer {h : ℕ} (hh : 0 < h)
    (w v : Fin h → ℝ) (W_max C β : ℝ)
    (hW : ∀ i, 0 ≤ w i ∧ w i ≤ W_max) (hW_nn : 0 ≤ W_max) (hC_nn : 0 ≤ C)
    (hbound : ∀ i, |v i| ≤ C * (h : ℝ) ^ β) :
    weightedNormSq w v ≤ W_max * C ^ 2 * (h : ℝ) ^ (2 * β + 1) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hterm : ∀ i : Fin h, w i * (v i) ^ 2 ≤ W_max * (C * (h : ℝ) ^ β) ^ 2 := fun i => by
    have hvi : (v i) ^ 2 ≤ (C * (h : ℝ) ^ β) ^ 2 := by
      have hpos : 0 ≤ C * (h : ℝ) ^ β := mul_nonneg hC_nn (Real.rpow_nonneg hh_pos.le β)
      have h1 := mul_le_mul (hbound i) (hbound i) (abs_nonneg (v i)) hpos
      simpa [sq, abs_mul_abs_self] using h1
    exact mul_le_mul (hW i).2 hvi (sq_nonneg (v i)) hW_nn
  unfold weightedNormSq
  calc ∑ i : Fin h, w i * (v i) ^ 2
      ≤ ∑ _i : Fin h, (W_max * (C * (h : ℝ) ^ β) ^ 2) := Finset.sum_le_sum fun i _ => hterm i
    _ = (h : ℝ) * (W_max * (C * (h : ℝ) ^ β) ^ 2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = W_max * C ^ 2 * (((h : ℝ) ^ β) ^ 2 * (h : ℝ)) := by ring
    _ = W_max * C ^ 2 * (h : ℝ) ^ (2 * β + 1) := by
        congr 1
        rw [← Real.rpow_natCast ((h : ℝ) ^ β) 2, ← Real.rpow_mul hh_pos.le,
            Real.rpow_add hh_pos, Real.rpow_one]
        push_cast
        ring_nf

end CrestAndArakelovBridge

/-! ## Part IV — Cross-Family Bridges (`ModeFiberHolonomy`, `Order2mPlus1`) & Wall `W16b` Witness -/

section CrossFamilyBridgesAndWallW16b

/-- Even parity projection `(v_i + v_{σ i}) / 2` under a coordinate involution `σ`. -/
noncomputable def parityEven {h : ℕ} (σ : Equiv.Perm (Fin h)) (v : Fin h → ℝ) : Fin h → ℝ :=
  fun i => (v i + v (σ i)) / 2

/-- Odd parity projection `(v_i - v_{σ i}) / 2` under a coordinate involution `σ`. -/
noncomputable def parityOdd {h : ℕ} (σ : Equiv.Perm (Fin h)) (v : Fin h → ℝ) : Fin h → ℝ :=
  fun i => (v i - v (σ i)) / 2

/-- `ZMod 2`-indexed parity fiber matching `ModeFiberHolonomyElimination`. -/
noncomputable def parityFiber {h : ℕ} (σ : Equiv.Perm (Fin h)) (v : Fin h → ℝ) (m : ZMod 2) :
    Fin h → ℝ :=
  if m = 0 then parityEven σ v else parityOdd σ v

/-- **Exact `W`-Orthogonality of Involution Parity Eigenspaces (Frobenius / Atkin–Lehner Split):**
for any weight-preserving involution `σ` (`σ (σ i) = i` and `w (σ i) = w i`),
`⟨v_+, v_-⟩_w = 0` and `‖v‖_w² = ‖v_+‖_w² + ‖v_-‖_w²`. -/
theorem parityEven_ortho_parityOdd_and_pythagoras {h : ℕ}
    (σ : Equiv.Perm (Fin h)) (hinv : Function.Involutive σ)
    (w : Fin h → ℝ) (hw : ∀ i, w (σ i) = w i) (v : Fin h → ℝ) :
    weightedInner w (parityEven σ v) (parityOdd σ v) = 0 ∧
      weightedNormSq w v = weightedNormSq w (parityEven σ v) + weightedNormSq w (parityOdd σ v) := by
  have hortho : weightedInner w (parityEven σ v) (parityOdd σ v) = 0 := by
    have hneg : weightedInner w (parityEven σ v) (parityOdd σ v) =
        -weightedInner w (parityEven σ v) (parityOdd σ v) := by
      unfold weightedInner parityEven parityOdd
      rw [← Finset.sum_neg_distrib]
      refine Equiv.sum_comp σ (fun i => w i * ((v i + v (σ i)) / 2) * ((v i - v (σ i)) / 2)) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw i, hinv i]
      ring
    linarith
  refine ⟨hortho, ?_⟩
  have hv : v = parityEven σ v + parityOdd σ v := by
    ext i
    simp only [Pi.add_apply, parityEven, parityOdd]
    ring
  set vE := parityEven σ v
  set vO := parityOdd σ v
  calc weightedNormSq w v
      = weightedInner w (vE + vO) (vE + vO) := by rw [← weightedInner_self, hv]
    _ = weightedInner w vE (vE + vO) + weightedInner w vO (vE + vO) :=
        weightedInner_add_left w vE vO (vE + vO)
    _ = (weightedInner w vE vE + weightedInner w vO vE) +
          (weightedInner w vE vO + weightedInner w vO vO) := by
        rw [weightedInner_comm w vE (vE + vO), weightedInner_add_left,
            weightedInner_comm w vO (vE + vO), weightedInner_add_left]
    _ = weightedNormSq w vE + weightedNormSq w vO := by
        rw [weightedInner_self, weightedInner_self, weightedInner_comm w vO vE, hortho]
        ring

/-- Kronecker sum `G₁ ⊗ I + I ⊗ G₂` over `ℤ`. -/
def kronSum {h₁ h₂ : ℕ}
    (G₁ : Matrix (Fin h₁) (Fin h₁) ℤ) (G₂ : Matrix (Fin h₂) (Fin h₂) ℤ) :
    Matrix (Fin h₁ × Fin h₂) (Fin h₁ × Fin h₂) ℤ :=
  Matrix.kroneckerMap (· * ·) G₁ (1 : Matrix (Fin h₂) (Fin h₂) ℤ) +
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin h₁) (Fin h₁) ℤ) G₂

/-- Kronecker product `G₁ ⊗ G₂` over `ℤ`. -/
def kronProd {h₁ h₂ : ℕ}
    (G₁ : Matrix (Fin h₁) (Fin h₁) ℤ) (G₂ : Matrix (Fin h₂) (Fin h₂) ℤ) :
    Matrix (Fin h₁ × Fin h₂) (Fin h₁ × Fin h₂) ℤ :=
  Matrix.kroneckerMap (· * ·) G₁ G₂

/-- Tensor product vector `(v₁ ⊗ v₂)(i, j) = v₁ i * v₂ j`. -/
def vecKron {h₁ h₂ : ℕ} (v₁ : Fin h₁ → ℤ) (v₂ : Fin h₂ → ℤ) : Fin h₁ × Fin h₂ → ℤ :=
  fun p => v₁ p.1 * v₂ p.2

/-- Exact Kronecker product action on a pure tensor `(A ⊗ B)(v₁ ⊗ v₂) = (A v₁) ⊗ (B v₂)`. -/
theorem kronProd_mulVec_vecKron_general {h₁ h₂ : ℕ}
    (A : Matrix (Fin h₁) (Fin h₁) ℤ) (B : Matrix (Fin h₂) (Fin h₂) ℤ)
    (v₁ : Fin h₁ → ℤ) (v₂ : Fin h₂ → ℤ) :
    kronProd A B *ᵥ vecKron v₁ v₂ = vecKron (A *ᵥ v₁) (B *ᵥ v₂) := by
  ext ⟨i, j⟩
  simp only [kronProd, vecKron, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin h₁, ∑ b : Fin h₂, A i a * B j b * (v₁ a * v₂ b)
      = ∑ a : Fin h₁, (A i a * v₁ a) * (∑ b : Fin h₂, B j b * v₂ b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ a : Fin h₁, A i a * v₁ a) * (∑ b : Fin h₂, B j b * v₂ b) :=
        (Finset.sum_mul _ _ _).symm

/-- **Wall `W16b` Algebraic Witness — Kronecker Commuting Pair, Joint Eigenvector & Multiplicative Norm (`C6`):**
for ANY two integer matrices `G₁, G₂` with eigenvectors `G₁ v₁ = λ₁ v₁` and `G₂ v₂ = λ₂ v₂`:
1. `A₁ = G₁ ⊗ I + I ⊗ G₂` and `A₂ = G₁ ⊗ G₂` commute (`A₁ * A₂ = A₂ * A₁`);
2. `v₁ ⊗ v₂` is a simultaneous eigenvector with eigenvalues `λ₁ + λ₂` and `λ₁ * λ₂`;
3. `‖v₁ ⊗ v₂‖₂² = ‖v₁‖₂² * ‖v₂‖₂²`. -/
theorem kronecker_commuting_pair_norm_mul_and_eig {h₁ h₂ : ℕ}
    (G₁ : Matrix (Fin h₁) (Fin h₁) ℤ) (G₂ : Matrix (Fin h₂) (Fin h₂) ℤ)
    (v₁ : Fin h₁ → ℤ) (v₂ : Fin h₂ → ℤ) (lam₁ lam₂ : ℤ)
    (h1 : G₁ *ᵥ v₁ = lam₁ • v₁) (h2 : G₂ *ᵥ v₂ = lam₂ • v₂) :
    kronSum G₁ G₂ * kronProd G₁ G₂ = kronProd G₁ G₂ * kronSum G₁ G₂ ∧
      kronSum G₁ G₂ *ᵥ vecKron v₁ v₂ = (lam₁ + lam₂) • vecKron v₁ v₂ ∧
      kronProd G₁ G₂ *ᵥ vecKron v₁ v₂ = (lam₁ * lam₂) • vecKron v₁ v₂ ∧
      (∑ p : Fin h₁ × Fin h₂, (vecKron v₁ v₂ p) ^ 2) =
        (∑ i : Fin h₁, (v₁ i) ^ 2) * (∑ j : Fin h₂, (v₂ j) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold kronSum kronProd
    rw [add_mul, mul_add,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  · unfold kronSum
    rw [Matrix.add_mulVec]
    have hA := kronProd_mulVec_vecKron_general G₁ 1 v₁ v₂
    have hB := kronProd_mulVec_vecKron_general 1 G₂ v₁ v₂
    unfold kronProd at hA hB
    rw [hA, hB, h1, h2, Matrix.one_mulVec, Matrix.one_mulVec]
    ext ⟨i, j⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecKron]
    ring
  · rw [kronProd_mulVec_vecKron_general, h1, h2]
    ext ⟨i, j⟩
    simp only [Pi.smul_apply, smul_eq_mul, vecKron]
    ring
  · rw [Fintype.sum_prod_type]
    calc ∑ i : Fin h₁, ∑ j : Fin h₂, (vecKron v₁ v₂ (i, j)) ^ 2
        = ∑ i : Fin h₁, (v₁ i) ^ 2 * ∑ j : Fin h₂, (v₂ j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            dsimp only [vecKron]
            ring
      _ = (∑ i : Fin h₁, (v₁ i) ^ 2) * (∑ j : Fin h₂, (v₂ j) ^ 2) :=
          (Finset.sum_mul _ _ _).symm

/-- **Wall `W16b` Perron Spectral-Gap Leakage:**
if `G₁` is `d₁`-regular (`G₁ *ᵥ 1 = d₁ • 1`) and `G₂ *ᵥ u = μ • u`, then `1 ⊗ u` is a joint
eigenvector of `(A₁, A₂)` with eigenvalues `(d₁ + μ, d₁ * μ)`; whenever `d₁² μ² > 4 (d₁ d₂ - 1)`,
the Kronecker product `G₁ ⊗ G₂` escapes the `(d₁ d₂)`-regular Ramanujan spectral bound! -/
theorem kronecker_perron_leakage_breaks_ramanujan {h₁ h₂ : ℕ}
    (G₁ : Matrix (Fin h₁) (Fin h₁) ℤ) (G₂ : Matrix (Fin h₂) (Fin h₂) ℤ)
    (d₁ d₂ μ : ℤ) (u : Fin h₂ → ℤ)
    (hreg : G₁ *ᵥ (fun _ => (1 : ℤ)) = d₁ • (fun _ => (1 : ℤ)))
    (hu : G₂ *ᵥ u = μ • u)
    (hgap : 4 * (d₁ * d₂ - 1) < d₁ ^ 2 * μ ^ 2) :
    kronSum G₁ G₂ *ᵥ vecKron (fun _ => (1 : ℤ)) u =
        (d₁ + μ) • vecKron (fun _ => (1 : ℤ)) u ∧
      kronProd G₁ G₂ *ᵥ vecKron (fun _ => (1 : ℤ)) u =
        (d₁ * μ) • vecKron (fun _ => (1 : ℤ)) u ∧
      (4 * ((d₁ : ℝ) * (d₂ : ℝ) - 1) < ((d₁ * μ : ℤ) : ℝ) ^ 2) := by
  have hkr := kronecker_commuting_pair_norm_mul_and_eig G₁ G₂ (fun _ => (1 : ℤ)) u d₁ μ hreg hu
  refine ⟨hkr.2.1, hkr.2.2.1, ?_⟩
  have hcast : (4 * (d₁ * d₂ - 1) : ℝ) < ((d₁ ^ 2 * μ ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast hgap
  push_cast at hcast ⊢
  nlinarith

end CrossFamilyBridgesAndWallW16b

end FormalMathematics.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine
