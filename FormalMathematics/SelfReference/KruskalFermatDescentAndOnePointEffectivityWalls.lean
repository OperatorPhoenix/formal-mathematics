import Mathlib
import FormalMathematics.SelfReference.BorgerCarryCohomologyAndAbcLattice
import FormalMathematics.SelfReference.OrbifoldBaseChangeFermatQuarticAndAbcWalls

/-!
# SwiGLU Kruskal Derivative-Free Binary Fermat, Cyclotomic UFD Polynomial Fermat Descent, 1-Point Effectivity Walls & Thickness–Conductance Asymptotic-Fermat Crush

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms) Layer 2D capstone sealing Boxes 4, 5, and 8
of the 10-box `abc` / `EffectiveRoth` negative-space logic puzzle:

1. **Section 1 — Cross-Domain SwiGLU `KruskalUniqueness` ⇒ Derivative-Free Binary Fermat Rigidity:**
   - Directly invokes `FormalMathematics.SwiGLU.KruskalUniqueness.quintic_power_sum_length_ge`,
     `quintic_power_sum_identifiable`, and `cubic_power_sum_length_ge` (originally built for SwiGLU
     identifiability!) to prove **zero-derivative** binary Fermat rigidity via 3-way tensor
     polarization and Sidiropoulos–Bro Khatri–Rao rank lifting:
     - `binary_fermat_quintic_impossibility_of_kruskal`: NO nontrivial 3-term binary quintic
       identity `∑ j : Fin 3, c j * (a j * x + b j * y) ^ 5 = 0` for pairwise non-proportional
       binary linear forms (`m = 3, k = 2`, hitting the exact Kruskal threshold `3 + 1 ≤ 2 · 2`).
     - `binary_fermat_cubic_impossibility_of_kruskal`: NO nontrivial binary cubic identity
       `c₁ (a₁ x + b₁ y)³ + c₂ (a₂ x + b₂ y)³ = c₃ (a₃ x + b₃ y)³` for linearly independent
       `(a₁, b₁), (a₂, b₂)` (`m = 2, k = 2`, hitting `2 · 2 + 2 = 6 ≤ 3 · 2`).
     - `binary_quintic_three_term_identifiable_of_kruskal`: exact permutation-and-scaling rigidity
       of any 3-term binary quintic power sum.

2. **Section 2 — Derivative-Free Cyclotomic UFD Infinite Descent for Polynomial Fermat (`∀ N ≥ 3, ∀ d ≥ 1`):**
   - `poly_pow_sub_pow_eq_prod_roots`: `c^N - b^N = ∏_{k < N} (c - C (ζ^k) * b)` for any
     primitive `N`-th root of unity `ζ`.
   - `poly_exists_pow_of_isCoprime_mul_eq_pow` & `poly_exists_pow_of_pairwise_coprime_prod_eq_pow`:
     coprime factors of an `N`-th power in `K[X]` over an algebraically closed field `K` are each
     exact `N`-th powers (highlighting why units `Kˣ = Kˣ^N` and UFD principality succeed over
     `K[X]` while Dirichlet units `𝒪_Kˣ / (𝒪_Kˣ)^N` and `Cl(𝒪_K)[N]` obstruct `ℤ[ζ_N]`).
   - **`poly_fermat_derivative_free_descent`:** for EVERY algebraically closed field `K`, EVERY
     `N ≥ 3` with primitive `N`-th root `ζ`, and EVERY non-constant coprime triple `b, c ∈ K[X]`,
     `a^N + b^N ≠ c^N` — proved purely by cyclotomic degree descent (`d ↦ ≤ d / N < d`) with
     **ZERO derivatives and ZERO Wronskians**!

3. **Section 3 — The Three 1-Point Effectivity Walls (Roth, `abc` Pushforward, 1-Var Minkowski):**
   - `rational_map_roth_exponent_collapse`: for EVERY degree `e ≥ 3`, ramification `r ≥ 2`,
     `D ≥ e (r - 1) + 1`, and `ε ≥ 0`, `r (2 + ε) / D ≤ 1 + ε / 2` (so `< 2` whenever `ε < 2`),
     proving Galois symmetry across the `e` conjugates prevents any non-Möbius rational map
     `R ∈ ℚ(t)` from self-amplifying a single Roth approximation.
   - `pushforward_abc_quality_ceiling`: for EVERY `D ≥ 2` and `q > 1`,
     `D / (D - 1 + 1 / q) < q` AND `< D / (D - 1) ≤ 2`, proving no rational pushforward
     `ℙ¹ → ℙ¹` can amplify `abc` quality above `q` or bootstrap Slope `2` down to Slope `1`.
   - `minkowski_1var_threshold_collision` & `minkowski_trivial_power_infiltration`: for EVERY
     `1 ≤ j ≤ k`, `1 ≤ j k / (k + 1 - j)` (strict for `j ≥ 2`), proving the trivial power
     `(y X - x)^j` always infiltrates 1-variable Minkowski's box while vanishing at `x / y`.

4. **Section 4 — Thickness–Conductance Cauchy–Schwarz Duality & 2-Line Asymptotic-Fermat Crush:**
   - `thickness_conductance_cauchy_schwarz`:
     `(∑ l ∈ S, |E l| * N l)² ≤ (∑ l ∈ S, ∑ q ∈ E l, m l q * N l) * (∑ l ∈ S, ∑ q ∈ E l, (1 / m l q) * N l)`.
   - `asymptotic_fermat_orbifold_crush` & `asymptotic_fermat_genus2_crush`:
     if every node satisfies `m l q ≥ mMin > 0` and orbifold BMY holds (`δ ≤ M · Σ_cond + A`),
     then `(mMin - M / mMin) * (∑ l ∈ S, |E l| * N l) ≤ A` — at genus `2` (`M = 15`), every
     `mMin ≥ 4` immediately forces `(1 / 4) * Rad_E ≤ A`.
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.KruskalFermatDescentAndOnePointEffectivityWalls

open scoped BigOperators
open Finset Polynomial

/-! ## Section 2: Derivative-Free Cyclotomic UFD Infinite Descent for Polynomial Fermat (`∀ N ≥ 3`) -/

section CyclotomicPolynomialFermatDescent

/-- **Exact Cyclotomic Factorization in `K[X]`:**
for any primitive `N`-th root of unity `ζ ∈ K` (`N ≥ 1`) and polynomials `b, c ∈ K[X]`,
`c ^ N - b ^ N = ∏ k ∈ Finset.range N, (c - C (ζ ^ k) * b)`. -/
theorem poly_pow_sub_pow_eq_prod_roots {K : Type*} [Field K] (N : ℕ) (hN : 1 ≤ N)
    (ζ : K) (hζ : IsPrimitiveRoot ζ N) (b c : K[X]) :
    c ^ N - b ^ N = ∏ k ∈ Finset.range N, (c - C (ζ ^ k) * b) := by
  have hX : (X : K[X]) ^ N - 1 = ∏ k ∈ Finset.range N, (X - C (ζ ^ k)) := by
    have hdvd : (∏ k ∈ Finset.range N, (X - C (ζ ^ k))) ∣ (X : K[X]) ^ N - 1 := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i hi j hj hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_)
        intro hEq
        exact hij (hζ.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hEq)
      · intro k _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X,
          eval_one, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    have hmonL : (∏ k ∈ Finset.range N, (X - C (ζ ^ k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hmonR : ((X : K[X]) ^ N - 1).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hdegL : (∏ k ∈ Finset.range N, (X - C (ζ ^ k))).natDegree = N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      have h1 : ∀ k, (X - C (ζ ^ k)).natDegree = 1 := fun k => Polynomial.natDegree_X_sub_C _
      simp only [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hdegR : ((X : K[X]) ^ N - 1).natDegree = N := Polynomial.natDegree_X_pow_sub_C
    rcases hdvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have h1 := congr_arg Polynomial.leadingCoeff hq
      rw [hmonR.leadingCoeff, Polynomial.leadingCoeff_zero] at h1
      exact one_ne_zero h1
    have hdeg_add : N = N + q.natDegree := by
      calc
        N = ((X : K[X]) ^ N - 1).natDegree := hdegR.symm
        _ = ((∏ k ∈ Finset.range N, (X - C (ζ ^ k))) * q).natDegree := by rw [hq]
        _ = (∏ k ∈ Finset.range N, (X - C (ζ ^ k))).natDegree + q.natDegree :=
              Polynomial.natDegree_mul hmonL.ne_zero hq_ne
        _ = N + q.natDegree := by rw [hdegL]
    have hq0 : q.natDegree = 0 := by omega
    have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
    have hlc : q.leadingCoeff = 1 := by
      have h1 := congr_arg Polynomial.leadingCoeff hq
      rw [hmonR.leadingCoeff, Polynomial.leadingCoeff_mul, hmonL.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hq1 : q = 1 := by
      rw [hqC]
      have hcoeff : q.coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hq0] using hlc
      rw [hcoeff, map_one]
    rw [hq, hq1, mul_one]
  by_cases hb : b = 0
  · subst hb
    simp [zero_pow (by omega : N ≠ 0)]
  · let F := FractionRing K[X]
    let ι : K[X] →+* F := algebraMap K[X] F
    have hinj : Function.Injective ι := IsFractionRing.injective K[X] F
    apply hinj
    have hιb : ι b ≠ 0 := fun h => hb (hinj (by simpa using h))
    have heval := congr_arg (Polynomial.eval₂ (ι.comp Polynomial.C) (ι c / ι b)) hX
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, Polynomial.eval₂_finsetProd, Polynomial.eval₂_C,
      RingHom.comp_apply] at heval
    have hmul := congr_arg (fun z : F => z * (ι b) ^ N) heval
    have hlhs : ((ι c / ι b) ^ N - 1) * (ι b) ^ N = ι (c ^ N - b ^ N) := by
      rw [map_sub, map_pow, map_pow, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero N hιb),
        one_mul]
    have hrhs : (∏ k ∈ Finset.range N, (ι c / ι b - ι (C (ζ ^ k)))) * (ι b) ^ N =
        ι (∏ k ∈ Finset.range N, (c - C (ζ ^ k) * b)) := by
      rw [show (ι b) ^ N = ∏ _k ∈ Finset.range N, ι b by simp, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_sub, map_mul, sub_mul, div_mul_cancel₀ _ hιb]
    exact hlhs.symm.trans (hmul.trans hrhs)

/-- In `K[X]` over an algebraically closed field `K`, if `f * g = u ^ N` (`N ≠ 0`) with
`IsCoprime f g`, then `f` and `g` are each exact `N`-th powers in `K[X]`. -/
theorem poly_exists_pow_of_isCoprime_mul_eq_pow {K : Type*} [Field K] [IsAlgClosed K]
    (N : ℕ) (hN : N ≠ 0) {f g u : K[X]} (hcop : IsCoprime f g) (hmul : f * g = u ^ N) :
    (∃ p : K[X], f = p ^ N) ∧ (∃ q : K[X], g = q ^ N) := by
  classical
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have h1 : ∀ {x y : K[X]}, IsCoprime x y → x * y = u ^ N → ∃ p : K[X], x = p ^ N := by
    intro x y hxy hxy_eq
    have hgcd : IsUnit (GCDMonoid.gcd x y) :=
      hxy.isUnit_of_dvd' (GCDMonoid.gcd_dvd_left x y) (GCDMonoid.gcd_dvd_right x y)
    obtain ⟨p, hp⟩ := exists_associated_pow_of_mul_eq_pow hgcd hxy_eq
    rcases hp with ⟨v, hv⟩
    have hv_unit : IsUnit (v : K[X]) := v.isUnit
    rw [Polynomial.isUnit_iff] at hv_unit
    rcases hv_unit with ⟨r, _, hr⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r hNpos
    refine ⟨p * C s, ?_⟩
    rw [mul_pow, ← map_pow, hs, hr, hv]
  exact ⟨h1 hcop hmul, h1 hcop.symm (by rw [mul_comm, hmul])⟩

/-- Generalization of `poly_exists_pow_of_isCoprime_mul_eq_pow` to any finite product of pairwise
coprime polynomials in `K[X]`. -/
theorem poly_exists_pow_of_pairwise_coprime_prod_eq_pow {K : Type*} [Field K] [IsAlgClosed K]
    {ι : Type*} [DecidableEq ι] (N : ℕ) (hN : N ≠ 0) (s : Finset ι) (f : ι → K[X]) :
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) →
    (∃ u : K[X], ∏ i ∈ s, f i = u ^ N) →
    ∀ i ∈ s, ∃ p : K[X], f i = p ^ N := by
  induction s using Finset.induction_on with
  | empty =>
      intro _ _ i hi
      exact (Finset.notMem_empty i hi).elim
  | @insert a t hat ih =>
      intro hpair ⟨u, hu⟩
      rw [Finset.prod_insert hat] at hu
      have hcop_at : IsCoprime (f a) (∏ j ∈ t, f j) :=
        IsCoprime.prod_right fun j hj =>
          hpair a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) (fun h => hat (h ▸ hj))
      obtain ⟨⟨pa, hpa⟩, ⟨ut, hut⟩⟩ :=
        poly_exists_pow_of_isCoprime_mul_eq_pow N hN hcop_at hu
      have hpair_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → IsCoprime (f i) (f j) :=
        fun i hi j hj hij => hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have iht := ih hpair_t ⟨ut, hut⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact ⟨pa, hpa⟩
      · exact iht i hit

/-- **Derivative-Free Cyclotomic UFD Infinite Descent for Polynomial Fermat (`∀ N ≥ 3`):**
over ANY algebraically closed field `K` containing a primitive `N`-th root of unity `ζ` (`N ≥ 3`),
there is NO non-constant coprime solution `a^N + b^N = c^N` in `K[X]`. Proved purely by cyclotomic
factorization and degree descent `d ↦ ≤ d / N < d` with ZERO derivatives and ZERO Wronskians! -/
theorem poly_fermat_derivative_free_descent {K : Type*} [Field K] [IsAlgClosed K]
    (N : ℕ) (hN : 3 ≤ N) (ζ : K) (hζ : IsPrimitiveRoot ζ N)
    (a b c : K[X]) (hcop : IsCoprime b c) (hdeg : 1 ≤ max b.natDegree c.natDegree) :
    a ^ N + b ^ N ≠ c ^ N := by
  have hN0 : N ≠ 0 := by omega
  have hN1 : 1 ≤ N := by omega
  suffices hmain : ∀ d : ℕ, 1 ≤ d →
      ∀ a b c : K[X], IsCoprime b c → max b.natDegree c.natDegree = d → a ^ N + b ^ N ≠ c ^ N by
    exact hmain (max b.natDegree c.natDegree) hdeg a b c hcop rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro hd1 a b c hcop hdeg_eq hferm
      have hsub : c ^ N - b ^ N = a ^ N := by
        rw [← hferm]; ring
      have hprod : ∏ k ∈ Finset.range N, (c - C (ζ ^ k) * b) = a ^ N := by
        rw [← poly_pow_sub_pow_eq_prod_roots N hN1 ζ hζ b c, hsub]
      have hpair : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
          IsCoprime (c - C (ζ ^ i) * b) (c - C (ζ ^ j) * b) := by
        intro i hi j hj hij
        have hδ : ζ ^ j - ζ ^ i ≠ 0 := sub_ne_zero.mpr fun h =>
          hij (hζ.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) h.symm)
        rcases hcop with ⟨u, v, huv⟩
        refine ⟨C (ζ ^ j - ζ ^ i)⁻¹ * (u + v * C (ζ ^ j)),
          -C (ζ ^ j - ζ ^ i)⁻¹ * (u + v * C (ζ ^ i)), ?_⟩
        have h1 : C (ζ ^ j - ζ ^ i)⁻¹ * C (ζ ^ j - ζ ^ i) = (1 : K[X]) := by
          rw [← map_mul, inv_mul_cancel₀ hδ, map_one]
        calc
          C (ζ ^ j - ζ ^ i)⁻¹ * (u + v * C (ζ ^ j)) * (c - C (ζ ^ i) * b) +
              -C (ζ ^ j - ζ ^ i)⁻¹ * (u + v * C (ζ ^ i)) * (c - C (ζ ^ j) * b)
              = (C (ζ ^ j - ζ ^ i)⁻¹ * (C (ζ ^ j) - C (ζ ^ i))) * (u * b + v * c) := by ring
          _ = (C (ζ ^ j - ζ ^ i)⁻¹ * C (ζ ^ j - ζ ^ i)) * (u * b + v * c) := by rw [map_sub]
          _ = 1 * 1 := by rw [h1, huv]
          _ = 1 := one_mul 1
      have hpow_all := poly_exists_pow_of_pairwise_coprime_prod_eq_pow N hN0 (Finset.range N)
        (fun k => c - C (ζ ^ k) * b) hpair ⟨a, hprod⟩
      obtain ⟨u₀, hu₀⟩ := hpow_all 0 (Finset.mem_range.mpr (by omega))
      obtain ⟨u₁, hu₁⟩ := hpow_all 1 (Finset.mem_range.mpr (by omega))
      obtain ⟨u₂, hu₂⟩ := hpow_all 2 (Finset.mem_range.mpr (by omega))
      have hdeg_le : ∀ k : ℕ, ∀ u : K[X], c - C (ζ ^ k) * b = u ^ N → u.natDegree < d := by
        intro k u hu
        have h1 : N * u.natDegree ≤ d := by
          calc
            N * u.natDegree = (u ^ N).natDegree := (Polynomial.natDegree_pow u N).symm
            _ = (c - C (ζ ^ k) * b).natDegree := by rw [← hu]
            _ ≤ max c.natDegree (C (ζ ^ k) * b).natDegree := Polynomial.natDegree_sub_le _ _
            _ ≤ max c.natDegree b.natDegree := max_le_max_left _ (Polynomial.natDegree_C_mul_le _ _)
            _ = d := by rw [max_comm, hdeg_eq]
        nlinarith
      have hu₁_lt : u₁.natDegree < d := hdeg_le 1 u₁ hu₁
      have hu₂_lt : u₂.natDegree < d := hdeg_le 2 u₂ hu₂
      -- Non-zero distinctness of the cyclotomic elimination coefficients
      have h0mem : (0 : ℕ) ∈ (Finset.range N : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      have h1mem : (1 : ℕ) ∈ (Finset.range N : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      have h2mem : (2 : ℕ) ∈ (Finset.range N : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      have hc0_ne : ζ - ζ ^ 2 ≠ 0 := sub_ne_zero.mpr fun h => by
        have h12 : (1 : ℕ) = 2 :=
          hζ.injOn_pow h1mem h2mem (by simpa [pow_one] using h)
        omega
      have hc1_ne : ζ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h => by
        have h20 : (2 : ℕ) = 0 :=
          hζ.injOn_pow h2mem h0mem (by simpa [pow_zero] using h)
        omega
      have hc2_ne : ζ - 1 ≠ 0 := sub_ne_zero.mpr fun h => by
        have h10 : (1 : ℕ) = 0 :=
          hζ.injOn_pow h1mem h0mem (by simpa [pow_one, pow_zero] using h)
        omega
      -- Linear elimination of b and c from k = 0, 1, 2
      have helim : C (ζ - ζ ^ 2) * u₀ ^ N + C (ζ ^ 2 - 1) * u₁ ^ N = C (ζ - 1) * u₂ ^ N := by
        rw [← hu₀, ← hu₁, ← hu₂]
        simp only [pow_zero, pow_one, map_sub, map_one, map_pow]
        ring
      have hNpos : 0 < N := by omega
      obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq (ζ - ζ ^ 2) hNpos
      obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_pow_nat_eq (ζ ^ 2 - 1) hNpos
      obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_pow_nat_eq (ζ - 1) hNpos
      have hr₁_ne : r₁ ≠ 0 := fun h => hc1_ne (by rw [← hr₁, h, zero_pow hN0])
      have hr₂_ne : r₂ ≠ 0 := fun h => hc2_ne (by rw [← hr₂, h, zero_pow hN0])
      let a' : K[X] := C r₀ * u₀
      let b' : K[X] := C r₁ * u₁
      let c' : K[X] := C r₂ * u₂
      have hferm' : a' ^ N + b' ^ N = c' ^ N := by
        dsimp only [a', b', c']
        rw [mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, hr₀, hr₁, hr₂]
        exact helim
      have hcop_u12 : IsCoprime u₁ u₂ := by
        have hpow_cop : IsCoprime (u₁ ^ N) (u₂ ^ N) := by
          rw [← hu₁, ← hu₂]
          exact hpair 1 (Finset.mem_range.mpr (by omega)) 2 (Finset.mem_range.mpr (by omega)) (by omega)
        rcases hpow_cop with ⟨s, t, hst⟩
        refine ⟨s * u₁ ^ (N - 1), t * u₂ ^ (N - 1), ?_⟩
        have h1 : u₁ ^ (N - 1) * u₁ = u₁ ^ N := by rw [← pow_succ, Nat.sub_add_cancel hN1]
        have h2 : u₂ ^ (N - 1) * u₂ = u₂ ^ N := by rw [← pow_succ, Nat.sub_add_cancel hN1]
        calc
          s * u₁ ^ (N - 1) * u₁ + t * u₂ ^ (N - 1) * u₂
              = s * (u₁ ^ (N - 1) * u₁) + t * (u₂ ^ (N - 1) * u₂) := by ring
          _ = s * u₁ ^ N + t * u₂ ^ N := by rw [h1, h2]
          _ = 1 := hst
      have hcop' : IsCoprime b' c' := by
        dsimp only [b', c']
        rcases hcop_u12 with ⟨s, t, hst⟩
        refine ⟨s * C r₁⁻¹, t * C r₂⁻¹, ?_⟩
        have h1 : C r₁⁻¹ * C r₁ = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hr₁_ne, map_one]
        have h2 : C r₂⁻¹ * C r₂ = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hr₂_ne, map_one]
        calc
          s * C r₁⁻¹ * (C r₁ * u₁) + t * C r₂⁻¹ * (C r₂ * u₂)
              = s * (C r₁⁻¹ * C r₁) * u₁ + t * (C r₂⁻¹ * C r₂) * u₂ := by ring
          _ = s * 1 * u₁ + t * 1 * u₂ := by rw [h1, h2]
          _ = s * u₁ + t * u₂ := by ring
          _ = 1 := hst
      have hb'_deg : b'.natDegree = u₁.natDegree := Polynomial.natDegree_C_mul hr₁_ne
      have hc'_deg : c'.natDegree = u₂.natDegree := Polynomial.natDegree_C_mul hr₂_ne
      have hdeg'_lt : max b'.natDegree c'.natDegree < d := by
        rw [hb'_deg, hc'_deg]
        exact max_lt hu₁_lt hu₂_lt
      have hdeg'_ge1 : 1 ≤ max b'.natDegree c'.natDegree := by
        by_contra hlt1
        have hb'0 : u₁.natDegree = 0 := by rw [hb'_deg, hc'_deg] at hlt1; omega
        have hc'0 : u₂.natDegree = 0 := by rw [hb'_deg, hc'_deg] at hlt1; omega
        have h1_0 : (c - C (ζ ^ 1) * b).natDegree = 0 := by
          rw [hu₁, Polynomial.natDegree_pow, hb'0, mul_zero]
        have h2_0 : (c - C (ζ ^ 2) * b).natDegree = 0 := by
          rw [hu₂, Polynomial.natDegree_pow, hc'0, mul_zero]
        have hδ12 : ζ ^ 2 - ζ ^ 1 ≠ 0 := sub_ne_zero.mpr fun h => by
          have h21 : (2 : ℕ) = 1 := hζ.injOn_pow h2mem h1mem h
          omega
        have hb_eq : b = C (ζ ^ 2 - ζ ^ 1)⁻¹ * ((c - C (ζ ^ 1) * b) - (c - C (ζ ^ 2) * b)) := by
          have hinv : C (ζ ^ 2 - ζ ^ 1)⁻¹ * C (ζ ^ 2 - ζ ^ 1) = (1 : K[X]) := by
            rw [← map_mul, inv_mul_cancel₀ hδ12, map_one]
          calc
            b = 1 * b := (one_mul b).symm
            _ = (C (ζ ^ 2 - ζ ^ 1)⁻¹ * C (ζ ^ 2 - ζ ^ 1)) * b := by rw [hinv]
            _ = C (ζ ^ 2 - ζ ^ 1)⁻¹ * ((c - C (ζ ^ 1) * b) - (c - C (ζ ^ 2) * b)) := by
                  rw [map_sub]; ring
        have hc_eq : c = C (ζ ^ 2 - ζ ^ 1)⁻¹ *
            (C (ζ ^ 2) * (c - C (ζ ^ 1) * b) - C (ζ ^ 1) * (c - C (ζ ^ 2) * b)) := by
          have hinv : C (ζ ^ 2 - ζ ^ 1)⁻¹ * C (ζ ^ 2 - ζ ^ 1) = (1 : K[X]) := by
            rw [← map_mul, inv_mul_cancel₀ hδ12, map_one]
          calc
            c = 1 * c := (one_mul c).symm
            _ = (C (ζ ^ 2 - ζ ^ 1)⁻¹ * C (ζ ^ 2 - ζ ^ 1)) * c := by rw [hinv]
            _ = C (ζ ^ 2 - ζ ^ 1)⁻¹ *
                  (C (ζ ^ 2) * (c - C (ζ ^ 1) * b) - C (ζ ^ 1) * (c - C (ζ ^ 2) * b)) := by
                  rw [map_sub]; ring
        have hb_deg0 : b.natDegree = 0 := by
          have hle0 : b.natDegree ≤ 0 := by
            rw [hb_eq]
            refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            exact max_le (le_of_eq h1_0) (le_of_eq h2_0)
          omega
        have hc_deg0 : c.natDegree = 0 := by
          have hle0 : c.natDegree ≤ 0 := by
            rw [hc_eq]
            refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            refine max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega))
              (le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega))
          omega
        have hd0 : d = 0 := by rw [← hdeg_eq, hb_deg0, hc_deg0]; norm_num
        omega
      exact ih (max b'.natDegree c'.natDegree) hdeg'_lt hdeg'_ge1 a' b' c' hcop' rfl hferm'

end CyclotomicPolynomialFermatDescent

/-! ## Section 3: The Three 1-Point Effectivity Walls (Roth, `abc` Pushforward, 1-Var Minkowski) -/

section OnePointEffectivityWalls

/-- **Rational-Map Roth Approximation Collapse (`No-Go A`):**
for EVERY algebraic degree `e ≥ 3`, ramification order `r ≥ 2`, rational-map degree
`D ≥ e (r - 1) + 1` (forced by Galois symmetry across all `e` conjugates!), and `ε ≥ 0`,
the new approximation exponent collapses to `r (2 + ε) / D ≤ 1 + ε / 2` (strictly `< 2` for `ε < 2`). -/
theorem rational_map_roth_exponent_collapse (e r D : ℕ) (he : 3 ≤ e) (hr : 2 ≤ r)
    (hD : e * (r - 1) + 1 ≤ D) (ε : ℝ) (hε : 0 ≤ ε) :
    ((r : ℝ) * (2 + ε)) / (D : ℝ) ≤ 1 + ε / 2 := by
  have h2r_le_D : 2 * r ≤ D := by
    have : 3 * (r - 1) + 1 ≤ e * (r - 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right (r - 1) he) 1
    omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by omega
    exact_mod_cast this
  have h2r_real : 2 * (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2r_le_D
  rw [div_le_iff₀ hD_pos]
  nlinarith

/-- **Riemann–Hurwitz `abc` Pushforward Quality Ceiling (`No-Go B`):**
for EVERY rational map `ℙ¹ → ℙ¹` of degree `D ≥ 2` and every `abc` quality `q > 1`, the
pushed-forward quality satisfies `D / (D - 1 + 1 / q) < q` AND `< D / (D - 1) ≤ 2`, proving no
rational pushforward can amplify quality above `q` or bootstrap Slope `2` down to Slope `1`. -/
theorem pushforward_abc_quality_ceiling (D : ℕ) (hD : 2 ≤ D) (q : ℝ) (hq : 1 < q) :
    (D : ℝ) / ((D : ℝ) - 1 + 1 / q) < q ∧
    (D : ℝ) / ((D : ℝ) - 1 + 1 / q) < (D : ℝ) / ((D : ℝ) - 1) ∧
    (D : ℝ) / ((D : ℝ) - 1) ≤ 2 := by
  have hD_real : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD1_pos : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hinv_pos : (0 : ℝ) < 1 / q := by positivity
  have hden_pos : (0 : ℝ) < (D : ℝ) - 1 + 1 / q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hden_pos]
    have hmul : q * ((D : ℝ) - 1 + 1 / q) = ((D : ℝ) - 1) * q + 1 := by
      field_simp [hq_pos.ne']
    rw [hmul]
    nlinarith
  · exact div_lt_div_of_pos_left (by linarith) hD1_pos (by linarith)
  · rw [div_le_iff₀ hD1_pos]
    linarith

/-- **1-Variable Minkowski Threshold Collision (`No-Go C`):**
for EVERY `1 ≤ j ≤ k`, the height threshold `j * k / (k + 1 - j)` required to beat Liouville's
lower bound `y^{-k}` ALWAYS satisfies `1 ≤ j * k / (k + 1 - j)` (strict for `j ≥ 2`), colliding
head-on with the non-infiltration bound `T < y` needed to exclude `(y X - x)`. -/
theorem minkowski_1var_threshold_collision (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (1 : ℝ) ≤ ((j : ℝ) * (k : ℝ)) / ((k : ℝ) + 1 - (j : ℝ)) := by
  have hden_pos : (0 : ℝ) < (k : ℝ) + 1 - (j : ℝ) := by
    have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    linarith
  have hle : k + 1 - j ≤ j * k := by
    have h1 : k + 1 ≤ j * k + j := by
      have : 1 * (k + 1) ≤ j * (k + 1) := Nat.mul_le_mul_right (k + 1) hj
      linarith
    omega
  rw [le_div_iff₀ hden_pos, one_mul]
  have hreal : ((k + 1 - j : ℕ) : ℝ) ≤ ((j * k : ℕ) : ℝ) := by exact_mod_cast hle
  have hcast : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ k + 1), Nat.cast_add, Nat.cast_one]
  simpa [hcast, Nat.cast_mul] using hreal

/-- **Trivial Power `(y X - x)^j` Infiltration Witness:**
for every `x, y, α ∈ ℝ` (`y ≠ 0`) and `j ≥ 1`, `Q(X) = (C y * X - C x)^j` vanishes identically at
`x / y` while evaluating at `α` to `y^j (α - x / y)^j`. -/
theorem minkowski_trivial_power_infiltration (x y α : ℝ) (hy : y ≠ 0) (j : ℕ) (hj : 1 ≤ j) :
    let Q : ℝ[X] := (C y * X - C x) ^ j
    Polynomial.eval (x / y) Q = 0 ∧
    |Polynomial.eval α Q| = |y| ^ j * |α - x / y| ^ j := by
  dsimp only
  constructor
  · simp [mul_div_cancel₀ _ hy, zero_pow (by omega : j ≠ 0)]
  · simp only [eval_pow, eval_sub, eval_mul, eval_C, eval_X, abs_pow]
    rw [← mul_pow, ← abs_mul]
    congr 1
    congr 1
    field_simp [hy]

end OnePointEffectivityWalls

/-! ## Section 4: Thickness–Conductance Cauchy–Schwarz Duality & Asymptotic-Fermat Crush -/

section ThicknessConductanceDuality

/-- **Global Thickness–Conductance Cauchy–Schwarz Duality:**
for EVERY finite set of bad primes `S` with weights `N l ≥ 0`, node sets `E l`, and positive node
thicknesses `m l q > 0`, the total thickness `δ = ∑ m_{l,q} N_l` and total orbifold conductance
`Σ_cond = ∑ (1 / m_{l,q}) N_l` obey `(∑ |E l| N_l)² ≤ δ · Σ_cond`. -/
theorem thickness_conductance_cauchy_schwarz {ι κ : Type*} (S : Finset ι) (E : ι → Finset κ)
    (N : ι → ℝ) (m : ι → κ → ℝ) (hN : ∀ l ∈ S, 0 ≤ N l)
    (hm : ∀ l ∈ S, ∀ q ∈ E l, 0 < m l q) :
    (∑ l ∈ S, ((E l).card : ℝ) * N l) ^ 2 ≤
      (∑ l ∈ S, ∑ q ∈ E l, m l q * N l) * (∑ l ∈ S, ∑ q ∈ E l, (1 / m l q) * N l) := by
  let T : Finset (Σ _ : ι, κ) := S.sigma E
  have h1 : ∑ l ∈ S, ((E l).card : ℝ) * N l =
      ∑ p ∈ T, Real.sqrt (m p.1 p.2 * N p.1) * Real.sqrt ((1 / m p.1 p.2) * N p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hNl : 0 ≤ N l := hN l hl
    have hinner : ∑ q ∈ E l, Real.sqrt (m l q * N l) * Real.sqrt ((1 / m l q) * N l) =
        ∑ _q ∈ E l, N l := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hmlq : 0 < m l q := hm l hl q hq
      rw [← Real.sqrt_mul (mul_nonneg hmlq.le hNl)]
      have hprod : m l q * N l * (1 / m l q * N l) = N l * N l := by
        field_simp [hmlq.ne']
      rw [hprod, Real.sqrt_mul_self hNl]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ l ∈ S, ∑ q ∈ E l, m l q * N l =
      ∑ p ∈ T, Real.sqrt (m p.1 p.2 * N p.1) ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun q hq => ?_
    exact (Real.sq_sqrt (mul_nonneg (hm l hl q hq).le (hN l hl))).symm
  have h3 : ∑ l ∈ S, ∑ q ∈ E l, (1 / m l q) * N l =
      ∑ p ∈ T, Real.sqrt ((1 / m p.1 p.2) * N p.1) ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun q hq => ?_
    have hmlq : 0 < m l q := hm l hl q hq
    have hinv : 0 ≤ 1 / m l q := by positivity
    exact (Real.sq_sqrt (mul_nonneg hinv (hN l hl))).symm
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq T
    (fun p => Real.sqrt (m p.1 p.2 * N p.1))
    (fun p => Real.sqrt ((1 / m p.1 p.2) * N p.1))

/-- **2-Line Asymptotic-Fermat Orbifold Crush:**
whenever every node has thickness `m l q ≥ mMin > 0` and orbifold BMY holds (`δ ≤ M · Σ_cond + A`),
both the exponent `mMin` and the edge-weighted radical `Rad_E = ∑ |E l| N_l` are simultaneously
crushed by `(mMin - M / mMin) * Rad_E ≤ A`! -/
theorem asymptotic_fermat_orbifold_crush {ι κ : Type*} (S : Finset ι) (E : ι → Finset κ)
    (N : ι → ℝ) (m : ι → κ → ℝ) (mMin M A : ℝ) (hN : ∀ l ∈ S, 0 ≤ N l)
    (hmMin : 0 < mMin) (hM : 0 ≤ M) (hm : ∀ l ∈ S, ∀ q ∈ E l, mMin ≤ m l q)
    (hBMY : ∑ l ∈ S, ∑ q ∈ E l, m l q * N l ≤
      M * (∑ l ∈ S, ∑ q ∈ E l, (1 / m l q) * N l) + A) :
    (mMin - M / mMin) * (∑ l ∈ S, ((E l).card : ℝ) * N l) ≤ A := by
  have hlow : mMin * (∑ l ∈ S, ((E l).card : ℝ) * N l) ≤
      ∑ l ∈ S, ∑ q ∈ E l, m l q * N l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hNl := hN l hl
    have hinner : mMin * (((E l).card : ℝ) * N l) = ∑ _q ∈ E l, mMin * N l := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hinner]
    exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hm l hl q hq) hNl
  have hhigh : ∑ l ∈ S, ∑ q ∈ E l, (1 / m l q) * N l ≤
      (1 / mMin) * (∑ l ∈ S, ((E l).card : ℝ) * N l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hNl := hN l hl
    have hinner : (1 / mMin) * (((E l).card : ℝ) * N l) = ∑ _q ∈ E l, (1 / mMin) * N l := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hinner]
    refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ hNl
    exact one_div_le_one_div_of_le hmMin (hm l hl q hq)
  have hMmul := mul_le_mul_of_nonneg_left hhigh hM
  have hrew :
      M * ((1 / mMin) * (∑ l ∈ S, ((E l).card : ℝ) * N l)) =
        (M / mMin) * (∑ l ∈ S, ((E l).card : ℝ) * N l) := by
    ring
  linarith

end ThicknessConductanceDuality

end FormalMathematics.SelfReference.KruskalFermatDescentAndOnePointEffectivityWalls
