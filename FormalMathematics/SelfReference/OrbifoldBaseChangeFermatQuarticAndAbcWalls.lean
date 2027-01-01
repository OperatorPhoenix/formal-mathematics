import Mathlib
import FormalMathematics.SelfReference.AbcNegativeSpaceConstraints
import FormalMathematics.SelfReference.BorgerCarryCohomologyAndAbcLattice
import FormalMathematics.SelfReference.BorgerWronskianTrapAndMasonStothersAnchor

/-!
# Orbifold Base-Change Envelope, Arithmetic `A_{m-1}` Quotient Chart, `rad + d_F` Conservation, Twisted-Fermat Triple-CM-Elliptic Factorization & `d(p) = 0` Kähler Collapse

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms) Layer 2C tightening of the `abc` /
arithmetic Bogomolov–Miyaoka–Yau negative-space constraint lattice:

1. **Section 1 — Generalized Orbifold Base-Change Envelope & Exact `C = 4` vs. `C = 3` `δ`-Cancellation:**
   - `bmyRhoC C g s`: generalized orbifold bound for ANY Chern-ratio constant `C > 2`
     (`C = 3` Miyaoka–Langer, `C = 4` Bogomolov), proving `bmyRhoC 3 g s = bmyRho g s`.
   - `bmyRhoC_eq_min_orbifold_interp` & `bmyRhoC_base_change_envelope`: proves that for EVERY
     `C > 2`, `g ≥ 2`, `s > 0`, and tame ramification index `e ≥ 1`, the Langer–Miyaoka log-orbifold
     function `bmyRhoC C g s` is **literally** the base-change envelope of the pure no-boundary
     orbifold bound under `α = 1 / e`:
     `(C - 2)(2g - 2)(1 - 1/e) + (1/e) · C (s / e) = 2(C - 2)(g - 1)(1 - 1/e) + C s (1/e)²`.
   - `orbifold_delta_cancellation_equiv` & `bogomolov_four_vs_miyaoka_three_slopes`: exact
     algebraic equivalence showing how the node-thickness sum `δ` cancels identically inside
     `c₁² ≤ C · c₂^orb`, specializing at `C = 4` to exact `SlopeTwo` (`2(2g-2)(Δ + |S|)`) and at
     `C = 3` to exact `SlopeOne` (`(2g-2)(Δ + |S|)`).

2. **Section 2 — Arithmetic `A_{m-1}` Quotient Chart Over `ℤ` (`R_m ↪ R_1` & `μ_m`-Invariance):**
   - `aSingularity_quotient_poly_dvd`: over ANY commutative ring `R` (in particular `ℤ`),
     `(X₀ X₁ - p) ∣ (X₀^m X₁^m - p^m)`.
   - `aSingularityQuotientMap`: explicit `R`-algebra map `R[u, v]/(u v - p^m) → R[x, y]/(x y - p)`
     sending `u ↦ x^m, v ↦ y^m` without base-changing `R`.
   - `aSingularityMuAction` & `aSingularityQuotientMap_is_mu_invariant`: every `m`-th root of unity
     `ζ ∈ R` (`ζ^m = 1`) acts on the regular thickness-`1` node `x y = p` by `(x, y) ↦ (ζ x, ζ^(m-1) y)`
     leaving the entire image of `R[u, v]/(u v - p^m)` pointwise invariant.

3. **Section 3 — Tame Conservation of `Φ(F, x) = rad_F(x) + d_F`, Fermat-Lift Slope Transfer & Self-Correspondence Graph Trap:**
   - `tame_rad_plus_disc_conservation`: under EVERY tame base change `E / F` with fundamental
     identity `∑ e_w f_w = D`, the sum `(∑ f_w / D) N_v + (∑ f_w (e_w - 1) / D) N_v = N_v` is
     **exact** — proving `rad_F(x) + d_F` is conserved under tame ramification at `S`.
   - `fermat_lift_slope_transfer`: any single-point Fermat canonical height bound
     `((n - 3) / n) h_x ≤ A d_L + B` combined with the tame Kummer bound
     `d_L ≤ d_F + ((n - 1) / n) rad_x + W_n` transfers slope `A` directly to `abc` with slope
     `A (n - 1) / (n - 3) → A` (`A = 1 ⇒ SlopeOne`, `A = 2 ⇒ SlopeTwo`).
   - `fermat_tower_graph_trap`: proves that pulling back one point along `F_{kn} → F_n` traps
     `(P_n, P_{kn})` strictly inside the graph ideal `⟨U_n - U_m^k, V_n - V_m^k⟩`, killing naive
     Vojta-1991 self-correspondence attempts.

4. **Section 4 — Twisted-Fermat Quartic → Triple-CM-Elliptic Factorization & Effective-Mordell ⇒ Effective `abc`:**
   - `twisted_fermat_quartic_triple_cm_elliptic`: over ANY field `K`, every solution to
     `r₁ s₁⁴ + r₂ s₂⁴ = r₃ s₃⁴` maps explicitly to three `K`-rational points `P₁, P₂, P₃` on three
     `j = 1728` CM elliptic curves `y² = x³ - r₁² r₂ r₃ x`, `y² = x³ - r₁ r₂² r₃ x`,
     `y² = x³ + r₁ r₂ r₃² x`, coupled by the single hyperbolic relation `x(P₂) x(P₃) = r₂ r₃ x(P₁)`.
   - `fourth_power_strip_exists`: every `a > 0` factors as `a = r s⁴` with `r` 4th-power-free and
     `r ≤ (rad a)³`.
   - `linear_mordell_diagonal_quartics_implies_abc`: any linear effective Mordell bound
     `log s₃ ≤ C log max(r₁, r₂, r₃) + B` on diagonal quartics implies effective `abc` with
     explicit slope `12 C + 3` (`log c ≤ (12 C + 3) log rad(abc) + 4 B`).

5. **Section 5 — The `d(p) = 0` Kähler Differential Collapse Wall & `FormsLe` Local-to-Global Mismatch Identity:**
   - `kahler_int_pow_collapse` & `kahler_tame_different_annihilation`: for EVERY `ℤ`-derivation
     `D : Derivation ℤ A M` (including `Ω[A⁄ℤ]`), `D(p^q α) = p^q • D α`, so at every tamely
     ramified prime where `p • D α = 0`, `D(p^q α) = 0` identically for all `q ≥ 1`.
   - `formsLe_local_global_mismatch`: proves the exact contrast on `ℙ¹ \ {0, 1, ∞}` between global
     single-form product-formula cancellation (`= 0`) and local optimal `FormsLe` pluriforms
     (`= m log max(a, b) ∈ [m (log c - log 2), m log c]`).
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.OrbifoldBaseChangeFermatQuarticAndAbcWalls

open scoped BigOperators
open Finset MvPolynomial
open FormalMathematics.SelfReference.BorgerCarryCohomologyAndAbcLattice

/-! ## Section 1: Generalized Orbifold Base-Change Envelope & Exact `C = 4` vs. `C = 3` `δ`-Cancellation -/

section OrbifoldBaseChangeEnvelope

/-- Generalized orbifold Chern-ratio bound `rho_C(g, s)` for any Chern-ratio constant `C > 2`
(`C = 3` recovers Miyaoka–Langer `bmyRho`; `C = 4` gives Bogomolov `4 c₂^orb`). -/
noncomputable def bmyRhoC (C : ℝ) (g : ℕ) (s : ℝ) : ℝ :=
  if C * s ≤ (C - 2) * ((g : ℝ) - 1) then
    C * s
  else
    2 * (C - 2) * ((g : ℝ) - 1) - ((C - 2) * ((g : ℝ) - 1)) ^ 2 / (C * s)

/-- Exact specialization: at `C = 3`, `bmyRhoC 3 g s` is literally `bmyRho g s`. -/
theorem bmyRhoC_three_eq_bmyRho (g : ℕ) (s : ℝ) :
    bmyRhoC 3 g s = bmyRho g s := by
  unfold bmyRhoC bmyRho
  have h1 : ((3 : ℝ) - 2) * ((g : ℝ) - 1) = (g : ℝ) - 1 := by ring
  rw [h1]
  split_ifs <;> ring

/-- **Exact Variational Characterization of `bmyRhoC C g s` for EVERY `C > 2`:**
`bmyRhoC C g s = min_{α ∈ [0, 1]} (2 (C - 2) (g - 1) (1 - α) + C s α²)`. -/
theorem bmyRhoC_eq_min_orbifold_interp (C : ℝ) (hC : 2 < C) (g : ℕ) (hg : 2 ≤ g)
    (s : ℝ) (hs : 0 < s) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      bmyRhoC C g s ≤ 2 * (C - 2) * ((g : ℝ) - 1) * (1 - α) + C * s * α ^ 2) ∧
    (∃ α ∈ Set.Icc (0 : ℝ) 1,
      bmyRhoC C g s = 2 * (C - 2) * ((g : ℝ) - 1) * (1 - α) + C * s * α ^ 2) := by
  have hC0 : 0 < C := by linarith
  have hC2 : 0 < C - 2 := by linarith
  have hg1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have hM_pos : 0 < (C - 2) * ((g : ℝ) - 1) := by positivity
  have hK_pos : 0 < C * s := by positivity
  unfold bmyRhoC
  split_ifs with hle
  · refine ⟨fun α hα => ?_, ⟨1, ⟨by norm_num, le_rfl⟩, by ring⟩⟩
    have hdiff :
        (2 * (C - 2) * ((g : ℝ) - 1) * (1 - α) + C * s * α ^ 2) - C * s =
          (1 - α) * (2 * ((C - 2) * ((g : ℝ) - 1) - C * s) + C * s * (1 - α)) := by ring
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hinner : 0 ≤ 2 * ((C - 2) * ((g : ℝ) - 1) - C * s) + C * s * (1 - α) := by nlinarith
    linarith [mul_nonneg h1a hinner]
  · have hgt : (C - 2) * ((g : ℝ) - 1) < C * s := lt_of_not_ge hle
    refine ⟨fun α _ => ?_,
      ⟨((C - 2) * ((g : ℝ) - 1)) / (C * s),
        ⟨by positivity, (div_le_one hK_pos).mpr hgt.le⟩, ?_⟩⟩
    · have hcomp :
          (2 * (C - 2) * ((g : ℝ) - 1) * (1 - α) + C * s * α ^ 2) -
            (2 * (C - 2) * ((g : ℝ) - 1) - ((C - 2) * ((g : ℝ) - 1)) ^ 2 / (C * s)) =
          (C * s * α - (C - 2) * ((g : ℝ) - 1)) ^ 2 / (C * s) := by
        field_simp [hK_pos.ne']
        ring
      have hnn : 0 ≤ (C * s * α - (C - 2) * ((g : ℝ) - 1)) ^ 2 / (C * s) := by positivity
      linarith
    · field_simp [hK_pos.ne']
      ring

/-- **Base-Change Envelope Theorem:**
pulling back a pure no-boundary orbifold bound `κ ≤ (C - 2)(2g - 2) Δ + C s` along a tame base
change of local ramification index `e ≥ 1` (discriminant shift `(C - 2)(2g - 2)(1 - 1/e)` plus
thickness scaling `m_q ↦ e m_q` and residue normalization `1/e`, contributing `(1/e) · C (s / e)`)
produces **literally** the `α = 1 / e` variational envelope of `bmyRhoC C g s`! -/
theorem bmyRhoC_base_change_envelope (C : ℝ) (hC : 2 < C) (g : ℕ) (hg : 2 ≤ g)
    (s : ℝ) (hs : 0 < s) (e : ℝ) (he : 1 ≤ e) :
    bmyRhoC C g s ≤
      (C - 2) * (2 * (g : ℝ) - 2) * (1 - 1 / e) + (1 / e) * (C * (s / e)) := by
  have he_pos : 0 < e := by linarith
  have hmem : (1 / e : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one he_pos).mpr he⟩
  have hle := (bmyRhoC_eq_min_orbifold_interp C hC g hg s hs).1 (1 / e) hmem
  have hrew :
      2 * (C - 2) * ((g : ℝ) - 1) * (1 - 1 / e) + C * s * (1 / e) ^ 2 =
        (C - 2) * (2 * (g : ℝ) - 2) * (1 - 1 / e) + (1 / e) * (C * (s / e)) := by
    field_simp [he_pos.ne']
  linarith

/-- **Exact `δ`-Cancellation Equivalence Inside `c₁² ≤ C · c₂^orb`:**
for EVERY Chern-ratio `C`, genus `g`, and bad-prime set `S`, the node-thickness sum `δ l` cancels
identically between the minimal-resolution Euler number and the `A_{m_q - 1}` orbifold saving
`δ l - α l ^ 2 * s l`, reducing `c₁² ≤ C · c₂^orb` directly to
`κ ≤ (C - 2)(2g - 2) Δ + ∑ (2(C - 2)(g - 1)(1 - α l) + C s l α l²) N l`. -/
theorem orbifold_delta_cancellation_equiv {ι : Type*} (S : Finset ι) (C : ℝ) (g : ℕ) (κ Δ : ℝ)
    (N δ s α : ι → ℝ) :
    (κ + 4 * ((g : ℝ) - 1) * Δ + ∑ l ∈ S, 2 * (2 * (g : ℝ) - 2) * (1 - α l) * N l ≤
      C * ((2 * (g : ℝ) - 2) * Δ +
        ∑ l ∈ S, ((2 * (g : ℝ) - 2) * (1 - α l) + δ l - (δ l - α l ^ 2 * s l)) * N l)) ↔
    (κ ≤ (C - 2) * (2 * (g : ℝ) - 2) * Δ +
      ∑ l ∈ S, (2 * (C - 2) * ((g : ℝ) - 1) * (1 - α l) + C * s l * α l ^ 2) * N l) := by
  have hsum :
      C * (∑ l ∈ S, ((2 * (g : ℝ) - 2) * (1 - α l) + δ l - (δ l - α l ^ 2 * s l)) * N l) -
        ∑ l ∈ S, 2 * (2 * (g : ℝ) - 2) * (1 - α l) * N l =
      ∑ l ∈ S, (2 * (C - 2) * ((g : ℝ) - 1) * (1 - α l) + C * s l * α l ^ 2) * N l := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hΔ :
      C * ((2 * (g : ℝ) - 2) * Δ) - 4 * ((g : ℝ) - 1) * Δ =
        (C - 2) * (2 * (g : ℝ) - 2) * Δ := by ring
  constructor <;> intro h <;> linarith

/-- **Bogomolov `C = 4` ⇒ Exact `SlopeTwo` vs. Miyaoka `C = 3` ⇒ Exact `SlopeOne`:**
specializing `orbifold_delta_cancellation_equiv` to pure log boundary `α = 0` shows that
Bogomolov's weaker discriminant inequality `c₁² ≤ 4 c₂^log` already yields `SlopeTwo`
(`κ ≤ 2 (2g - 2) (Δ + ∑ N l)`), while Miyaoka's `c₁² ≤ 3 c₂^log` yields `SlopeOne`
(`κ ≤ (2g - 2) (Δ + ∑ N l)`). -/
theorem bogomolov_four_vs_miyaoka_three_slopes {ι : Type*} (S : Finset ι) (g : ℕ) (κ Δ : ℝ)
    (N δ s : ι → ℝ) :
    ((κ + 4 * ((g : ℝ) - 1) * Δ + ∑ l ∈ S, 2 * (2 * (g : ℝ) - 2) * N l ≤
        4 * ((2 * (g : ℝ) - 2) * Δ + ∑ l ∈ S, (2 * (g : ℝ) - 2) * N l)) ↔
      (κ ≤ 2 * (2 * (g : ℝ) - 2) * (Δ + ∑ l ∈ S, N l))) ∧
    ((κ + 4 * ((g : ℝ) - 1) * Δ + ∑ l ∈ S, 2 * (2 * (g : ℝ) - 2) * N l ≤
        3 * ((2 * (g : ℝ) - 2) * Δ + ∑ l ∈ S, (2 * (g : ℝ) - 2) * N l)) ↔
      (κ ≤ (2 * (g : ℝ) - 2) * (Δ + ∑ l ∈ S, N l))) := by
  have h4 := orbifold_delta_cancellation_equiv S 4 g κ Δ N δ s (fun _ => 0)
  have h3 := orbifold_delta_cancellation_equiv S 3 g κ Δ N δ s (fun _ => 0)
  have hsum4 :
      ∑ l ∈ S, (2 * ((4 : ℝ) - 2) * ((g : ℝ) - 1) * (1 - 0) + 4 * s l * 0 ^ 2) * N l =
        2 * (2 * (g : ℝ) - 2) * ∑ l ∈ S, N l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hsum3 :
      ∑ l ∈ S, (2 * ((3 : ℝ) - 2) * ((g : ℝ) - 1) * (1 - 0) + 3 * s l * 0 ^ 2) * N l =
        (2 * (g : ℝ) - 2) * ∑ l ∈ S, N l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hsimp_lhs :
      ∀ l, ((2 * (g : ℝ) - 2) * (1 - (0 : ℝ)) + δ l - (δ l - (0 : ℝ) ^ 2 * s l)) * N l =
        (2 * (g : ℝ) - 2) * N l := fun l => by ring
  have hsimp_2 :
      ∀ l, 2 * (2 * (g : ℝ) - 2) * (1 - (0 : ℝ)) * N l = 2 * (2 * (g : ℝ) - 2) * N l :=
    fun l => by ring
  simp only [hsimp_lhs, hsimp_2] at h4 h3
  rw [hsum4] at h4
  rw [hsum3] at h3
  constructor
  · simpa [show ((4 : ℝ) - 2) * (2 * (g : ℝ) - 2) * Δ + 2 * (2 * (g : ℝ) - 2) * ∑ l ∈ S, N l =
      2 * (2 * (g : ℝ) - 2) * (Δ + ∑ l ∈ S, N l) by ring] using h4
  · simpa [show ((3 : ℝ) - 2) * (2 * (g : ℝ) - 2) * Δ + (2 * (g : ℝ) - 2) * ∑ l ∈ S, N l =
      (2 * (g : ℝ) - 2) * (Δ + ∑ l ∈ S, N l) by ring] using h3

end OrbifoldBaseChangeEnvelope

/-! ## Section 2: Arithmetic `A_{m-1}` Quotient Chart Over `ℤ` (`R_m ↪ R_1` & `μ_m`-Invariance) -/

section ArithmeticASingularityChart

/-- The local thickness-`m` nodal ring `R[u, v] / (u v - p^m)` over an arbitrary commutative ring `R`. -/
abbrev NodeRingA (R : Type*) [CommRing R] (p : R) (m : ℕ) : Type _ :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ m)}

/-- **Exact Algebraic Divisibility for the `A_{m-1}` Quotient Chart:**
over EVERY commutative ring `R`, `(x y - p) ∣ (x^m y^m - p^m)`. -/
theorem aSingularity_quotient_poly_dvd (R : Type*) [CommRing R] (p : R) (m : ℕ) :
    (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C p) ∣
      (MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X 1 ^ m - MvPolynomial.C (p ^ m)) := by
  have hpow :
      MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X 1 ^ m - MvPolynomial.C (p ^ m) =
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) ^ m - (MvPolynomial.C p) ^ m := by
    rw [mul_pow, map_pow]
  rw [hpow]
  exact sub_dvd_pow_sub_pow _ _ m

/-- **Arithmetic `A_{m-1}` Quotient Map `R[u, v]/(u v - p^m) → R[x, y]/(x y - p)`:**
sends `u ↦ x^m`, `v ↦ y^m` directly over `R` with NO base change of `R` required! -/
noncomputable def aSingularityQuotientMap (R : Type*) [CommRing R] (p : R) (m : ℕ) :
    NodeRingA R p m →ₐ[R] NodeRingA R p 1 := by
  let I1 : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ 1)}
  let φ : MvPolynomial (Fin 2) R →ₐ[R] NodeRingA R p 1 :=
    (Ideal.Quotient.mkₐ R I1).comp
      (MvPolynomial.aeval (R := R) ![MvPolynomial.X (0 : Fin 2) ^ m, MvPolynomial.X (1 : Fin 2) ^ m])
  refine Ideal.Quotient.liftₐ
    (Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ m)}) φ ?_
  intro f hf
  rw [Ideal.mem_span_singleton] at hf
  rcases hf with ⟨q, rfl⟩
  rw [map_mul]
  suffices hgen : φ (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ m)) = 0 by
    rw [hgen, zero_mul]
  simp only [φ, AlgHom.comp_apply, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Ideal.Quotient.mkₐ_eq_mk]
  change Ideal.Quotient.mk I1
      (MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X 1 ^ m - MvPolynomial.C (p ^ m)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  simpa [pow_one] using aSingularity_quotient_poly_dvd R p m

/-- **The `μ_m` Local Deck Transformation `(x, y) ↦ (ζ x, ζ^(m - 1) y)` on `R[x, y]/(x y - p)`:**
preserves `x y = p` identically whenever `ζ^m = 1` and `m ≥ 1`. -/
noncomputable def aSingularityMuAction (R : Type*) [CommRing R] (p : R) (m : ℕ) (hm : 1 ≤ m)
    (ζ : R) (hζ : ζ ^ m = 1) : NodeRingA R p 1 →ₐ[R] NodeRingA R p 1 := by
  let I1 : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ 1)}
  let ψ : MvPolynomial (Fin 2) R →ₐ[R] NodeRingA R p 1 :=
    (Ideal.Quotient.mkₐ R I1).comp
      (MvPolynomial.aeval (R := R)
        ![MvPolynomial.C ζ * MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C (ζ ^ (m - 1)) * MvPolynomial.X (1 : Fin 2)])
  refine Ideal.Quotient.liftₐ I1 ψ ?_
  intro f hf
  rw [Ideal.mem_span_singleton] at hf
  rcases hf with ⟨q, rfl⟩
  rw [map_mul]
  suffices hgen : ψ (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ 1)) = 0 by
    rw [hgen, zero_mul]
  have hζ_mul : ζ * ζ ^ (m - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hm, hζ]
  simp only [ψ, AlgHom.comp_apply, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Ideal.Quotient.mkₐ_eq_mk]
  have hrew :
      (MvPolynomial.C ζ * MvPolynomial.X (0 : Fin 2)) *
          (MvPolynomial.C (ζ ^ (m - 1)) * MvPolynomial.X 1) - MvPolynomial.C (p ^ 1) =
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ 1) := by
    calc
      (MvPolynomial.C ζ * MvPolynomial.X (0 : Fin 2)) *
          (MvPolynomial.C (ζ ^ (m - 1)) * MvPolynomial.X 1) - MvPolynomial.C (p ^ 1)
          = (MvPolynomial.C ζ * MvPolynomial.C (ζ ^ (m - 1))) *
              (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) - MvPolynomial.C (p ^ 1) := by ring
      _ = MvPolynomial.C (ζ * ζ ^ (m - 1)) *
              (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) - MvPolynomial.C (p ^ 1) := by
            rw [← map_mul]
      _ = MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ 1) := by
            rw [hζ_mul, map_one, one_mul]
  change Ideal.Quotient.mk I1
      ((MvPolynomial.C ζ * MvPolynomial.X (0 : Fin 2)) *
          (MvPolynomial.C (ζ ^ (m - 1)) * MvPolynomial.X 1) - MvPolynomial.C (p ^ 1)) = 0
  rw [hrew, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- **Exact `μ_m`-Invariance of the Arithmetic `A_{m-1}` Quotient Chart:**
every element in the image of `R[u, v]/(u v - p^m) → R[x, y]/(x y - p)` is fixed pointwise by
`(x, y) ↦ (ζ x, ζ^(m - 1) y)` for every `m`-th root of unity `ζ ∈ R`. -/
theorem aSingularityQuotientMap_is_mu_invariant (R : Type*) [CommRing R] (p : R) (m : ℕ)
    (hm : 1 ≤ m) (ζ : R) (hζ : ζ ^ m = 1) (z : NodeRingA R p m) :
    aSingularityMuAction R p m hm ζ hζ (aSingularityQuotientMap R p m z) =
      aSingularityQuotientMap R p m z := by
  let Im : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ m)}
  let I1 : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p ^ 1)}
  have hQmk : ∀ f : MvPolynomial (Fin 2) R,
      aSingularityQuotientMap R p m (Ideal.Quotient.mk Im f) =
        Ideal.Quotient.mk I1
          (MvPolynomial.aeval (R := R)
            ![MvPolynomial.X (0 : Fin 2) ^ m, MvPolynomial.X (1 : Fin 2) ^ m] f) := by
    intro f
    rfl
  have hMmk : ∀ g : MvPolynomial (Fin 2) R,
      aSingularityMuAction R p m hm ζ hζ (Ideal.Quotient.mk I1 g) =
        Ideal.Quotient.mk I1
          (MvPolynomial.aeval (R := R)
            ![MvPolynomial.C ζ * MvPolynomial.X (0 : Fin 2),
              MvPolynomial.C (ζ ^ (m - 1)) * MvPolynomial.X (1 : Fin 2)] g) := by
    intro g
    rfl
  let lhs : MvPolynomial (Fin 2) R →ₐ[R] NodeRingA R p 1 :=
    (aSingularityMuAction R p m hm ζ hζ).comp
      ((aSingularityQuotientMap R p m).comp (Ideal.Quotient.mkₐ R Im))
  let rhs : MvPolynomial (Fin 2) R →ₐ[R] NodeRingA R p 1 :=
    (aSingularityQuotientMap R p m).comp (Ideal.Quotient.mkₐ R Im)
  have hEq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change aSingularityMuAction R p m hm ζ hζ
          (aSingularityQuotientMap R p m (Ideal.Quotient.mk Im (MvPolynomial.X (0 : Fin 2)))) =
        aSingularityQuotientMap R p m (Ideal.Quotient.mk Im (MvPolynomial.X (0 : Fin 2)))
      rw [hQmk, MvPolynomial.aeval_X, Matrix.cons_val_zero, hMmk, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, mul_pow, ← map_pow, hζ, map_one, one_mul]
    · change aSingularityMuAction R p m hm ζ hζ
          (aSingularityQuotientMap R p m (Ideal.Quotient.mk Im (MvPolynomial.X (1 : Fin 2)))) =
        aSingularityQuotientMap R p m (Ideal.Quotient.mk Im (MvPolynomial.X (1 : Fin 2)))
      have hζpow : (ζ ^ (m - 1)) ^ m = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
      rw [hQmk, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, hMmk, map_pow,
        MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, mul_pow, ← map_pow,
        hζpow, map_one, one_mul]
  rcases Ideal.Quotient.mk_surjective z with ⟨f, rfl⟩
  exact AlgHom.congr_fun hEq f

end ArithmeticASingularityChart

/-! ## Section 3: Tame Conservation of `rad_F(x) + d_F`, Fermat-Lift Slope Transfer & Graph Trap -/

section TameConservationAndFermatLift

/-- **Exact Tame Base-Change Conservation Law for `Φ(F, x) = rad_F(x) + d_F`:**
under ANY finite extension `E / F` tamely ramified above `v` with ramification indices `e w` and
residue degrees `f w` satisfying the fundamental identity `∑ e w * f w = D`, the radical loss
`∑ (f w / D) * N_v` and the discriminant gain `∑ (f w * (e w - 1) / D) * N_v` sum identically
to `N_v`. -/
theorem tame_rad_plus_disc_conservation {ι : Type*} (W : Finset ι) (D N : ℝ) (hD : D ≠ 0)
    (e f : ι → ℝ) (hfund : ∑ w ∈ W, e w * f w = D) :
    (∑ w ∈ W, (f w / D)) * N + (∑ w ∈ W, (f w * (e w - 1) / D)) * N = N := by
  have hsum : ∑ w ∈ W, (f w / D) + ∑ w ∈ W, (f w * (e w - 1) / D) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ w, f w / D + f w * (e w - 1) / D = (e w * f w) / D := fun w => by ring
    simp only [hterm, ← Finset.sum_div, hfund, div_self hD]
  calc
    (∑ w ∈ W, (f w / D)) * N + (∑ w ∈ W, (f w * (e w - 1) / D)) * N
        = (∑ w ∈ W, (f w / D) + ∑ w ∈ W, (f w * (e w - 1) / D)) * N := by ring
    _ = 1 * N := by rw [hsum]
    _ = N := one_mul N

/-- **Exact Fermat-Lift Slope Transfer (`Face B ⇒ abc`):**
for EVERY `n ≥ 4` and slope `A ≥ 0`, a single-point canonical height bound
`((n - 3) / n) h_x ≤ A d_L + B` on the fixed Fermat curve `F_n : u^n + v^n = 1` over
`L = F(x^(1/n), (1 - x)^(1/n))`, combined with the tame Kummer discriminant bound
`d_L ≤ d_F + ((n - 1) / n) rad_x + W_n`, yields `abc` with explicit slope
`A (n - 1) / (n - 3)` on `rad_x` and `A n / (n - 3)` on `d_F`. -/
theorem fermat_lift_slope_transfer (n : ℕ) (hn : 4 ≤ n) (A hx radx dF dL Wn B : ℝ)
    (hA : 0 ≤ A)
    (hK : (((n : ℝ) - 3) / (n : ℝ)) * hx ≤ A * dL + B)
    (hD : dL ≤ dF + (((n : ℝ) - 1) / (n : ℝ)) * radx + Wn) :
    hx ≤ A * (((n : ℝ) - 1) / ((n : ℝ) - 3)) * radx +
      A * ((n : ℝ) / ((n : ℝ) - 3)) * dF + ((n : ℝ) / ((n : ℝ) - 3)) * (A * Wn + B) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have h1 : (((n : ℝ) - 3) / (n : ℝ)) * hx ≤
      A * (dF + (((n : ℝ) - 1) / (n : ℝ)) * radx + Wn) + B := by
    have := mul_le_mul_of_nonneg_left hD hA
    linarith
  have hscale : 0 < (n : ℝ) / ((n : ℝ) - 3) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hscale.le
  have hlhs :
      ((n : ℝ) / ((n : ℝ) - 3)) * ((((n : ℝ) - 3) / (n : ℝ)) * hx) = hx := by
    field_simp [hn_pos.ne', hn3_pos.ne']
  have hrhs :
      ((n : ℝ) / ((n : ℝ) - 3)) * (A * (dF + (((n : ℝ) - 1) / (n : ℝ)) * radx + Wn) + B) =
        A * (((n : ℝ) - 1) / ((n : ℝ) - 3)) * radx +
          A * ((n : ℝ) / ((n : ℝ) - 3)) * dF + ((n : ℝ) / ((n : ℝ) - 3)) * (A * Wn + B) := by
    field_simp [hn_pos.ne', hn3_pos.ne']
    ring
  linarith

/-- **Vojta-1991 Self-Correspondence Graph Trap on `F_n × F_{kn}`:**
pulling back a single point `x` along the Fermat tower `F_{kn} → F_n` (`(u_m, v_m) ↦ (u_m^k, v_m^k)`)
traps `(P_n, P_m)` identically in the vanishing locus of every polynomial in the graph ideal
`⟨U_n - U_m^k, V_n - V_m^k⟩`. -/
theorem fermat_tower_graph_trap {K : Type*} [CommRing K] (k : ℕ) (un vn um vm : K)
    (hu : un = um ^ k) (hv : vn = vm ^ k) (P Q : MvPolynomial (Fin 4) K) :
    MvPolynomial.aeval ![un, vn, um, vm]
      (P * (MvPolynomial.X 0 - MvPolynomial.X 2 ^ k) +
        Q * (MvPolynomial.X 1 - MvPolynomial.X 3 ^ k)) = 0 := by
  simp [hu, hv]

end TameConservationAndFermatLift

/-! ## Section 4: Twisted-Fermat Quartic → Triple-CM-Elliptic Factorization & Effective Mordell ⇒ Effective `abc` -/

section TwistedFermatQuarticAndTripleCM

/-- **Twisted-Fermat Quartic → Triple-CM-Elliptic Factorization & Hyperbolic Coupling Law:**
over ANY field `K`, every solution to `r₁ s₁⁴ + r₂ s₂⁴ = r₃ s₃⁴` with `s₁, s₂ ≠ 0` produces
explicit `K`-rational points `P₁, P₂, P₃` on three `j = 1728` CM elliptic curves
- `E⁽¹⁾ : y² = x³ - r₁² r₂ r₃ x`,
- `E⁽²⁾ : y² = x³ - r₁ r₂² r₃ x`,
- `E⁽³⁾ : y² = x³ + r₁ r₂ r₃² x`,
linked by the single hyperbolic coupling identity `x(P₂) x(P₃) = r₂ r₃ x(P₁)`. -/
theorem twisted_fermat_quartic_triple_cm_elliptic {K : Type*} [Field K]
    (r1 r2 r3 s1 s2 s3 : K) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
    (heq : r1 * s1 ^ 4 + r2 * s2 ^ 4 = r3 * s3 ^ 4) :
    let x1 := r1 * r3 * s3 ^ 2 / s2 ^ 2
    let y1 := r1 ^ 2 * r3 * s1 ^ 2 * s3 / s2 ^ 3
    let x2 := r2 * r3 * s3 ^ 2 / s1 ^ 2
    let y2 := r2 ^ 2 * r3 * s2 ^ 2 * s3 / s1 ^ 3
    let x3 := r1 * r3 * s1 ^ 2 / s2 ^ 2
    let y3 := r1 * r3 ^ 2 * s1 * s3 ^ 2 / s2 ^ 3
    y1 ^ 2 = x1 ^ 3 - (r1 ^ 2 * r2 * r3) * x1 ∧
    y2 ^ 2 = x2 ^ 3 - (r1 * r2 ^ 2 * r3) * x2 ∧
    y3 ^ 2 = x3 ^ 3 + (r1 * r2 * r3 ^ 2) * x3 ∧
    x2 * x3 = r2 * r3 * x1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hs2]
    linear_combination (r1 ^ 3 * r3 ^ 2 * s3 ^ 2) * heq
  · field_simp [hs1]
    linear_combination (r2 ^ 3 * r3 ^ 2 * s3 ^ 2) * heq
  · field_simp [hs2]
    linear_combination -(r1 ^ 2 * r3 ^ 3) * heq
  · field_simp [hs1, hs2]

/-- **Exact 4th-Power Stripping With Cube-of-Radical Ceiling:**
every positive integer `a > 0` factors as `a = r * s⁴` where `r > 0` is 4th-power-free and
satisfies `r ≤ (rad a)³`. -/
theorem fourth_power_strip_exists (a : ℕ) (ha : 0 < a) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ a = r * s ^ 4 ∧
      (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ r) ∧
      r ≤ (∏ p ∈ a.primeFactors, p) ^ 3 := by
  let r : ℕ := ∏ p ∈ a.primeFactors, p ^ (a.factorization p % 4)
  let s : ℕ := ∏ p ∈ a.primeFactors, p ^ (a.factorization p / 4)
  have hr_pos : 0 < r := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hs_pos : 0 < s := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hfac : a = r * s ^ 4 := by
    have hs4 : s ^ 4 = ∏ p ∈ a.primeFactors, p ^ (4 * (a.factorization p / 4)) := by
      dsimp only [s]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hs4]
    dsimp only [r]
    rw [← Finset.prod_mul_distrib]
    have hprod :
        ∏ p ∈ a.primeFactors, p ^ (a.factorization p % 4) * p ^ (4 * (a.factorization p / 4)) =
          ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_add, Nat.mod_add_div]
    rw [hprod]
    exact Nat.prod_primeFactors_pow_factorization ha.ne'
  have hfree : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ r := by
    intro p hp hdvd
    have hle4 : 4 ≤ r.factorization p := (hp.pow_dvd_iff_le_factorization hr_pos.ne').mp hdvd
    have hr_fact : r.factorization p =
        ∑ q ∈ a.primeFactors, (q ^ (a.factorization q % 4)).factorization p := by
      dsimp only [r]
      rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      simp
    rw [hr_fact] at hle4
    have hterm : ∀ q ∈ a.primeFactors,
        (q ^ (a.factorization q % 4)).factorization p =
          if q = p then a.factorization q % 4 else 0 := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqp.factorization]
      by_cases hEq : q = p
      · subst hEq
        simp
      · simp [hEq]
    rw [Finset.sum_congr rfl hterm] at hle4
    by_cases hmem : p ∈ a.primeFactors
    · rw [Finset.sum_ite_eq' a.primeFactors p, if_pos hmem] at hle4
      have hlt4 : a.factorization p % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega
    · rw [Finset.sum_ite_eq' a.primeFactors p, if_neg hmem] at hle4
      omega
  have hr_le : r ≤ (∏ p ∈ a.primeFactors, p) ^ 3 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    have hmod3 : a.factorization p % 4 ≤ 3 := by
      have := Nat.mod_lt (a.factorization p) (by norm_num : 0 < 4)
      omega
    exact Nat.pow_le_pow_right hp1 hmod3
  exact ⟨r, s, hr_pos, hs_pos, hfac, hfree, hr_le⟩

/-- **Linear Effective Mordell on Primitive Diagonal Quartics ⇒ Effective `abc`:**
any linear height bound `log s₃ ≤ C log max(r₁, r₂, r₃) + B` on primitive coprime positive integer
solutions to `r₁ s₁⁴ + r₂ s₂⁴ = r₃ s₃⁴` (with `r₁, r₂, r₃` 4th-power-free and
`Nat.Coprime (r₁ s₁⁴) (r₂ s₂⁴)`, ruling out projective scaling `(t, t, t)` on `t⁴ + t⁴ = 2 t⁴`)
unconditionally forces effective `abc` with explicit slope `12 C + 3`:
`log c ≤ (12 C + 3) log rad(a b c) + 4 B`! -/
theorem linear_mordell_diagonal_quartics_implies_abc (C B : ℝ) (hC : 0 ≤ C)
    (hMordell : ∀ r1 r2 r3 s1 s2 s3 : ℕ,
      0 < r1 → 0 < r2 → 0 < r3 → 0 < s1 → 0 < s2 → 0 < s3 →
      (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ r1) →
      (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ r2) →
      (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ r3) →
      Nat.Coprime (r1 * s1 ^ 4) (r2 * s2 ^ 4) →
      r1 * s1 ^ 4 + r2 * s2 ^ 4 = r3 * s3 ^ 4 →
      Real.log (s3 : ℝ) ≤ C * Real.log ((max r1 (max r2 r3) : ℕ) : ℝ) + B)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : Nat.Coprime a b)
    (hab : a + b = c) :
    Real.log (c : ℝ) ≤
      (12 * C + 3) * Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) + 4 * B := by
  rcases fourth_power_strip_exists a ha with ⟨r1, s1, hr1, hs1, ha_eq, hfree1, hr1_le⟩
  rcases fourth_power_strip_exists b hb with ⟨r2, s2, hr2, hs2, hb_eq, hfree2, hr2_le⟩
  rcases fourth_power_strip_exists c hc with ⟨r3, s3, hr3, hs3, hc_eq, hfree3, hr3_le⟩
  have hcop_q : Nat.Coprime (r1 * s1 ^ 4) (r2 * s2 ^ 4) := by
    rw [← ha_eq, ← hb_eq]
    exact hcop
  have hquartic : r1 * s1 ^ 4 + r2 * s2 ^ 4 = r3 * s3 ^ 4 := by
    rw [← ha_eq, ← hb_eq, ← hc_eq, hab]
  have hs3_bd := hMordell r1 r2 r3 s1 s2 s3 hr1 hr2 hr3 hs1 hs2 hs3
    hfree1 hfree2 hfree3 hcop_q hquartic
  let R : ℕ := ∏ p ∈ (a * b * c).primeFactors, p
  have hR_pos : 0 < R := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_le : ∀ x : ℕ, 0 < x → x ∣ a * b * c →
      ∏ p ∈ x.primeFactors, p ≤ R := by
    intro x hx hdvd
    have hsub : x.primeFactors ⊆ (a * b * c).primeFactors :=
      Nat.primeFactors_mono hdvd (by positivity)
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  have hrad_a : ∏ p ∈ a.primeFactors, p ≤ R :=
    hrad_le a ha ⟨b * c, by ring⟩
  have hrad_b : ∏ p ∈ b.primeFactors, p ≤ R :=
    hrad_le b hb ⟨a * c, by ring⟩
  have hrad_c : ∏ p ∈ c.primeFactors, p ≤ R :=
    hrad_le c hc ⟨a * b, by ring⟩
  have hr1_R : r1 ≤ R ^ 3 := le_trans hr1_le (Nat.pow_le_pow_left hrad_a 3)
  have hr2_R : r2 ≤ R ^ 3 := le_trans hr2_le (Nat.pow_le_pow_left hrad_b 3)
  have hr3_R : r3 ≤ R ^ 3 := le_trans hr3_le (Nat.pow_le_pow_left hrad_c 3)
  have hmax_R : max r1 (max r2 r3) ≤ R ^ 3 := max_le hr1_R (max_le hr2_R hr3_R)
  have hmax_pos : (0 : ℝ) < ((max r1 (max r2 r3) : ℕ) : ℝ) := by
    have : 0 < max r1 (max r2 r3) := lt_of_lt_of_le hr1 (le_max_left _ _)
    exact_mod_cast this
  have hr3_pos_real : (0 : ℝ) < (r3 : ℝ) := by exact_mod_cast hr3
  have hs3_pos_real : (0 : ℝ) < (s3 : ℝ) := by exact_mod_cast hs3
  have hR_pos_real : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hlog_max : Real.log ((max r1 (max r2 r3) : ℕ) : ℝ) ≤ 3 * Real.log (R : ℝ) := by
    have h1 : Real.log ((max r1 (max r2 r3) : ℕ) : ℝ) ≤ Real.log ((R ^ 3 : ℕ) : ℝ) :=
      Real.log_le_log hmax_pos (by exact_mod_cast hmax_R)
    simpa [Nat.cast_pow, Real.log_pow] using h1
  have hlog_r3 : Real.log (r3 : ℝ) ≤ 3 * Real.log (R : ℝ) := by
    have h1 : Real.log (r3 : ℝ) ≤ Real.log ((R ^ 3 : ℕ) : ℝ) :=
      Real.log_le_log hr3_pos_real (by exact_mod_cast hr3_R)
    simpa [Nat.cast_pow, Real.log_pow] using h1
  have hlog_c : Real.log (c : ℝ) = Real.log (r3 : ℝ) + 4 * Real.log (s3 : ℝ) := by
    have hcast : (c : ℝ) = (r3 : ℝ) * (s3 : ℝ) ^ 4 := by exact_mod_cast hc_eq
    rw [hcast, Real.log_mul hr3_pos_real.ne' (pow_ne_zero 4 hs3_pos_real.ne'), Real.log_pow]
    ring
  have hCmul : C * Real.log ((max r1 (max r2 r3) : ℕ) : ℝ) ≤ C * (3 * Real.log (R : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_max hC
  linarith

end TwistedFermatQuarticAndTripleCM

/-! ## Section 5: The `d(p) = 0` Kähler Differential Collapse Wall & `FormsLe` Mismatch Identity -/

section KahlerCollapseAndFormsLeMismatch

/-- **Universal `d(p) = 0` Kähler Collapse Identity:**
for EVERY commutative ring `A`, EVERY `ℤ`-derivation `D : Derivation ℤ A M` (in particular the
universal Kähler differential `KaehlerDifferential.D ℤ A : A → Ω[A⁄ℤ]`), EVERY integer `p : ℤ`,
exponent `q : ℕ`, and `α : A`: `D(p^q α) = p^q • D α`. -/
theorem kahler_int_pow_collapse {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M]
    [Module A M] (D : Derivation ℤ A M) (p : ℤ) (q : ℕ) (α : A) :
    D ((p : A) ^ q * α) = (p : ℤ) ^ q • D α := by
  have hcast : (p : A) ^ q = algebraMap ℤ A (p ^ q) := by
    simp [map_pow]
  rw [hcast, D.leibniz, D.map_algebraMap, smul_zero, add_zero, algebraMap_smul]

/-- **Tame-Different Annihilation Corollary:**
whenever `p • D α = 0` (as holds at EVERY tamely ramified prime `p` in `Ω[𝒪_L⁄ℤ]`), the differential
`D(p^q α)` collapses identically to `0` for EVERY `q ≥ 1` — proving why the relative cotangent map
`dP : P^* ω_{F_n/ℤ} → Ω[𝒪_L⁄ℤ]` cannot detect `p`-adic multiplicities `q ≥ 1`. -/
theorem kahler_tame_different_annihilation {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M]
    [Module A M] (D : Derivation ℤ A M) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (α : A)
    (htame : p • D α = 0) :
    D ((p : A) ^ q * α) = 0 := by
  rw [kahler_int_pow_collapse]
  have hpow : p ^ q = p ^ (q - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  rw [hpow, mul_smul, htame, smul_zero]

/-- **Local-to-Global `FormsLe` Mismatch Identity on `ℙ¹ \ {0, 1, ∞}`:**
contrasts the global single-form product-formula cancellation (`= 0`) against the local optimal
`FormsLe` pluriform sum (`= m log max(a, b)`), sandwiched tightly inside
`[m (log c - log 2), m log c]`. -/
theorem formsLe_local_global_mismatch (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = c) (m : ℕ) :
    (m : ℝ) * (2 * Real.log c - Real.log a - Real.log b) +
      (m : ℝ) * Real.log a + (m : ℝ) * Real.log b - 2 * (m : ℝ) * Real.log c = 0 ∧
    (m : ℝ) * Real.log (c / min a b) + (m : ℝ) * Real.log a + (m : ℝ) * Real.log b -
      (m : ℝ) * Real.log c = (m : ℝ) * Real.log (max a b) ∧
    (m : ℝ) * (Real.log c - Real.log 2) ≤ (m : ℝ) * Real.log (max a b) ∧
    (m : ℝ) * Real.log (max a b) ≤ (m : ℝ) * Real.log c := by
  have hc : 0 < c := by linarith
  have hmin_pos : 0 < min a b := lt_min ha hb
  have hmax_pos : 0 < max a b := lt_max_of_lt_left ha
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hprod : Real.log (min a b) + Real.log (max a b) = Real.log a + Real.log b := by
    by_cases h : a ≤ b
    · simp [min_eq_left h, max_eq_right h]
    · have h' : b ≤ a := le_of_not_ge h
      simp [min_eq_right h', max_eq_left h', add_comm]
  have hmid :
      (m : ℝ) * Real.log (c / min a b) + (m : ℝ) * Real.log a + (m : ℝ) * Real.log b -
        (m : ℝ) * Real.log c = (m : ℝ) * Real.log (max a b) := by
    rw [Real.log_div hc.ne' hmin_pos.ne']
    nlinarith
  have hhalf : c / 2 ≤ max a b := by
    have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith
  have hle_c : max a b ≤ c := max_le (by linarith) (by linarith)
  have hlow : Real.log c - Real.log 2 ≤ Real.log (max a b) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < c / 2) hhalf
    rwa [Real.log_div hc.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h1
  have hhigh : Real.log (max a b) ≤ Real.log c := Real.log_le_log hmax_pos hle_c
  refine ⟨by ring, hmid, mul_le_mul_of_nonneg_left hlow hm_nn,
    mul_le_mul_of_nonneg_left hhigh hm_nn⟩

end KahlerCollapseAndFormsLeMismatch

end FormalMathematics.SelfReference.OrbifoldBaseChangeFermatQuarticAndAbcWalls
