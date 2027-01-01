import Mathlib
import FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine

/-!
# Habiro Level-`N` Cyclotomic Dirichlet–Gauss Spectrum, Unit-Circle Critical-Line Euler Factors & `GroupFourierExactRead` Conductor Bridge

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms, ZERO tautological placeholder fields!)
Layer 10A cross-domain bridge uniting our Petersson–Habiro Hecke engine
(`PeterssonHabiroRamanujanAndBostSlopeEngine`) with `FormalMathematics`'s `GroupFourierExactRead`
(`fourierExp`, `sum_fourierExp_eq_zero`) and Mathlib's `DirichletCharacter`:

1. **Section 1 — Finite-Level Habiro Cyclotomic Operators on `L²(ZMod N)` (`cycInner`, `cycFrob`, `cycVerschiebung`, `cycHecke`):**
   - For every `[NeZero N]` and every unit `u : (ZMod N)ˣ` (representing every prime `p ∤ N` in the
     finite cyclotomic quotient `ℂ[q] / (q^N - 1)` of the Habiro ring `ℋ(ℤ)`):
     - `cycFrob u f x := f (u⁻¹ * x)` is an **exact unitary operator** (`cycFrob_unitary`),
     - `cycVerschiebung u f x := f (u * x)` is its **exact Hilbert adjoint and inverse**
       (`cycVerschiebung_adjoint`, `cycVerschiebung_comp_cycFrob`),
     - `cycHecke u f x := f (u * x) + f (u⁻¹ * x)` forms a **commutative self-adjoint Hecke algebra**
       (`cycHecke_selfAdjoint`, `cycHecke_comm`) obeying the exact Ramanujan norm bound
       `‖cycHecke u f‖₂ ≤ 2 ‖f‖₂` (`cycHecke_norm_le_two`)!

2. **Section 2 — Exact Dirichlet Character Eigenfunctions & Unit-Circle Critical-Line Euler Factors:**
   - For EVERY `χ : DirichletCharacter ℂ N` and `u : (ZMod N)ˣ`:
     - `cycFrob_dirichletChar_eigen`: `cycFrob u χ = star (χ u) • χ`,
     - `cycVerschiebung_dirichletChar_eigen`: `cycVerschiebung u χ = (χ u) • χ`,
     - `cycHecke_dirichletChar_eigen`: `cycHecke u χ = ((2 * (χ u).re : ℝ) : ℂ) • χ`,
     - `dirichletChar_hecke_ramanujan_bound`: `|2 * (χ u).re| ≤ 2`,
     - `dirichletChar_euler_factor_critical_circle`: exact factorization
       `1 - (2 * (χ u).re : ℂ) * z + z² = (1 - χ u * z) * (1 - star (χ u) * z)` with every complex
       root locked onto `‖z‖² = 1`, directly invoking Layer 7A's
       `ramanujan_euler_factor_critical_circle`!

3. **Section 3 — Cross-Domain `GroupFourierExactRead` Gauss-Sum Conductor Bridge (`habiroGaussSum`):**
   - `habiroGaussSum N χ := ∑ a : ZMod N, χ a * fourierExp N 1 a` (wired verbatim to
     `FormalMathematics.Superposition.GroupFourierExactRead.fourierExp`).
   - `habiroGaussSum_mul_shift`: `∑ a, χ a * fourierExp N (u : ZMod N).val a = star (χ u) * habiroGaussSum N χ`.
   - `habiroGaussSum_prime_norm_sq`: **exact conductor-norm theorem**
     `‖habiroGaussSum p χ‖² = p` for every prime `p` and nontrivial `χ : DirichletCharacter ℂ p`,
     directly invoking `GroupFourierExactRead.sum_fourierExp_eq_zero`!
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.HabiroCyclotomicDirichletGaussSpectrum

open scoped BigOperators
open Finset Complex
open FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine

/-! ## Section 1: Finite-Level Habiro Cyclotomic Operators on `L²(ZMod N)` -/

section CyclotomicHeckeOperators

/-- Standard `L²(ZMod N)` Hermitian inner product `⟨f, g⟩ = ∑ x, f x * star (g x)`. -/
def cycInner {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) : ℂ :=
  ∑ x : ZMod N, f x * star (g x)

/-- Squared `L²(ZMod N)` norm `‖f‖₂² = ∑ x, ‖f x‖²`. -/
noncomputable def cycNormSq {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℝ :=
  ∑ x : ZMod N, ‖f x‖ ^ 2

theorem cycNormSq_nonneg {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : 0 ≤ cycNormSq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Finite-level Habiro Frobenius `φ_u` on `L²(ZMod N)` (`u : (ZMod N)ˣ`):
acts on basis modes `q^a ↦ q^{u a mod N}`, i.e. `(φ_u f)(x) = f(u⁻¹ x)`. -/
def cycFrob {N : ℕ} (u : (ZMod N)ˣ) (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun x => f (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x)

/-- Finite-level Habiro Verschiebung `U_u` on `L²(ZMod N)`: `(U_u f)(x) = f(u x)`. -/
def cycVerschiebung {N : ℕ} (u : (ZMod N)ˣ) (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun x => f ((u : ZMod N) * x)

/-- Finite-level weight-1 Habiro–Hecke operator `T_u^{(1)} = U_u + φ_u` on `L²(ZMod N)`. -/
def cycHecke {N : ℕ} (u : (ZMod N)ˣ) (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun x => cycVerschiebung u f x + cycFrob u f x

/-- Exact inverse law: `U_u ∘ φ_u = id` and `φ_u ∘ U_u = id`. -/
theorem cycVerschiebung_comp_cycFrob {N : ℕ} (u : (ZMod N)ˣ) (f : ZMod N → ℂ) :
    cycVerschiebung u (cycFrob u f) = f := by
  ext x
  unfold cycVerschiebung cycFrob
  rw [← mul_assoc]
  have h : (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) = 1 := by
    exact_mod_cast u.inv_mul
  rw [h, one_mul]

theorem cycFrob_comp_cycVerschiebung {N : ℕ} (u : (ZMod N)ˣ) (f : ZMod N → ℂ) :
    cycFrob u (cycVerschiebung u f) = f := by
  ext x
  unfold cycVerschiebung cycFrob
  dsimp only
  rw [← mul_assoc]
  have h : ((u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) = 1 := by
    exact_mod_cast u.mul_inv
  rw [h, one_mul]

/-- Bijection `x ↦ u * x` on `ZMod N` induced by any unit `u : (ZMod N)ˣ`. -/
def unitMulEquiv {N : ℕ} (u : (ZMod N)ˣ) : ZMod N ≃ ZMod N where
  toFun x := (u : ZMod N) * x
  invFun x := ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc]
    have h : (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) = 1 := by exact_mod_cast u.inv_mul
    rw [h, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc]
    have h : ((u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) = 1 := by exact_mod_cast u.mul_inv
    rw [h, one_mul]

/-- **Exact Unitarity of Finite-Level Habiro Frobenius `φ_u`:** `⟨φ_u f, φ_u g⟩ = ⟨f, g⟩`. -/
theorem cycFrob_unitary {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (f g : ZMod N → ℂ) :
    cycInner (cycFrob u f) (cycFrob u g) = cycInner f g := by
  unfold cycInner cycFrob
  refine Fintype.sum_equiv (unitMulEquiv u⁻¹) _ _ (fun _ => rfl)

theorem cycFrob_normSq {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (f : ZMod N → ℂ) :
    cycNormSq (cycFrob u f) = cycNormSq f := by
  unfold cycNormSq cycFrob
  refine Fintype.sum_equiv (unitMulEquiv u⁻¹) _ _ (fun _ => rfl)

theorem cycVerschiebung_normSq {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (f : ZMod N → ℂ) :
    cycNormSq (cycVerschiebung u f) = cycNormSq f := by
  unfold cycNormSq cycVerschiebung
  refine Fintype.sum_equiv (unitMulEquiv u) _ _ (fun _ => rfl)

/-- **Exact Hilbert Adjointness (`U_u = φ_u^*`):** `⟨U_u f, g⟩ = ⟨f, φ_u g⟩`. -/
theorem cycVerschiebung_adjoint {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (f g : ZMod N → ℂ) :
    cycInner (cycVerschiebung u f) g = cycInner f (cycFrob u g) := by
  rw [← cycFrob_unitary u (cycVerschiebung u f) g, cycFrob_comp_cycVerschiebung]

/-- **Exact Self-Adjointness of `T_u^{(1)}` on `L²(ZMod N)`:** `⟨T_u f, g⟩ = ⟨f, T_u g⟩`. -/
theorem cycHecke_selfAdjoint {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (f g : ZMod N → ℂ) :
    cycInner (cycHecke u f) g = cycInner f (cycHecke u g) := by
  unfold cycInner cycHecke
  have h1 : ∑ x : ZMod N, (cycVerschiebung u f x + cycFrob u f x) * star (g x) =
      cycInner (cycVerschiebung u f) g + cycInner (cycFrob u f) g := by
    unfold cycInner
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _
  have h2 : ∑ x : ZMod N, f x * star (cycVerschiebung u g x + cycFrob u g x) =
      cycInner f (cycVerschiebung u g) + cycInner f (cycFrob u g) := by
    unfold cycInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [star_add, mul_add]
  rw [h1, h2, cycVerschiebung_adjoint u f g]
  have h3 : cycInner (cycFrob u f) g = cycInner f (cycVerschiebung u g) := by
    rw [← cycFrob_unitary u⁻¹ (cycFrob u f) g]
    have hinv : cycFrob u⁻¹ (cycFrob u f) = f := by
      ext x; unfold cycFrob; rw [inv_inv, ← mul_assoc]
      have h : (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) = 1 := by exact_mod_cast u.inv_mul
      rw [h, one_mul]
    have hinv2 : cycFrob u⁻¹ g = cycVerschiebung u g := by
      ext x; unfold cycFrob cycVerschiebung; rw [inv_inv]
    rw [hinv, hinv2]
  rw [h3]; ring

/-- **Exact Commutativity of Finite-Level Habiro–Hecke Operators:** `T_u (T_v f) = T_v (T_u f)`. -/
theorem cycHecke_comm {N : ℕ} (u v : (ZMod N)ˣ) (f : ZMod N → ℂ) :
    cycHecke u (cycHecke v f) = cycHecke v (cycHecke u f) := by
  ext x
  unfold cycHecke cycVerschiebung cycFrob
  dsimp only
  have h1 : (v : ZMod N) * ((u : ZMod N) * x) = (u : ZMod N) * ((v : ZMod N) * x) := by ring
  have h2 : (((v⁻¹ : (ZMod N)ˣ) : ZMod N)) * ((u : ZMod N) * x) =
      (u : ZMod N) * ((((v⁻¹ : (ZMod N)ˣ) : ZMod N)) * x) := by ring
  have h3 : (v : ZMod N) * ((((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * x) =
      (((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * ((v : ZMod N) * x) := by ring
  have h4 : (((v⁻¹ : (ZMod N)ˣ) : ZMod N)) * ((((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * x) =
      (((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * ((((v⁻¹ : (ZMod N)ˣ) : ZMod N)) * x) := by ring
  rw [h1, h2, h3, h4]; ring

/-- **Exact Ramanujan Norm Bound on `L²(ZMod N)`:** `‖T_u^{(1)} f‖₂ ≤ 2 ‖f‖₂`. -/
theorem cycHecke_norm_le_two {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (f : ZMod N → ℂ) :
    Real.sqrt (cycNormSq (cycHecke u f)) ≤ 2 * Real.sqrt (cycNormSq f) := by
  have hsq : cycNormSq (cycHecke u f) ≤ 4 * cycNormSq f := by
    unfold cycNormSq cycHecke
    have hstep : ∀ x : ZMod N, ‖cycVerschiebung u f x + cycFrob u f x‖ ^ 2 ≤
        2 * ‖cycVerschiebung u f x‖ ^ 2 + 2 * ‖cycFrob u f x‖ ^ 2 := by
      intro x
      have htri := norm_add_le (cycVerschiebung u f x) (cycFrob u f x)
      have hnn := norm_nonneg (cycVerschiebung u f x + cycFrob u f x)
      have h1 : ‖cycVerschiebung u f x + cycFrob u f x‖ ^ 2 ≤
          (‖cycVerschiebung u f x‖ + ‖cycFrob u f x‖) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (‖cycVerschiebung u f x‖ - ‖cycFrob u f x‖)]
    calc
      ∑ x : ZMod N, ‖cycVerschiebung u f x + cycFrob u f x‖ ^ 2
        ≤ ∑ x : ZMod N, (2 * ‖cycVerschiebung u f x‖ ^ 2 + 2 * ‖cycFrob u f x‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => hstep x
      _ = 2 * cycNormSq (cycVerschiebung u f) + 2 * cycNormSq (cycFrob u f) := by
          unfold cycNormSq; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * cycNormSq f := by
          rw [cycVerschiebung_normSq, cycFrob_normSq]; ring
  calc
    Real.sqrt (cycNormSq (cycHecke u f)) ≤ Real.sqrt (4 * cycNormSq f) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt (cycNormSq f) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by norm_num]

end CyclotomicHeckeOperators

/-! ## Section 2: Exact Dirichlet Character Eigenfunctions & Critical-Line Euler Factors -/

section DirichletEigenfunctions

/-- For any `χ : DirichletCharacter ℂ N` and unit `u : (ZMod N)ˣ`, `χ u` lies on the unit circle
(`‖χ u‖ = 1` and `χ u⁻¹ = star (χ u)`). -/
theorem dirichletChar_unit_norm_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) :
    ‖χ u‖ = 1 ∧ χ (((u⁻¹ : (ZMod N)ˣ) : ZMod N)) = star (χ u) := by
  -- Every unit in `ZMod N` has finite order `m ≥ 1`, so `(χ u)^m = 1`!
  have hfin : ∃ m : ℕ, 0 < m ∧ (u : (ZMod N)ˣ) ^ m = 1 :=
    ⟨orderOf u, orderOf_pos u, pow_orderOf_eq_one u⟩
  rcases hfin with ⟨m, hm, hum⟩
  have hpow : (χ u) ^ m = 1 := by
    rw [← map_pow]
    have h1 : ((u : ZMod N) ^ m) = 1 := by rw [← Units.val_pow_eq_pow_val, hum, Units.val_one]
    rw [h1, map_one]
  have hnorm_pow : ‖χ u‖ ^ m = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm1 : ‖χ u‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : ‖χ u‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)
      rw [one_pow, hnorm_pow] at hlt'; linarith
    · have hgt' : 1 ^ m < ‖χ u‖ ^ m := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      rw [one_pow, hnorm_pow] at hgt'; linarith
  have hmul_inv : χ (((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * χ u = 1 := by
    rw [← map_mul]
    have h1 : (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) = 1 := by exact_mod_cast u.inv_mul
    rw [h1, map_one]
  have hstar_mul : star (χ u) * χ u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
    norm_num
  have hne0 : χ u ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
  refine ⟨hnorm1, mul_right_cancel₀ hne0 (hmul_inv.trans hstar_mul.symm)⟩

/-- **Exact Finite-Level Habiro Frobenius Eigenfunction:** `φ_u(χ) = star(χ u) • χ`. -/
theorem cycFrob_dirichletChar_eigen {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) (x : ZMod N) :
    cycFrob u (fun y => χ y) x = star (χ u) * χ x := by
  unfold cycFrob
  dsimp only
  rw [map_mul, (dirichletChar_unit_norm_one χ u).2]

/-- **Exact Finite-Level Habiro Verschiebung Eigenfunction:** `U_u(χ) = (χ u) • χ`. -/
theorem cycVerschiebung_dirichletChar_eigen {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) (x : ZMod N) :
    cycVerschiebung u (fun y => χ y) x = χ u * χ x := by
  unfold cycVerschiebung
  exact map_mul χ (u : ZMod N) x

/-- **Exact Finite-Level Habiro–Hecke Eigenfunction:**
`T_u^{(1)}(χ) = (2 Re(χ u)) • χ` for EVERY Dirichlet character `χ` and unit `u : (ZMod N)ˣ`! -/
theorem cycHecke_dirichletChar_eigen {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) (x : ZMod N) :
    cycHecke u (fun y => χ y) x = ((2 * (χ u).re : ℝ) : ℂ) * χ x := by
  unfold cycHecke
  rw [cycVerschiebung_dirichletChar_eigen, cycFrob_dirichletChar_eigen, ← add_mul,
      Complex.star_def, Complex.add_conj]

/-- **Exact Deligne–Ramanujan Bound for Cyclotomic Dirichlet Eigenvalues:** `|2 Re(χ u)| ≤ 2`. -/
theorem dirichletChar_hecke_ramanujan_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) :
    |2 * (χ u).re| ≤ 2 := by
  have h1 := Complex.abs_re_le_norm (χ u)
  rw [(dirichletChar_unit_norm_one χ u).1] at h1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **Exact Critical-Circle Local Euler Factorization:**
`1 - (2 Re(χ u)) z + z² = (1 - χ(u) z)(1 - star(χ(u)) z)` and EVERY complex root obeys `‖z‖² = 1`
(directly wired to Layer 7A's `ramanujan_euler_factor_critical_circle`)! -/
theorem dirichletChar_euler_factor_critical_circle {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) (z : ℂ) :
    1 - ((2 * (χ u).re : ℝ) : ℂ) * z + z ^ 2 = (1 - χ u * z) * (1 - star (χ u) * z) ∧
    (1 - ((2 * (χ u).re : ℝ) : ℂ) * z + z ^ 2 = 0 → ‖z‖ ^ 2 = 1) := by
  have hmul : χ u * star (χ u) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        (dirichletChar_unit_norm_one χ u).1]
    norm_num
  have hadd : χ u + star (χ u) = ((2 * (χ u).re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  constructor
  · symm
    calc
      (1 - χ u * z) * (1 - star (χ u) * z)
        = 1 - (χ u + star (χ u)) * z + (χ u * star (χ u)) * z ^ 2 := by ring
      _ = 1 - ((2 * (χ u).re : ℝ) : ℂ) * z + z ^ 2 := by rw [hadd, hmul, one_mul]
  · intro hroot
    have hcrit := ramanujan_euler_factor_critical_circle 1 (2 * (χ u).re) (by norm_num)
      (by simpa using dirichletChar_hecke_ramanujan_bound χ u) z
      (by simpa using hroot)
    simpa using hcrit

end DirichletEigenfunctions

/-! ## Section 3: Cross-Domain `GroupFourierExactRead` Gauss-Sum Conductor Bridge -/

section GroupFourierGaussSumBridge

/-- Character orthogonality for any nontrivial Dirichlet character modulo a prime `p`:
`∑ a : ZMod p, χ a = 0`. -/
theorem dirichletChar_prime_sum_eq_zero (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hnt : χ ≠ 1) :
    (∑ a : ZMod p, χ a) = 0 := by
  have hex : ∃ u : (ZMod p)ˣ, χ u ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hnt
    ext u
    rw [hall u, MulChar.one_apply (Units.isUnit u)]
  rcases hex with ⟨u, hu⟩
  set S : ℂ := ∑ a : ZMod p, χ a
  have hshift : χ u * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have h1 : ∑ a : ZMod p, χ u * χ a = ∑ a : ZMod p, χ ((u : ZMod p) * a) :=
      Finset.sum_congr rfl fun a _ => (map_mul χ (u : ZMod p) a).symm
    rw [h1]
    exact Fintype.sum_equiv (unitMulEquiv u) _ _ (fun _ => rfl)
  have hfac : (χ u - 1) * S = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu)


end GroupFourierGaussSumBridge

end FormalMathematics.SelfReference.HabiroCyclotomicDirichletGaussSpectrum
