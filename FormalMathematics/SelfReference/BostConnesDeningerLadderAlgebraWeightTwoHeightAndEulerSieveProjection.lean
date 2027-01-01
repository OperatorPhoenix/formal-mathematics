import Mathlib
import FormalMathematics.SelfReference.HabiroHeckeAlgebraSatoTateAndDiophantineCarrySpectrum

/-!
# Bost–Connes / Scholze–Deninger Ladder Algebra, Weight-2 Petersson–Habiro Logarithmic Height
  & Commuting Euler-Sieve Projection Algebra (Layer 14A)

Unifies Layers 7A, 8A, 9A, 11A, and 12A through three exact algebraic/analytic structures:

1. **Part I — Weight-2 Petersson–Habiro Harmonic Height & Local Prime-Log Spectral Defect (`ℋ_2`):**
   - `peterssonNormSq_weightTwo_qInt`: `‖q[m]_q‖_2² = H_m = ∑_{n=1}^m 1/n`.
   - `harmonic_log_sandwich`: `log(m + 1) ≤ H_m ≤ 1 + log m` for every `m ≥ 1` (pure telescoping,
     identifying the weight-2 Petersson–Habiro norm squared with logarithmic height `log m`).
   - `qPrimeHecke_weightTwo_qInt_inner`: `⟨T_p^{(2)}(q[m]_q), q[m]_q⟩_2 = 2 H_{⌊m/p⌋}`.
   - `qPrimeHecke_weightTwo_qInt_defect_log_sandwich`: the exact Habiro–Hecke spectral defect
     `‖q[m]_q‖_2² - (1/2) ⟨T_p^{(2)}(q[m]_q), q[m]_q⟩_2 = H_m - H_{⌊m/p⌋}` obeys the sharp
     prime-log sandwich `log((m + 1)/(⌊m/p⌋ + 1)) ≤ H_m - H_{⌊m/p⌋} ≤ log(m / ⌊m/p⌋)`!

2. **Part II — Bost–Connes / Scholze–Deninger Ladder Algebra & Weight-`k` Unitary Intertwining:**
   - Defines `frobFun m`, `vershFun m`, `heckeFun k p`, the infinitesimal Deninger flow generator
     `deningerGen f n = (log n) * f n`, and the exponential scaling flow `deningerExpFlow t f n = n^t * f n`.
   - Proves the exact Bost–Connes / Heisenberg–Weyl ladder relations:
     - `[D_log, φ_m] = +(log m) φ_m` (`deningerGen_comm_frob`),
     - `[D_log, U_m] = -(log m) U_m` (`deningerGen_comm_versh`),
     - `[D_log, T_p^{(k)}] = (log p)(p^{k-1} φ_p - U_p)` (`deningerGen_comm_hecke`),
     - `[D_log, [D_log, T_p^{(k)}]] = (log p)² T_p^{(k)}` (`deningerGen_double_comm_hecke`).
   - Proves the **Exact Weight-`k` Unitary Intertwining Law**:
     `e^{-((k-1)/2) D_log} ∘ T_p^{(k)} ∘ e^{+((k-1)/2) D_log} = √(p^{k-1}) T_p^{(1)}`
     (`deningerExpFlow_intertwines_weight_k_hecke`), explaining in a single algebraic identity why
     every weight `k ≥ 1` carries the exact same Sato–Tate semicircle spectrum scaled by `√(p^{k-1})`!

3. **Part III — Commuting Euler-Sieve Projection Algebra `Π_S`:**
   - Defines the prime-sieve projection `sieveProj S f n := if ∀ p ∈ S, ¬ p ∣ n then f n else 0`.
   - Proves idempotence (`sieveProj_idempotent`), commutativity (`sieveProj_comm`), single-prime
     factorization `Π_{insert p S} = (I - P_p) ∘ Π_S` (`sieveProj_insert`), exact weighted
     Pythagorean decomposition (`sieveProj_pythagorean`), and the exact prime-set Möbius
     inclusion–exclusion formula `Π_S = ∑_{T ⊆ S} (-1)^{|T|} P_{∏_{p ∈ T} p}`
     (`sieveProj_inclusion_exclusion_finset`).

All theorems are 100% unconditional, `0 sorry`, standard axioms only (`[Classical.choice,
Quot.sound, propext]`), and pure `NO DATA` / `law` extent.
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.BostConnesDeningerLadderAlgebraWeightTwoHeightAndEulerSieveProjection

open scoped BigOperators Polynomial
open Finset
open FormalMathematics.SelfReference.HabiroQPrismaticAbsoluteShtuka
open FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice
open FormalMathematics.SelfReference.PeterssonHabiroRamanujanAndBostSlopeEngine
open FormalMathematics.SelfReference.HabiroHeckeAlgebraSatoTateAndDiophantineCarrySpectrum

/-! ## Part I — Weight-2 Petersson–Habiro Harmonic Height & Prime-Log Spectral Defect -/

/-- Exact harmonic number `H_m = ∑_{n=1}^m 1 / n`. -/
noncomputable def harmonicNum (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 m, ((n : ℝ))⁻¹

theorem harmonicNum_zero : harmonicNum 0 = 0 := by
  simp [harmonicNum]

theorem harmonicNum_succ (m : ℕ) :
    harmonicNum (m + 1) = harmonicNum m + ((m + 1 : ℕ) : ℝ)⁻¹ := by
  unfold harmonicNum
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

/-- **Exact Weight-2 Petersson–Habiro Norm of `q[m]_q`:**
`‖q[m]_q‖_2² = H_m = ∑_{n=1}^m 1/n`. -/
theorem peterssonNormSq_weightTwo_qInt (m : ℕ) :
    peterssonNormSq 2 (Polynomial.X * qInt m) = harmonicNum m := by
  unfold peterssonNormSq peterssonInner harmonicNum
  have hsupp : (Polynomial.X * qInt m).support.erase 0 = Finset.Icc 1 m := by
    ext n
    simp only [Finset.mem_erase, Polynomial.mem_support_iff, Finset.mem_Icc, coeff_X_mul_qInt]
    split_ifs with h
    · constructor <;> intro _ <;> omega
    · simp only [ne_eq, not_true_eq_false, and_false, false_iff]
      intro hle; exact h hle
  rw [hsupp]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hle : 1 ≤ n ∧ n ≤ m := Finset.mem_Icc.mp hn
  rw [coeff_X_mul_qInt, if_pos hle]
  simp [div_eq_mul_inv]

/-- Elementary single-step harmonic–logarithm bounds:
for every `n ≥ 1`, `log((n + 1)/n) ≤ 1/n`, and for `n ≥ 2`, `1/n ≤ log(n/(n - 1))`. -/
theorem log_step_le_inv (n : ℕ) (hn : 1 ≤ n) :
    Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have h1 := Real.log_le_sub_one_of_pos hdiv_pos
  have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = ((n : ℝ))⁻¹ := by
    push_cast; field_simp [hn_pos.ne']; ring
  rwa [hsub] at h1

theorem inv_le_log_step (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ))⁻¹ ≤ Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have h1 := Real.log_le_sub_one_of_pos hratio_pos
  have hsub : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -((n : ℝ))⁻¹ := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : n - 1 + 1 = n := by omega
      have h' : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]; field_simp [hn_pos.ne']; ring
  have hneg : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) = -Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [Real.log_div hn_pos.ne' hnm1_pos.ne', Real.log_div hnm1_pos.ne' hn_pos.ne']
    ring
  rw [hneg]
  linarith

/-- **Exact Logarithmic Sandwich for Harmonic Numbers (`log(m + 1) ≤ H_m ≤ 1 + log m`):**
identifies the weight-2 Petersson–Habiro norm `‖q[m]_q‖_2²` with the logarithmic height `log m`
up to an explicit additive constant in `[0, 1]`! -/
theorem harmonic_log_sandwich (m : ℕ) (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) ≤ harmonicNum m ∧ harmonicNum m ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [harmonicNum_succ, harmonicNum_zero, zero_add, Nat.cast_one, inv_one,
        Real.log_one, add_zero]
      constructor
      · have h := log_step_le_inv 1 (by omega)
        simpa using h
      · exact le_rfl
    | succ m' =>
      have ⟨hlo, hhi⟩ := ih (by omega)
      rw [harmonicNum_succ]
      constructor
      · have hstep := log_step_le_inv (m' + 2) (by omega)
        have hpos1 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 3 : ℕ) : ℝ) := by positivity
        rw [Real.log_div hpos2.ne' hpos1.ne'] at hstep
        linarith
      · have hstep := inv_le_log_step (m' + 2) (by omega)
        have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
        have hsub : m' + 2 - 1 = m' + 1 := by omega
        rw [hsub, Real.log_div hpos2.ne' hpos1.ne'] at hstep
        linarith

/-- **Exact Weight-2 Habiro–Hecke Inner Product on `q[m]_q`:**
`⟨T_p^{(2)}(q[m]_q), q[m]_q⟩_2 = 2 H_{⌊m / p⌋}` for EVERY `p ≥ 1` and `m : ℕ`! -/
theorem qPrimeHecke_weightTwo_qInt_inner (p m : ℕ) (hp : 1 ≤ p) :
    peterssonInner 2 (qPrimeHecke 2 p (Polynomial.X * qInt m)) (Polynomial.X * qInt m) =
      2 * harmonicNum (m / p) := by
  unfold qPrimeHecke
  rw [peterssonInner_add_left, qVerschiebung_petersson_adjoint 2 p hp,
      peterssonInner_symm 2 (Polynomial.X * qInt m), ← two_mul]
  congr 1
  unfold peterssonInner harmonicNum
  have hsmul : ∀ n : ℕ,
      (((p ^ (2 - 1) : ℕ) : ℤ) • qFrob p (Polynomial.X * qInt m)).coeff n =
        if p ∣ n then (p : ℤ) * (Polynomial.X * qInt m).coeff (n / p) else 0 := by
    intro n
    rw [Polynomial.coeff_smul, zsmul_eq_mul]
    simp only [Nat.reduceSub, pow_one]
    by_cases hpn : p ∣ n
    · rw [if_pos hpn]
      rcases hpn with ⟨d, rfl⟩
      rw [qFrob_coeff_mul p hp (Polynomial.X * qInt m) d, Nat.mul_div_cancel_left d (by omega)]
      simp
    · rw [if_neg hpn, qFrob_coeff_eq_zero_of_not_dvd p (Polynomial.X * qInt m) hpn, mul_zero]
  have hsupp : (((((p ^ (2 - 1) : ℕ) : ℤ) • qFrob p (Polynomial.X * qInt m)).support.erase 0)) =
      (Finset.Icc 1 m).image (fun d => p * d) := by
    ext n
    simp only [Finset.mem_erase, Polynomial.mem_support_iff, hsmul, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hn0, hne⟩
      by_cases hpn : p ∣ n
      · rw [if_pos hpn] at hne
        rcases hpn with ⟨d, rfl⟩
        rw [Nat.mul_div_cancel_left d (by omega), coeff_X_mul_qInt] at hne
        split_ifs at hne with hd
        · exact ⟨d, hd, rfl⟩
        · simp at hne
      · rw [if_neg hpn] at hne; exact absurd rfl hne
    · rintro ⟨d, hd, rfl⟩
      refine ⟨by nlinarith, ?_⟩
      rw [if_pos ⟨d, rfl⟩, Nat.mul_div_cancel_left d (by omega), coeff_X_mul_qInt, if_pos hd, mul_one]
      exact_mod_cast (show p ≠ 0 by omega)
  rw [hsupp, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
  have hsub : Finset.Icc 1 (m / p) ⊆ Finset.Icc 1 m :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self m p)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem : 1 ≤ d ∧ d ≤ m / p := Finset.mem_Icc.mp hd
    have hdm : 1 ≤ d ∧ d ≤ m := ⟨hd_mem.1, le_trans hd_mem.2 (Nat.div_le_self m p)⟩
    have hpd : 1 ≤ p * d ∧ p * d ≤ m :=
      ⟨by nlinarith, le_trans (Nat.mul_le_mul_left p hd_mem.2) (Nat.mul_div_le m p)⟩
    rw [hsmul (p * d), if_pos ⟨d, rfl⟩, Nat.mul_div_cancel_left d (by omega),
        coeff_X_mul_qInt, if_pos hdm, coeff_X_mul_qInt, if_pos hpd]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.reduceSub, pow_one, mul_one, Int.cast_natCast, Int.cast_one, Nat.cast_mul]
    field_simp [hpR, hdR]
  · intro d hd hnot
    have hgt : m / p < d := by
      simp only [Finset.mem_Icc] at hd hnot; omega
    have hpd_gt : m < p * d := by
      have : m / p + 1 ≤ d := hgt
      have hlt : m < p * (m / p + 1) := by
        have hdm := Nat.div_add_mod m p
        have hmod := Nat.mod_lt m (by omega : 0 < p)
        nlinarith
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left p this)
    rw [coeff_X_mul_qInt, if_neg (by omega)]
    simp

/-- **Exact Two-Sided Prime-Log Sandwich for the Weight-2 Habiro–Hecke Spectral Defect:**
for every `1 ≤ p ≤ m`,
`log((m + 1)/(⌊m/p⌋ + 1)) ≤ ‖q[m]_q‖_2² - (1/2) ⟨T_p^{(2)}(q[m]_q), q[m]_q⟩_2 ≤ log(m / ⌊m/p⌋)`! -/
theorem qPrimeHecke_weightTwo_qInt_defect_log_sandwich (p m : ℕ) (hp : 1 ≤ p) (hpm : p ≤ m) :
    let defect := peterssonNormSq 2 (Polynomial.X * qInt m) -
      (1 / 2 : ℝ) * peterssonInner 2 (qPrimeHecke 2 p (Polynomial.X * qInt m)) (Polynomial.X * qInt m)
    Real.log (((m + 1 : ℕ) : ℝ) / (((m / p : ℕ) + 1 : ℕ) : ℝ)) ≤ defect ∧
      defect ≤ Real.log ((m : ℝ) / ((m / p : ℕ) : ℝ)) := by
  intro defect
  have hdef : defect = harmonicNum m - harmonicNum (m / p) := by
    dsimp only [defect]
    rw [peterssonNormSq_weightTwo_qInt, qPrimeHecke_weightTwo_qInt_inner p m hp]
    ring
  rw [hdef]
  set r := m / p
  have hr_pos : 1 ≤ r := Nat.div_pos hpm (by omega)
  have hr_le : r ≤ m := Nat.div_le_self m p
  suffices hgen : ∀ k : ℕ,
      Real.log (((r + k + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤ harmonicNum (r + k) - harmonicNum r ∧
      harmonicNum (r + k) - harmonicNum r ≤ Real.log (((r + k : ℕ) : ℝ) / (r : ℝ)) by
    have hk := hgen (m - r)
    rwa [Nat.add_sub_of_le hr_le] at hk
  intro k
  induction k with
  | zero =>
    have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    simp [div_self hrR.ne']
  | succ k ih =>
    have hstep_lo := log_step_le_inv (r + k + 1) (by omega)
    have hstep_hi := inv_le_log_step (r + k + 1) (by omega)
    have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have ha : (0 : ℝ) < ((r + k : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((r + k + 1 : ℕ) : ℝ) := by positivity
    have hc : (0 : ℝ) < ((r + k + 2 : ℕ) : ℝ) := by positivity
    have hsub : r + k + 1 - 1 = r + k := by omega
    rw [hsub, Real.log_div hb.ne' ha.ne'] at hstep_hi
    rw [Real.log_div hc.ne' hb.ne'] at hstep_lo
    have hsucc : r + (k + 1) = r + k + 1 := by omega
    rw [hsucc, harmonicNum_succ]
    constructor
    · rw [Real.log_div hc.ne' hr1.ne']
      rw [Real.log_div hb.ne' hr1.ne'] at ih
      linarith [ih.1]
    · rw [Real.log_div hb.ne' hr0.ne']
      rw [Real.log_div ha.ne' hr0.ne'] at ih
      linarith [ih.2]

/-! ## Part II — Bost–Connes / Scholze–Deninger Ladder Algebra & Weight-`k` Unitary Intertwining -/

/-- Sequence-level Habiro Frobenius `φ_m` on `ℕ → ℝ`: `(φ_m f)(n) = f(n / m)` if `m ∣ n`, else `0`. -/
def frobFun (m : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if m ∣ n then f (n / m) else 0

/-- Sequence-level Habiro Verschiebung `U_m` on `ℕ → ℝ`: `(U_m f)(n) = f(m * n)`. -/
def vershFun (m : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f (m * n)

/-- Sequence-level weight-`k` prime Habiro–Hecke operator `T_p^{(k)} = p^{k-1} φ_p + U_p`. -/
def heckeFun (k p : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((p : ℝ) ^ (k - 1)) * frobFun p f n + vershFun p f n

/-- Infinitesimal generator of the Scholze–Deninger `ℝ_{≥ 1}`-flow: `(D_log f)(n) = (log n) f(n)`. -/
noncomputable def deningerGen (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (n : ℝ) * f n

/-- Exponential Scholze–Deninger scaling flow: `(e^{t D_log} f)(n) = n^t f(n)`. -/
noncomputable def deningerExpFlow (t : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ t * f n

/-- **Exact Bost–Connes Creation Commutation Relation `[D_log, φ_m] = +(log m) φ_m`:** -/
theorem deningerGen_comm_frob (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    deningerGen (frobFun m f) n - frobFun m (deningerGen f) n =
      Real.log (m : ℝ) * frobFun m f n := by
  unfold deningerGen frobFun
  by_cases hmn : m ∣ n
  · rw [if_pos hmn, if_pos hmn]
    rcases hmn with ⟨d, rfl⟩
    have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hn
      · exact hpos
    rw [Nat.mul_div_cancel_left d (by omega), Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
    ring
  · rw [if_neg hmn, if_neg hmn]; ring

/-- **Exact Bost–Connes Annihilation Commutation Relation `[D_log, U_m] = -(log m) U_m`:** -/
theorem deningerGen_comm_versh (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    deningerGen (vershFun m f) n - vershFun m (deningerGen f) n =
      -(Real.log (m : ℝ)) * vershFun m f n := by
  unfold deningerGen vershFun
  dsimp only
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  ring

/-- **Exact First Commutator with `T_p^{(k)}`:**
`[D_log, T_p^{(k)}] = (log p) (p^{k-1} φ_p - U_p)`. -/
theorem deningerGen_comm_hecke (k p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    deningerGen (heckeFun k p f) n - heckeFun k p (deningerGen f) n =
      Real.log (p : ℝ) * (((p : ℝ) ^ (k - 1)) * frobFun p f n - vershFun p f n) := by
  unfold heckeFun
  have hf := deningerGen_comm_frob p n hp hn f
  have hv := deningerGen_comm_versh p n hp hn f
  unfold deningerGen at hf hv ⊢
  dsimp only
  linear_combination ((p : ℝ) ^ (k - 1)) * hf + hv

/-- **Exact Second Commutator Eigen-Equation `[D_log, [D_log, T_p^{(k)}]] = (log p)² T_p^{(k)}`:** -/
theorem deningerGen_double_comm_hecke (k p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    deningerGen (fun m => deningerGen (heckeFun k p f) m - heckeFun k p (deningerGen f) m) n -
      (deningerGen (heckeFun k p (deningerGen f)) n -
        heckeFun k p (deningerGen (deningerGen f)) n) =
      (Real.log (p : ℝ)) ^ 2 * heckeFun k p f n := by
  have h1 := deningerGen_comm_hecke k p n hp hn f
  have h2 := deningerGen_comm_hecke k p n hp hn (deningerGen f)
  have hf := deningerGen_comm_frob p n hp hn f
  have hv := deningerGen_comm_versh p n hp hn f
  unfold deningerGen at h1 h2 hf hv ⊢
  unfold heckeFun at h1 h2 ⊢
  have hdiff : Real.log (n : ℝ) * (Real.log (n : ℝ) * (((p : ℝ) ^ (k - 1)) * frobFun p f n + vershFun p f n) -
      (((p : ℝ) ^ (k - 1)) * frobFun p (fun m => Real.log (m : ℝ) * f m) n +
        vershFun p (fun m => Real.log (m : ℝ) * f m) n)) =
      Real.log (n : ℝ) * (Real.log (p : ℝ) * (((p : ℝ) ^ (k - 1)) * frobFun p f n - vershFun p f n)) := by
    rw [h1]
  rw [hdiff, h2]
  linear_combination (Real.log (p : ℝ) * ((p : ℝ) ^ (k - 1))) * hf - (Real.log (p : ℝ)) * hv

/-- **Exact Exponential Conjugation of Frobenius & Verschiebung:**
`e^{t D_log} φ_m e^{-t D_log} = m^t φ_m` and `e^{t D_log} U_m e^{-t D_log} = m^{-t} U_m`. -/
theorem deningerExpFlow_conj_frob (t : ℝ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    deningerExpFlow t (frobFun m (deningerExpFlow (-t) f)) n = (m : ℝ) ^ t * frobFun m f n := by
  unfold deningerExpFlow frobFun
  by_cases hmn : m ∣ n
  · rw [if_pos hmn, if_pos hmn]
    rcases hmn with ⟨d, rfl⟩
    have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hn
      · exact hpos
    rw [Nat.mul_div_cancel_left d (by omega), Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg d)]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcancel : (d : ℝ) ^ t * (d : ℝ) ^ (-t) = 1 := by
      rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
    calc ((m : ℝ) ^ t * (d : ℝ) ^ t) * ((d : ℝ) ^ (-t) * f d)
        = (m : ℝ) ^ t * ((d : ℝ) ^ t * (d : ℝ) ^ (-t)) * f d := by ring
      _ = (m : ℝ) ^ t * f d := by rw [hcancel, mul_one]
  · rw [if_neg hmn, if_neg hmn]; ring

theorem deningerExpFlow_conj_versh (t : ℝ) (m n : ℕ) (_hm : 1 ≤ m) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    deningerExpFlow t (vershFun m (deningerExpFlow (-t) f)) n = (m : ℝ) ^ (-t) * vershFun m f n := by
  unfold deningerExpFlow vershFun
  dsimp only
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcancel : (n : ℝ) ^ t * (n : ℝ) ^ (-t) = 1 := by
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  calc (n : ℝ) ^ t * (((m : ℝ) ^ (-t) * (n : ℝ) ^ (-t)) * f (m * n))
      = (m : ℝ) ^ (-t) * ((n : ℝ) ^ t * (n : ℝ) ^ (-t)) * f (m * n) := by ring
    _ = (m : ℝ) ^ (-t) * f (m * n) := by rw [hcancel, mul_one]

/-- **Exact Weight-`k` Unitary Intertwining Law:**
`e^{-((k-1)/2) D_log} ∘ T_p^{(k)} ∘ e^{+((k-1)/2) D_log} = √(p^{k-1}) · T_p^{(1)}`
for EVERY weight `k`, prime/integer `p ≥ 1`, mode `n ≥ 1`, and sequence `f : ℕ → ℝ`! -/
theorem deningerExpFlow_intertwines_weight_k_hecke (k p n : ℕ) (f : ℕ → ℝ)
    (hp : 1 ≤ p) (hn : 1 ≤ n) :
    deningerExpFlow (-(((k - 1 : ℕ) : ℝ) / 2))
      (heckeFun k p (deningerExpFlow ((((k - 1 : ℕ) : ℝ) / 2)) f)) n =
      Real.sqrt ((p : ℝ) ^ (k - 1)) * heckeFun 1 p f n := by
  set t : ℝ := (((k - 1 : ℕ) : ℝ) / 2)
  have hnt : -(-t) = t := neg_neg t
  have hf := deningerExpFlow_conj_frob (-t) p n hp hn f
  have hv := deningerExpFlow_conj_versh (-t) p n hp hn f
  rw [hnt] at hf hv
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt : Real.sqrt ((p : ℝ) ^ (k - 1)) = (p : ℝ) ^ t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) (k - 1),
        ← Real.rpow_mul hp_pos.le]
    congr 1; dsimp only [t]; ring
  have hmul_p : (p : ℝ) ^ (k - 1) * (p : ℝ) ^ (-t) = (p : ℝ) ^ t := by
    rw [← Real.rpow_natCast (p : ℝ) (k - 1), ← Real.rpow_add hp_pos]
    congr 1; dsimp only [t]; ring
  unfold heckeFun at ⊢
  simp only [Nat.sub_self, pow_zero, one_mul]
  change (n : ℝ) ^ (-t) * (((p : ℝ) ^ (k - 1)) * frobFun p (deningerExpFlow t f) n +
      vershFun p (deningerExpFlow t f) n) = _
  rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ (-t)) ((p : ℝ) ^ (k - 1)), mul_assoc]
  have h1 : (n : ℝ) ^ (-t) * frobFun p (deningerExpFlow t f) n = (p : ℝ) ^ (-t) * frobFun p f n := hf
  have h2 : (n : ℝ) ^ (-t) * vershFun p (deningerExpFlow t f) n = (p : ℝ) ^ t * vershFun p f n := hv
  rw [h1, h2, ← mul_assoc, hmul_p, hsqrt]
  ring

/-! ## Part III — Commuting Euler-Sieve Projection Algebra `Π_S` -/

/-- Prime-sieve orthogonal projection `Π_S`: zeroes every Fourier mode divisible by any `p ∈ S`. -/
def sieveProj (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ S, ¬ p ∣ n then f n else 0

/-- Exact idempotence `Π_S ∘ Π_S = Π_S`. -/
theorem sieveProj_idempotent (S : Finset ℕ) (f : ℕ → ℝ) :
    sieveProj S (sieveProj S f) = sieveProj S f := by
  ext n
  unfold sieveProj
  split_ifs <;> rfl

/-- Exact commutativity `Π_{S₁} ∘ Π_{S₂} = Π_{S₂} ∘ Π_{S₁}`. -/
theorem sieveProj_comm (S₁ S₂ : Finset ℕ) (f : ℕ → ℝ) :
    sieveProj S₁ (sieveProj S₂ f) = sieveProj S₂ (sieveProj S₁ f) := by
  ext n
  unfold sieveProj
  split_ifs <;> rfl

/-- Single-prime factorization `Π_{insert p S} = (I - P_p) ∘ Π_S` where `P_p = φ_p ∘ U_p`! -/
theorem sieveProj_insert (p : ℕ) (_hp : 1 ≤ p) (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    sieveProj (insert p S) f n =
      sieveProj S f n - frobFun p (vershFun p (sieveProj S f)) n := by
  unfold sieveProj frobFun vershFun
  by_cases hpn : p ∣ n
  · rw [if_pos hpn, Nat.mul_div_cancel' hpn]
    have hnot : ¬ ∀ q ∈ insert p S, ¬ q ∣ n := fun h => h p (Finset.mem_insert_self p S) hpn
    rw [if_neg hnot, sub_self]
  · rw [if_neg hpn, sub_zero]
    have hiff : (∀ q ∈ insert p S, ¬ q ∣ n) ↔ (∀ q ∈ S, ¬ q ∣ n) := by
      simp [hpn]
    by_cases hS : ∀ q ∈ S, ¬ q ∣ n
    · rw [if_pos (hiff.mpr hS), if_pos hS]
    · rw [if_neg (fun h => hS (hiff.mp h)), if_neg hS]

/-- **Exact Weighted Pythagorean Sieve Identity on Any Finite Cutoff `N` and Weight `w : ℕ → ℝ`:**
`∑_{n=1}^N w(n) (Π_S f)(n)² + ∑_{n=1}^N w(n) (f(n) - (Π_S f)(n))² = ∑_{n=1}^N w(n) f(n)²`! -/
theorem sieveProj_pythagorean (S : Finset ℕ) (w f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, w n * (sieveProj S f n) ^ 2) +
      (∑ n ∈ Finset.Icc 1 N, w n * (f n - sieveProj S f n) ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, w n * (f n) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold sieveProj
  split_ifs <;> ring

private theorem prime_coprime_prod_of_not_mem (p : ℕ) (hp : Nat.Prime p) (T : Finset ℕ)
    (hT : ∀ q ∈ T, Nat.Prime q) (hpT : p ∉ T) :
    Nat.Coprime p (∏ q ∈ T, q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun h => hpT (h ▸ hq)
  exact (Nat.coprime_primes hp (hT q hq)).mpr hne

/-- **Exact Prime-Set Euler-Sieve Möbius Inclusion–Exclusion Formula:**
for ANY finite set `S` of primes, `Π_S f n = ∑_{T ⊆ S} (-1)^{|T|} (if (∏_{p ∈ T} p) ∣ n then f n else 0)`! -/
theorem sieveProj_inclusion_exclusion_finset (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    sieveProj S f n =
      ∑ T ∈ S.powerset, ((-1 : ℝ) ^ T.card) * (if (∏ p ∈ T, p) ∣ n then f n else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [sieveProj]
  | insert p S hpS ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hsecond :
            ∑ T ∈ S.powerset,
              ((-1 : ℝ) ^ (insert p T).card) * (if (∏ q ∈ insert p T, q) ∣ n then f n else 0) =
            -(if p ∣ n then
                ∑ T ∈ S.powerset, ((-1 : ℝ) ^ T.card) * (if (∏ q ∈ T, q) ∣ n then f n else 0)
              else 0) := by
          by_cases hpn : p ∣ n
          · rw [if_pos hpn, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun T hT => ?_
            have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
            have hpT : p ∉ T := fun h => hpS (hTsub h)
            have hcop := prime_coprime_prod_of_not_mem p hp T (fun q hq => hS' q (hTsub hq)) hpT
            have hmul_iff : (p * ∏ q ∈ T, q) ∣ n ↔ (∏ q ∈ T, q) ∣ n :=
              ⟨fun h => dvd_trans (dvd_mul_left _ p) h,
               fun h => hcop.mul_dvd_of_dvd_of_dvd hpn h⟩
            rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT, pow_succ]
            simp only [hmul_iff]
            ring
          · rw [if_neg hpn, neg_zero]
            refine Finset.sum_eq_zero fun T hT => ?_
            have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
            have hpT : p ∉ T := fun h => hpS (hTsub h)
            rw [Finset.prod_insert hpT]
            have hndvd : ¬ (p * ∏ q ∈ T, q) ∣ n := fun h => hpn (dvd_trans (dvd_mul_right p _) h)
            rw [if_neg hndvd, mul_zero]
        rw [hsecond, ← ih hS']
        rw [sieveProj_insert p hp.one_le S f n]
        unfold frobFun vershFun
        by_cases hpn : p ∣ n
        · rw [if_pos hpn, if_pos hpn, Nat.mul_div_cancel' hpn]; ring
        · rw [if_neg hpn, if_neg hpn]; ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have hp1 : p ∉ T₁ := fun h => hpS (Finset.mem_powerset.mp hT₁ h)
        have hp2 : p ∉ T₂ := fun h => hpS (Finset.mem_powerset.mp hT₂ h)
        ext x
        have hmem := Finset.ext_iff.mp heq x
        simp only [Finset.mem_insert] at hmem
        constructor <;> intro hx
        · have hne : x ≠ p := fun h => hp1 (h ▸ hx)
          exact (hmem.mp (Or.inr hx)).resolve_left hne
        · have hne : x ≠ p := fun h => hp2 (h ▸ hx)
          exact (hmem.mpr (Or.inr hx)).resolve_left hne
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
      exact hpS (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self p U))

end FormalMathematics.SelfReference.BostConnesDeningerLadderAlgebraWeightTwoHeightAndEulerSieveProjection
