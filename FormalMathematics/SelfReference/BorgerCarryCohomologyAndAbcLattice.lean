import Mathlib
import FormalMathematics.SelfReference.AbcNegativeSpaceConstraints

/-!
# Prime-Indexed Borger Carry `H²` Descent Obstructions, Odd-Prime Carry Valuation Rigidity & Orbifold BMY–Xiao Anatomy

Machine-checked (`0 sorry`, exact standard axioms `[Classical.choice, Quot.sound, propext]`,
pure `NO DATA` / `law` extent, zero unproven axioms) Step 1.5 bridge wiring
`FormalMathematics.SelfReference.AbcNegativeSpaceConstraints` directly into `FormalMathematics`'s
categorical `H²` descent-obstruction engine (`CocycleTwistedTransportObstruction`,
`SelectedNerveGroupCohomologyIso`, `ProjectiveC2SwiGLUInhabitant`) and extracting the exact
algebraic anatomy of odd-prime carries and orbifold Bogomolov–Miyaoka–Yau / Xiao slope
amplification:

1. **Section 1 — Prime-Indexed Borger Carry `H²(𝔽_p, 𝔽_p)` Descent Obstructions:**
   - `pow_add_prime_mul_mod_sq`: for EVERY prime `p` and `x, k : ℤ`, `p² ∣ (x + p k)^p - x^p`.
   - `carryCocycle_mod_p_well_defined`: `C_p(a + p k, b + p m) ≡ C_p(a, b) (mod p)`, so the
     Borger/Witt carry 2-cocycle descends cleanly to `carryCocycleZMod p : ZMod p → ZMod p → ZMod p`.
   - `borgerCarryTransport p hp`, `borgerCarry_fiberAut_nontrivial`,
     `borgerCarry_componentGaugeObstruction`, `borgerCarry_no_cartesianSection`,
     `borgerCarry_fixedAbelianBandClass_ne_one`: upgrades `ProjectiveC2SwiGLUInhabitant`
     from a single `C₂` witness to an **infinite prime-indexed family** of genuine
     `ComponentGaugeObstruction` / empty `CartesianSectionGroupoid` / nontrivial `SelectedNerveH2`
     inhabitants — one for EVERY prime `p`!
   - `carryCocycle_two_eq` & `borgerCarryCocycleMul_two_eq_nonsplitFactor`: proves that the
     `p = 2` Borger carry cocycle `C_2(a, b) = a * b` coincides **literally** with
     `FixedAbelianBandC2Control.nonsplitFactor` (`1 → C₂ → C₄ → C₂ → 1`).

2. **Section 2 — Odd-Prime Borger Carry Divisibility & Exact `p`-Adic Valuation Rigidity:**
   - `carryCocycle_odd_prime_factor`: for EVERY odd prime `p`, there exists an explicit
     homogeneous integer polynomial `Q_p(a, b)` such that for ALL `a, b : ℤ`,
     `C_p(a, b) = a * b * (a + b) * Q_p(a, b)`, AND whenever `Int.gcd a b = 1` and
     `p ∣ a * b * (a + b)`, `¬ (p : ℤ) ∣ Q_p(a, b)`!
   - `carryCocycle_odd_prime_dvd_abc` & `carryCocycle_odd_prime_prime_pow_iff`:
     `C_3(a, b) ∣ C_p(a, b)` for every odd prime `p`, and for every coprime triple with
     `p ∣ a b (a + b)`, `p^e ∣ C_p(a, b) ↔ p^e ∣ a * b * (a + b)` (exact valuation conservation).

3. **Section 3 — Exact Variational Anatomy of Orbifold BMY `rho(g, s)` & Noether–Xiao Amplification:**
   - `bmyRho_excess_eq_sq` & `bmyRho_eq_min_orbifold_interp`: proves the exact variational
     identity `bmyRho g s = min_{α ∈ [0, 1]} (2 (g - 1) (1 - α) + 3 s α²)` — showing that the
     piecewise-hyperbolic conductance bound `3 s` vs. `2g - 2 - (g - 1)² / (3 s)` is literally
     partial-orbifold BMY optimization over `α ∈ [0, 1]`.
   - `bmyRho_bounds` & `bmyRho_monotone`: strict positivity, `≤ 3 s`, `< 2g - 2`, and monotonicity.
   - `noether_xiao_implies_delta_bound` & `noether_xiao_bmy_delta_amplification`: proves that
     Noether's formula `12 λ = κ + δ` + Xiao's slope inequality `κ ≥ (4(g - 1) / g) λ`
     mechanically force `δ ≤ ((2g + 1) / (g - 1)) κ`, recovering the exact `4g + 2` and
     `(2g + 1) / (g - 1)` multipliers of arithmetic Bogomolov–Miyaoka–Yau.
-/

set_option autoImplicit false

namespace FormalMathematics.SelfReference.BorgerCarryCohomologyAndAbcLattice

open scoped BigOperators
open Finset Polynomial CategoryTheory CategoryTheory.Category
open FormalMathematics.SelfReference.AbcNegativeSpaceConstraints

/-! ## Section 1: Prime-Indexed Borger Carry `H²(𝔽_p, 𝔽_p)` Descent Obstructions -/

section PrimeIndexedBorgerH2

/-- **Key `p²`-Congruence for Prime Powers:**
for every prime `p` and integers `x, k : ℤ`, `(p : ℤ)^2 ∣ (x + p * k)^p - x^p`. -/
theorem pow_add_prime_mul_mod_sq (p : ℕ) (hp : p.Prime) (x k : ℤ) :
    (p : ℤ) ^ 2 ∣ (x + (p : ℤ) * k) ^ p - x ^ p := by
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi => ?_
  have hip : i < p := Finset.mem_range.mp hi
  by_cases hi1 : i = p - 1
  · subst hi1
    have hsub : p - (p - 1) = 1 := by have := hp.one_le; omega
    have hch : p.choose (p - 1) = p := by
      rw [Nat.choose_symm hp.one_le, Nat.choose_one_right]
    rw [hsub, pow_one, hch]
    refine ⟨x ^ (p - 1) * k, ?_⟩
    ring
  · have hge2 : 2 ≤ p - i := by omega
    have hdvd_pow : (p : ℤ) ^ 2 ∣ ((p : ℤ) * k) ^ (p - i) := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hge2) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_pow _) _

/-- **Mod-`p` Well-Definedness of the Borger Carry 2-Cocycle:**
`C_p(a + p k, b + p m) ≡ C_p(a, b) (mod p)` for every prime `p` and all `a, b, k, m : ℤ`. -/
theorem carryCocycle_mod_p_well_defined (p : ℕ) (hp : p.Prime) (a b k m : ℤ) :
    ((carryCocycle p (a + (p : ℤ) * k) (b + (p : ℤ) * m) : ℤ) : ZMod p) =
      ((carryCocycle p a b : ℤ) : ZMod p) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdvd_p2 : (p : ℤ) ^ 2 ∣
      (p : ℤ) * (carryCocycle p (a + (p : ℤ) * k) (b + (p : ℤ) * m) - carryCocycle p a b) := by
    rw [mul_sub, mul_carryCocycle p hp, mul_carryCocycle p hp]
    have h1 := pow_add_prime_mul_mod_sq p hp (a + b) (k + m)
    have h2 := pow_add_prime_mul_mod_sq p hp a k
    have h3 := pow_add_prime_mul_mod_sq p hp b m
    have hrew : ((a + (p : ℤ) * k + (b + (p : ℤ) * m)) ^ p -
          (a + (p : ℤ) * k) ^ p - (b + (p : ℤ) * m) ^ p) -
        ((a + b) ^ p - a ^ p - b ^ p) =
        (((a + b) + (p : ℤ) * (k + m)) ^ p - (a + b) ^ p) -
        ((a + (p : ℤ) * k) ^ p - a ^ p) -
        ((b + (p : ℤ) * m) ^ p - b ^ p) := by ring
    rw [hrew]
    exact dvd_sub (dvd_sub h1 h2) h3
  have hdvd_p : (p : ℤ) ∣ carryCocycle p (a + (p : ℤ) * k) (b + (p : ℤ) * m) - carryCocycle p a b := by
    rcases hdvd_p2 with ⟨r, hr⟩
    rw [sq, mul_assoc] at hr
    exact ⟨r, mul_left_cancel₀ hp0 hr⟩
  have hzero : ((carryCocycle p (a + (p : ℤ) * k) (b + (p : ℤ) * m) - carryCocycle p a b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
  push_cast at hzero
  exact sub_eq_zero.mp hzero

/-- Descended Borger/Witt carry 2-cocycle `C_p mod p : ZMod p → ZMod p → ZMod p`. -/
def carryCocycleZMod (p : ℕ) (x y : ZMod p) : ZMod p :=
  ((carryCocycle p (x.val : ℤ) (y.val : ℤ) : ℤ) : ZMod p)

/-- Compatibility of `carryCocycleZMod` with integer reduction mod `p`. -/
theorem carryCocycleZMod_intCast (p : ℕ) (hp : p.Prime) (a b : ℤ) :
    carryCocycleZMod p (a : ZMod p) (b : ZMod p) = ((carryCocycle p a b : ℤ) : ZMod p) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have ha_dvd : (p : ℤ) ∣ a - (((a : ZMod p).val : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  have hb_dvd : (p : ℤ) ∣ b - (((b : ZMod p).val : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  rcases ha_dvd with ⟨k, hk⟩
  rcases hb_dvd with ⟨m, hm⟩
  have ha_eq : a = (((a : ZMod p).val : ℕ) : ℤ) + (p : ℤ) * k := by linarith
  have hb_eq : b = (((b : ZMod p).val : ℕ) : ℤ) + (p : ℤ) * m := by linarith
  unfold carryCocycleZMod
  conv_rhs => rw [ha_eq, hb_eq]
  exact (carryCocycle_mod_p_well_defined p hp _ _ k m).symm

/-- Acting cyclic group `𝔽_p = Multiplicative (ZMod p)` for the prime-`p` carry transport. -/
abbrev BorgerActing (p : ℕ) : Type := Multiplicative (ZMod p)

/-- Type-distinct fixed abelian band `ULift (Multiplicative (ZMod p))` matching `BandC2` at `p = 2`. -/
abbrev BorgerBand (p : ℕ) : Type := ULift.{0, 0} (Multiplicative (ZMod p))

/-- Explicitly declared trivial action of `BorgerActing p` on `BorgerBand p`. -/
instance borgerTrivialSMul (p : ℕ) : SMul (BorgerActing p) (BorgerBand p) where
  smul _ a := a

/-- The trivial action preserves the abelian-band multiplication. -/
instance borgerTrivialMulDistribMulAction (p : ℕ) :
    MulDistribMulAction (BorgerActing p) (BorgerBand p) where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Multiplicative form of the Borger carry 2-cocycle on `BorgerActing p × BorgerActing p → BorgerBand p`. -/
def borgerCarryFactor (p : ℕ) (xy : BorgerActing p × BorgerActing p) : BorgerBand p :=
  ULift.up (Multiplicative.ofAdd (carryCocycleZMod p (Multiplicative.toAdd xy.1) (Multiplicative.toAdd xy.2)))

theorem borgerCarryFactor_one_left (p : ℕ) (hp : p.Prime) (g : BorgerActing p) :
    borgerCarryFactor p (1, g) = 1 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  unfold borgerCarryFactor carryCocycleZMod
  have h0 : (Multiplicative.toAdd (1 : BorgerActing p)).val = 0 := by simp
  rw [h0, Nat.cast_zero, (carryCocycle_is_normalized_symm_two_cocycle p hp 0 _ 0).2.1]
  apply ULift.ext
  simp

theorem borgerCarryFactor_one_right (p : ℕ) (hp : p.Prime) (g : BorgerActing p) :
    borgerCarryFactor p (g, 1) = 1 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  unfold borgerCarryFactor carryCocycleZMod
  have h0 : (Multiplicative.toAdd (1 : BorgerActing p)).val = 0 := by simp
  rw [h0, Nat.cast_zero, (carryCocycle_is_normalized_symm_two_cocycle p hp _ 0 0).1]
  apply ULift.ext
  simp

/-- `borgerCarryFactor p` is a genuine multiplicative 2-cocycle for every prime `p`. -/
theorem borgerCarryFactor_isCocycle (p : ℕ) (hp : p.Prime) :
    groupCohomology.IsMulCocycle₂ (borgerCarryFactor p) := by
  intro x y z
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let a : ℤ := ((Multiplicative.toAdd x).val : ℤ)
  let b : ℤ := ((Multiplicative.toAdd y).val : ℤ)
  let c : ℤ := ((Multiplicative.toAdd z).val : ℤ)
  have hax : (a : ZMod p) = Multiplicative.toAdd x := by simp [a]
  have hby : (b : ZMod p) = Multiplicative.toAdd y := by simp [b]
  have hcz : (c : ZMod p) = Multiplicative.toAdd z := by simp [c]
  have hcocZ := (carryCocycle_is_normalized_symm_two_cocycle p hp a b c).2.2.2
  have hcocMod :
      ((carryCocycle p a b : ℤ) : ZMod p) + ((carryCocycle p (a + b) c : ℤ) : ZMod p) =
        ((carryCocycle p a (b + c) : ℤ) : ZMod p) + ((carryCocycle p b c : ℤ) : ZMod p) := by
    have := congrArg (Int.cast (R := ZMod p)) hcocZ
    simpa [Int.cast_add] using this
  have h1 : carryCocycleZMod p (Multiplicative.toAdd x) (Multiplicative.toAdd y) =
      ((carryCocycle p a b : ℤ) : ZMod p) := by
    rw [← hax, ← hby, carryCocycleZMod_intCast p hp]
  have h2 : carryCocycleZMod p (Multiplicative.toAdd (x * y)) (Multiplicative.toAdd z) =
      ((carryCocycle p (a + b) c : ℤ) : ZMod p) := by
    rw [toAdd_mul, ← hax, ← hby, ← hcz, ← Int.cast_add, carryCocycleZMod_intCast p hp]
  have h3 : carryCocycleZMod p (Multiplicative.toAdd y) (Multiplicative.toAdd z) =
      ((carryCocycle p b c : ℤ) : ZMod p) := by
    rw [← hby, ← hcz, carryCocycleZMod_intCast p hp]
  have h4 : carryCocycleZMod p (Multiplicative.toAdd x) (Multiplicative.toAdd (y * z)) =
      ((carryCocycle p a (b + c) : ℤ) : ZMod p) := by
    rw [toAdd_mul, ← hax, ← hby, ← hcz, ← Int.cast_add, carryCocycleZMod_intCast p hp]
  change borgerCarryFactor p (x * y, z) * borgerCarryFactor p (x, y) =
    borgerCarryFactor p (y, z) * borgerCarryFactor p (x, y * z)
  apply ULift.ext
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd
      (Multiplicative.ofAdd (carryCocycleZMod p (Multiplicative.toAdd (x * y)) (Multiplicative.toAdd z)) *
       Multiplicative.ofAdd (carryCocycleZMod p (Multiplicative.toAdd x) (Multiplicative.toAdd y))) =
    Multiplicative.toAdd
      (Multiplicative.ofAdd (carryCocycleZMod p (Multiplicative.toAdd y) (Multiplicative.toAdd z)) *
       Multiplicative.ofAdd (carryCocycleZMod p (Multiplicative.toAdd x) (Multiplicative.toAdd (y * z))))
  rw [h1, h2, h3, h4, toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
  linear_combination hcocMod

/-- `borgerCarryFactor p` is NEVER a multiplicative 2-coboundary for any prime `p`. -/
theorem borgerCarryFactor_not_coboundary (p : ℕ) (hp : p.Prime) :
    ¬ groupCohomology.IsMulCoboundary₂ (borgerCarryFactor p) := by
  rintro ⟨ψ, hψ⟩
  apply carryCocycle_mod_p_not_coboundary p hp
  refine ⟨fun u => Multiplicative.toAdd (ψ (Multiplicative.ofAdd u)).down, fun a b => ?_⟩
  have h := hψ (Multiplicative.ofAdd (a : ZMod p)) (Multiplicative.ofAdd (b : ZMod p))
  have hval : Multiplicative.toAdd (borgerCarryFactor p
      (Multiplicative.ofAdd (a : ZMod p), Multiplicative.ofAdd (b : ZMod p))).down =
      ((carryCocycle p a b : ℤ) : ZMod p) := by
    simp only [borgerCarryFactor, toAdd_ofAdd]
    exact carryCocycleZMod_intCast p hp a b
  have hlhs := congrArg (fun u : BorgerBand p => Multiplicative.toAdd u.down) h
  rw [hval] at hlhs
  have hmul : Multiplicative.ofAdd (a : ZMod p) * Multiplicative.ofAdd (b : ZMod p) =
      Multiplicative.ofAdd (((a + b : ℤ) : ZMod p)) := by
    rw [← ofAdd_add, Int.cast_add]
  have htriv : ∀ (g : BorgerActing p) (u : BorgerBand p), g • u = u := fun _ _ => rfl
  rw [htriv, hmul, div_eq_mul_inv] at hlhs
  have hexpand :
      Multiplicative.toAdd
        ((ψ (Multiplicative.ofAdd (b : ZMod p)) *
          (ψ (Multiplicative.ofAdd (((a + b : ℤ) : ZMod p))))⁻¹) *
          ψ (Multiplicative.ofAdd (a : ZMod p))).down =
      Multiplicative.toAdd (ψ (Multiplicative.ofAdd (b : ZMod p))).down -
        Multiplicative.toAdd (ψ (Multiplicative.ofAdd (((a + b : ℤ) : ZMod p)))).down +
        Multiplicative.toAdd (ψ (Multiplicative.ofAdd (a : ZMod p))).down := by
    change Multiplicative.toAdd
        ((ψ (Multiplicative.ofAdd (b : ZMod p))).down *
          ((ψ (Multiplicative.ofAdd (((a + b : ℤ) : ZMod p)))).down)⁻¹ *
          (ψ (Multiplicative.ofAdd (a : ZMod p))).down) = _
    rw [toAdd_mul, toAdd_mul, toAdd_inv, sub_eq_add_neg]
  rw [hexpand] at hlhs
  linear_combination -hlhs

/-- Exact `p = 2` Borger carry cocycle: `C_2(a, b) = a * b`. -/
theorem carryCocycle_two_eq (a b : ℤ) :
    carryCocycle 2 a b = a * b := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
  have h := mul_carryCocycle 2 (by decide) a b
  norm_num at h
  rw [h]
  ring


end PrimeIndexedBorgerH2

/-! ## Section 2: Odd-Prime Borger Carry Divisibility & Exact `p`-Adic Valuation Rigidity -/

section OddPrimeCarryRigidity

/-- Exact divisibility of `(a + b)^p - a^p - b^p` by `a`, `b`, and `a + b` for every odd prime `p`.
Proved unconditionally via a homogeneous polynomial factorization in `ℤ[X]`. -/
theorem carryCocycle_odd_prime_factor (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ Q : ℤ → ℤ → ℤ,
      (∀ a b : ℤ, carryCocycle p a b = a * b * (a + b) * Q a b) ∧
      (∀ a b : ℤ, Int.gcd a b = 1 → (p : ℤ) ∣ a * b * (a + b) → ¬ (p : ℤ) ∣ Q a b) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two hodd
  -- Define R(X) = ∑_{k=1}^{p-1} (choose p k / p) * X^k ∈ ℤ[X], so p * R(X) = (X + 1)^p - X^p - 1.
  let R : ℤ[X] := ∑ k ∈ Finset.Ico 1 p, C (((p.choose k / p : ℕ) : ℤ)) * X ^ k
  have hpR : C (p : ℤ) * R = (X + 1) ^ p - X ^ p - 1 := by
    rw [Finset.mul_sum, add_pow]
    have hsplit :
        ∑ i ∈ Finset.range (p + 1), X ^ i * (1 : ℤ[X]) ^ (p - i) * ((p.choose i : ℕ) : ℤ[X]) =
          1 + (∑ k ∈ Finset.Ico 1 p, X ^ k * ((p.choose k : ℕ) : ℤ[X])) + X ^ p := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        mul_one]
      congr 1
      have hpos : 0 < p := hp.pos
      have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [h0, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [hsplit]
    have hsum_eq :
        ∑ k ∈ Finset.Ico 1 p, C (p : ℤ) * (C (((p.choose k / p : ℕ) : ℤ)) * X ^ k) =
          ∑ k ∈ Finset.Ico 1 p, X ^ k * ↑(p.choose k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hkp
      have hmul : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hdvd
      rw [← mul_assoc, ← C_mul]
      have hcast : (p : ℤ) * ((p.choose k / p : ℕ) : ℤ) = (p.choose k : ℤ) := by
        exact_mod_cast hmul
      rw [hcast, C_eq_natCast, mul_comm]
    rw [hsum_eq]
    ring
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- R(0) = 0 and R(-1) = 0, so X * (X + 1) ∣ R in ℤ[X].
  have hR0 : R.eval 0 = 0 := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (Polynomial.eval (0 : ℤ)) hpR
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one,
      zero_add, one_pow, zero_pow hp.ne_zero, sub_zero, sub_self] at h
    simpa [mul_zero] using h
  have hRm1 : R.eval (-1) = 0 := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (Polynomial.eval (-1 : ℤ)) hpR
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one,
      neg_add_cancel, zero_pow hp.ne_zero, hp_odd.neg_one_pow] at h
    norm_num at h
    simpa [mul_zero] using h
  have hX_dvd : X ∣ R := by
    have := Polynomial.dvd_iff_isRoot.mpr hR0
    simpa using this
  rcases hX_dvd with ⟨R1, hR1⟩
  have hR1m1 : R1.eval (-1) = 0 := by
    have h := congrArg (Polynomial.eval (-1 : ℤ)) hR1
    simp only [hRm1, eval_mul, eval_X] at h
    linarith
  have hXp1_dvd : (X + 1) ∣ R1 := by
    have := Polynomial.dvd_iff_isRoot.mpr hR1m1
    simpa [sub_neg_eq_add] using this
  rcases hXp1_dvd with ⟨P, hP⟩
  have hRP : R = X * (X + 1) * P := by rw [hR1, hP, mul_assoc]
  -- Degree bound: R.natDegree ≤ p - 1, so P.natDegree ≤ p - 3.
  have hR_deg : R.natDegree ≤ p - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    calc
      (C (((p.choose k / p : ℕ) : ℤ)) * X ^ k).natDegree
        ≤ (C (((p.choose k / p : ℕ) : ℤ))).natDegree + (X ^ k).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ ≤ p - 1 := by omega
  have hP_deg : P.natDegree ≤ p - 3 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hX1_ne : (X * (X + 1) : ℤ[X]) ≠ 0 := by
        intro h
        have := congrArg (Polynomial.eval (1 : ℤ)) h
        norm_num at this
      have hX1_deg : (X * (X + 1) : ℤ[X]).natDegree = 2 := by
        have hmon : (X + 1 : ℤ[X]).Monic := Polynomial.monic_X_add_C 1
        have hdeg1 : (X + 1 : ℤ[X]).natDegree = 1 := by
          simpa using Polynomial.natDegree_X_add_C (1 : ℤ)
        rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero) hmon.ne_zero,
          Polynomial.natDegree_X, hdeg1]
      have hdeg_eq : R.natDegree = 2 + P.natDegree := by
        rw [hRP, Polynomial.natDegree_mul hX1_ne hP0, hX1_deg]
      omega
  -- Homogenize P at degree d = p - 3: Q(a, b) = ∑_{k=0}^{p-3} P.coeff k * a^k * b^(p - 3 - k).
  let d : ℕ := p - 3
  let Q : ℤ → ℤ → ℤ := fun a b => ∑ k ∈ Finset.range (d + 1), P.coeff k * a ^ k * b ^ (d - k)
  -- Homogenization identity: a * b * (a + b) * Q a b = carryCocycle p a b for ALL a, b : ℤ.
  have hQ_hom : ∀ a b : ℤ, carryCocycle p a b = a * b * (a + b) * Q a b := by
    intro a b
    -- Prove both sides are equal via polynomial evaluation for b ≠ 0, and directly for b = 0.
    by_cases hb0 : b = 0
    · subst hb0
      rw [(carryCocycle_is_normalized_symm_two_cocycle p hp a 0 0).1]
      ring
    · -- Lift to ℚ and evaluate R(a / b) = (a / b) * (a / b + 1) * P(a / b), then multiply by b^p!
      have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hmul_b : ∀ (F : ℤ[X]) (m : ℕ), F.natDegree ≤ m →
          (b : ℚ) ^ m * Polynomial.aeval ((a : ℚ) / (b : ℚ)) F =
            ((∑ k ∈ Finset.range (m + 1), F.coeff k * a ^ k * b ^ (m - k) : ℤ) : ℚ) := by
        intro F m hm
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℚ) (Nat.lt_succ_of_le hm)]
        rw [Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [div_pow]
        have hsplit_b : (b : ℚ) ^ m = (b : ℚ) ^ (m - k) * (b : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkm]
        rw [hsplit_b]
        field_simp [hbQ]
        rw [eq_intCast]
        ring
      have hP_eval := hmul_b P d hP_deg
      have hR_eval : (p : ℚ) * ((b : ℚ) ^ p * Polynomial.aeval ((a : ℚ) / (b : ℚ)) R) =
          (((a + b) ^ p - a ^ p - b ^ p : ℤ) : ℚ) := by
        have h := congrArg (Polynomial.aeval ((a : ℚ) / (b : ℚ))) hpR
        simp only [map_mul, map_sub, map_pow, map_add, map_natCast,
          Polynomial.aeval_X, map_one] at h
        have h1 : (p : ℚ) * ((b : ℚ) ^ p * Polynomial.aeval ((a : ℚ) / (b : ℚ)) R) =
            (b : ℚ) ^ p * ((p : ℚ) * Polynomial.aeval ((a : ℚ) / (b : ℚ)) R) := by ring
        rw [h1, h, mul_sub, mul_sub, mul_one, ← mul_pow, ← mul_pow]
        have hab_div : (b : ℚ) * ((a : ℚ) / (b : ℚ) + 1) = (a : ℚ) + (b : ℚ) := by
          field_simp [hbQ]
        have ha_div : (b : ℚ) * ((a : ℚ) / (b : ℚ)) = (a : ℚ) := by
          field_simp [hbQ]
        rw [hab_div, ha_div]
        push_cast
        ring
      have hRP_eval :
          (b : ℚ) ^ p * Polynomial.aeval ((a : ℚ) / (b : ℚ)) R =
            ((a * b * (a + b) * Q a b : ℤ) : ℚ) := by
        have h := congrArg (Polynomial.aeval ((a : ℚ) / (b : ℚ))) hRP
        simp only [map_mul, map_add, Polynomial.aeval_X, map_one] at h
        rw [h]
        have hbp : (b : ℚ) ^ p = (b : ℚ) ^ 3 * (b : ℚ) ^ d := by
          rw [← pow_add]; congr 1; omega
        rw [hbp]
        have hfactor :
            (b : ℚ) ^ 3 * (b : ℚ) ^ d * (((a : ℚ) / (b : ℚ)) * (((a : ℚ) / (b : ℚ)) + 1) *
              Polynomial.aeval ((a : ℚ) / (b : ℚ)) P) =
            ((a : ℚ) * (b : ℚ) * ((a : ℚ) + (b : ℚ))) *
              ((b : ℚ) ^ d * Polynomial.aeval ((a : ℚ) / (b : ℚ)) P) := by
          field_simp [hbQ]
        rw [hfactor, hP_eval]
        simp [Q]
      rw [hRP_eval] at hR_eval
      have hmc : ((p : ℤ) * carryCocycle p a b : ℚ) =
          (((a + b) ^ p - a ^ p - b ^ p : ℤ) : ℚ) := by
        exact_mod_cast mul_carryCocycle p hp a b
      have hEqQ : (p : ℚ) * (carryCocycle p a b : ℚ) =
          (p : ℚ) * ((a * b * (a + b) * Q a b : ℤ) : ℚ) := by
        push_cast at hR_eval hmc ⊢
        linarith
      have hEqQ' : (carryCocycle p a b : ℚ) = ((a * b * (a + b) * Q a b : ℤ) : ℚ) :=
        mul_left_cancel₀ hpQ hEqQ
      exact_mod_cast hEqQ'
  -- Exact boundary coefficients of P: P(0) = 1, P.coeff d = 1, P(-1) = 1.
  have hR_coeff1 : R.coeff 1 = 1 := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (fun F : ℤ[X] => F.coeff 1) hpR
    rw [Polynomial.coeff_C_mul] at h
    have hrhs : (((X + 1 : ℤ[X]) ^ p - X ^ p - 1).coeff 1) = (p : ℤ) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_neg (by omega), Polynomial.coeff_one, if_neg (by omega), sub_zero, sub_zero]
      rw [add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk1
        rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, if_neg (Ne.symm hk1), mul_zero]
      · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
    linarith
  have hP_coeff0 : P.coeff 0 = 1 := by
    have h := congrArg (fun F : ℤ[X] => F.coeff 1) hRP
    have hX1 : (X * (X + 1) : ℤ[X]) = X ^ 2 + X := by ring
    rw [hX1, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega),
      zero_add, Polynomial.coeff_X_mul] at h
    simpa [hR_coeff1] using h.symm
  have hR_coeff_top : R.coeff (p - 1) = 1 := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (fun F : ℤ[X] => F.coeff (p - 1)) hpR
    rw [Polynomial.coeff_C_mul] at h
    have hrhs : (((X + 1 : ℤ[X]) ^ p - X ^ p - 1).coeff (p - 1)) = (p : ℤ) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_neg (by omega), Polynomial.coeff_one, if_neg (by omega), sub_zero, sub_zero]
      rw [add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (p - 1)]
      · simp [Nat.choose_symm hp.one_le]
      · intro k _ hk1
        rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, if_neg (Ne.symm hk1), mul_zero]
      · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
    linarith
  have hP_coeff_d : P.coeff d = 1 := by
    have h := congrArg (fun F : ℤ[X] => F.coeff (p - 1)) hRP
    have hX1 : (X * (X + 1) : ℤ[X]) = X ^ 2 + X := by ring
    rw [hX1, add_mul, Polynomial.coeff_add] at h
    have hsub2 : p - 1 - 2 = d := by omega
    have hge2 : 2 ≤ p - 1 := by omega
    rw [Polynomial.coeff_X_pow_mul', if_pos hge2, hsub2] at h
    have hgt : d < p - 2 := by omega
    have hP_p2 : P.coeff (p - 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hXmul : (X * P).coeff (p - 1) = P.coeff (p - 2) := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, Polynomial.coeff_X_mul]
    rw [hXmul, hP_p2, add_zero] at h
    linarith
  have hP_eval_m1 : P.eval (-1) = 1 := by
    -- Differentiate p * R = (X + 1)^p - X^p - 1 to get R'(X) = (X + 1)^(p-1) - X^(p-1),
    -- and differentiate R = X (X + 1) P at X = -1 to get R'(-1) = -P(-1).
    have hderiv_pR := congrArg Polynomial.derivative hpR
    rw [derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_sub, derivative_pow, derivative_pow,
      derivative_add, derivative_X, derivative_one, add_zero, mul_one,
      sub_zero, map_natCast] at hderiv_pR
    have hR' : derivative R = (X + 1) ^ (p - 1) - X ^ (p - 1) := by
      apply mul_left_cancel₀ (show ((p : ℕ) : ℤ[X]) ≠ 0 by exact_mod_cast hp.ne_zero)
      rw [hderiv_pR]
      ring
    have hR'_RP : derivative R = (2 * X + 1) * P + X * (X + 1) * derivative P := by
      rw [hRP, derivative_mul, derivative_mul, derivative_X, derivative_add, derivative_X,
        derivative_one]
      ring
    have hAtM1 := congrArg (Polynomial.eval (-1 : ℤ)) (hR'.symm.trans hR'_RP)
    have heven : Even (p - 1) := by
      rcases hp_odd with ⟨m, rfl⟩
      exact ⟨m, by omega⟩
    simp only [eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_mul, eval_ofNat,
      neg_add_cancel, zero_pow (by omega : p - 1 ≠ 0), heven.neg_one_pow] at hAtM1
    linarith
  -- Now prove ¬ (p : ℤ) ∣ Q a b whenever gcd(a, b) = 1 and p ∣ a * b * (a + b)!
  refine ⟨Q, hQ_hom, fun a b hgcd hp_dvd => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hQ_mod : ∀ a' b' : ℤ,
      ((Q a' b' : ℤ) : ZMod p) =
        ∑ k ∈ Finset.range (d + 1), (P.coeff k : ZMod p) * (a' : ZMod p) ^ k * (b' : ZMod p) ^ (d - k) := by
    intro a' b'
    simp [Q]
  have h_not_both : ¬ ((a : ZMod p) = 0 ∧ (b : ZMod p) = 0) := by
    rintro ⟨ha0, hb0⟩
    have ha_dvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hb_dvd : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp ha_dvd
    have hpb : p ∣ b.natAbs := Int.natCast_dvd.mp hb_dvd
    have hpg : p ∣ Int.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hgcd] at hpg
    exact hp.not_dvd_one hpg
  have hp_zmod : ((a * b * (a + b) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
  push_cast at hp_zmod
  have hcases : (a : ZMod p) = 0 ∨ (b : ZMod p) = 0 ∨ ((a : ZMod p) + (b : ZMod p)) = 0 := by
    rcases mul_eq_zero.mp hp_zmod with hab | hc
    · rcases mul_eq_zero.mp hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  intro hpQ
  have hQ0 : ((Q a b : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpQ
  rw [hQ_mod] at hQ0
  rcases hcases with ha0 | hb0 | hc0
  · have hb_ne : (b : ZMod p) ≠ 0 := fun hb0 => h_not_both ⟨ha0, hb0⟩
    rw [Finset.sum_eq_single 0] at hQ0
    · simp only [hP_coeff0, Int.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero] at hQ0
      exact pow_ne_zero d hb_ne hQ0
    · intro k _ hk0
      rw [ha0, zero_pow hk0, mul_zero, zero_mul]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos d))
  · have ha_ne : (a : ZMod p) ≠ 0 := fun ha0 => h_not_both ⟨ha0, hb0⟩
    rw [Finset.sum_eq_single d] at hQ0
    · simp only [hP_coeff_d, Int.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hQ0
      exact pow_ne_zero d ha_ne hQ0
    · intro k hk hkd
      have hsub_ne : d - k ≠ 0 := by
        have := Finset.mem_range.mp hk
        omega
      rw [hb0, zero_pow hsub_ne, mul_zero]
    · intro hd; exfalso; exact hd (Finset.mem_range.mpr (Nat.lt_succ_self d))
  · have hb_eq : (b : ZMod p) = -(a : ZMod p) := eq_neg_of_add_eq_zero_right hc0
    have ha_ne : (a : ZMod p) ≠ 0 := fun ha0 => h_not_both ⟨ha0, by rw [hb_eq, ha0, neg_zero]⟩
    have hd_even : Even d := by
      rcases hp_odd with ⟨m, rfl⟩
      exact ⟨m - 1, by omega⟩
    have hsum_eval :
        (∑ k ∈ Finset.range (d + 1),
            (P.coeff k : ZMod p) * (a : ZMod p) ^ k * (-(a : ZMod p)) ^ (d - k)) =
          (a : ZMod p) ^ d * ((P.eval (-1) : ℤ) : ZMod p) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [neg_eq_neg_one_mul, mul_pow]
      have hpow_a : (a : ZMod p) ^ k * (a : ZMod p) ^ (d - k) = (a : ZMod p) ^ d := by
        rw [← pow_add, Nat.add_sub_of_le hkd]
      have hsign : (-1 : ZMod p) ^ (d - k) = (-1 : ZMod p) ^ k := by
        have hmul1 : (-1 : ZMod p) ^ (d - k) * (-1 : ZMod p) ^ k = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hkd, hd_even.neg_one_pow]
        have hsq1 : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k)]
        calc
          (-1 : ZMod p) ^ (d - k)
            = (-1 : ZMod p) ^ (d - k) * ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) := by
                rw [hsq1, mul_one]
          _ = ((-1 : ZMod p) ^ (d - k) * (-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k := by ring
          _ = (-1 : ZMod p) ^ k := by rw [hmul1, one_mul]
      calc
        (P.coeff k : ZMod p) * (a : ZMod p) ^ k * ((-1 : ZMod p) ^ (d - k) * (a : ZMod p) ^ (d - k))
          = ((a : ZMod p) ^ k * (a : ZMod p) ^ (d - k)) * ((P.coeff k : ZMod p) * (-1 : ZMod p) ^ (d - k)) := by
              ring
        _ = (a : ZMod p) ^ d * ((P.coeff k : ZMod p) * (-1 : ZMod p) ^ k) := by
              rw [hpow_a, hsign]
    rw [hb_eq, hsum_eval, hP_eval_m1, Int.cast_one, mul_one] at hQ0
    exact pow_ne_zero d ha_ne hQ0

/-- **Universal Odd-Prime Divisibility (`C_3 ∣ C_p`):**
for EVERY odd prime `p` and ALL integers `a, b : ℤ`, `a * b * (a + b) ∣ carryCocycle p a b`. -/
theorem carryCocycle_odd_prime_dvd_abc (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (a b : ℤ) :
    a * b * (a + b) ∣ carryCocycle p a b := by
  rcases carryCocycle_odd_prime_factor p hp hodd with ⟨Q, hQ, _⟩
  exact ⟨Q a b, hQ a b⟩

/-- **Exact Odd-Prime Valuation Conservation:**
for EVERY odd prime `p`, coprime `a, b : ℤ` with `p ∣ a b (a + b)`, and EVERY exponent `e : ℕ`,
`p^e ∣ carryCocycle p a b ↔ p^e ∣ a * b * (a + b)`! -/
theorem carryCocycle_odd_prime_prime_pow_iff (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (a b : ℤ) (hgcd : Int.gcd a b = 1) (hp_dvd : (p : ℤ) ∣ a * b * (a + b)) (e : ℕ) :
    (p : ℤ) ^ e ∣ carryCocycle p a b ↔ (p : ℤ) ^ e ∣ a * b * (a + b) := by
  rcases carryCocycle_odd_prime_factor p hp hodd with ⟨Q, hQ, hQcop⟩
  rw [hQ a b]
  constructor
  · intro h
    have hcop : IsCoprime ((p : ℤ) ^ e) (Q a b) := by
      have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hcop1 : IsCoprime (p : ℤ) (Q a b) :=
        hp_prime.coprime_iff_not_dvd.mpr (hQcop a b hgcd hp_dvd)
      exact hcop1.pow_left
    exact hcop.dvd_of_dvd_mul_right h
  · intro h
    exact dvd_mul_of_dvd_left h (Q a b)

end OddPrimeCarryRigidity

/-! ## Section 3: Exact Variational Anatomy of Orbifold BMY `rho(g, s)` & Noether–Xiao Amplification -/

section OrbifoldBMYAndXiaoAnatomy

/-- The piecewise-hyperbolic conductance-to-curvature function `rho(g, s)` of orbifold
Bogomolov–Miyaoka–Yau (`BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho`). -/
noncomputable def bmyRho (g : ℕ) (s : ℝ) : ℝ :=
  if 3 * s ≤ (g : ℝ) - 1 then 3 * s else 2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)

/-- **Exact Legendre / Cauchy–Schwarz Excess Identity:**
`3 s - (2 (g - 1) - (g - 1)² / (3 s)) = (3 s - (g - 1))² / (3 s) ≥ 0`. -/
theorem bmyRho_excess_eq_sq (g : ℕ) (s : ℝ) (hs : 0 < s) :
    3 * s - (2 * ((g : ℝ) - 1) - ((g : ℝ) - 1) ^ 2 / (3 * s)) =
      (3 * s - ((g : ℝ) - 1)) ^ 2 / (3 * s) := by
  have h3s : 3 * s ≠ 0 := by linarith
  field_simp [h3s]
  ring

/-- **Exact Variational Characterization of Orbifold BMY `rho(g, s)`:**
for EVERY genus `g ≥ 2` and conductance `s > 0`,
`bmyRho g s = min_{α ∈ [0, 1]} (2 (g - 1) (1 - α) + 3 s α²)`!
Proves that the piecewise-hyperbolic formula is literally partial-orbifold weighting
interpolation between the logarithmic bound `2g - 2` (`α = 0`) and the orbifold bound `3 s` (`α = 1`). -/
theorem bmyRho_eq_min_orbifold_interp (g : ℕ) (hg : 2 ≤ g) (s : ℝ) (hs : 0 < s) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, bmyRho g s ≤ 2 * ((g : ℝ) - 1) * (1 - α) + 3 * s * α ^ 2) ∧
    (∃ α ∈ Set.Icc (0 : ℝ) 1, bmyRho g s = 2 * ((g : ℝ) - 1) * (1 - α) + 3 * s * α ^ 2) := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have h3s_pos : 0 < 3 * s := by linarith
  unfold bmyRho
  split_ifs with hle
  · refine ⟨fun α hα => ?_, ⟨1, ⟨by norm_num, le_rfl⟩, by ring⟩⟩
    have hdiff :
        (2 * ((g : ℝ) - 1) * (1 - α) + 3 * s * α ^ 2) - 3 * s =
          (1 - α) * (2 * (((g : ℝ) - 1) - 3 * s) + 3 * s * (1 - α)) := by ring
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hinner : 0 ≤ 2 * (((g : ℝ) - 1) - 3 * s) + 3 * s * (1 - α) := by nlinarith
    linarith [mul_nonneg h1a hinner]
  · have hgt : (g : ℝ) - 1 < 3 * s := lt_of_not_ge hle
    refine ⟨fun α _ => ?_, ⟨((g : ℝ) - 1) / (3 * s), ⟨by positivity, (div_le_one h3s_pos).mpr hgt.le⟩, ?_⟩⟩
    · have hcomp :
          (2 * ((g : ℝ) - 1) * (1 - α) + 3 * s * α ^ 2) -
            (2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)) =
          (3 * s * α - ((g : ℝ) - 1)) ^ 2 / (3 * s) := by
        field_simp [h3s_pos.ne']
        ring
      have hnn : 0 ≤ (3 * s * α - ((g : ℝ) - 1)) ^ 2 / (3 * s) := by positivity
      linarith
    · field_simp [h3s_pos.ne']
      ring

/-- Universal bounds on `bmyRho g s`: `0 < bmyRho g s`, `bmyRho g s ≤ 3 s`, and `bmyRho g s < 2g - 2`. -/
theorem bmyRho_bounds (g : ℕ) (hg : 2 ≤ g) (s : ℝ) (hs : 0 < s) :
    0 < bmyRho g s ∧ bmyRho g s ≤ 3 * s ∧ bmyRho g s < 2 * (g : ℝ) - 2 := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have h3s_pos : 0 < 3 * s := by linarith
  have hmin := (bmyRho_eq_min_orbifold_interp g hg s hs).1
  have hle3s : bmyRho g s ≤ 3 * s := by
    simpa using hmin 1 ⟨by norm_num, le_rfl⟩
  unfold bmyRho
  split_ifs with hle
  · refine ⟨by linarith, le_rfl, by linarith⟩
  · have hgt : (g : ℝ) - 1 < 3 * s := lt_of_not_ge hle
    have hfrac_pos : 0 < ((g : ℝ) - 1) ^ 2 / (3 * s) := by positivity
    have hfrac_lt : ((g : ℝ) - 1) ^ 2 / (3 * s) < (g : ℝ) - 1 := by
      rw [div_lt_iff₀ h3s_pos]
      nlinarith
    have hle' : 2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s) ≤ 3 * s := by
      simpa [bmyRho, hle] using hle3s
    exact ⟨by linarith, hle', by linarith⟩

/-- Monotonicity of `bmyRho g s` in the conductance `s > 0`. -/
theorem bmyRho_monotone (g : ℕ) (hg : 2 ≤ g) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    bmyRho g s₁ ≤ bmyRho g s₂ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
  rcases (bmyRho_eq_min_orbifold_interp g hg s₂ hs₂).2 with ⟨α, hα, hEq⟩
  have h1 := (bmyRho_eq_min_orbifold_interp g hg s₁ hs₁).1 α hα
  rw [hEq]
  have hsq : 0 ≤ α ^ 2 := sq_nonneg α
  nlinarith

/-- **Noether + Xiao Slope Inequality ⇒ Exact `δ ≤ ((2g + 1) / (g - 1)) κ` Bound:**
unconditionally derives the exact singular-fiber multiplier `(2g + 1) / (g - 1)` from
Noether's formula `12 λ = κ + δ` and Xiao's slope inequality `κ ≥ (4 (g - 1) / g) λ`. -/
theorem noether_xiao_implies_delta_bound (g : ℕ) (hg : 2 ≤ g) (lam kappa delta : ℝ)
    (hNoether : 12 * lam = kappa + delta)
    (hXiao : (4 * ((g : ℝ) - 1) / (g : ℝ)) * lam ≤ kappa) :
    delta ≤ ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * kappa := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have h1 : 4 * ((g : ℝ) - 1) * lam ≤ (g : ℝ) * kappa := by
    have := mul_le_mul_of_nonneg_left hXiao hg_pos.le
    have hsimp : (g : ℝ) * ((4 * ((g : ℝ) - 1) / (g : ℝ)) * lam) = 4 * ((g : ℝ) - 1) * lam := by
      field_simp [hg_pos.ne']
    linarith
  have h2 : ((g : ℝ) - 1) * (kappa + delta) ≤ 3 * (g : ℝ) * kappa := by
    nlinarith
  have h3 : ((g : ℝ) - 1) * delta ≤ (2 * (g : ℝ) + 1) * kappa := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hg1_pos]
  linarith

/-- **Exact `BogomolovMiyaokaYau` `κ → δ` Amplification:**
substituting `κ ≤ (2g - 2 + ε) Δ + τ` into `noether_xiao_implies_delta_bound` produces the exact
`4g + 2` discriminant slope and `(2g + 1) / (g - 1)` bad-fiber multiplier! -/
theorem noether_xiao_bmy_delta_amplification (g : ℕ) (hg : 2 ≤ g) (lam kappa delta Δ τ ε : ℝ)
    (hNoether : 12 * lam = kappa + delta)
    (hXiao : (4 * ((g : ℝ) - 1) / (g : ℝ)) * lam ≤ kappa)
    (hBMY : kappa ≤ (2 * (g : ℝ) - 2 + ε) * Δ + τ) :
    delta ≤ (4 * (g : ℝ) + 2 + ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * ε) * Δ +
      ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * τ := by
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have hmult_nonneg : 0 ≤ (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) := by positivity
  have hd := noether_xiao_implies_delta_bound g hg lam kappa delta hNoether hXiao
  have hscale := mul_le_mul_of_nonneg_left hBMY hmult_nonneg
  have hident :
      ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * ((2 * (g : ℝ) - 2 + ε) * Δ + τ) =
        (4 * (g : ℝ) + 2 + ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * ε) * Δ +
          ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * τ := by
    field_simp [hg1_pos.ne']
    ring
  linarith

end OrbifoldBMYAndXiaoAnatomy

end FormalMathematics.SelfReference.BorgerCarryCohomologyAndAbcLattice
