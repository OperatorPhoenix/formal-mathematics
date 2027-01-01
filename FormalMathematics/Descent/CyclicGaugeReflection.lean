import FormalMathematics.Descent.CyclicCarryGroupExtension
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-!
# Reflection of cyclic comparison gauges under a change of coefficient group

Power-word equations characterize reflection. A retraction suffices. For a
normalizing root, a quotient of coprime index forces the root itself back into
the original subgroup. The odd-prime carry construction realizes the sharp
index p with a root in the centralizer of the embedded group.
-/

open FormalMathematics.Descent.CyclicCarryObstruction FormalMathematics.Descent.CyclicCarryGroupExtension

namespace FormalMathematics.Descent.CyclicGaugeReflection

variable {G L : Type*} [Group G] [Group L] (φ : G →* L)

/-- The inverse carry belongs to the power image precisely when the table can be neutralized. -/
theorem neutralizable_iff_inverse_in_power (m : ℕ) (z : G) :
    Neutralizable (m+2) z ↔ z⁻¹ ∈ Set.range (fun x : G => x^(m+2)) := by
  rw [neutralizable_iff_root]
  simp only [Set.mem_range, mul_eq_one_iff_eq_inv]

/-- Exact single-word verbal closure criterion. Quantification is over literal carry tables. -/
theorem reflects_all_carries_iff (m : ℕ) :
    (∀ z : G, Neutralizable (m+2) (φ z) → Neutralizable (m+2) z) ↔
      φ ⁻¹' Set.range (fun x : L => x^(m+2)) = Set.range (fun x : G => x^(m+2)) := by
  constructor
  · intro href
    ext g
    constructor
    · intro hg
      have h := href g⁻¹
      simp only [neutralizable_iff_inverse_in_power, map_inv, inv_inv] at h
      exact h hg
    · rintro ⟨x, rfl⟩
      exact ⟨φ x, (map_pow φ x _).symm⟩
  · intro h z hz
    rw [neutralizable_iff_inverse_in_power] at hz ⊢
    rw [← h]
    change φ z⁻¹ ∈ Set.range (fun x : L => x^(m+2))
    rw [map_inv]
    exact hz

/-- Retracting a candidate ambient root recovers a root in the original coefficient group. -/
theorem reflects_of_retraction (ρ : L →* G) (hρ : Function.LeftInverse ρ φ)
    (n : ℕ) (z : G) :
    (∃ y : L, y^n * φ z = 1) ↔ ∃ x : G, x^n*z = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨ρ y, by simpa only [map_mul, map_pow, map_one, hρ z] using congrArg ρ hy⟩
  · rintro ⟨x,hx⟩
    exact ⟨φ x, by simpa only [map_mul, map_pow, map_one] using congrArg φ hx⟩

/-- Quotient order and power exponents force an ambient root into a normal subgroup. -/
theorem mem_of_pow_mem_of_coprime (K : Subgroup L) [K.Normal] (n : ℕ)
    (hc : n.Coprime K.index) {y : L} (hy : y^n ∈ K) : y ∈ K := by
  let q := QuotientGroup.mk' K
  have hpow : (q y)^n = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hy
  have horder : orderOf (q y) = 1 :=
    Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_natCard _)
  exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp horder)

/-- Normality of the whole subgroup can be weakened to membership of the particular root
in its normalizer. The relative index of the subgroup in its normalizer suffices. -/
theorem normalizing_root_mem (K : Subgroup L) (n : ℕ)
    (hc : n.Coprime (K.relIndex (Subgroup.normalizer K))) {y : L}
    (hyN : y ∈ Subgroup.normalizer K) (hy : y^n ∈ K) : y ∈ K := by
  exact mem_of_pow_mem_of_coprime (K.subgroupOf (Subgroup.normalizer K)) n hc
    (y := ⟨y,hyN⟩) hy

/-- A faithful inclusion with normal image reflects roots at coprime index. -/
theorem reflects_of_normal_coprime (hφ : Function.Injective φ) [φ.range.Normal]
    (n : ℕ) (hc : n.Coprime φ.range.index) (z : G) :
    (∃ y : L, y^n * φ z = 1) ↔ ∃ x : G, x^n*z = 1 := by
  constructor
  · rintro ⟨y,hy⟩
    have hyPow : y^n ∈ φ.range := ⟨z⁻¹, by rw [map_inv, mul_eq_one_iff_eq_inv.mp hy]⟩
    obtain ⟨x,hx⟩ := mem_of_pow_mem_of_coprime φ.range n hc hyPow
    exact ⟨x, hφ (by simpa only [map_mul, map_pow, hx, map_one] using hy)⟩
  · rintro ⟨x,hx⟩
    exact ⟨φ x, by simpa only [map_mul, map_pow, map_one] using congrArg φ hx⟩

/-- A prime-order obstruction can disappear in a normal overgroup only at an index
divisible by that prime. For finite positive index this gives the numerical lower bound. -/
theorem prime_dvd_index_of_lost_root (hφ : Function.Injective φ) [φ.range.Normal]
    {p : ℕ} (hp : p.Prime) (z : G) (hno : ¬ ∃ x : G, x^p*z=1)
    (hyes : ∃ y : L, y^p*φ z=1) : p ∣ φ.range.index := by
  by_contra h
  exact hno ((reflects_of_normal_coprime φ hφ p (hp.coprime_iff_not_dvd.mpr h) z).mp hyes)

/-- The carry extension itself has index exactly the order of its cyclic quotient. -/
theorem inclusion_index (n : ℕ) [NeZero n] (z : Subgroup.center G) :
    (includeKernel (n:=n) z).range.index = n := by
  let s := extension (n:=n) z
  change s.inl.range.index = n
  rw [s.range_inl_eq_ker_rightHom]
  change Nat.card (_ ⧸ s.rightHom.ker) = n
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective s.rightHom
    s.rightHom_surjective).toEquiv]
  exact Nat.card_fin n

/-- At exactly the cyclic index, a faithful inclusion adjoins a root centralizing every
original element. This applies even when the original group contained no root. -/
theorem sharp_centralizing_enlargement (m : ℕ) (z : Subgroup.center G) :
    Function.Injective (includeKernel (n:=m+2) z) ∧
      (includeKernel (n:=m+2) z).range.index = m+2 ∧
      (includeKernel (n:=m+2) z).range.Normal ∧
      ∃ y : Total (m+2) z, y^(m+2) * includeKernel z (z:G) = 1 ∧
        ∀ x : G, Commute y (includeKernel z x) := by
  let s := extension (n:=m+2) z
  refine ⟨s.inl_injective, inclusion_index _ _, ?_, (generator z m)⁻¹, ?_, ?_⟩
  · change s.inl.range.Normal
    rw [s.range_inl_eq_ker_rightHom]
    infer_instance
  · rw [inv_pow, generator_power, inv_mul_cancel]
  · intro x
    exact (generator_commutes_kernel z m x).inv_left

end FormalMathematics.Descent.CyclicGaugeReflection

