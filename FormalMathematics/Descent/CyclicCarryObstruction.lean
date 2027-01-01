import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# A cyclic coherence obstruction invisible in every abelian image

A cyclic carry comparison table for a nonabelian coefficient group is
neutralizable precisely when the carry admits the required root. The Heisenberg
groups in odd characteristic have central commutators which violate this
criterion while mapping to the identity under every abelian observation.
-/

namespace FormalMathematics.Descent.CyclicCarryObstruction

variable {G : Type*} [Group G]

/-- A single carry at the cut between the last and the zero residue. -/
def carry {n : ℕ} (z : G) (i j : Fin n) : G :=
  if i.val + j.val < n then 1 else z

/-- The carry is a normalized degree-two cocycle for trivial coefficient transport. -/
theorem carry_cocycle {n : ℕ} (z : G) (i j k : Fin n) :
    carry z i j * carry z (i+j) k = carry z j k * carry z i (j+k) := by
  simp only [carry, Fin.val_add_eq_ite]
  split_ifs <;> first | solve | simp | omega

/-- A normalized choice of comparisons cancels the entire carry table. -/
def Neutralizable (n : ℕ) [NeZero n] (z : G) : Prop :=
  ∃ a : Fin n → G, a 0 = 1 ∧ ∀ i j, a (i+j) = a i * a j * carry z i j

/-- Exact criterion for all cyclic orders at least two. -/
theorem neutralizable_iff_root (m : ℕ) (z : G) :
    Neutralizable (m+2) z ↔ ∃ x : G, x^(m+2) * z = 1 := by
  let g : Fin (m+2) := ⟨1, by omega⟩
  constructor
  · rintro ⟨a, h0, ha⟩
    have seq (k : ℕ) (hk : k < m+2) : a ⟨k,hk⟩ = (a g)^k := by
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        have hk' : k < m+2 := by omega
        let i : Fin (m+2) := ⟨k,hk'⟩
        have hlt : i.val + g.val < m+2 := hk
        have hi : i+g = ⟨k+1,hk⟩ := Fin.ext (Fin.val_add_eq_of_add_lt hlt)
        rw [← hi, ha]
        simp [carry, hlt, i, ih hk', pow_succ]
    let last : Fin (m+2) := ⟨m+1, by omega⟩
    have hnlt : ¬ last.val + g.val < m+2 := Nat.lt_irrefl (m+2)
    have hwrap : last+g = 0 := by
      apply Fin.ext
      rw [Fin.val_add_eq_ite, if_pos (Nat.le_of_not_gt hnlt)]
      simp [last, g]
    refine ⟨a g, ?_⟩
    have h := ha last g
    have hlast : a last = (a g)^(m+1) := seq (m+1) (by omega)
    rw [hwrap, h0, carry, if_neg hnlt, hlast] at h
    rw [pow_succ (a g) (m+1)]
    exact h.symm
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x^i.val, by simp, ?_⟩
    intro i j
    by_cases h : i.val + j.val < m+2
    · simp [carry, h, Fin.val_add_eq_of_add_lt h, pow_add]
    · have hv : (i+j).val + (m+2) = i.val+j.val := by
        rw [Fin.val_add_eq_ite, if_pos (Nat.le_of_not_gt h)]
        omega
      simp only [carry, if_neg h]
      rw [← pow_add, ← hv, pow_add, mul_assoc, hx, mul_one]

/-- Three upper-triangular coordinates with unit diagonal. -/
@[ext] structure Heisenberg (R : Type*) where
  x : R
  y : R
  t : R
  deriving DecidableEq

namespace Heisenberg
variable {R : Type*} [CommRing R]

instance : Group (Heisenberg R) where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.t + b.t + a.x*b.y⟩
  one := ⟨0,0,0⟩
  inv a := ⟨-a.x,-a.y,-a.t+a.x*a.y⟩
  mul_assoc a b c := by
    apply Heisenberg.ext (add_assoc _ _ _) (add_assoc _ _ _)
    change (a.t+b.t+a.x*b.y)+c.t+(a.x+b.x)*c.y = a.t+(b.t+c.t+b.x*c.y)+a.x*(b.y+c.y)
    ring
  one_mul a := by
    apply Heisenberg.ext (zero_add _) (zero_add _)
    change 0+a.t+0*a.y = a.t
    ring
  mul_one a := by
    apply Heisenberg.ext (add_zero _) (add_zero _)
    change a.t+0+a.x*0 = a.t
    ring
  inv_mul_cancel a := by
    apply Heisenberg.ext (neg_add_cancel _) (neg_add_cancel _)
    change (-a.t+a.x*a.y)+a.t+(-a.x)*a.y = 0
    ring

@[simp] theorem mul_x (a b : Heisenberg R) : (a*b).x = a.x+b.x := rfl
@[simp] theorem mul_y (a b : Heisenberg R) : (a*b).y = a.y+b.y := rfl
@[simp] theorem mul_t (a b : Heisenberg R) : (a*b).t = a.t+b.t+a.x*b.y := rfl
@[simp] theorem one_x : (1 : Heisenberg R).x = 0 := rfl
@[simp] theorem one_y : (1 : Heisenberg R).y = 0 := rfl
@[simp] theorem one_t : (1 : Heisenberg R).t = 0 := rfl

/-- The doubled central coordinate avoids any division by two in the universal power formula. -/
theorem power_coordinates (a : Heisenberg R) (n : ℕ) :
    (a^n).x = n*a.x ∧ (a^n).y = n*a.y ∧
      2*(a^n).t = 2*n*a.t + (n:R)*(n-1)*a.x*a.y := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hx, hy, ht⟩ := ih
    simp only [pow_succ, mul_x, mul_y, mul_t, Nat.cast_succ, hx, hy]
    constructor
    · ring
    constructor
    · ring
    · linear_combination ht

def centralUnit : Heisenberg R := ⟨0,0,1⟩

theorem centralUnit_commutes (a : Heisenberg R) :
    a * centralUnit = centralUnit * a := by
  ext <;> simp [centralUnit, add_comm]

/-- Every abelian image kills the central unit, since it is a commutator. -/
theorem map_centralUnit {A : Type*} [CommGroup A] (φ : Heisenberg R →* A) :
    φ centralUnit = 1 := by
  let x : Heisenberg R := ⟨1,0,0⟩
  let y : Heisenberg R := ⟨0,1,0⟩
  have he : x*y = centralUnit*(y*x) := by ext <;> simp [x,y,centralUnit]
  have mapped := congrArg φ he
  simp only [map_mul] at mapped
  apply mul_right_cancel (b := φ y * φ x)
  simpa [mul_comm (φ x) (φ y)] using mapped.symm

/-- In any field of odd prime characteristic every Heisenberg element has p-th power one. -/
theorem pow_prime {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : Heisenberg (ZMod p)) :
    a^p = 1 := by
  obtain ⟨hx,hy,ht⟩ := power_coordinates a p
  have cast_zero : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
  have two_ne : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  simp only [cast_zero, zero_mul, mul_zero, add_zero] at hx hy ht
  apply Heisenberg.ext
  · exact hx
  · exact hy
  · exact (mul_eq_zero.mp ht).resolve_left two_ne

/-- For every odd prime the central carry is obstructed, while every abelian image
has the everywhere-identity comparison as a neutralizer. -/
theorem all_abelian_shadows_split {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ¬ Neutralizable p (centralUnit : Heisenberg (ZMod p)) ∧
      ∀ {A : Type*} [CommGroup A] (φ : Heisenberg (ZMod p) →* A),
        Neutralizable p (φ centralUnit) := by
  have hn : p = (p-2)+2 := by omega
  constructor
  · intro h
    have hroot : ∃ a : Heisenberg (ZMod p), a^p * centralUnit = 1 := by
      conv at h => arg 1; rw [hn]
      obtain ⟨a, ha⟩ := (neutralizable_iff_root (p-2) _).mp h
      exact ⟨a, by simpa only [← hn] using ha⟩
    obtain ⟨a,ha⟩ := hroot
    rw [pow_prime hp a, one_mul] at ha
    exact one_ne_zero (congrArg Heisenberg.t ha)
  · intro A _ φ
    rw [map_centralUnit]
    exact ⟨fun _ => 1, rfl, fun i j => by simp [carry]⟩

end Heisenberg
end FormalMathematics.Descent.CyclicCarryObstruction

