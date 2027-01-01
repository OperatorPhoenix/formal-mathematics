import FormalMathematics.Descent.CyclicCarryObstruction
import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# Non-split cyclic group extensions invisible under abelian changes of kernel

The carry formula defines a Mathlib short exact sequence. A group splitting
is equivalent to an actual neutralizer of the carry. Changing coefficients maps
the groups, commutes with the endpoint maps, and sends the odd-prime Heisenberg
example to a split sequence for every abelian target.
-/

open FormalMathematics.Descent.CyclicCarryObstruction

namespace FormalMathematics.Descent.CyclicCarryGroupExtension

variable {G H : Type*} [Group G] [Group H]

/-- A residue in the quotient and a coefficient in the kernel. -/
@[ext] structure Total (n : ℕ) (z : Subgroup.center G) where
  residue : Fin n
  coeff : G
  deriving DecidableEq

variable {n : ℕ} [NeZero n] (z : Subgroup.center G)

private theorem carry_left (i : Fin n) : carry (z:G) 0 i = 1 := by simp [carry, i.isLt]
private theorem carry_right (i : Fin n) : carry (z:G) i 0 = 1 := by simp [carry, i.isLt]
omit [NeZero n] in
private theorem carry_commutes (i j : Fin n) (g : G) :
    carry (z:G) i j * g = g * carry (z:G) i j := by
  unfold carry
  split
  · simp
  · exact (Subgroup.mem_center_iff.mp z.2 g).symm

instance : Group (Total n z) where
  mul a b := ⟨a.residue+b.residue, a.coeff*b.coeff*carry (z:G) a.residue b.residue⟩
  one := ⟨0,1⟩
  inv a := ⟨-a.residue, (carry (z:G) (-a.residue) a.residue)⁻¹*a.coeff⁻¹⟩
  one_mul a := by
    apply Total.ext (zero_add _)
    change 1*a.coeff*carry (z:G) 0 a.residue = _
    rw [carry_left, one_mul, mul_one]
  mul_one a := by
    apply Total.ext (add_zero _)
    change a.coeff*1*carry (z:G) a.residue 0 = _
    rw [carry_right, mul_one, mul_one]
  inv_mul_cancel a := by
    apply Total.ext (neg_add_cancel _)
    change (carry (z:G) (-a.residue) a.residue)⁻¹ * a.coeff⁻¹ * a.coeff *
      carry (z:G) (-a.residue) a.residue = 1
    group
  mul_assoc a b c := by
    apply Total.ext (add_assoc _ _ _)
    let u := a.coeff
    let v := b.coeff
    let w := c.coeff
    let i := a.residue
    let j := b.residue
    let k := c.residue
    change (u*v*carry (z:G) i j*w)*carry (z:G) (i+j) k =
      u*(v*w*carry (z:G) j k)*carry (z:G) i (j+k)
    calc
      _ = (u*v*(carry (z:G) i j*w))*carry (z:G) (i+j) k := by group
      _ = (u*v*(w*carry (z:G) i j))*carry (z:G) (i+j) k := by rw [carry_commutes]
      _ = (u*(v*w))*(carry (z:G) i j*carry (z:G) (i+j) k) := by group
      _ = _ := by rw [carry_cocycle]; group

/-- Inclusion into the zero-residue fiber. -/
def includeKernel : G →* Total n z where
  toFun g := ⟨0,g⟩
  map_one' := rfl
  map_mul' g h := by
    apply Total.ext (zero_add 0).symm
    change g*h = g*h*carry (z:G) (0 : Fin n) 0
    rw [carry_left, mul_one]

/-- Projection onto the cyclic group. -/
def project : Total n z →* Multiplicative (Fin n) where
  toFun a := Multiplicative.ofAdd a.residue
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The short exact sequence of the cyclic carry. -/
def extension : GroupExtension G (Total n z) (Multiplicative (Fin n)) where
  inl := includeKernel z
  rightHom := project z
  inl_injective := fun _ _ h => congrArg Total.coeff h
  rightHom_surjective := fun i => ⟨⟨i.toAdd,1⟩, rfl⟩
  range_inl_eq_ker_rightHom := by
    ext a
    constructor
    · rintro ⟨g, rfl⟩
      rfl
    · intro h
      refine ⟨a.coeff, Total.ext ?_ rfl⟩
      exact (show a.residue = 0 from h).symm

/-- A literal section homomorphism is exactly a solution to the comparison table. -/
theorem splitting_iff_neutralizable :
    Nonempty (extension (n:=n) z).Splitting ↔ Neutralizable n (z:G) := by
  constructor
  · rintro ⟨s⟩
    let a : Fin n → G := fun i => (s (Multiplicative.ofAdd i)).coeff
    have hres (i : Fin n) : (s (Multiplicative.ofAdd i)).residue = i :=
      congrArg Multiplicative.toAdd (s.rightInverse_rightHom (Multiplicative.ofAdd i))
    refine ⟨a, congrArg Total.coeff (map_one s), ?_⟩
    intro i j
    have h := congrArg Total.coeff (map_mul s (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
    change a (i+j) = a i*a j*carry (z:G) _ _ at h
    simpa only [hres] using h
  · rintro ⟨a,ha0,ha⟩
    refine ⟨{ toFun := fun i => ⟨i.toAdd,a i.toAdd⟩, map_one' := Total.ext rfl ha0,
              map_mul' := fun i j => Total.ext rfl (ha i.toAdd j.toAdd),
              rightInverse_rightHom := fun _ => rfl }⟩

/-- A coefficient homomorphism preserving the carry induces a homomorphism of total groups. -/
def mapTotal (z' : Subgroup.center H) (φ : G →* H) (hz : φ z = z') :
    Total n z →* Total n z' where
  toFun e := ⟨e.residue,φ e.coeff⟩
  map_one' := Total.ext rfl (map_one φ)
  map_mul' a b := by
    apply Total.ext
    · rfl
    change φ (a.coeff*b.coeff*carry (z:G) a.residue b.residue) =
      φ a.coeff*φ b.coeff*carry (z':H) a.residue b.residue
    simp only [map_mul, carry]
    split <;> simp [hz]

@[simp] theorem mapTotal_inclusion (z' : Subgroup.center H) (φ : G →* H) (hz : φ z = z') (g : G) :
    mapTotal (n:=n) z z' φ hz (includeKernel z g) = includeKernel z' (φ g) := rfl

@[simp] theorem mapTotal_projection (z' : Subgroup.center H) (φ : G →* H) (hz : φ z = z')
    (e : Total n z) : project z' (mapTotal z z' φ hz e) = project z e := rfl

/-- Distinguished lift of the positive cyclic generator. -/
def generator (m : ℕ) : Total (m+2) z := ⟨1,1⟩

/-- A full period of the chosen lift records one copy of the central carry. -/
theorem generator_power (m : ℕ) : (generator z m)^(m+2) = includeKernel z (z:G) := by
  let t := generator z m
  have partialPower (k : ℕ) (hk : k < m+2) :
      t^k = (⟨⟨k,hk⟩,1⟩ : Total (m+2) z) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : k < m+2 := by omega
      rw [pow_succ, ih h]
      apply Total.ext
      · change (⟨k,h⟩ : Fin (m+2)) + 1 = _
        apply Fin.ext
        rw [Fin.val_add_eq_of_add_lt]
        · simp
        · simpa using hk
      · change 1 * 1 * carry (z:G) (⟨k,h⟩ : Fin (m+2)) 1 = 1
        simp [carry, hk]
  change t^(m+2) = _
  rw [pow_succ t (m+1), partialPower (m+1) (by omega)]
  apply Total.ext
  · change (⟨m+1,by omega⟩ : Fin (m+2)) + 1 = 0
    apply Fin.ext
    rw [Fin.val_add_eq_ite]
    simp
  · change 1 * 1 * carry (z:G) (⟨m+1,by omega⟩ : Fin (m+2)) 1 = z
    simp [carry]

theorem generator_commutes_kernel (m : ℕ) (g : G) :
    Commute (generator z m) (includeKernel z g) := by
  change _ * _ = _ * _
  apply Total.ext
  · change (1 : Fin (m+2)) + 0 = 0+1
    simp
  · change 1*g*carry (z:G) (1 : Fin (m+2)) 0 = g*1*carry (z:G) (0 : Fin (m+2)) 1
    simp only [carry_left, carry_right, one_mul, mul_one]

/-- The nontrivial central Heisenberg carry. -/
def twist {p : ℕ} [Fact p.Prime] : Subgroup.center (Heisenberg (ZMod p)) :=
  ⟨Heisenberg.centralUnit, Subgroup.mem_center_iff.mpr Heisenberg.centralUnit_commutes⟩

/-- An abelian target receives the push-forward carry, which is the identity. -/
def abelianTwist {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A]
    (φ : Heisenberg (ZMod p) →* A) : Subgroup.center A :=
  ⟨φ (twist (p:=p)), Subgroup.mem_center_iff.mpr (fun a => mul_comm a _)⟩

/-- For every odd prime the original short exact sequence does not split and
every abelian coefficient image has a homomorphic splitting. -/
theorem nonsplit_with_split_abelian_images {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ¬ Nonempty (extension (n:=p) (twist (p:=p))).Splitting ∧
    ∀ {A : Type*} [CommGroup A] (φ : Heisenberg (ZMod p) →* A),
      Nonempty (extension (n:=p) (abelianTwist φ)).Splitting := by
  obtain ⟨hno, hyes⟩ := Heisenberg.all_abelian_shadows_split hp
  exact ⟨fun h => hno ((splitting_iff_neutralizable _).mp h),
    fun φ => (splitting_iff_neutralizable _).mpr (hyes φ)⟩

end FormalMathematics.Descent.CyclicCarryGroupExtension

