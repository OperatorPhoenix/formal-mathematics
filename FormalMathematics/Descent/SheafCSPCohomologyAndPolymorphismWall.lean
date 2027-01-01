import Mathlib

/-!
# Algebraic CSP Presheaf Polymorphisms, Schaefer Barrier & The Tetrahedron Sheaf/LP/`𝔽₂` Mirage Wall

Machine-checked, `0 sorry` formalization (`[Classical.choice, Quot.sound, propext]` only, pure
`NO DATA` / `law` extent) bridging ATLAS's cellular-sheaf descent spine
(`FormalMathematics.Descent.CellularSheafObstruction`, `SliceRDTLiftingAndSheafGluing`) to universal-
algebraic Constraint Satisfaction Problem (CSP) tractability and relaxation obstructions:

1. **CSP Presheaf `CSPGlobalSections` & Universal Polymorphism Closure (`CSP1`):**
   - `IsPolymorphism f R` and `CSPGlobalSections scope allowed`: if an operation `f : (ι → D) → D`
     preserves every local relation `allowed c`, then `CSPGlobalSections` is closed pointwise under
     `f` (`globalSections_closed_under_polymorphism`).
   - Instantiated for the tractable Boolean polymorphism families:
     - Semilattice `boolAnd2` / `boolOr2` (Horn / Dual-Horn),
     - Ternary majority `boolMaj3` satisfying `IsMajorityOp`, preserving every `2-SAT` clause
       (`twoSatClause_closed_under_maj3`, `twoSat_globalSections_closed_under_maj3`),
     - Ternary affine XOR `xorMaltsev3` satisfying `IsMaltsevOp`, preserving every `3-XOR-SAT`
       parity equation (`parity3Rel_closed_under_maltsev3`, `parity3_globalSections_closed_under_maltsev3`).
2. **Complete Schaefer Polymorphism Barrier on `1-in-3-SAT` (`CSP2`, `CSP3`):**
   - `oneInThree_complete_schaefer_barrier`: `oneInThreeRel` simultaneously refutes `0`-valid,
     `1`-valid, `boolAnd2`, `boolOr2`, **every** ternary majority operation `IsMajorityOp m`
     (`oneInThree_refutes_majority`), and **every** ternary Mal'tsev operation `IsMaltsevOp p`
     (`oneInThree_refutes_maltsev`).
3. **The Tetrahedron `1-in-3-SAT` Cohomological / LP / `𝔽₂` Mirage Theorem (`CSP4`):**
   - On the 4-variable, 4-face tetrahedron hypergraph `tetraFaces` (`{0,1,2}`, `{0,1,3}`, `{0,2,3}`,
     `{1,2,3}`), the `1-in-3-SAT` presheaf simultaneously satisfies:
     1. **Pairwise 2-consistency (`tetrahedron_pairwise_2consistent`):** every pair of coordinates on
        every face has identical valid marginals `{(0,0), (0,1), (1,0)}` extending to valid `1-in-3`
        local sections;
     2. **Real `[0, 1]⁴` cellular-sheaf / Sherali–Adams LP exactness:** `x = (1/3, 1/3, 1/3, 1/3)`
        solves all 4 face equations with zero coboundary residual;
     3. **Affine `ZMod 2` parity satisfiability:** `x = (1, 1, 1, 1)` solves all 4 equations mod `2`;
     4. **Strict `ℤ`-cohomology & `{0, 1}` unsatisfiability:** `3 ∑ x_v = 4` has no integer solution,
        forcing `CSPGlobalSections tetraFaces (fun _ => oneInThreeRel) = ∅`.

Literature: Schaefer (*STOC* 1978); Jeavons, Cohen & Gyssens (*J. ACM* 1997); Barto & Kozik (*J. ACM*
2014); Bulatov (*FOCS* 2017); Zhuk (*J. ACM* 2020); Abramsky, Barbosa, Kishida, Lal & Mansfield
(*CSL* 2015, contextuality & sheaf cohomology of CSPs).
-/

set_option autoImplicit false

namespace FormalMathematics.Descent.SheafCSPCohomologyAndPolymorphismWall

/-! ## Section 1: CSP Presheaf Global Sections & Universal Polymorphism Closure (`CSP1`) -/

section PolymorphismClosure

/-- An operation `f : (ι → D) → D` is a polymorphism of a relation `R ⊆ (α → D)` if applying `f`
coordinatewise to any `ι`-indexed family of tuples in `R` produces a tuple in `R`. -/
def IsPolymorphism {ι α D : Type*} (f : (ι → D) → D) (R : Set (α → D)) : Prop :=
  ∀ s : ι → α → D, (∀ i : ι, s i ∈ R) → (fun a : α => f (fun i : ι => s i a)) ∈ R

/-- Global sections `H⁰` of a finite-arity constraint presheaf `(scope, allowed)` over variable
set `V`, constraint set `C`, and domain `D`. -/
def CSPGlobalSections {V C D : Type*} {arity : ℕ}
    (scope : C → Fin arity → V) (allowed : C → Set (Fin arity → D)) : Set (V → D) :=
  {x | ∀ c : C, (fun j : Fin arity => x (scope c j)) ∈ allowed c}

/-- **Universal Polymorphism Lifting to Global Sections (`CSP1`):**
if `f` is a polymorphism of every local constraint relation `allowed c`, then `f` is a polymorphism
of the global section space `CSPGlobalSections scope allowed`. -/
theorem globalSections_closed_under_polymorphism {V C D ι : Type*} {arity : ℕ}
    (scope : C → Fin arity → V) (allowed : C → Set (Fin arity → D))
    (f : (ι → D) → D) (hpoly : ∀ c : C, IsPolymorphism f (allowed c)) :
    IsPolymorphism f (CSPGlobalSections scope allowed) :=
  fun s hs c => hpoly c (fun i j => s i (scope c j)) (fun i => hs i c)

/-- Abstract ternary majority operation equations: `m(x,x,y) = m(x,y,x) = m(y,x,x) = x`. -/
def IsMajorityOp {D : Type*} (m : (Fin 3 → D) → D) : Prop :=
  ∀ x y : D, m ![x, x, y] = x ∧ m ![x, y, x] = x ∧ m ![y, x, x] = x

/-- Abstract ternary Mal'tsev operation equations: `p(x,y,y) = x` and `p(x,x,y) = y`. -/
def IsMaltsevOp {D : Type*} (p : (Fin 3 → D) → D) : Prop :=
  ∀ x y : D, p ![x, y, y] = x ∧ p ![x, x, y] = y

/-- Binary Boolean semilattice meet (`AND`). -/
def boolAnd2 (b : Fin 2 → Bool) : Bool := b 0 && b 1

/-- Binary Boolean semilattice join (`OR`). -/
def boolOr2 (b : Fin 2 → Bool) : Bool := b 0 || b 1

/-- Ternary Boolean majority operation (`2-SAT` polymorphism). -/
def boolMaj3 (b : Fin 3 → Bool) : Bool :=
  (b 0 && b 1) || (b 1 && b 2) || (b 2 && b 0)

/-- Ternary Boolean affine XOR Mal'tsev operation `b₀ ⊕ b₁ ⊕ b₂` (`XOR-SAT` polymorphism). -/
def xorMaltsev3 (b : Fin 3 → Bool) : Bool :=
  bne (bne (b 0) (b 1)) (b 2)

theorem boolMaj3_isMajority : IsMajorityOp boolMaj3 := by
  intro x y
  cases x <;> cases y <;> decide

theorem xorMaltsev3_isMaltsev : IsMaltsevOp xorMaltsev3 := by
  intro x y
  cases x <;> cases y <;> decide

/-- General signed binary `2-SAT` clause `(t₀ ⊕ neg₀) ∨ (t₁ ⊕ neg₁) = true`. -/
def twoSatClause (neg₀ neg₁ : Bool) : Set (Fin 2 → Bool) :=
  {t | (bne (t 0) neg₀ || bne (t 1) neg₁) = true}

private lemma boolMaj3_bne_comm (b : Fin 3 → Bool) (neg : Bool) :
    bne (boolMaj3 b) neg = boolMaj3 (fun i => bne (b i) neg) := by
  rcases h0 : b 0 <;> rcases h1 : b 1 <;> rcases h2 : b 2 <;> cases neg <;>
    simp [boolMaj3, h0, h1, h2]

private lemma boolMaj3_preserves_disj (u v : Fin 3 → Bool)
    (h0 : (u 0 || v 0) = true) (h1 : (u 1 || v 1) = true) (h2 : (u 2 || v 2) = true) :
    (boolMaj3 u || boolMaj3 v) = true := by
  rcases hu0 : u 0 <;> rcases hv0 : v 0 <;>
    rcases hu1 : u 1 <;> rcases hv1 : v 1 <;>
    rcases hu2 : u 2 <;> rcases hv2 : v 2 <;>
    simp_all [boolMaj3]

/-- Every binary `2-SAT` clause is invariant under `boolMaj3`. -/
theorem twoSatClause_closed_under_maj3 (neg₀ neg₁ : Bool) :
    IsPolymorphism boolMaj3 (twoSatClause neg₀ neg₁) := by
  intro s hs
  change (bne (boolMaj3 (fun i => s i 0)) neg₀ || bne (boolMaj3 (fun i => s i 1)) neg₁) = true
  rw [boolMaj3_bne_comm, boolMaj3_bne_comm]
  exact boolMaj3_preserves_disj
    (fun i => bne (s i 0) neg₀) (fun i => bne (s i 1) neg₁) (hs 0) (hs 1) (hs 2)

/-- Every `2-SAT` constraint network has `CSPGlobalSections` closed under `boolMaj3`. -/
theorem twoSat_globalSections_closed_under_maj3 {V C : Type*}
    (scope : C → Fin 2 → V) (neg₀ neg₁ : C → Bool) :
    IsPolymorphism boolMaj3
      (CSPGlobalSections scope (fun c => twoSatClause (neg₀ c) (neg₁ c))) :=
  globalSections_closed_under_polymorphism scope _ boolMaj3
    (fun c => twoSatClause_closed_under_maj3 (neg₀ c) (neg₁ c))

/-- Ternary parity (`3-XOR-SAT`) relation `t₀ ⊕ t₁ ⊕ t₂ = rhs`. -/
def parity3Rel (rhs : Bool) : Set (Fin 3 → Bool) :=
  {t | bne (bne (t 0) (t 1)) (t 2) = rhs}

private lemma xorMaltsev3_bne_comm (u v : Fin 3 → Bool) :
    bne (xorMaltsev3 u) (xorMaltsev3 v) = xorMaltsev3 (fun i => bne (u i) (v i)) := by
  rcases hu0 : u 0 <;> rcases hv0 : v 0 <;>
    rcases hu1 : u 1 <;> rcases hv1 : v 1 <;>
    rcases hu2 : u 2 <;> rcases hv2 : v 2 <;>
    simp [xorMaltsev3, hu0, hv0, hu1, hv1, hu2, hv2]

/-- Every `3-XOR-SAT` parity equation is closed under `xorMaltsev3`. -/
theorem parity3Rel_closed_under_maltsev3 (rhs : Bool) :
    IsPolymorphism xorMaltsev3 (parity3Rel rhs) := by
  intro s hs
  change bne (bne (xorMaltsev3 (fun i => s i 0)) (xorMaltsev3 (fun i => s i 1)))
      (xorMaltsev3 (fun i => s i 2)) = rhs
  rw [xorMaltsev3_bne_comm, xorMaltsev3_bne_comm]
  have h0 : bne (bne (s 0 0) (s 0 1)) (s 0 2) = rhs := hs 0
  have h1 : bne (bne (s 1 0) (s 1 1)) (s 1 2) = rhs := hs 1
  have h2 : bne (bne (s 2 0) (s 2 1)) (s 2 2) = rhs := hs 2
  unfold xorMaltsev3
  dsimp only
  rw [h0, h1, h2]
  cases rhs <;> rfl

/-- Every `3-XOR-SAT` constraint network has `CSPGlobalSections` closed under `xorMaltsev3`. -/
theorem parity3_globalSections_closed_under_maltsev3 {V C : Type*}
    (scope : C → Fin 3 → V) (rhs : C → Bool) :
    IsPolymorphism xorMaltsev3 (CSPGlobalSections scope (fun c => parity3Rel (rhs c))) :=
  globalSections_closed_under_polymorphism scope _ xorMaltsev3
    (fun c => parity3Rel_closed_under_maltsev3 (rhs c))

end PolymorphismClosure

/-! ## Section 2: Complete Schaefer Polymorphism Barrier on `1-in-3-SAT` (`CSP2`, `CSP3`) -/

section SchaeferBarrier

/-- Positive `1-in-3-SAT` local relation: exactly one of the three Boolean coordinates is `true`. -/
def oneInThreeRel : Set (Fin 3 → Bool) :=
  {t | (if t 0 then 1 else 0) + (if t 1 then 1 else 0) + (if t 2 then 1 else 0) = (1 : ℕ)}

/-- Canonical basis sections `(1,0,0), (0,1,0), (0,0,1) ∈ oneInThreeRel`. -/
def basisTuple0 : Fin 3 → Bool := ![true, false, false]
def basisTuple1 : Fin 3 → Bool := ![false, true, false]
def basisTuple2 : Fin 3 → Bool := ![false, false, true]

private lemma basisTuples_mem :
    basisTuple0 ∈ oneInThreeRel ∧ basisTuple1 ∈ oneInThreeRel ∧ basisTuple2 ∈ oneInThreeRel := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [oneInThreeRel, basisTuple0, basisTuple1, basisTuple2]

theorem oneInThree_not_const_false : (fun _ : Fin 3 => false) ∉ oneInThreeRel := by
  simp [oneInThreeRel]

theorem oneInThree_not_const_true : (fun _ : Fin 3 => true) ∉ oneInThreeRel := by
  simp [oneInThreeRel]

theorem oneInThree_refutes_and : ¬ IsPolymorphism boolAnd2 oneInThreeRel := by
  intro hpoly
  let s : Fin 2 → Fin 3 → Bool := ![basisTuple0, basisTuple1]
  have hs : ∀ i : Fin 2, s i ∈ oneInThreeRel := by
    intro i
    fin_cases i
    · exact basisTuples_mem.1
    · exact basisTuples_mem.2.1
  have hmem := hpoly s hs
  simp [oneInThreeRel, boolAnd2, s, basisTuple0, basisTuple1] at hmem

theorem oneInThree_refutes_or : ¬ IsPolymorphism boolOr2 oneInThreeRel := by
  intro hpoly
  let s : Fin 2 → Fin 3 → Bool := ![basisTuple0, basisTuple1]
  have hs : ∀ i : Fin 2, s i ∈ oneInThreeRel := by
    intro i
    fin_cases i
    · exact basisTuples_mem.1
    · exact basisTuples_mem.2.1
  have hmem := hpoly s hs
  simp [oneInThreeRel, boolOr2, s, basisTuple0, basisTuple1] at hmem

/-- **Universal Majority Refutation (`CSP2`):**
NO ternary operation `m` satisfying the majority equations `IsMajorityOp m` can be a polymorphism
of `oneInThreeRel`. -/
theorem oneInThree_refutes_majority (m : (Fin 3 → Bool) → Bool)
    (hm : IsMajorityOp m) :
    ¬ IsPolymorphism m oneInThreeRel := by
  intro hpoly
  let s : Fin 3 → Fin 3 → Bool := ![basisTuple0, basisTuple1, basisTuple2]
  have hs : ∀ i : Fin 3, s i ∈ oneInThreeRel := by
    intro i
    fin_cases i
    · exact basisTuples_mem.1
    · exact basisTuples_mem.2.1
    · exact basisTuples_mem.2.2
  have hmem := hpoly s hs
  have hc0 : (fun i : Fin 3 => s i 0) = ![true, false, false] := by
    funext i; fin_cases i <;> rfl
  have hc1 : (fun i : Fin 3 => s i 1) = ![false, true, false] := by
    funext i; fin_cases i <;> rfl
  have hc2 : (fun i : Fin 3 => s i 2) = ![false, false, true] := by
    funext i; fin_cases i <;> rfl
  change (if m (fun i => s i 0) then 1 else 0) +
      (if m (fun i => s i 1) then 1 else 0) +
      (if m (fun i => s i 2) then 1 else 0) = 1 at hmem
  rw [hc0, hc1, hc2, (hm false true).2.2, (hm false true).2.1, (hm false true).1] at hmem
  norm_num at hmem

/-- **Universal Mal'tsev Refutation (`CSP3`):**
NO ternary operation `p` satisfying the Mal'tsev identities `IsMaltsevOp p` can be a polymorphism
of `oneInThreeRel`. -/
theorem oneInThree_refutes_maltsev (p : (Fin 3 → Bool) → Bool)
    (hp : IsMaltsevOp p) :
    ¬ IsPolymorphism p oneInThreeRel := by
  intro hpoly
  let s : Fin 3 → Fin 3 → Bool := ![basisTuple0, basisTuple1, basisTuple2]
  have hs : ∀ i : Fin 3, s i ∈ oneInThreeRel := by
    intro i
    fin_cases i
    · exact basisTuples_mem.1
    · exact basisTuples_mem.2.1
    · exact basisTuples_mem.2.2
  have hmem := hpoly s hs
  have hc0 : (fun i : Fin 3 => s i 0) = ![true, false, false] := by
    funext i; fin_cases i <;> rfl
  have hc2 : (fun i : Fin 3 => s i 2) = ![false, false, true] := by
    funext i; fin_cases i <;> rfl
  change (if p (fun i => s i 0) then 1 else 0) +
      (if p (fun i => s i 1) then 1 else 0) +
      (if p (fun i => s i 2) then 1 else 0) = 1 at hmem
  rw [hc0, hc2, (hp true false).1, (hp false true).2] at hmem
  cases p (fun i => s i 1) <;> simp at hmem

/-- **Complete 6-Way Schaefer Polymorphism Barrier for `1-in-3-SAT`:**
simultaneously rules out `0`-valid, `1`-valid, `AND`, `OR`, every majority polymorphism, and every
Mal'tsev polymorphism. -/
theorem oneInThree_complete_schaefer_barrier :
    (fun _ : Fin 3 => false) ∉ oneInThreeRel ∧
    (fun _ : Fin 3 => true) ∉ oneInThreeRel ∧
    ¬ IsPolymorphism boolAnd2 oneInThreeRel ∧
    ¬ IsPolymorphism boolOr2 oneInThreeRel ∧
    (∀ m : (Fin 3 → Bool) → Bool, IsMajorityOp m → ¬ IsPolymorphism m oneInThreeRel) ∧
    (∀ p : (Fin 3 → Bool) → Bool, IsMaltsevOp p → ¬ IsPolymorphism p oneInThreeRel) :=
  ⟨oneInThree_not_const_false, oneInThree_not_const_true,
    oneInThree_refutes_and, oneInThree_refutes_or,
    oneInThree_refutes_majority, oneInThree_refutes_maltsev⟩

end SchaeferBarrier

/-! ## Section 3: The Tetrahedron `1-in-3-SAT` Cohomology / LP / `𝔽₂` Mirage Wall (`CSP4`) -/

section TetrahedronMirageWall

/-- The 4-variable, 4-face tetrahedron hypergraph on `Fin 4`:
`{0, 1, 2}`, `{0, 1, 3}`, `{0, 2, 3}`, `{1, 2, 3}`. -/
def tetraFaces : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]

/-- **Pairwise 2-Consistency of `oneInThreeRel` on Every Face Overlap:**
every pair `(b₁, b₂)` of Booleans with at most one `true` extends to a valid local section in
`oneInThreeRel` on ANY pair of distinct face positions `j₁ ≠ j₂` (so every edge `{u, v}` of the
tetrahedron carries the identical non-empty 2-consistent marginal `{(0,0), (0,1), (1,0)}`). -/
theorem tetrahedron_pairwise_2consistent (j₁ j₂ : Fin 3) (hne : j₁ ≠ j₂)
    (b₁ b₂ : Bool) (hle : (if b₁ then 1 else 0) + (if b₂ then 1 else 0) ≤ (1 : ℕ)) :
    ∃ t ∈ oneInThreeRel, t j₁ = b₁ ∧ t j₂ = b₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all only [ne_eq, not_true_eq_false] <;>
    cases b₁ <;> cases b₂ <;> simp_all only [ ↓reduceIte, Nat.reduceAdd, Nat.not_ofNat_le_one]
  all_goals
    first
    | exact ⟨basisTuple0, basisTuples_mem.1, rfl, rfl⟩
    | exact ⟨basisTuple1, basisTuples_mem.2.1, rfl, rfl⟩
    | exact ⟨basisTuple2, basisTuples_mem.2.2, rfl, rfl⟩

/-- **Real `[0, 1]⁴` Cellular-Sheaf / LP Satisfaction (`x = (1/3, 1/3, 1/3, 1/3)`):** -/
theorem tetrahedron_real_lp_satisfiable :
    ∃ x_lp : Fin 4 → ℝ,
      (∀ v : Fin 4, 0 ≤ x_lp v ∧ x_lp v ≤ 1) ∧
      ∀ f : Fin 4,
        x_lp (tetraFaces f 0) + x_lp (tetraFaces f 1) + x_lp (tetraFaces f 2) = 1 := by
  refine ⟨fun _ => (1 / 3 : ℝ), fun _ => by norm_num, fun _ => by norm_num⟩

/-- **Affine `ZMod 2` Parity Satisfaction (`x = (1, 1, 1, 1)`):** -/
theorem tetrahedron_zmod2_satisfiable :
    ∃ x_mod2 : Fin 4 → ZMod 2,
      ∀ f : Fin 4,
        x_mod2 (tetraFaces f 0) + x_mod2 (tetraFaces f 1) + x_mod2 (tetraFaces f 2) = 1 := by
  have h1 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  exact ⟨fun _ => 1, fun _ => h1⟩

/-- **Strict `ℤ`-Linear Unsatisfiability (`3 ∑ x_v = 4` obstruction):** -/
theorem tetrahedron_int_unsatisfiable (x_int : Fin 4 → ℤ) :
    ¬ ∀ f : Fin 4,
      x_int (tetraFaces f 0) + x_int (tetraFaces f 1) + x_int (tetraFaces f 2) = 1 := by
  intro hall
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  have h3 := hall 3
  simp [tetraFaces] at h0 h1 h2 h3
  have hsum : 3 * (x_int 0 + x_int 1 + x_int 2 + x_int 3) = 4 := by linarith
  omega

/-- **Strict Boolean Presheaf `CSPGlobalSections = ∅`:** -/
theorem tetrahedron_bool_unsatisfiable :
    CSPGlobalSections tetraFaces (fun _ => oneInThreeRel) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  apply tetrahedron_int_unsatisfiable (fun v => if x v then (1 : ℤ) else 0)
  intro f
  have hf : (if x (tetraFaces f 0) then 1 else 0) +
      (if x (tetraFaces f 1) then 1 else 0) +
      (if x (tetraFaces f 2) then 1 else 0) = (1 : ℕ) := hx f
  have hf_cast : ((if x (tetraFaces f 0) then (1 : ℕ) else 0) : ℤ) +
      ((if x (tetraFaces f 1) then (1 : ℕ) else 0) : ℤ) +
      ((if x (tetraFaces f 2) then (1 : ℕ) else 0) : ℤ) = (1 : ℤ) := by
    exact_mod_cast hf
  rcases hx0 : x (tetraFaces f 0) <;> rcases hx1 : x (tetraFaces f 1) <;>
    rcases hx2 : x (tetraFaces f 2) <;> simp_all

/-- **The Tetrahedron `1-in-3-SAT` Mirage Theorem (`CSP4`):**
real `[0, 1]⁴` cellular-sheaf LP satisfiability and `ZMod 2` Gaussian-elimination satisfiability
BOTH hold simultaneously on `tetraFaces`, yet `ℤ`-linear equations and discrete `CSPGlobalSections`
are strictly unsatisfiable (`= ∅`). -/
theorem tetrahedron_lp_zmod2_mirage_vs_unsat :
    (∃ x_lp : Fin 4 → ℝ,
      (∀ v : Fin 4, 0 ≤ x_lp v ∧ x_lp v ≤ 1) ∧
      ∀ f : Fin 4,
        x_lp (tetraFaces f 0) + x_lp (tetraFaces f 1) + x_lp (tetraFaces f 2) = 1) ∧
    (∃ x_mod2 : Fin 4 → ZMod 2,
      ∀ f : Fin 4,
        x_mod2 (tetraFaces f 0) + x_mod2 (tetraFaces f 1) + x_mod2 (tetraFaces f 2) = 1) ∧
    (∀ x_int : Fin 4 → ℤ,
      ¬ ∀ f : Fin 4,
        x_int (tetraFaces f 0) + x_int (tetraFaces f 1) + x_int (tetraFaces f 2) = 1) ∧
    CSPGlobalSections tetraFaces (fun _ => oneInThreeRel) = ∅ :=
  ⟨tetrahedron_real_lp_satisfiable, tetrahedron_zmod2_satisfiable,
    tetrahedron_int_unsatisfiable, tetrahedron_bool_unsatisfiable⟩

end TetrahedronMirageWall

end FormalMathematics.Descent.SheafCSPCohomologyAndPolymorphismWall
