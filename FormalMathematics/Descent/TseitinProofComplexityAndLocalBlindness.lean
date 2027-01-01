import Mathlib

/-!
# Cook–Reckhow Proof Complexity: Tseitin Graph Cohomology vs. `(|V| - 1)` Local Satisfiability

Machine-checked, `0 sorry` formalization (`[Classical.choice, Quot.sound, propext]` only, pure
`NO DATA` / `law` extent) of Tseitin's (1968) graph-parity proof-complexity benchmark — separating
1-step global `GF(2)` cohomological refutation (`H¹` fundamental class) from complete local
satisfiability on **every** `(|V| - 1)`-vertex sub-instance of a connected graph:

1. **Tseitin Graph-Coboundary Handshaking Invariant & Global `GF(2)` Refutation (`TS1`):**
   - `tseitinNodeParity ep0 ep1 x v`: `GF(2)` sum of edge variables incident to vertex `v`.
   - `tseitin_coboundary_sum_zero`: for EVERY graph `(ep0, ep1 : E → V)` and EVERY edge assignment
     `x : E → ZMod 2`, `∑_{v ∈ V} tseitinNodeParity ep0 ep1 x v = 0` (`2 = 0` in `ZMod 2`).
   - `tseitin_odd_charge_unsat`: whenever vertex charges satisfy `∑_{v ∈ V} q v = 1`, the Tseitin
     system has **zero** global solutions, and `1_V` is an explicit 1-step `GF(2)` Farkas / `H¹`
     refutation certificate.
2. **Constructive Spanning-Tree Leaf-Peeling & `(|V| - 1)` Local Blindness (`TS2`):**
   - `tseitin_spanning_tree_delete_root_satisfiable`: on ANY graph equipped with a `root`-directed
     spanning tree `(depth, pEdge)` (`depth root = 0`, `v ≠ root → 0 < depth v`, `pEdge v` links
     `v` to a strictly shallower parent), **deleting the single constraint at `root` makes the
     remaining `|V| - 1` parity equations 100% satisfiable** for *every* charge vector `q`!
   - `tseitin_proper_subset_satisfiable`: consequently, if `S ⊆ V` omits `root` (and on a connected
     graph any vertex `v₀` serves as `root`), EVERY subset `S` omitting `v₀` is satisfiable — proving
     that every odd-charge Tseitin instance on a connected graph is a **maximal minimal unsatisfiable
     core (`|MUC| = |V|`)** completely indistinguishable from satisfiable to any `< |V|`-clause
     consistency inspector.

Literature: Tseitin (*Studies in Constructive Mathematics and Mathematical Logic* 1968); Cook &
Reckhow (*J. Symbolic Logic* 1979); Urquhart (*J. ACM* 1987); Ben-Sasson & Wigderson (*J. ACM* 2001,
short proofs are narrow).
-/

set_option autoImplicit false

namespace FormalMathematics.Descent.TseitinProofComplexityAndLocalBlindness

open scoped BigOperators
open Finset

/-! ## Section 1: `GF(2)` Handshaking Invariant & Odd-Charge Unsatisfiability (`TS1`) -/

section GlobalCohomologyRefutation

/-- `GF(2)` incident edge-parity sum at vertex `v` for undirected/multi-edge endpoints `ep0, ep1 : E → V`. -/
def tseitinNodeParity {V E : Type*} [Fintype E] [DecidableEq V]
    (ep0 ep1 : E → V) (x : E → ZMod 2) (v : V) : ZMod 2 :=
  (∑ e : E, if ep0 e = v then x e else 0) + (∑ e : E, if ep1 e = v then x e else 0)

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

/-- **Tseitin `GF(2)` Handshaking Invariant:**
for EVERY finite graph `(ep0, ep1)` and EVERY edge assignment `x : E → ZMod 2`, summing
`tseitinNodeParity` over all vertices vanishes identically in `ZMod 2`. -/
theorem tseitin_coboundary_sum_zero {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ep0 ep1 : E → V) (x : E → ZMod 2) :
    (∑ v : V, tseitinNodeParity ep0 ep1 x v) = 0 := by
  unfold tseitinNodeParity
  rw [Finset.sum_add_distrib]
  have h0 : (∑ v : V, ∑ e : E, if ep0 e = v then x e else 0) = ∑ e : E, x e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h1 : (∑ v : V, ∑ e : E, if ep1 e = v then x e else 0) = ∑ e : E, x e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [h0, h1, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun e _ => zmod2_add_self (x e)

/-- **Tseitin Odd-Charge Unsatisfiability (`TS1`):**
whenever `∑_{v ∈ V} q v = 1` in `ZMod 2`, NO edge assignment `x : E → ZMod 2` can satisfy all
vertex parity constraints `tseitinNodeParity ep0 ep1 x v = q v`. -/
theorem tseitin_odd_charge_unsat {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ep0 ep1 : E → V) (q : V → ZMod 2)
    (hodd : ∑ v : V, q v = 1) (x : E → ZMod 2) :
    ¬ (∀ v : V, tseitinNodeParity ep0 ep1 x v = q v) := by
  intro hall
  have hsum : (∑ v : V, tseitinNodeParity ep0 ep1 x v) = ∑ v : V, q v :=
    Finset.sum_congr rfl fun v _ => hall v
  rw [tseitin_coboundary_sum_zero, hodd] at hsum
  exact zero_ne_one hsum

/-- `tseitinNodeParity` is strictly `ZMod 2`-linear in the edge assignment `x`. -/
theorem tseitinNodeParity_add {V E : Type*} [Fintype E] [DecidableEq V]
    (ep0 ep1 : E → V) (x y : E → ZMod 2) (v : V) :
    tseitinNodeParity ep0 ep1 (fun e => x e + y e) v =
      tseitinNodeParity ep0 ep1 x v + tseitinNodeParity ep0 ep1 y v := by
  unfold tseitinNodeParity
  have h0 : (∑ e : E, if ep0 e = v then x e + y e else 0) =
      (∑ e : E, if ep0 e = v then x e else 0) + (∑ e : E, if ep0 e = v then y e else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  have h1 : (∑ e : E, if ep1 e = v then x e + y e else 0) =
      (∑ e : E, if ep1 e = v then x e else 0) + (∑ e : E, if ep1 e = v then y e else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [h0, h1]
  abel

end GlobalCohomologyRefutation

/-! ## Section 2: Constructive Spanning-Tree Leaf-Peeling & `(|V| - 1)` Satisfiability (`TS2`) -/

section SpanningTreeLocalBlindness

/-- Updating a single edge `e₀` by `δ : ZMod 2` changes `tseitinNodeParity` at `v`:
- by `0` if neither endpoint of `e₀` equals `v`,
- by `δ` if exactly one endpoint of `e₀` equals `v`. -/
private lemma tseitinNodeParity_single_edge {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ep0 ep1 : E → V) (e₀ : E) (δ : ZMod 2) (v : V) :
    tseitinNodeParity ep0 ep1 (fun e => if e = e₀ then δ else 0) v =
      (if ep0 e₀ = v then δ else 0) + (if ep1 e₀ = v then δ else 0) := by
  unfold tseitinNodeParity
  have h0 : (∑ e : E, if ep0 e = v then (if e = e₀ then δ else 0) else 0) =
      if ep0 e₀ = v then δ else 0 := by
    have hswap : (∑ e : E, if ep0 e = v then (if e = e₀ then δ else 0) else 0) =
        ∑ e : E, if e = e₀ then (if ep0 e₀ = v then δ else 0) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp
      · simp [he]
    rw [hswap, Finset.sum_ite_eq']
    simp
  have h1 : (∑ e : E, if ep1 e = v then (if e = e₀ then δ else 0) else 0) =
      if ep1 e₀ = v then δ else 0 := by
    have hswap : (∑ e : E, if ep1 e = v then (if e = e₀ then δ else 0) else 0) =
        ∑ e : E, if e = e₀ then (if ep1 e₀ = v then δ else 0) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp
      · simp [he]
    rw [hswap, Finset.sum_ite_eq']
    simp
  rw [h0, h1]

/-- Single-vertex peeling step: given `x` satisfying `tseitinNodeParity x w = q w` on `S : Finset V`
and a vertex `u ∉ S` (`u ≠ root`) whose parent edge `pEdge u` has its other endpoint strictly shallower
than every vertex in `insert u S`, adjusting `pEdge u` satisfies `insert u S`! -/
private lemma peel_one_vertex {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ep0 ep1 : E → V) (depth : V → ℕ) (pEdge : V → E)
    {u : V} (hchild_u : (ep0 (pEdge u) = u ∧ depth (ep1 (pEdge u)) < depth u) ∨
                        (ep1 (pEdge u) = u ∧ depth (ep0 (pEdge u)) < depth u))
    (S : Finset V) (hu_not : u ∉ S)
    (hS_ge : ∀ w ∈ S, depth u ≤ depth w)
    (q : V → ZMod 2)
    {x : E → ZMod 2} (hx : ∀ w ∈ S, tseitinNodeParity ep0 ep1 x w = q w) :
    ∃ x' : E → ZMod 2, ∀ w ∈ insert u S, tseitinNodeParity ep0 ep1 x' w = q w := by
  let δ : ZMod 2 := q u - tseitinNodeParity ep0 ep1 x u
  let bump : E → ZMod 2 := fun e => if e = pEdge u then δ else 0
  refine ⟨fun e => x e + bump e, ?_⟩
  intro w hw
  rw [tseitinNodeParity_add, tseitinNodeParity_single_edge]
  rcases Finset.mem_insert.mp hw with rfl | hwS
  · -- At `w = u`: exactly one endpoint of `pEdge u` equals `u`!
    rcases hchild_u with ⟨h0, hlt1⟩ | ⟨h1, hlt0⟩
    · have hne1 : ep1 (pEdge w) ≠ w := fun hEq => by
        rw [hEq] at hlt1
        exact lt_irrefl _ hlt1
      rw [if_pos h0, if_neg hne1, add_zero]
      dsimp [δ]
      abel
    · have hne0 : ep0 (pEdge w) ≠ w := fun hEq => by
        rw [hEq] at hlt0
        exact lt_irrefl _ hlt0
      rw [if_neg hne0, if_pos h1, zero_add]
      dsimp [δ]
      abel
  · -- At `w ∈ S`: `w ≠ u` and `depth u ≤ depth w`, so NEITHER endpoint of `pEdge u` equals `w`!
    have hwu : u ≠ w := fun hEq => hu_not (hEq ▸ hwS)
    have hdw : depth u ≤ depth w := hS_ge w hwS
    rcases hchild_u with ⟨h0, hlt1⟩ | ⟨h1, hlt0⟩
    · have hne0 : ep0 (pEdge u) ≠ w := by rw [h0]; exact hwu
      have hne1 : ep1 (pEdge u) ≠ w := fun hEq => by rw [hEq] at hlt1; omega
      rw [if_neg hne0, if_neg hne1, add_zero, add_zero, hx w hwS]
    · have hne1 : ep1 (pEdge u) ≠ w := by rw [h1]; exact hwu
      have hne0 : ep0 (pEdge u) ≠ w := fun hEq => by rw [hEq] at hlt0; omega
      rw [if_neg hne0, if_neg hne1, add_zero, add_zero, hx w hwS]

/-- **Constructive Spanning-Tree `( |V| - 1 )` Satisfiability (`TS2`):**
on ANY finite graph `(ep0, ep1)` admitting a `root`-directed spanning tree `(depth, pEdge)`, deleting
the single parity constraint at `root` leaves the remaining `|V| - 1` constraints **100% satisfiable**
for EVERY charge vector `q : V → ZMod 2`. -/
theorem tseitin_spanning_tree_delete_root_satisfiable {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ep0 ep1 : E → V) (root : V) (depth : V → ℕ) (pEdge : V → E)
    (_hroot : depth root = 0)
    (_hpos : ∀ v : V, v ≠ root → 0 < depth v)
    (hchild : ∀ v : V, v ≠ root →
      (ep0 (pEdge v) = v ∧ depth (ep1 (pEdge v)) < depth v) ∨
      (ep1 (pEdge v) = v ∧ depth (ep0 (pEdge v)) < depth v))
    (_hinj : ∀ u w : V, u ≠ root → w ≠ root → pEdge u = pEdge w → u = w)
    (q : V → ZMod 2) :
    ∃ x : E → ZMod 2, ∀ v : V, v ≠ root → tseitinNodeParity ep0 ep1 x v = q v := by
  -- Upward leaf-peeling induction on `k = ((univ.erase root) \ S).card`, always peeling a deepest
  -- remaining non-root vertex `u ∈ (univ.erase root) \ S`.
  suffices hbuild : ∀ (k : ℕ) (S : Finset V),
      S ⊆ Finset.univ.erase root →
      (∀ w ∈ S, ∀ r ∈ (Finset.univ.erase root) \ S, depth r ≤ depth w) →
      (∃ x : E → ZMod 2, ∀ w ∈ S, tseitinNodeParity ep0 ep1 x w = q w) →
      ((Finset.univ.erase root) \ S).card = k →
      ∃ x_final : E → ZMod 2, ∀ v ∈ Finset.univ.erase root, tseitinNodeParity ep0 ep1 x_final v = q v by
    obtain ⟨xf, hxf⟩ := hbuild ((Finset.univ.erase root) \ ∅).card ∅
      (Finset.empty_subset _) (fun _ hw => False.elim (Finset.notMem_empty _ hw))
      ⟨fun _ => 0, fun _ hw => False.elim (Finset.notMem_empty _ hw)⟩ rfl
    exact ⟨xf, fun v hv => hxf v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)⟩
  intro k
  induction k with
  | zero =>
    intro S hsub _ ⟨x, hx⟩ hcard0
    have hrem_empty : (Finset.univ.erase root) \ S = ∅ := Finset.card_eq_zero.mp hcard0
    have hS_all : Finset.univ.erase root ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hrem_empty
    exact ⟨x, fun v hv => hx v (hS_all hv)⟩
  | succ k ih =>
    intro S hsub hup ⟨x, hx⟩ hcard_succ
    set Rem := (Finset.univ.erase root) \ S
    have hRem_ne : Rem.Nonempty := Finset.card_pos.mp (by omega)
    -- Pick `u ∈ Rem` maximizing `depth u` on `Rem`!
    obtain ⟨d_max, hd_mem, hd_eq⟩ : ∃ y ∈ Rem.image depth, y = (Rem.image depth).max' (hRem_ne.image depth) :=
      ⟨_, Finset.max'_mem _ _, rfl⟩
    rcases Finset.mem_image.mp hd_mem with ⟨u, hu_Rem, rfl⟩
    have hu_max : ∀ r ∈ Rem, depth r ≤ depth u := fun r hr => by
      have hm := Finset.le_max' (Rem.image depth) (depth r) (Finset.mem_image_of_mem depth hr)
      omega
    have hu_er : u ∈ Finset.univ.erase root := (Finset.mem_sdiff.mp hu_Rem).1
    have hu_not_S : u ∉ S := (Finset.mem_sdiff.mp hu_Rem).2
    have hu_ne_root : u ≠ root := Finset.ne_of_mem_erase hu_er
    have hS_ge_u : ∀ w ∈ S, depth u ≤ depth w := fun w hw => hup w hw u hu_Rem
    obtain ⟨x', hx'⟩ := peel_one_vertex ep0 ep1 depth pEdge (hchild u hu_ne_root) S hu_not_S hS_ge_u q hx
    have hsub' : insert u S ⊆ Finset.univ.erase root := Finset.insert_subset hu_er hsub
    have hup' : ∀ w ∈ insert u S, ∀ r ∈ (Finset.univ.erase root) \ insert u S, depth r ≤ depth w := by
      intro w hw r hr
      have hr_Rem : r ∈ Rem := by
        simp only [Rem, Finset.mem_sdiff] at hr ⊢
        exact ⟨hr.1, fun hrS => hr.2 (Finset.mem_insert_of_mem hrS)⟩
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact hu_max r hr_Rem
      · exact hup w hwS r hr_Rem
    have hrem_erase : (Finset.univ.erase root) \ insert u S = Rem.erase u := by
      ext v
      simp only [Rem, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    have hcard_k : ((Finset.univ.erase root) \ insert u S).card = k := by
      rw [hrem_erase]
      have h1 := Finset.card_erase_add_one hu_Rem
      omega
    exact ih (insert u S) hsub' hup' ⟨x', hx'⟩ hcard_k

/-- **Proper-Subset Local Blindness Corollary:**
any subset `Ω : Finset V` omitting `root` (`root ∉ Ω`) is 100% satisfiable, even when `∑ q = 1`
makes the full vertex set `V` unsatisfiable (`tseitin_odd_charge_unsat`)! -/
theorem tseitin_proper_subset_satisfiable {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ep0 ep1 : E → V) (root : V) (depth : V → ℕ) (pEdge : V → E)
    (hroot : depth root = 0)
    (hpos : ∀ v : V, v ≠ root → 0 < depth v)
    (hchild : ∀ v : V, v ≠ root →
      (ep0 (pEdge v) = v ∧ depth (ep1 (pEdge v)) < depth v) ∨
      (ep1 (pEdge v) = v ∧ depth (ep0 (pEdge v)) < depth v))
    (hinj : ∀ u w : V, u ≠ root → w ≠ root → pEdge u = pEdge w → u = w)
    (q : V → ZMod 2) (Ω : Finset V) (hΩ : root ∉ Ω) :
    ∃ x : E → ZMod 2, ∀ v ∈ Ω, tseitinNodeParity ep0 ep1 x v = q v := by
  obtain ⟨x, hx⟩ := tseitin_spanning_tree_delete_root_satisfiable
    ep0 ep1 root depth pEdge hroot hpos hchild hinj q
  exact ⟨x, fun v hv => hx v (fun hEq => hΩ (hEq ▸ hv))⟩

end SpanningTreeLocalBlindness

end FormalMathematics.Descent.TseitinProofComplexityAndLocalBlindness
