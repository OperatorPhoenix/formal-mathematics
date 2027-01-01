import FormalMathematics.TensorSpectrum.EuclideanAsymptoticSpectrum

/-!
# Exact size of the two terms in the exterior relocation formula

The identity A+B=I hides large opposite contributions. On coefficients i ∈ S
and inputs bounded by one, the largest possible absolute error on scaling A
by 1+ε is |ε| (Q - |S|). A single input family attains every such bound.
The parameter Q counts basis indices. This is an exterior algebra result.
-/

namespace FormalMathematics.TensorSpectrum.ExteriorCancellation

open FormalMathematics.TensorSpectrum.EuclideanAsymptoticSpectrum

variable {Q : ℕ}

abbrev State (Q : ℕ) (R : Type*) := Finset (Fin Q) → R

section Ring

variable {R : Type*} [CommRing R]

/-- Insert before deleting. -/
def up (v : Fin Q → State Q R) (i : Fin Q) (S : Finset (Fin Q)) : R :=
  ∑ j : Fin Q, extDelete j (extCreate i (v j)) S

/-- Delete before inserting. -/
def down (v : Fin Q → State Q R) (i : Fin Q) (S : Finset (Fin Q)) : R :=
  ∑ j : Fin Q, extCreate i (extDelete j (v j)) S

theorem recover (v : Fin Q → State Q R) (i : Fin Q) (S : Finset (Fin Q)) :
    up v i S + down v i S = v i S :=
  car_one_index_relocation_sum i v S

/-- The shared input generating the second branch. -/
def contraction (v : Fin Q → State Q R) (S : Finset (Fin Q)) : R :=
  ∑ j : Fin Q, extDelete j (v j) S

theorem down_factor (v : Fin Q → State Q R) :
    down v = fun i => extCreate i (contraction v) := by
  funext i S
  by_cases hi : i ∈ S <;> simp [down, contraction, extCreate, hi, Finset.mul_sum]

/-- Exactly the missing indices contribute. -/
theorem count_complement (f : State Q R) (S : Finset (Fin Q)) :
    contraction (fun j => extCreate j f) S = ((Q - S.card : ℕ) : R) * f S := by
  unfold contraction
  have he (j : Fin Q) :
      extDelete j (extCreate j f) S = if j ∈ Sᶜ then f S else 0 := by
    by_cases hj : j ∈ S
    · simp [extDelete, hj]
    have h := car_anticommutation j j f S
    have h0 : extCreate j (extDelete j f) S = 0 := by simp [extCreate, hj]
    simpa [h0, hj] using h
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter (fun j => j ∈ Sᶜ)) = Sᶜ := by ext; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]

/-- On a family obtained by creation, the descending branch has gain Q-k+1. -/
theorem down_creation (f : State Q R) (i : Fin Q) (S : Finset (Fin Q)) :
    down (fun j => extCreate j f) i S =
      (((Q - S.card : ℕ) : R) + 1) * extCreate i f S := by
  rw [down_factor]
  by_cases hi : i ∈ S
  · have hcard : Q - (S.erase i).card = Q - S.card + 1 := by
      rw [Finset.card_erase_of_mem hi]
      have hc : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
      have hb : S.card ≤ Q := by simpa using S.card_le_univ
      omega
    simp only [extCreate, if_pos hi]
    change extSign (S.erase i) i * contraction (fun j => extCreate j f) (S.erase i) = _
    rw [count_complement, hcard, Nat.cast_add, Nat.cast_one]
    ring
  simp [extCreate, hi]

theorem up_creation (f : State Q R) (i : Fin Q) (S : Finset (Fin Q)) :
    up (fun j => extCreate j f) i S =
      -((Q - S.card : ℕ) : R) * extCreate i f S := by
  have h := recover (fun j => extCreate j f) i S
  rw [down_creation] at h
  rw [eq_sub_of_add_eq h]
  ring

/-- On each degree the second branch satisfies a quadratic relation. No
division by Q-k+1 is needed, even when this scalar is zero in R. -/
theorem down_squared (v : Fin Q → State Q R) (i : Fin Q) (S : Finset (Fin Q)) :
    down (down v) i S = (((Q - S.card : ℕ) : R) + 1) * down v i S := by
  rw [down_factor v]
  exact down_creation _ _ _

theorem edit_creation (f : State Q R) (i : Fin Q) (S : Finset (Fin Q)) (ε : R) :
    (1 + ε) * up (fun j => extCreate j f) i S + down (fun j => extCreate j f) i S =
      (1 - ε * ((Q - S.card : ℕ) : R)) * extCreate i f S := by
  rw [up_creation, down_creation]
  ring

end Ring

section Real

private theorem create_le_one (f : State Q ℝ) (hf : ∀ T, |f T| ≤ 1)
    (i : Fin Q) (S : Finset (Fin Q)) : |extCreate i f S| ≤ 1 := by
  by_cases h : i ∈ S
  · simpa [extCreate, extSign, h, abs_mul, abs_pow] using hf (S.erase i)
  simp [extCreate, h]

/-- A direct coefficient estimate for arbitrary inputs. -/
theorem up_bound (v : Fin Q → State Q ℝ) (hv : ∀ j T, |v j T| ≤ 1)
    (i : Fin Q) (S : Finset (Fin Q)) :
    |up v i S| ≤ ((Q - S.card : ℕ) : ℝ) := by
  have he : up v i S = ∑ j ∈ Sᶜ, extDelete j (extCreate i (v j)) S := by
    unfold up
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp at hj
    simp [extDelete, hj]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Sᶜ, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_compl.mp hj
      simpa [extDelete, h, extSign, abs_mul, abs_pow] using
        create_le_one (v j) (hv j) i (insert j S)
    _ = _ := by simp [Finset.card_compl]

/-- At every occupied coordinate, the maximum absolute drift equals
|ε| times the number of unused indices. The witness works simultaneously. -/
theorem sharp_edit (i : Fin Q) (S : Finset (Fin Q)) (hi : i ∈ S) (ε : ℝ) :
    IsGreatest {d : ℝ | ∃ v : Fin Q → State Q ℝ, (∀ j T, |v j T| ≤ 1) ∧
      d = |(1 + ε) * up v i S + down v i S - v i S|}
      (|ε| * ((Q - S.card : ℕ) : ℝ)) := by
  constructor
  · let f : State Q ℝ := fun _ => 1
    refine ⟨fun j => extCreate j f, fun j T => create_le_one f (by simp [f]) j T, ?_⟩
    rw [edit_creation, show ∀ a b : ℝ, (1 - a) * b - b = -(a * b) by intros; ring]
    simp [extCreate, hi, f, extSign, abs_neg, abs_mul, abs_pow]
  · rintro d ⟨v, hv, rfl⟩
    have h : (1 + ε) * up v i S + down v i S - v i S = ε * up v i S := by
      linarith only [recover v i S]
    rw [h, abs_mul]
    exact mul_le_mul_of_nonneg_left (up_bound v hv i S) (abs_nonneg ε)

/-- The 1% example as an actual exterior identity at degree one. -/
theorem singleton_201 (i : Fin 201) :
    let v : Fin 201 → State 201 ℝ := fun j => extCreate j (fun _ => 1)
    up v i {i} = -200 ∧ down v i {i} = 201 ∧
    (1 + 1/100) * up v i {i} + down v i {i} = -1 := by
  dsimp only
  rw [up_creation, down_creation]
  norm_num [extCreate, extSign]

end Real
end FormalMathematics.TensorSpectrum.ExteriorCancellation
