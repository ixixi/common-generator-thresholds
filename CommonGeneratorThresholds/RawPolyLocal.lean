module

public import CommonGeneratorThresholds.RawPolyDefs
public import CommonGeneratorThresholds.RawGrade

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open InvariantTensorRank Tensor
open scoped Classical

variable {ι A B : Type} [Fintype ι] [Fintype A] [Fintype B]

/-- A local matrix on one leg, with the identity on every other leg. -/
theorem apply_axis_le (P : RawPoint ι) (X : (ι → A) → ℚ) (i : ι) (R : A → A → ℚ) :
    P.eval (fun x : ι → A => ∑ t, X (Function.update x i t) * R (x i) t) ≤ P.eval X := by
  let M (k : ι) (x y : A) : ℚ :=
    if k = i then R x y else if y = x then 1 else 0
  refine le_trans (le_of_eq ?_) (P.restriction X M)
  apply congrArg (P.eval (I := fun _ => A))
  funext x
  unfold localMap
  have h (y : ι → A) :
      (∏ k, M k (x k) (y k)) =
        ∑ t, if y = Function.update x i t then R (x i) t else 0 := by
    rw [Fintype.sum_eq_single (y i)]
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [M, ite_true]
      by_cases hy : y = Function.update x i (y i)
      · rw [ite_eq_left hy, Finset.prod_eq_one, mul_one]
        intro k hk
        have hki := (Finset.mem_erase.mp hk).1
        have he : y k = x k := (congrFun hy k).trans (Function.update_of_ne hki _ _)
        simp [hki, he]
      rw [ite_eq_right hy]
      have hn : ∃ k, k ≠ i ∧ y k ≠ x k := by
        by_contra! he
        apply hy
        funext k
        by_cases hk : k = i
        · simp [hk]
        rw [Function.update_of_ne hk, he k hk]
      obtain ⟨k,hk,hne⟩ := hn
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩) (by simp [hk,hne]))
    intro t ht
    exact ite_eq_right fun he => ht (by simpa using (congrFun he i).symm)
  simp_rw [h, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := Finset.univ (α := ι → A))]
  simp

/-- Select a coordinate on each leg and suppress invalid local indices. -/
theorem select_le (P : RawPoint ι) (X : (ι → A) → ℚ) (f : ι → B → A)
    (p : ι → B → Prop) :
    P.eval (fun x : ι → B => if ∀ k, p k (x k) then X (fun k => f k (x k)) else 0) ≤
      P.eval X := by
  let M (k : ι) (x : B) (y : A) : ℚ := if p k x ∧ y = f k x then 1 else 0
  refine le_trans (le_of_eq ?_) (P.restriction X M)
  apply congrArg (P.eval (I := fun _ => B))
  funext x
  simp only [localMap, M, Finset.prod_boole, Finset.mem_univ, true_implies, mul_ite,
    mul_one, mul_zero, forall_and]
  rw [Fintype.sum_eq_single (fun k => f k (x k))]
  · simp
  intro y hy
  exact ite_eq_right (fun h => hy (funext h.2))

/-- An integer grading supported on two distinguished legs. -/
theorem pair_grade_le (P : RawPoint ι) {i j : ι} (_hij : i ≠ j) (X : (ι → A) → ℚ)
    (u v : A → ℤ) (h : ∀ x, X x ≠ 0 → 0 ≤ u (x i) + v (x j)) :
    P.eval (fun x => if u (x i) + v (x j) = 0 then X x else 0) ≤ P.eval X := by
  let w (k : ι) (a : A) := (if i = k then u a else 0) + if j = k then v a else 0
  have hw (x : ι → A) : ∑ k, w k (x k) = u (x i) + v (x j) := by
    simp [w,Finset.sum_add_distrib]
  simpa only [hw] using P.grade_le X w (fun x hx => (hw x).symm ▸ h x hx)

variable {i j : ι} {L : ℕ}

/-- Separate the distinguished input from the sum of shared degrees. -/
theorem poly_pair (hij : i ≠ j) (d : ι → ℕ) (n : ℕ) (x : ι → Fin L) :
    poly i (Function.update d j n) L x =
      if (∀ k, k ≠ i → k ≠ j → (x k).val ≤ d k) ∧ (x j).val ≤ n ∧
          (x i).val = rest i j (fun k => (x k).val) + (x j).val then 1 else 0 := by
  unfold poly width rest
  rw [← Finset.sum_erase_add _ (fun k => (x k).val)
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  refine if_congr ⟨fun h => ⟨?_, ?_, h.2⟩, fun h => ⟨?_, h.2.2⟩⟩ rfl rfl
  · exact fun k hi hj => by simpa only [Function.update_of_ne hj] using h.1 k hi
  · simpa only [Function.update_self] using h.1 j hij.symm
  intro k hi
  by_cases hj : k = j
  · simpa [hj] using h.2.1
  rw [Function.update_of_ne hj]
  exact h.1 k hi hj

theorem shared_le {d e : ι → ℕ} (h : ∀ k, k ≠ i → k ≠ j → e k ≤ d k) :
    rest i j e ≤ rest i j d := by
  refine Finset.sum_le_sum fun k hk => ?_
  have h₁ := Finset.mem_erase.mp hk
  exact h k (Finset.mem_erase.mp h₁.2).1 h₁.1

end CommonGeneratorThresholds.CP
