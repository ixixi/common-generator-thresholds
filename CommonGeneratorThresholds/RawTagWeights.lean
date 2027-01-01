module

public import CommonGeneratorThresholds.RawPolyBound

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP.Separation
open scoped Classical

variable {ι : Type} [Fintype ι] {i j : ι} {M : ℕ}

def shared (i j : ι) := (Finset.univ.erase i).erase j

theorem mem_shared {k : ι} : k ∈ shared i j ↔ k ≠ i ∧ k ≠ j := by
  simp [shared, and_comm]

theorem split_sum {R : Type} [AddCommMonoid R] (hij : i ≠ j) (a : ι → R) :
    ∑ k, a k = (∑ k ∈ shared i j, a k) + a j + a i := by
  unfold shared
  rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
    Finset.sum_erase_add _ _ (Finset.mem_univ _)]

/-- The shared digits must add to the output degree, after adding the digit
at the other tagged site. -/
def balanced (i j : ι) (g u : ι → Fin M) : Prop :=
  (shared i j).card * (g i).val + (u i).val =
    (∑ k ∈ shared i j, (g k).val) + (u j).val

def charge (i j k : ι) (g u : Fin M) : ℤ :=
  if k = i then -((shared i j).card : ℤ) * (g.val : ℤ)^2 - 2 * g.val * (u.val : ℤ)
  else if k = j then 2 * g.val * (u.val : ℤ)
  else (g.val : ℤ)^2

/-- The integer grading has no cross terms between different sites. -/
theorem charge_sum (hij : i ≠ j) (g u : ι → Fin M)
    (he : g i = g j) (hb : balanced i j g u) :
    ∑ k, charge i j k (g k) (u k) =
      ∑ k ∈ shared i j, ((g k).val - ((g i).val : ℤ)) ^ 2 := by
  have hb' : ((shared i j).card : ℤ) * (g i).val + (u i).val =
      (∑ k ∈ shared i j, ((g k).val : ℤ)) + (u j).val := by
    unfold balanced at hb
    exact_mod_cast hb
  have hs : ∑ k ∈ shared i j, charge i j k (g k) (u k) =
      ∑ k ∈ shared i j, ((g k).val : ℤ)^2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hki,hkj⟩ := mem_shared.mp hk
    simp [charge,hki,hkj]
  rw [split_sum hij, hs]
  simp only [charge, ite_eq_left, ite_eq_right hij.symm, ← he]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linear_combination -2 * ((g i).val : ℤ) * hb'

theorem charge_zero_iff (hij : i ≠ j) (g u : ι → Fin M)
    (he : g i = g j) (hb : balanced i j g u) :
    ∑ k, charge i j k (g k) (u k) = 0 ↔ ∀ k, g k = g i := by
  rw [charge_sum hij g u he hb, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h k
    by_cases hki : k = i
    · rw [hki]
    by_cases hkj : k = j
    · rw [hkj, he]
    have hv := h k (mem_shared.mpr ⟨hki,hkj⟩)
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hv))
  intro h k _
  rw [h k]
  simp

theorem balanced_iff (g u : ι → Fin M) (h : ∀ k, g k = g i) :
    balanced i j g u ↔ u i = u j := by
  unfold balanced
  have he : (∑ k ∈ shared i j, (g k).val) = (shared i j).card * (g i).val := by
    simp [Finset.sum_congr (s₁ := shared i j) (s₂ := shared i j) rfl
      (fun k _ => congrArg Fin.val (h k))]
  rw [he, Nat.add_left_cancel_iff, Fin.ext_iff]

end CommonGeneratorThresholds.CP.Separation
