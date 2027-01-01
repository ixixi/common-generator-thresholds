module

public import CommonGeneratorThresholds.RawPolyRow

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical
open OAI.LinearAlgebra.TensorSpectrum

variable {ι : Type} [Fintype ι]

private theorem rooted {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (h : x ^ p ≤ y) :
    x ≤ y ^ (1 / p) := by
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h (one_div_pos.mpr hp).le
  rwa [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one] at hh

/-- For the two distinguished legs the charge of the binary diagonal cancels
the exponent in the optimized tag inequality. The three-sector comparison
uses the opposite orientation in its middle sector. -/
theorem rows_of_blocks (P : RawPoint ι)
    (ht : ∀ {s L : ℕ} {i j : ι}, i ≠ j → 0 < P.profile {i,j} → 0 < s →
      ∀ A : Fin s → (ι → Fin L) → ℚ, (∀ k, 0 < P.eval (A k)) →
      (∑ k, P.eval (A k) ^ (1 / P.profile {i,j})) ^ P.profile {i,j} ≤ P.eval (tag i j A))
    (hd : ∀ {i j : ι}, i ≠ j → ∀ (d : ι → ℕ) (n : ℕ),
      let L := rest i j d + n + 3
      P.eval (tag i j ![poly i (Function.update d j (n+2)) L, poly i (Function.update d j n) L]) ≤
        (2 : ℝ) ^ P.profile {i,j} * value P i (Function.update d j (n+1)))
    (hb : ∀ {i j : ι}, i ≠ j → ∀ (d : ι → ℕ) (n : ℕ),
      let L := rest i j d + n + 1
      P.eval (tag i j ![poly i (Function.update d j n) L, poly j (Function.update d i n) L,
        poly i (Function.update d j n) L]) ≤ value P i (Function.update d j (3*n + rest i j d + 2))) :
    PolyRows P := by
  intro i j hij hp d
  have he (n : ℕ) : 0 < value P i (Function.update d j n) := value_pos _ _ _
  refine ⟨fun n => Real.rpow_pos_of_pos (he n) _, ?_, ?_⟩
  · apply antitone_nat_of_succ_le
    intro n
    let L := rest i j d + n + 3
    have h₀ := poly_eval P i (Function.update d j n)
      (show width i (Function.update d j n) < L by rw [width_update hij]; unfold L; omega)
    have h₂ := poly_eval P i (Function.update d j (n+2))
      (show width i (Function.update d j (n+2)) < L by rw [width_update hij]; unfold L; omega)
    have ht' := ht hij hp (by decide : 0 < 2)
      ![poly i (Function.update d j (n+2)) L, poly i (Function.update d j n) L] (by
        intro k
        fin_cases k
        · exact (he (n+2)).trans_eq h₂.symm
        · exact (he n).trans_eq h₀.symm)
    have hh := ht'.trans (hd hij d n)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h₂, h₀] at hh
    have hr := rooted hp (add_nonneg (Real.rpow_nonneg (he _).le _)
      (Real.rpow_nonneg (he _).le _)) hh
    rw [Real.mul_rpow (by positivity) (he _).le, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hp.ne', Real.rpow_one] at hr
    simp only [rowDifference,oriented, Nat.add_assoc, Nat.reduceAdd]
    linarith only [hr]
  · intro n
    let L := rest i j d + n + 1
    have h₁ := poly_eval P i (Function.update d j n)
      (show width i (Function.update d j n) < L by rw [width_update hij]; unfold L; omega)
    have h₂ := poly_eval P j (Function.update d i n)
      (show width j (Function.update d i n) < L by
        rw [width_update hij.symm, rest_comm j i]; unfold L; omega)
    have he' := value_pos P j (Function.update d i n)
    have ht' := ht hij hp (by decide : 0 < 3)
      ![poly i (Function.update d j n) L, poly j (Function.update d i n) L,
        poly i (Function.update d j n) L] (by
        intro k
        fin_cases k
        · exact (he n).trans_eq h₁.symm
        · exact he'.trans_eq h₂.symm
        · exact (he n).trans_eq h₁.symm)
    have hh := ht'.trans (hb hij d n)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h₁,h₂] at hh
    have hr := rooted hp (add_nonneg (add_nonneg (Real.rpow_nonneg (he n).le _)
      (Real.rpow_nonneg he'.le _)) (Real.rpow_nonneg (he n).le _)) hh
    unfold oriented
    rw [Set.pair_comm j i]
    linarith only [hr]

end CommonGeneratorThresholds.CP
