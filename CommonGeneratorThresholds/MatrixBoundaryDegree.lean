module

public import CommonGeneratorThresholds.MatrixBoundaryShape

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u

variable {x : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ} {n t j d q : ℕ} {c : ℝ}

theorem delta_split (x : ℕ → ℕ) (t : ℕ) :
    rowDelta x (t+1) =
      (∏ i ∈ Finset.range t, (x 0 + (i+1) - x (i+1))) * rowDelta (shiftedRows x) t := by
  unfold rowDelta
  rw [Finset.prod_range_succ']
  simp only [Finset.range_zero,Finset.prod_empty,mul_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_range_succ']
  simp [shiftedRows,mul_comm]
  left
  exact Finset.prod_congr rfl (fun _ _ => by omega)

theorem row_factorial_split (x : ℕ → ℕ) (t : ℕ) :
    rowFactorials x (t+1) = (x 0 + t).factorial * rowFactorials (shiftedRows x) t := by
  unfold rowFactorials
  rw [Finset.prod_range_succ']
  simp only [shiftedRows,Nat.sub_zero,← Nat.add_assoc,Nat.add_sub_cancel]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  omega

theorem row_factorial_pos (x : ℕ → ℕ) (t : ℕ) : 0 < rowFactorials x t :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- Apply Frobenius with exactly as many padded tail rows as tail boxes.
The first factorial in the denominator is then the numerator factorial. -/
theorem young_factor (H : YoungDegrees F) (hx : RowShape x n) (ht : n - x 0 = t) :
    F x * t.factorial = F (shiftedRows x) *
      ∏ i ∈ Finset.range t, (x 0 + (i+1) - x (i+1)) := by
  have hy : RowShape (shiftedRows x) t := ht ▸ shape_tail hx
  have hv := shape_vanish hy le_rfl
  have h1 := H.frobenius (t+1) hx hv
  have h2 := H.frobenius t hy hv
  have hh := shape_row_le hx 0
  rw [row_factorial_split,show x 0 + t = n by omega,delta_split,mul_left_comm] at h1
  have h3 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) h1
  apply Nat.eq_of_mul_eq_mul_right (row_factorial_pos (shiftedRows x) t)
  rw [mul_right_comm,h3,mul_right_comm (F (shiftedRows x)),h2]
  ring

theorem young_bounds (H : YoungDegrees F) (hx : RowShape x n) (ht : n - x 0 = t) :
    F (shiftedRows x) * (n - 2*t)^t ≤ F x * t.factorial ∧
    F x * t.factorial ≤ F (shiftedRows x) * n^t := by
  have hy : RowShape (shiftedRows x) t := ht ▸ shape_tail hx
  have h0 := shape_row_le hx 0
  have h1 (i : ℕ) : x (i+1) ≤ t := shape_row_le hy i
  rw [young_factor H hx ht]
  constructor
  · apply Nat.mul_le_mul_left
    have he : (n-2*t)^t = ∏ _i ∈ Finset.range t, (n-2*t) := by simp
    rw [he]
    apply Finset.prod_le_prod
    intro i _
    specialize h1 i
    omega
  apply Nat.mul_le_mul_left
  have he : n^t = ∏ _i ∈ Finset.range t, n := by simp
  rw [he]
  apply Finset.prod_le_prod
  intro i hi
  have hi' := Finset.mem_range.mp hi
  omega

theorem young_degree_ceiling (H : YoungDegrees F) (hx : RowShape x n) :
    F x ≤ n^(n - x 0) := by
  have he := (young_bounds H hx rfl).2.trans
    (Nat.mul_le_mul_right _ (H.bounded (shape_tail hx)))
  rw [mul_comm (n - x 0).factorial] at he
  exact Nat.le_of_mul_le_mul_right he (Nat.factorial_pos _)

theorem young_pair_bounds (H : YoungDegrees F) (hj : 1 ≤ j) (hn : 2*j ≤ n) :
    (n-2*j)^j ≤ F (rowPair n j) * j.factorial ∧ F (rowPair n j) * j.factorial ≤ n^j := by
  have hx := shape_pair hj hn
  have ht : n - rowPair n j 0 = j := by simp [rowPair]; omega
  have hh := young_bounds H hx ht
  have hf := H.row (shape_tail hx) (by simp [shiftedRows,rowPair])
  simpa only [hf,one_mul] using hh

theorem weyl_outer_lower (hx : RowShape x n) (hd : 1 ≤ d) (hq : q * d ≤ x 0 - x 1) :
    q^(d-1) * rowDelta 0 d ≤ rowDelta x d := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hm : rowDelta (shiftedRows 0) a ≤ rowDelta (shiftedRows x) a := by
    unfold rowDelta
    apply Finset.prod_le_prod
    intro i _
    apply Finset.prod_le_prod
    intro k hk
    have h : x (i+1) ≤ x (k+1) := hx.decreasing (Nat.succ_le_succ (Finset.mem_range.mp hk).le)
    simp only [shiftedRows,Pi.zero_apply]
    omega
  rw [delta_split,delta_split,← mul_assoc]
  apply Nat.mul_le_mul _ hm
  rw [show a.succ - 1 = a from rfl,show q^a = ∏ _i ∈ Finset.range a, q by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i hi
  have h := hx.decreasing (show 1 ≤ i+1 by omega)
  simp only [Pi.zero_apply,zero_add,Nat.sub_zero]
  exact (Nat.mul_le_mul_left q (show i+1 ≤ a.succ by simpa using (Finset.mem_range.mp hi).le)).trans
    (by omega)

theorem weyl_outer (hx : RowShape x n) (hd : 1 ≤ d) (hq : q*d ≤ x 0 - x 1)
    {b : ℕ} (hb : b * rowDelta 0 d = rowDelta x d) : q^(d-1) ≤ b := by
  have hp : 0 < rowDelta 0 d := by
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro k hk
    simpa using Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
  exact Nat.le_of_mul_le_mul_right ((weyl_outer_lower hx hd hq).trans_eq hb.symm) hp

end CommonGeneratorThresholds
