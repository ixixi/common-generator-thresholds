module

public import CommonGeneratorThresholds.SpechtLabels

@[expose] public section
namespace CommonGeneratorThresholds
variable {F : (ℕ → ℕ) → ℕ} {n j : ℕ}

namespace LowDegree

theorem column_shape (h : 2 * j ≤ n) : RowShape (columnPair n j) n := by
  constructor
  · intro a b hab
    unfold columnPair
    split_ifs <;> omega
  intro k hk
  have hs (a : ℕ) (ha : a ≤ k) : ∑ i ∈ Finset.range k, (if i < a then 1 else 0) = a := by
    have he : (Finset.range k).filter (fun i => i < a) = Finset.range a := by
      ext i
      simp
      omega
    rw [Finset.sum_boole, he, Finset.card_range, Nat.cast_id]
  have he (i : ℕ) : columnPair n j i = (if i < j then 1 else 0) +
      (if i < n - j then 1 else 0) := by
    unfold columnPair
    split_ifs <;> omega
  simp_rw [he, Finset.sum_add_distrib, hs j (by omega), hs (n - j) (by omega)]
  omega

private theorem single_column (H : YoungDegrees F) (n : ℕ) : F (columnPair n 0) = 1 := by
  induction n with
  | zero => exact H.row (column_shape le_rfl) (by simp [columnPair])
  | succ n ih =>
    have ht : shiftedRows (columnPair (n + 1) 0) = columnPair n 0 := by
      ext i
      simp [shiftedRows, columnPair]
    have hf := young_factor H (column_shape (n:=n+1) (j:=0) (by omega))
      (show n + 1 - columnPair (n + 1) 0 0 = n by simp [columnPair])
    rw [ht, ih, one_mul] at hf
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
    rw [hf, one_mul, Nat.factorial_eq_prod_range_add_one]
    apply Finset.prod_congr rfl
    intro i hi
    simp [columnPair, Finset.mem_range.mp hi]

private theorem missing_factor (r : ℕ) (hj : j ≤ r) :
    (∏ i ∈ Finset.range r, (if i < j then i + 1 else i + 2)) * (j + 1) =
      (r + 1).factorial := by
  induction r, hj using Nat.le_induction with
  | base =>
    rw [Nat.factorial_succ, Nat.factorial_eq_prod_range_add_one, Nat.mul_comm (j + 1)]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  | succ r h ih =>
    rw [Finset.prod_range_succ, ite_eq_right h.not_gt, Nat.mul_right_comm, ih,
      Nat.factorial_succ (r + 1), Nat.mul_comm]

private theorem column_formula (H : YoungDegrees F) (h : 2 * j ≤ n) :
    F (columnPair n j) * ((n - j + 1).factorial * j.factorial) =
      n.factorial * (n - 2 * j + 1) := by
  induction j generalizing n with
  | zero => simp [single_column H, Nat.factorial_succ, Nat.mul_comm]
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    let r := n - j
    let x := columnPair (n + 2) (j + 1)
    let y := columnPair n j
    let p := ∏ i ∈ Finset.range r, (x 0 + (i + 1) - x (i + 1))
    have ht : shiftedRows x = y := by
      ext i
      unfold shiftedRows x y columnPair
      split_ifs <;> omega
    have h₀ : x 0 = 2 := by simp [x, columnPair]
    have hz : y r = 0 := by simp [y, columnPair, r, show ¬ n - j < j by omega]
    have hv : x (r + 1) = 0 := by change shiftedRows x r = 0; rwa [ht]
    have hx := H.frobenius (x:=x) _ (column_shape h) hv
    rw [row_factorial_split, delta_split, ht, h₀, Nat.add_comm 2 r] at hx
    have hx' : F x * ((r + 2).factorial * rowFactorials y r) =
        (n + 2).factorial * (p * rowDelta y r) := by
      unfold p
      rw [h₀]
      exact hx
    have hy := H.frobenius (x:=y) _ (column_shape (n:=n) (j:=j) (by omega)) hz
    have hp : p * (j + 1) = (r + 1).factorial := by
      rw [← missing_factor (j:=j) r (by unfold r; omega)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      unfold r at this
      rw [h₀]
      unfold x columnPair
      split_ifs <;> omega
    have he : F y * ((r + 1).factorial * j.factorial) =
        n.factorial * (n - 2 * j + 1) := ih (by omega)
    rw [show n + 2 - (j + 1) + 1 = r + 2 by unfold r; omega,
      show n + 2 - 2 * (j + 1) = n - 2 * j by omega, Nat.factorial_succ j]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (row_factorial_pos y r) (Nat.factorial_pos n))
    calc
      _ = F x * ((r + 2).factorial * rowFactorials y r) *
          ((j + 1) * j.factorial * n.factorial) := by unfold x; ring
      _ = (n + 2).factorial * (n.factorial * rowDelta y r) * (p * (j + 1)) *
          j.factorial := by rw [hx']; ring
      _ = (n + 2).factorial * (F y * ((r + 1).factorial * j.factorial)) *
          rowFactorials y r := by rw [hp, ← hy]; unfold y; ring
      _ = _ := by rw [he]; ring

end LowDegree

/-- The two-row label and its transpose have the same degree, including
the empty shape and the case of equal row lengths. -/
theorem young_conjugate (H : YoungDegrees F) (h : 2 * j ≤ n) :
    F (columnPair n j) = F (rowPair n j) := by
  have hx : RowShape (rowPair n j) n := by
    by_cases hj : j = 0
    · subst j
      exact shape_row n
    · exact shape_pair (by omega) h
  have he := H.frobenius 2 hx (by simp [rowPair])
  have hf : rowFactorials (rowPair n j) 2 = (n - j + 1).factorial * j.factorial := by
    simp [rowFactorials, Finset.prod_range_succ, rowPair]
  have hd : rowDelta (rowPair n j) 2 = n - 2 * j + 1 := by
    simp [rowDelta, Finset.prod_range_succ, rowPair]
    omega
  rw [hf,hd] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    ((LowDegree.column_formula H h).trans he.symm)

end CommonGeneratorThresholds
