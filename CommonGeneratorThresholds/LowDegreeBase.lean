module

public import CommonGeneratorThresholds.SpechtLabels

@[expose] public section
namespace CommonGeneratorThresholds.LowDegree

/-- The shapes remaining after removing the two extremal pairs of labels. -/
def Interior (x : ℕ → ℕ) (n : ℕ) : Prop := x 0 ≤ n - 2 ∧ x (n - 2) = 0

variable {F : (ℕ → ℕ) → ℕ} {x : ℕ → ℕ} {n : ℕ}

private def product (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => product f k * f k

private theorem product_eq (f : ℕ → ℕ) (k : ℕ) :
    product f k = ∏ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [product]
  | succ k ih => rw [product, ih, Finset.prod_range_succ]

private def passes (n : ℕ) (x : ℕ → ℕ) : Bool :=
  let r := n - 2
  decide (n * (n - 3) / 2 * product (fun i => (x i + r - 1 - i).factorial) r ≤
    n.factorial * product (fun i => product (fun k => x k + i - (x i + k)) i) r)

private def visit (test : (ℕ → ℕ) → Bool) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, amount, _, acc => if amount = 0 then test acc else true
  | t + 1, k, amount, bound, acc =>
    (List.range (min amount bound + 1)).all fun a =>
      visit test t (k + 1) (amount - a) a (fun i => if i = k then a else acc i)

private theorem visit_spec (hx : RowShape x n) (test : (ℕ → ℕ) → Bool)
    (t k amount bound : ℕ) (acc : ℕ → ℕ) (h : visit test t k amount bound acc = true)
    (hs : ∑ i ∈ Finset.range k, x i + amount = n)
    (hb : x k ≤ bound) (hz : x (k + t) = 0)
    (ha : ∀ i, acc i = if i < k then x i else 0) : test x = true := by
  induction t generalizing k amount bound acc with
  | zero =>
    rw [Nat.add_zero] at hz
    have he : acc = x := by
      ext i
      rw [ha]
      split
      · rfl
      · exact (Nat.eq_zero_of_le_zero ((hx.decreasing (by omega : k ≤ i)).trans hz.le)).symm
    have ht := hx.total (k + n) (by omega)
    have hh : ∑ i ∈ Finset.range k, x i = n := by
      rw [← ht]
      exact Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi =>
        Nat.eq_zero_of_le_zero ((hx.decreasing (by simpa using hi : k ≤ i)).trans hz.le)
    have hm : amount = 0 := by omega
    simpa [visit, hm, he] using h
  | succ t ih =>
    have hle : ∑ i ∈ Finset.range (k + 1), x i ≤ n := by
      rw [← hx.total (k + 1 + n) (by omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_range_succ] at hle
    rw [visit, List.all_eq_true] at h
    refine ih _ _ _ _ (h (x k) (List.mem_range.mpr (by omega))) ?_
      (hx.decreasing (by omega)) ?_ ?_
    · rw [Finset.sum_range_succ]
      omega
    · rwa [show k + 1 + t = k + (t + 1) by omega]
    · intro i
      simp only [ha]
      split_ifs <;> subst_vars <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem check_nine : visit (passes 9) 7 0 9 7 (fun _ => 0) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem check_ten : visit (passes 10) 8 0 10 8 (fun _ => 0) = true := by
  decide +kernel

theorem base (H : YoungDegrees F) (hn : n = 9 ∨ n = 10)
    (hx : RowShape x n) (hi : Interior x n) : n * (n - 3) / 2 ≤ F x := by
  have he : visit (passes n) (n-2) 0 n (n-2) (fun _ => 0) = true := by
    rcases hn with rfl|rfl
    · exact check_nine
    · exact check_ten
  have hh := visit_spec hx _ _ _ _ _ _ he (by simp) hi.1 (by simpa using hi.2) (by simp)
  simp only [passes, decide_eq_true_eq, product_eq] at hh
  apply Nat.le_of_mul_le_mul_right _ (row_factorial_pos x (n-2))
  rw [H.frobenius _ hx hi.2]
  exact hh

end CommonGeneratorThresholds.LowDegree
