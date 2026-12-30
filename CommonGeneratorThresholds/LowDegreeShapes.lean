module

public import CommonGeneratorThresholds.LowDegreeBase

@[expose] public section
namespace CommonGeneratorThresholds.LowDegree
open scoped Classical

variable {x y z : ℕ → ℕ} {n i j : ℕ}

private theorem wide (hx : RowShape x n) (h : n - 1 ≤ x 0) :
    x = rowPair n (n - x 0) := by
  have hm := shape_row_le hx 0
  have ht := shape_tail hx
  have hb := shape_row_le ht 0
  have he : x 1 = n - x 0 := by
    have hu := shape_width ht (shape_vanish ht (show n - x 0 ≤ 1 by omega))
    simp only [shiftedRows, Nat.zero_add, one_mul] at hb hu
    omega
  ext k
  cases k with
  | zero => simp [rowPair]; omega
  | succ k =>
    cases k with
    | zero => simpa [rowPair] using he
    | succ k => simpa [shiftedRows, rowPair] using
        shape_vanish ht (show n - x 0 ≤ k + 1 by omega)

private theorem tall (hn : 9 ≤ n) (hx : RowShape x n) (h : x (n - 2) ≠ 0) :
    x = columnPair n (n - rowCount x n) := by
  let r := rowCount x n
  have hr : r ≤ n := (rowCount_iff hx _).mpr (shape_vanish hx le_rfl)
  have hr' : n - 2 < r := lt_of_not_ge (h ∘ (rowCount_iff hx _).mp)
  have hh := shape_width hx ((rowCount_iff hx r).mp le_rfl)
  have ht := shape_tail hx
  have hw : r ≤ n - x 0 + 1 :=
    (rowCount_iff hx _).mpr (shape_vanish ht le_rfl)
  have hq : r ≤ n - x 0 - x 1 + 1 + 1 :=
    (rowCount_iff hx _).mpr (shape_vanish (shape_tail ht) le_rfl)
  have hm := hx.decreasing (show 0 ≤ 1 by omega)
  have he : x 0 = n - r + 1 := by
    by_contra! he'
    have hl : x 0 ≤ 1 := by omega
    have hu := hh.trans (Nat.mul_le_mul_left r hl)
    rw [Nat.mul_one] at hu
    have hp : x 0 ≠ 0 := by
      intro hz
      simp [hz] at hh
      omega
    omega
  ext k
  change x k = columnPair n (n - r) k
  have hk : r ≤ k ↔ x k = 0 := rowCount_iff hx k
  by_cases hk' : k = 0
  · subst k
    unfold columnPair
    split_ifs <;> omega
  have hb := hx.decreasing (show 1 ≤ k by omega)
  unfold columnPair
  split_ifs <;> omega

theorem outside (hn : 9 ≤ n) (hx : RowShape x n) (hi : ¬ Interior x n) :
    ∃ j : ℕ, j ≤ 1 ∧ (x = rowPair n j ∨ x = columnPair n j) := by
  by_cases h : n - 1 ≤ x 0
  · exact ⟨n - x 0, by omega, .inl (wide hx h)⟩
  have hz : x (n - 2) ≠ 0 := fun he => hi ⟨by omega, he⟩
  have ht : n - 2 < rowCount x n := lt_of_not_ge (hz ∘ (rowCount_iff hx _).mp)
  exact ⟨n - rowCount x n, by omega, .inr (tall hn hx hz)⟩

theorem outside_parent (hn : 9 ≤ n) (hi : Interior x (n + 1))
    (hy : RowShape y n) (h : y ≤ x) (hiy : ¬ Interior y n) :
    y = rowPair n 1 ∨ y = columnPair n 1 := by
  obtain ⟨j, hj, he⟩ := outside hn hy hiy
  interval_cases j
  · obtain ⟨hu,hv⟩ := hi
    rcases he with rfl|rfl
    · have ha := h 0
      simp [rowPair] at ha
      omega
    · have ha := h (n + 1 - 2)
      rw [hv] at ha
      simp [columnPair, show 0 < n by omega] at ha
  exact he

theorem interior_parent (hn : 9 ≤ n) (hx : RowShape x (n + 1)) (hi : Interior x (n + 1))
    (hy : RowShape y n) (hz : RowShape z n) (hyx : y ≤ x) (hzx : z ≤ x) (hne : y ≠ z) :
    Interior y n ∨ Interior z n := by
  by_contra! h
  have hh : ¬ (rowPair n 1 ≤ x ∧ columnPair n 1 ≤ x) := by
    rintro ⟨ha,hb⟩
    have h₀ := ha 0
    simp only [rowPair, ite_true] at h₀
    have h₃ := hb 3
    have hv : x 3 = 0 := shape_vanish (shape_tail hx) (show n + 1 - x 0 ≤ 2 by omega)
    simp [columnPair, show 3 < n - 1 by omega, hv] at h₃
  rcases outside_parent hn hi hy hyx h.1 with rfl|rfl <;>
    rcases outside_parent hn hi hz hzx h.2 with rfl|rfl
  · exact hne rfl
  · exact hh ⟨hyx,hzx⟩
  · exact hh ⟨hzx,hyx⟩
  · exact hne rfl

/-- Decrease the row containing the specified removable corner. -/
def cut (x : ℕ → ℕ) (i k : ℕ) : ℕ := if k = i then x k - 1 else x k

theorem cut_le (x : ℕ → ℕ) (i : ℕ) : cut x i ≤ x := by
  intro k
  change (if k = i then x k - 1 else x k) ≤ x k
  split <;> omega

theorem cut_ne (hi : x (i + 1) < x i) (hne : i ≠ j) : cut x i ≠ cut x j := by
  intro h
  have he := congrFun h i
  simp [cut, hne] at he
  omega

theorem cut_shape (hx : RowShape x (n + 1)) (hi : x (i + 1) < x i) :
    RowShape (cut x i) n := by
  have h : Antitone (cut x i) := by
    intro a b hab
    have h₁ := hx.decreasing hab
    by_cases h : a = i ∧ i < b
    · obtain ⟨rfl,h⟩ := h
      have h₂ := hx.decreasing (show a + 1 ≤ b by omega)
      simp [cut, show b ≠ a by omega]
      omega
    unfold cut
    split_ifs <;> omega
  have hin : i < n + 1 := by
    by_contra! hn
    have he := shape_vanish hx hn
    omega
  have hs (k : ℕ) (hk : n + 1 ≤ k) : ∑ j ∈ Finset.range k, cut x i j = n := by
    have he (j : ℕ) : x j = cut x i j + if j = i then 1 else 0 := by
      unfold cut
      split_ifs <;> subst_vars <;> omega
    have ht := hx.total k hk
    simp_rw [he, Finset.sum_add_distrib] at ht
    simpa [show i < k by omega] using ht
  refine ⟨h, fun k hk => ?_⟩
  rcases hk.eq_or_lt with rfl|hlt
  · have he := hs (n + 1) le_rfl
    have hl := Finset.sum_le_sum (s := Finset.range (n + 1)) (f := fun _ => cut x i n)
      (g := cut x i) fun j hj => h (by simpa using Finset.mem_range.mp hj)
    rw [he, Finset.sum_const, Finset.card_range, smul_eq_mul] at hl
    have hz : cut x i n = 0 := by
      by_contra! hne
      have hu := Nat.mul_le_mul_left (n + 1) (Nat.one_le_iff_ne_zero.mpr hne)
      omega
    simpa [Finset.sum_range_succ, hz] using he
  exact hs k hlt

private theorem find_drop (h : x i < x 0) :
    ∃ k, k < i ∧ x (k + 1) < x k := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi : x i < x 0
    · obtain ⟨k, hk, he⟩ := ih hi
      exact ⟨k, by omega, he⟩
    exact ⟨i, by omega, by omega⟩

/-- Either the diagram has two removable corners, or it is rectangular.
In the latter case removing its only corner produces two, and the width
and height bounds persist after a second removal. -/
theorem two_corners (hn : 9 ≤ n) (hx : RowShape x (n + 2)) (hi : Interior x (n + 2)) :
    (∃ y z, RowShape y (n + 1) ∧ RowShape z (n + 1) ∧ y ≤ x ∧ z ≤ x ∧ y ≠ z) ∨
    (∃ t y z, RowShape t (n + 1) ∧ t ≤ x ∧ RowShape y n ∧ RowShape z n ∧
      y ≤ t ∧ z ≤ t ∧ y ≠ z ∧ Interior y n ∧ Interior z n) := by
  let r := rowCount x (n + 2)
  let i := r - 1
  obtain ⟨hb,hz⟩ := hi
  have hr : r ≤ n + 2 - 2 := (rowCount_iff hx _).mpr hz
  have hv : x r = 0 := (rowCount_iff hx _).mp le_rfl
  have hr' : 2 ≤ r := by
    by_contra! hl
    have hw := shape_width hx ((rowCount_iff hx 1).mp (show r ≤ 1 by omega))
    omega
  have hi' : i + 1 = r := by unfold i; omega
  have hpos : x i ≠ 0 := fun he => by
    have : r ≤ i := (rowCount_iff hx _).mpr he
    omega
  have hdrop : x (i + 1) < x i := by rw [hi',hv]; omega
  by_cases h : x i < x 0
  · obtain ⟨j,hj,hj'⟩ := find_drop h
    exact .inl ⟨cut x i,cut x j,cut_shape hx hdrop,cut_shape hx hj',
      cut_le _ _,cut_le _ _,cut_ne hdrop (by omega)⟩
  right
  have he : x i = x 0 := le_antisymm (hx.decreasing (Nat.zero_le _)) (le_of_not_gt h)
  have hrw : r * x 0 = n + 2 := by
    have hs := hx.total (n + 2) le_rfl
    calc
      r * x 0 = ∑ _ ∈ Finset.range r, x 0 := by simp
      _ = ∑ k ∈ Finset.range r, x k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≤ i := by have := Finset.mem_range.mp hk; omega
        exact le_antisymm (he.symm.le.trans (hx.decreasing hki)) (hx.decreasing (Nat.zero_le _))
      _ = ∑ k ∈ Finset.range (n + 2), x k :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk =>
          (rowCount_iff hx k).mp (by simpa [r] using hk)
      _ = n + 2 := hs
  have hw : 2 ≤ x 0 := by
    by_contra! hl
    have hu := Nat.mul_le_mul_left r (show x 0 ≤ 1 by omega)
    omega
  have hu : x 0 ≤ n - 2 := by have := Nat.mul_le_mul_right (x 0) hr'; omega
  have hv' : x (n - 2) = 0 := by
    have := Nat.mul_le_mul_left r hw
    exact (rowCount_iff hx _).mp (show r ≤ n - 2 by omega)
  let t := cut x i
  let j := i - 1
  have hj : j + 1 = i := by unfold j; omega
  have hti : t (i + 1) < t i := by
    simp only [t, cut, Nat.succ_ne_self, ↓reduceIte]
    rw [hi',hv]
    omega
  have htj : t (j + 1) < t j := by
    rw [hj]
    have := hx.decreasing (show j ≤ i by omega)
    simp only [t, cut, show j ≠ i by omega, ↓reduceIte]
    omega
  have ht : RowShape t (n + 1) := cut_shape hx hdrop
  have hit (k : ℕ) : Interior (cut t k) n := by
    have hl : cut t k ≤ x := (cut_le _ _).trans (cut_le _ _)
    exact ⟨(hl 0).trans hu,Nat.eq_zero_of_le_zero ((hl _).trans hv'.le)⟩
  exact ⟨t,cut t i,cut t j,ht,cut_le _ _,cut_shape ht hti,cut_shape ht htj,
    cut_le _ _,cut_le _ _,cut_ne hti (by omega),hit i,hit j⟩

end CommonGeneratorThresholds.LowDegree
