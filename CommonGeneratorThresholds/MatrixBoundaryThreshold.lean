module

public import CommonGeneratorThresholds.MatrixBoundaryDegree

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u

open scoped Topology
variable {x : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ} {n t j d q : ℕ} {c : ℝ}


theorem shifted_power_lt (j : ℕ) {a c : ℝ} (ha : c < a) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^j < a * ((n - 2*j : ℕ) : ℝ)^j := by
  have h : Tendsto (fun n : ℕ => (2*j : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => a * (1 - (2*j : ℝ)/(n : ℝ))^j) atTop (𝓝 a) := by
    simpa using (((h.const_sub 1).pow j).const_mul a)
  filter_upwards [hh.eventually (lt_mem_nhds ha),eventually_ge_atTop (2*j),
    eventually_ge_atTop 1] with n hn h2 h1
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr h1
  change c < a * (1 - (2*j : ℝ)/(n : ℝ))^j at hn
  rw [← div_self hp.ne',← sub_div,div_pow,← mul_div_assoc] at hn
  rw [Nat.cast_sub h2,Nat.cast_mul,Nat.cast_ofNat]
  exact (lt_div_iff₀ (by positivity)).mp hn

/-- Uniform over every tail of size j, including the equality case. -/
theorem young_boundary_iff (H : YoungDegrees F) (j : ℕ) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, RowShape x n → n - x 0 = j →
      ((F x : ℝ) ≤ c*(n:ℝ)^j ↔ (F (shiftedRows x) : ℝ) / j.factorial ≤ c) := by
  have hf : (0:ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Finset.range (j.factorial+1),
      c * j.factorial < (a:ℝ) →
        c*j.factorial * (n:ℝ)^j < (a:ℝ) * ((n - 2*j : ℕ):ℝ)^j := by
    apply (Finset.finite_toSet _).eventually_all.mpr
    intro a _
    by_cases ha : c * j.factorial < (a:ℝ)
    · exact (shifted_power_lt j ha).mono (fun _ h _ => h)
    exact Eventually.of_forall fun _ hc => (ha hc).elim
  filter_upwards [h] with n hn
  intro x hx ht
  have hy : RowShape (shiftedRows x) j := ht ▸ shape_tail hx
  obtain ⟨hl,hu⟩ := young_bounds H hx ht
  have hl' : (F (shiftedRows x) : ℝ) * ((n - 2*j : ℕ):ℝ)^j ≤
      (F x : ℝ) * j.factorial := by exact_mod_cast hl
  have hu' : (F x : ℝ) * j.factorial ≤ (F (shiftedRows x) : ℝ) * (n:ℝ)^j :=
    by exact_mod_cast hu
  rw [div_le_iff₀ hf]
  constructor
  · intro hh
    by_contra! hlt
    have hm := hn (F (shiftedRows x)) (Finset.mem_range.mpr (Nat.lt_succ_of_le (H.bounded hy))) hlt
    apply hm.not_ge
    exact hl'.trans ((mul_le_mul_of_nonneg_right hh hf.le).trans_eq (by ring))
  intro hh
  apply le_of_mul_le_mul_right _ hf
  exact hu'.trans ((mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)^j)).trans_eq (by ring))

theorem young_low_admitted (H : YoungDegrees F) (j : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ x, RowShape x n → n - x 0 < j →
      (F x : ℝ) ≤ c*(n:ℝ)^j := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/c))]
    with n h1 hn
  intro x hx hj
  have hp : (1:ℝ) ≤ n := by exact_mod_cast h1
  have ht : (1:ℝ) ≤ c*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hn
  calc
    _ ≤ (n:ℝ)^(n-x 0) := by exact_mod_cast young_degree_ceiling H hx
    _ ≤ (c*n)*(n:ℝ)^(n-x 0) := le_mul_of_one_le_left (by positivity) ht
    _ = c*(n:ℝ)^(n-x 0 + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hj) hc.le

theorem young_deep_estimate (H : YoungDegrees F) (hx : RowShape x n)
    (hd : x d = 0) (hj : j ≤ n - x 0) (hn : 2*d*j ≤ n) :
    n^j ≤ (2*d)^j * (F x * j.factorial) := by
  obtain ⟨y,hy,hy0,hle⟩ := shape_subdegree H hx hj
  have he := (young_bounds H hy (show x 0 + j - y 0 = j by omega)).1
  have hf : (x 0 + j - 2*j)^j ≤ F x * j.factorial :=
    (Nat.le_mul_of_pos_left _ (H.positive (shape_tail hy))).trans
      (he.trans (Nat.mul_le_mul_right _ hle))
  have hw := shape_width hx hd
  have hm : n ≤ 2*d * (x 0 + j - 2*j) := by
    have h1 : x 0 + j - 2*j + j ≥ x 0 := by omega
    have h2 := Nat.mul_le_mul_left d h1
    rw [mul_add] at h2
    rw [mul_assoc] at hn ⊢
    omega
  exact (Nat.pow_le_pow_left hm j).trans ((mul_pow _ _ _).le.trans (Nat.mul_le_mul_left _ hf))

theorem young_deep_excluded (H : YoungDegrees F) (j d : ℕ) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, RowShape x n → x d = 0 → j < n - x 0 →
      c*(n:ℝ)^j < F x := by
  let A := (2*d)^(j+1) * (j+1).factorial
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2*d*(j+1)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (c*A))]
    with n h1 hn h
  intro x hx hd hj
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr h1
  have hl : n^(j+1) ≤ A * F x := (young_deep_estimate H hx hd hj hn).trans_eq
    (by unfold A; ac_rfl)
  have hl' : (n:ℝ)^(j+1) ≤ (A:ℝ) * F x := by exact_mod_cast hl
  by_contra! he
  have hle := hl'.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg A))
  have hlt := mul_lt_mul_of_pos_right (show c*A < (n:ℝ) from h)
    (by positivity : 0 < (n:ℝ)^j)
  rw [pow_succ] at hle
  linarith

end CommonGeneratorThresholds
