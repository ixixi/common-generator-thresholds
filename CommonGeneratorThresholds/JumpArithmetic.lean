module

public import CommonGeneratorThresholds.Application

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real
open scoped Classical

/-- Excess over the sum of the two largest multiplicities. -/
def gain (x y z : ℝ) : ℝ :=
  (max ((x + y) * z - x * y) 0)^2 / (4 * x * y * z)

theorem gain_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ gain x y z := by
  unfold gain
  positivity

theorem sqrt_gain {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    √(gain x y z) = max ((x + y) * z - x * y) 0 / (2 * √(x * y) * √z) := by
  rw [gain, sqrt_div' _ (by positivity), sqrt_sq (le_max_right _ _)]
  rw [show 4 * x * y * z = 2^2 * (x * y) * z by ring, sqrt_mul (by positivity),
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

theorem sqrt_gain_diag {t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z) :
    √(gain t t z) = max (z - t/2) 0 / √z := by
  have h : max ((t+t)*z-t*t) 0 = 2*t*max (z-t/2) 0 := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1
    ring
  rw [sqrt_gain ht.le ht.le hz, sqrt_mul_self ht.le, h]
  exact mul_div_mul_left _ _ (by positivity)

theorem sqrt_gain_lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (z - (x+y)/4) / √z ≤ √(gain x y z) := by
  rw [sqrt_gain hx.le hy.le hz.le, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (z - (x+y)/4) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (le_max_right _ _)
  have ha : 2 * √(x * y) ≤ x+y := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    nlinarith [sq_sqrt (mul_pos hx hy).le, sq_nonneg (x-y)]
  refine (mul_le_mul_of_nonneg_left ha h).trans (le_trans ?_ (le_max_left _ _))
  nlinarith [sq_nonneg (x-y)]

theorem gain_step {t p q z : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 < z) :
    √(gain t t (z+1)) ≤ √(gain (t+p) (t+q) z) + (1+(p+q)/4)/√z := by
  rw [sqrt_gain_diag ht (by positivity)]
  refine (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity : 0 < √z)
    (sqrt_le_sqrt (by linarith : z ≤ z+1))).trans ?_
  rcases le_total (z+1-t/2) 0 with h | h
  · rw [max_eq_right h, zero_div]
    positivity
  rw [max_eq_left h]
  convert add_le_add_left (sqrt_gain_lower (add_pos_of_pos_of_nonneg ht hp)
    (add_pos_of_pos_of_nonneg ht hq) hz) ((1+(p+q)/4)/√z) using 1
  ring

theorem gain_step_error {n z R : ℝ} (hn : 0 < n) (hz : 0 < z) (h : n ≤ 8*z)
    (hr : 0 ≤ R) : (1+R/4)/√z ≤ (R+3)/√n := by
  have hs : √n ≤ 3*√z := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt hz.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+R/4)).trans ?_
  nlinarith [mul_nonneg hr (sqrt_nonneg z)]

theorem gain_diag_top {t : ℝ} (ht : 0 < t) : gain t t t = t/4 := by
  rw [gain, max_eq_left (by nlinarith [sq_nonneg t])]
  field_simp
  ring

/-- The integer is maximal below the prescribed squared excess. -/
theorem gain_choice {n t p q R : ℕ} {θ : ℝ} (hn : 10 ≤ n) (ht : t = n / 2)
    (hpq : p + q = R) (hθ : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃ z : ℕ, 1 ≤ z ∧ z ≤ t ∧ gain t t z ≤ θ ∧
      (max (√θ - ((R:ℝ)+3)/√n) 0)^2 ≤ gain ((t:ℝ)+p) ((t:ℝ)+q) z := by
  have ht' : 4 < (t:ℝ) := by exact_mod_cast (show 4 < t by omega)
  have ht0 : 0 < (t:ℝ) := by linarith
  let P (z : ℕ) := gain t t z ≤ θ
  have hbase : P (t/2) := by
    have hl : 2 * ((t/2 : ℕ) : ℝ) ≤ t := by
      exact_mod_cast (show 2 * (t/2) ≤ t by omega)
    unfold P
    rw [← sqrt_le_sqrt_iff hθ, sqrt_gain_diag ht0 (by positivity),
        max_eq_right (by linarith), zero_div]
    exact sqrt_nonneg _
  let z := Nat.findGreatest P t
  have hz : t/2 ≤ z := Nat.le_findGreatest (by omega) hbase
  have hzt : z ≤ t := Nat.findGreatest_le t
  have hP : P z := Nat.findGreatest_spec (by omega) hbase
  have hlt : z < t := by
    apply lt_of_le_of_ne hzt
    intro he
    rw [he] at hP
    unfold P at hP
    rw [gain_diag_top ht0] at hP
    linarith
  have hnext : θ < gain t t ((z:ℝ)+1) := by
    rw [← Nat.cast_add_one]
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (show z < z+1 by omega) hlt)
  refine ⟨z, by omega, hzt, hP, ?_⟩
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hstep := gain_step ht0 (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg q) hz0
  rw [← Nat.cast_add p q, hpq] at hstep
  have herr := gain_step_error (n := n) (by positivity) hz0
    (by exact_mod_cast (show n ≤ 8*z by omega)) (Nat.cast_nonneg R)
  rw [← sqrt_le_sqrt_iff (gain_nonneg (by positivity) (by positivity) hz0.le),
      sqrt_sq (le_max_right _ _)]
  exact max_le (sub_le_iff_le_add.mpr ((sqrt_le_sqrt hnext.le).trans
    (hstep.trans (by gcongr)))) (sqrt_nonneg _)

end CommonGeneratorThresholds
