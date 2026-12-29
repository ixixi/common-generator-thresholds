module

public import CommonGeneratorThresholds.JumpArithmetic

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real

theorem sqrt_gain_expansion {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x*y ≤ (x+y)*z) :
    2 * √(gain x y z) = √z * (z/√(x*y)) - (x-z)*(y-z)/(√(x*y)*√z) := by
  rw [sqrt_gain hx.le hy.le hz.le, max_eq_left (sub_nonneg.mpr h)]
  field_simp
  nlinarith [sq_sqrt hz.le]

theorem shift_ratio {x y z : ℝ} (hz : 1 < z) (hy : z ≤ y) (hx : y ≤ x) :
    (z-1)/√((x-1)*(y-1)) ≤ z/√(x*y) := by
  have hz0 : 0 < z-1 := by linarith
  have hy0 : 0 < y-1 := by linarith
  have hx0 : 0 < x-1 := by linarith
  have hr (w : ℝ) (hw : z ≤ w) : (z-1)/(w-1) ≤ z/w := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hx1 : 0 < x := by linarith
  have h := sqrt_le_sqrt (mul_le_mul (hr x (hy.trans hx)) (hr y hy)
    (by positivity) (by positivity))
  rw [div_mul_div_comm, div_mul_div_comm, sqrt_div (by positivity),
    sqrt_div (by positivity), sqrt_mul_self hz0.le, sqrt_mul_self (by linarith)] at h
  exact h

theorem shift_increment {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z)
    (h : x*y ≤ (x+y)*z) :
    1/(2*√(x+y)) ≤ (√z - √(z-1)) * (z / √(x*y)) := by
  have ha : √(x*y) ≤ √(x+y)*√z := by
    rw [← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt h
  have hb : 1 ≤ 2 * √z * (√z - √(z-1)) := by
    nlinarith [sq_nonneg (√z - √(z-1)), sq_sqrt (show 0 ≤ z by linarith),
      sq_sqrt (show 0 ≤ z-1 by linarith)]
  calc
    _ ≤ √z / (2 * √(x*y)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ ≤ _ := by
      field_simp
      have hc := mul_le_mul_of_nonneg_left hb (sqrt_nonneg z)
      rw [show √z * (2 * √z * (√z - √(z-1))) = 2 * (√z)^2 * (√z - √(z-1)) by ring,
        sq_sqrt (show 0 ≤ z by linarith)] at hc
      linarith

/-- The penalty follows by comparing the two square roots directly. -/
theorem unit_shift {x y z : ℝ} (hz : 1 ≤ z) (hy : z ≤ y) (hx : y ≤ x) :
    √(gain (x-1) (y-1) (z-1)) ≤ max (√(gain x y z) - 1/(4*√(x+y))) 0 := by
  rcases hz.eq_or_lt with he | hz
  · subst z
    simp [gain]
  have hz0 : 0 < z-1 := by linarith
  have hy0 : 0 < y-1 := by linarith
  have hx0 : 0 < x-1 := by linarith
  have hz' : 0 < z := by linarith
  have hy' : 0 < y := by linarith
  have hx' : 0 < x := by linarith
  rcases le_total (((x-1)+(y-1))*(z-1)) ((x-1)*(y-1)) with h | h
  · rw [sqrt_gain hx0.le hy0.le hz0.le, max_eq_right (sub_nonpos.mpr h), zero_div]
    exact le_max_right _ _
  have h' : x*y ≤ (x+y)*z := by nlinarith
  have hc : 0 ≤ (x-z)*(y-z) :=
    mul_nonneg (sub_nonneg.mpr (hy.trans hx)) (sub_nonneg.mpr hy)
  have hd : √((x-1)*(y-1))*√(z-1) ≤ √(x*y)*√z := by
    gcongr <;> linarith
  have he := div_le_div_of_nonneg_left hc (by positivity) hd
  have hs := mul_le_mul_of_nonneg_left (shift_ratio hz hy hx) (sqrt_nonneg (z-1))
  have hf := sqrt_gain_expansion hx0 hy0 hz0 h
  rw [show x-1-(z-1) = x-z by ring, show y-1-(z-1) = y-z by ring] at hf
  refine le_trans ?_ (le_max_left _ _)
  rw [show 1/(4*√(x+y)) = (1/(2*√(x+y)))/2 by ring]
  linear_combination (hf - sqrt_gain_expansion hx' hy' hz' h' + he + hs +
    shift_increment hx' hy' hz h') / 2

theorem clipped_loss_mono {x y d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d) :
    x - (max (√x - d) 0)^2 ≤ y - (max (√y - d) 0)^2 := by
  have h := sqrt_le_sqrt hxy
  have hs := sq_sqrt hx
  have ht := sq_sqrt (hx.trans hxy)
  rcases le_total (√y) d with h₁ | h₁
  · rw [max_eq_right (sub_nonpos.mpr (h.trans h₁)), max_eq_right (sub_nonpos.mpr h₁)]
    linarith
  rw [max_eq_left (sub_nonneg.mpr h₁)]
  rcases le_total (√x) d with h₂ | h₂
  · rw [max_eq_right (sub_nonpos.mpr h₂)]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr h₁), (sq_le_sq₀ (sqrt_nonneg x) hd).mpr h₂]
  rw [max_eq_left (sub_nonneg.mpr h₂)]
  nlinarith [mul_nonneg hd (sub_nonneg.mpr h)]

theorem gain_budget {x y z b n θ : ℝ} (hz : 1 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (hb : x+y ≤ b) (hθ : 0 ≤ θ) (hb' : b ≤ n) (hf : b + gain x y z ≤ n+θ) :
    b + gain (x-1) (y-1) (z-1) ≤ n + (max (√θ - 1/(4*√n)) 0)^2 := by
  have hs : 0 < x+y := by linarith
  have hd : 1/(4*√n) ≤ 1/(4*√(x+y)) := by
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hb.trans hb')) (by norm_num))
  have h := (unit_shift hz hy hx).trans
    (max_le_max (sub_le_sub (sqrt_le_sqrt (show gain x y z ≤ n+θ-b by linarith)) hd) le_rfl)
  have ht := (sq_le_sq₀ (sqrt_nonneg _) (le_max_right _ _)).mpr h
  rw [sq_sqrt (gain_nonneg (by linarith) (by linarith) (by linarith))] at ht
  linarith only [ht, clipped_loss_mono hθ (show θ ≤ n+θ-b by linarith)
    (show 0 ≤ 1/(4*√n) by positivity)]

end CommonGeneratorThresholds
