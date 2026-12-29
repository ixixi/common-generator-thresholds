module

public import CommonGeneratorThresholds.Application

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

/-- The three ranges for a star of total mass `m + R` with shared weight `t`. -/
def envelope (m R t : ℝ) : ℝ :=
  if (m + R) * t ≤ m * R then m + R
  else if m * R ≤ (R - m) * t then R + t
  else (m * R + (m + R) * t)^2 / (4 * m * R * t)

/-- Optimize the quadratic bound at the star mass, the cut ratio or the mass difference. -/
theorem envelope_upper {m R t v h : ℝ}
    (hm : 0 < m) (hR : m ≤ R) (ht : 0 ≤ t) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hu : ∀ x : ℝ, 0 < x → 4 * x * v + 4 * m * R * h ≤ (m + R + x)^2) :
    v + t * h ≤ envelope m R t := by
  have hRp := hm.trans_le hR
  unfold envelope
  split
  · rename_i hsmall
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * (m + R))).mp
    linarith only [hu (m + R) (by positivity), mul_le_mul_of_nonneg_right hsmall hh]
  · rename_i hsmall
    have htp : 0 < t := pos_of_mul_pos_right
      (lt_trans (by positivity : 0 < m * R) (lt_of_not_ge hsmall)) (by positivity)
    split
    · rename_i hlarge
      have hd : 0 < R - m := pos_of_mul_pos_left
        (lt_of_lt_of_le (by positivity : 0 < m * R) hlarge) ht
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * (R - m))).mp
      linarith only [hu (R - m) hd, mul_nonneg (sub_nonneg.mpr hlarge) (sub_nonneg.mpr hh')]
    · have hx := hu (m * R / t) (by positivity)
      field_simp at hx ⊢
      linarith only [hx]

/-- Evaluate a cyclically invariant triangle formula by moving a lightest edge to
the third position. The small range includes `t = 0`. -/
theorem envelope_triangle (ψ : ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c → ψ a b c = ψ b c a)
    (val : ∀ a b c, 0 ≤ c → c ≤ a → c ≤ b →
      ψ a b c = a + b + (max ((a+b)*c-a*b) 0)^2 / (4*a*b*c))
    {m R t : ℝ} (hm : 0 < m) (hR : m ≤ R) (ht : 0 ≤ t) :
    ψ m R t = envelope m R t := by
  have hRp := hm.trans_le hR
  rcases le_total t m with htm | hmt
  · rw [val m R t ht htm (htm.trans hR)]
    by_cases hlo : (m + R) * t ≤ m * R
    · rw [max_eq_right (sub_nonpos.mpr hlo), envelope, ite_eq_left hlo]
      simp
    have htp : 0 < t := pos_of_mul_pos_right
      (lt_trans (by positivity : 0 < m * R) (lt_of_not_ge hlo)) (by positivity)
    have hhi : (R - m) * t < m * R := by
      linarith only [mul_le_mul_of_nonneg_left htm (sub_nonneg.mpr hR), sq_pos_of_pos hm]
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hlo)), envelope, ite_eq_right hlo,
      ite_eq_right hhi.not_ge]
    field_simp
    ring
  · rw [rot m R t hm.le hRp.le ht, val R t m hm.le hR hmt]
    have htp := hm.trans_le hmt
    have hlo : m * R < (m + R) * t := by
      linarith only [mul_le_mul_of_nonneg_left hmt (by positivity : 0 ≤ m + R), sq_pos_of_pos hm]
    rw [envelope, ite_eq_right hlo.not_ge]
    split
    · rename_i hhi
      rw [max_eq_right (by linarith only [hhi] : (R + t) * m - R * t ≤ 0)]
      simp
    · rename_i hhi
      rw [max_eq_left (by linarith only [hhi] : 0 ≤ (R + t) * m - R * t)]
      field_simp
      ring

/-- The envelope is linear above `2 * m` when the other leaves weigh at least `2 * m`. -/
theorem envelope_large {m R t : ℝ} (hm : 0 < m) (hR : 2 * m ≤ R) (ht : 2 * m ≤ t) :
    envelope m R t = R + t := by
  have hhi : m * R ≤ (R - m) * t := by
    linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ R - m),
      mul_le_mul_of_nonneg_left hR hm.le]
  have hlo : m * R < (m + R) * t := by
    linarith only [hhi, mul_pos hm (by linarith : 0 < t)]
  rw [envelope, ite_eq_right hlo.not_ge, ite_eq_left hhi]

theorem envelope_saving {m R t : ℝ} (hm : 0 < m) (hR : m ≤ R) (ht : 0 < t) :
    envelope m R t < m + R + t := by
  have hRp := hm.trans_le hR
  unfold envelope
  split
  · exact lt_add_of_pos_right _ ht
  split
  · linarith
  · rename_i hsmall hlarge
    have hlt : ((m + R)*t - m*R)^2 < (2*m*t)^2 :=
      pow_lt_pow_left₀ (by linarith only [hlarge]) (by linarith only [hsmall]) (by decide)
    apply (div_lt_iff₀ (by positivity : 0 < 4*m*R*t)).mpr
    linarith only [hlt, mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ m*t^2)]

end CommonGeneratorThresholds
