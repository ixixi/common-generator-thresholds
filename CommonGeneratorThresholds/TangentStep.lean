module

public import CommonGeneratorThresholds.TangentBoundary

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

def boundaryCurve (V S w t : ℝ) :=
  V * rootBoundary S t - w^2 * (rootBoundary S t / S)

variable {N S T t V w w' M b D K : ℝ}

theorem band_quotient (h : CrossingBand N S t) :
    1 ≤ rootBoundary S t / S * N^2 ∧ rootBoundary S t / S * N^2 ≤ 26 := by
  rw [div_mul_eq_mul_div,le_div_iff₀ h.pos,div_le_iff₀ h.pos]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h.factor.1 (sq_nonneg N),h.upper]
  linarith only [mul_le_mul_of_nonneg_right h.factor.2 (sq_nonneg N),h.lower]

theorem band_quotient_step (h : CrossingBand N S t) (k : CrossingBand N T t)
    (hST : S ≤ T) :
    |rootBoundary S t/S - rootBoundary T t/T| * N^4 ≤ 100*(T-S) := by
  have hn : 0 < N := by linarith [h.large]
  have hs := h.pos
  have ht := k.pos
  have hd := boundary_factor_step h k hST
  have h₁ : |rootBoundary S t-rootBoundary T t|/S*N^4 ≤ 48*(T-S) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    have hN : N ≤ 2*S := by nlinarith [h.large,h.lower]
    linarith only [mul_le_mul_of_nonneg_right hd hn.le,
      mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr hST)]
  have h₂ : |rootBoundary T t/S-rootBoundary T t/T| * N^4 ≤ 52*(T-S) := by
    rw [abs_of_nonneg (sub_nonneg.mpr
      (div_le_div_of_nonneg_left (zero_le_one.trans k.factor.1) hs hST))]
    field_simp
    have hst := mul_le_mul h.lower k.lower (sq_nonneg N) (by positivity)
    have hf : rootBoundary T t * N^4 ≤ 52*S*T := by
      linarith only [hst,mul_le_mul_of_nonneg_right k.factor.2 (by positivity : 0 ≤ N^4)]
    linarith only [mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hST)]
  have hh := mul_le_mul_of_nonneg_right (abs_sub_le (rootBoundary S t/S)
    (rootBoundary T t/S) (rootBoundary T t/T)) (show 0 ≤ N^4 by positivity)
  rw [← sub_div,abs_div,abs_of_pos hs] at hh
  linarith only [hh,h₁,h₂]

theorem band_linear_step (h : CrossingBand N S t) (k : CrossingBand N T t)
    (hST : S ≤ T) (hV : |V| ≤ 2*N^2) :
    (V*rootBoundary T t - V*rootBoundary S t)*N ≤ 48*(T-S) := by
  have hn : 0 < N := by linarith [h.large]
  have hh := mul_le_mul_of_nonneg_right (le_abs_self
    (V*(rootBoundary T t-rootBoundary S t))) hn.le
  rw [abs_mul,abs_sub_comm] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hV
    (mul_nonneg (abs_nonneg (rootBoundary S t-rootBoundary T t)) hn.le),
    boundary_factor_step h k hST]

theorem tangent_step (h : CrossingBand N S t) (k : CrossingBand N T t)
    (hST : S ≤ T) (hD : T-S = D) (hV : |V| ≤ 2*N^2)
    (hw : |w| ≤ M*N) (hw' : |w'| ≤ M*N) (hb : |w-w'| ≤ b) :
    (boundaryCurve V T w t - boundaryCurve V S w' t)*N ≤
      48*D + 100*D*M^2 + 52*M*b := by
  have hn : 0 < N := by linarith [h.large]
  have hM := nonneg_of_mul_nonneg_left ((abs_nonneg w).trans hw) hn
  have hb₀ := (abs_nonneg _).trans hb
  have he := band_quotient_step h k hST
  have hf : (rootBoundary S t/S-rootBoundary T t/T)*N^4 ≤ 100*D := by
    rw [← hD]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity : 0 ≤ N^4)).trans he
  have hq : 0 ≤ rootBoundary S t/S := div_nonneg (zero_le_one.trans h.factor.1) h.pos.le
  have hw₂ : w^2 ≤ M^2*N^2 := by rw [← mul_pow,← sq_abs w]; gcongr
  have h₁ : (rootBoundary S t/S-rootBoundary T t/T)*w^2*N ≤ 100*D*M^2 := by
    have hd : 0 ≤ D := hD ▸ sub_nonneg.mpr hST
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < N^3)).mp
    have hw₃ : w^2 ≤ M^2*N^3 := by
      exact hw₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.large (by decide)) (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg w),
      mul_le_mul_of_nonneg_left hw₃ (show 0 ≤ 100*D by positivity)]
  have h₂ : w'^2-w^2 ≤ b*(2*M*N) := by
    rw [sq_sub_sq]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm,mul_comm |w'+w|]
    exact mul_le_mul hb (by linarith [abs_add_le w' w]) (abs_nonneg _) hb₀
  have h₃ : (w'^2-w^2)*(rootBoundary S t/S)*N ≤ 52*M*b := by
    linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hq hn.le),
      mul_le_mul_of_nonneg_left (band_quotient h).2 (mul_nonneg hM hb₀)]
  unfold boundaryCurve
  linarith only [band_linear_step h k hST hV,hD,h₁,h₃]

theorem tangent_endpoint (h : CrossingBand N S t) (k : CrossingBand N T t)
    (hST : S ≤ T) (hV : |V| ≤ 2*N^2) (hw : |w| ≤ 1) (hw' : K*N ≤ |w'|)
    (hK : 0 ≤ K) (hd : T-S ≤ D*N) (hD : 48*D+27 ≤ K^2) :
    boundaryCurve V S w' t ≤ boundaryCurve V T w t - 1 := by
  have hn : 0 < N := by linarith [h.large]
  have h₁ : w'^2*(rootBoundary S t/S) ≥ K^2 := by
    have hw₂ : K^2*N^2 ≤ w'^2 := by rw [← mul_pow,← sq_abs w']; gcongr
    have hq : 0 ≤ rootBoundary S t/S := div_nonneg (zero_le_one.trans h.factor.1) h.pos.le
    linarith only [mul_le_mul_of_nonneg_right hw₂ hq,
      mul_le_mul_of_nonneg_left (band_quotient h).1 (sq_nonneg K)]
  have h₂ : w^2*(rootBoundary T t/T) ≤ 26 := by
    have hw₂ : w^2 ≤ N^2 := by rw [← sq_abs w]; gcongr; exact hw.trans k.large
    have hq : 0 ≤ rootBoundary T t/T := div_nonneg (zero_le_one.trans k.factor.1) k.pos.le
    linarith only [mul_le_mul_of_nonneg_right hw₂ hq,(band_quotient k).2]
  have h₃ : V*rootBoundary S t-V*rootBoundary T t ≤ 48*D := by
    have h₄ := band_linear_step (V:=-V) h k hST (by rwa [abs_neg])
    apply (mul_le_mul_iff_left₀ hn).mp
    linarith only [h₄,hd]
  unfold boundaryCurve
  linarith only [h₁,h₂,h₃,hD]

end CommonGeneratorThresholds
