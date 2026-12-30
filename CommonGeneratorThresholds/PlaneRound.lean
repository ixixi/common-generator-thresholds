module

public import CommonGeneratorThresholds.LocalPlane
public import CommonGeneratorThresholds.TangentCrossing

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter MeasureTheory

variable {a h l S t w U V E n r : ℝ}

def ClearBox (a l A U V E : ℝ) : Prop :=
  ∀ d j k : ℤ, 1 ≤ d → (d:ℝ)*E ≤ 2 →
    |(j:ℝ) + l*d| *V ≤ 2 → 2 < |(k:ℝ) + a*j + A*d| *U

def BoxProperty : Prop :=
  ∀ {U V E : ℝ}, 2 < U → 2 < V → 0 < E →
    ∀ (a l A : ℝ), ClearBox a l A U V E →
    ∀ S₀ w₀ Z₀ : ℝ,
    ∃ S x z : ℤ, |(S:ℝ)-S₀| ≤ U ∧ |(x:ℝ)-a*S-w₀| ≤ V ∧
      2*E ≤ Z₀+A*(S-S₀)+l*(x-a*S-w₀)-z ∧
      Z₀+A*(S-S₀)+l*(x-a*S-w₀)-z ≤ 4*E

theorem approx_affine (S₀ w₀ S w a t n : ℝ) :
    approxShort a n S₀ w₀ t + (a*(1-a)+a*(1-a)*t/√n)*(S-S₀) +
      (1-2*a)*(w-w₀) = approxShort a n S w t := by
  unfold approxShort
  ring

theorem plane_round (box : BoxProperty) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : 8 ≤ √n) (he : 0 < E)
    (hU : 2 < U) (hV : 2 < V) (hU' : U ≤ √n) (hV' : V ≤ √n)
    (hscale : 9*(U^2/(n*√n)) + 100*(V^2/n) ≤ E)
    (hc : ClearBox a (1-2*a) (a*(1-a)+a*(1-a)*t/√n) U V E) :
    ∃ S x z : ℤ, U ≤ n-S ∧ n-S ≤ 3*U ∧ |(x:ℝ)-a*S| ≤ 2*√n ∧
    E ≤ shortLimit a S (x-a*S) t - z ∧
    shortLimit a S (x-a*S) t - z ≤ 4*E := by
  let S₀ := n-2*U
  let w₀ := (1-2*a)*t*√n
  obtain ⟨S,x,z,hs,hx,hl,hu⟩ := box hU hV he _ _ _ hc S₀ w₀ (approxShort a n S₀ w₀ t)
  rw [approx_affine] at hl hu
  unfold S₀ at hs
  have hs' : U ≤ n-S := by linarith [(abs_le.mp hs).2]
  have hs'' : n-S ≤ 3*U := by linarith [(abs_le.mp hs).1]
  have hh := plane_bounds ha ha' ht ht' hn (by linarith : 1 ≤ U) hU' (by linarith : 1 ≤ V)
    hs' hs'' hx
  refine ⟨S,x,z,hs',hs'',?_,by linarith [hh.2],by linarith [hh.1]⟩
  have hw : |w₀| ≤ √n := by
    rw [show w₀=(1-2*a)*t*√n from rfl,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (by positivity) (by rw [abs_le]; constructor <;> nlinarith)
  linarith only [abs_sub_abs_le_abs_sub ((x:ℝ)-a*S) w₀,hx,hV',hw]


def ThinExceptional (a : ℝ) : Prop :=
  ∀ (u v : ℝ), 0 < u → u < v → v < 1 →
    ∃ C c : ℝ, 109 ≤ C ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ B : Set ℝ, B ⊆ Set.Icc u v ∧ c ≤ volume.real B ∧
        ∀ t ∈ B, ClearBox a (1-2*a) (a*(1-a)+a*(1-a)*t/√n)
          (n^((2:ℝ)/5)) (n^((1:ℝ)/5)) (C*n^(-(3:ℝ)/5))

theorem round_frequency (box : BoxProperty) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hex : ThinExceptional a) : FrequentCandidates a (1/10) := by
  intro u v hu huv hv
  obtain ⟨C,c,hC,hC',hc,h⟩ := hex u v hu huv hv
  refine ⟨4*C,c,by positivity,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 100] with n h hn
  have hn₀ : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by linarith
  have hn₂ : 8 ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
  have hU : 2 < (n:ℝ)^((1:ℝ)/5) := by
    have hlo := Real.rpow_lt_rpow (by norm_num : 0 ≤ (2:ℝ)^5) (show (2:ℝ)^5 < n by linarith)
      (by norm_num : (0:ℝ) < 1/5)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),show ↑(5:ℕ)*((1:ℝ)/5)=1 by norm_num,
      Real.rpow_one] at hlo
    exact hlo
  have hV := Real.rpow_le_rpow_of_exponent_le hn₁ (show (1:ℝ)/5 ≤ 2/5 by norm_num)
  have hV' : (n:ℝ)^((2:ℝ)/5) ≤ √n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)

  obtain ⟨B,hB,hc',hb⟩ := h
  refine ⟨B,hB,hc',?_⟩
  intro t ht
  obtain ⟨hu',hv'⟩ := hB ht
  obtain ⟨S,x,z,hs,hs',hx,hz,hz'⟩ := plane_round box ha ha' (hu.le.trans hu') (hv'.trans hv.le)
    hn₂ (by positivity) (hU.trans_le hV) hU hV' (hV.trans hV')
    ((plane_scale hn₁).trans (mul_le_mul_of_nonneg_right hC (by positivity))) (hb t ht)
  unfold NearCandidate
  rw [show (1:ℝ)/2-1/10=2/5 by norm_num,show -(1:ℝ)/2-1/10= -3/5 by norm_num]
  refine ⟨S,x,z,le_trans (by positivity) hs,hs'.trans ?_,hx.trans ?_,le_trans (by positivity) hz,?_⟩
  · gcongr; linarith
  · gcongr; linarith
  · rw [mul_assoc]
    exact hz'

end CommonGeneratorThresholds
