module

public import CommonGeneratorThresholds.ThreeTarget

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter MeasureTheory

variable {a h l S t w U V E n r : ℝ}

def approxShort (a n S w t : ℝ) : ℝ :=
  a*(1-a)*(n+2*t^2+2*t*√n+t^3/√n)+(a*(1-a)+a*(1-a)*t/√n)*(S-n)+
    (1-2*a)*w+((1-2*a)*t)^2

theorem short_square (hS : 0 < S) (t w a : ℝ) :
    shortLimit a S w t =
      a*(1-a)*(√(S+t^2)+t)^2 + (1-2*a)*w + ((1-2*a)*t)^2 -
        ((w-(1-2*a)*t*(√(S+t^2)-t))/(√(S+t^2)-t))^2 := by
  let x := √(S+t^2)
  have hx : x^2 = S+t^2 := Real.sq_sqrt (by positivity)
  have hp : (x+t)*(x-t) = S := by linarith
  have hp' : (x+t)*(x-t) ≠ 0 := hp ▸ hS.ne'
  have hm : x-t ≠ 0 := right_ne_zero_of_mul hp'
  have hy : √(1+t^2/S) = x/√S := by
    unfold x
    rw [← Real.sqrt_div (by positivity),add_div,div_self hS.ne']
  rw [shortLimit,rootBoundary,hy,← add_div,div_pow,Real.sq_sqrt hS.le]
  change _ = a*(1-a)*(x+t)^2 + (1-2*a)*w + ((1-2*a)*t)^2 -
    ((w-(1-2*a)*t*(x-t))/(x-t))^2
  rw [← hp]
  have hx' : x+t ≠ 0 := left_ne_zero_of_mul hp'
  field_simp
  ring


theorem approx_square (hn : 0 < n) (hS : 0 < S) (t w a : ℝ) :
    approxShort a n S w t - shortLimit a S w t =
      a*(1-a)*t/√n*(√(S+t^2)-√n)^2 +
        ((w-(1-2*a)*t*(√(S+t^2)-t))/(√(S+t^2)-t))^2 := by
  rw [short_square hS,approxShort]
  rw [sub_sub_eq_add_sub,sub_add_eq_sub_sub,sub_add_eq_sub_sub]
  field_simp
  linear_combination
    -a*(1-a)*(√n+t)*Real.sq_sqrt (by positivity : 0 ≤ S+t^2) +
     a*(1-a)*t*Real.sq_sqrt hn.le


theorem plane_gap (hs : 0 < S) (hn : 0 < n) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hU : 1 ≤ U) (hl : U ≤ n-S) (hu : n-S ≤ 3*U) :
    |√(S+t^2)-√n| ≤ 3*U/√n := by
  have hx : √(S+t^2) ≤ √n := Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hx),neg_sub,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (√n-√(S+t^2))*(√n+√(S+t^2)) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    _ ≤ 3*U := by
      nlinarith [Real.sq_sqrt hn.le,Real.sq_sqrt (show 0 ≤ S+t^2 by positivity)]

theorem plane_bounds (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hn : 8 ≤ √n) (hU : 1 ≤ U) (hU' : U ≤ √n) (hV : 1 ≤ V)
    (hl : U ≤ n-S) (hu : n-S ≤ 3*U) (hw : |w-(1-2*a)*t*√n| ≤ V) :
    0 ≤ approxShort a n S w t - shortLimit a S w t ∧
    approxShort a n S w t - shortLimit a S w t ≤
      9*(U^2/(n*√n)) + 100*(V^2/n) := by
  have hn' := Real.sqrt_pos.mp (by linarith : 0 < √n)
  have hS : 0 < S := by nlinarith [Real.sq_sqrt hn'.le]
  have hd := plane_gap hS hn' ht ht' hU hl hu
  have hd' := hd.trans (show 3*U/√n ≤ 3 by rw [div_le_iff₀ (by positivity)]; linarith)
  have hh : √n/2 ≤ √(S+t^2)-t := by linarith [(abs_le.mp hd').1]
  have hh' : 0 < √(S+t^2)-t := by linarith
  have hα := sub_nonneg.mpr ha'
  rw [approx_square hn' hS]
  refine ⟨by positivity,add_le_add ?_ ?_⟩
  · calc
      _ ≤ 1/√n*(3*U/√n)^2 := by
        rw [←sq_abs]
        gcongr; nlinarith [mul_nonneg ha hα]
      _ = _ := by
        rw [div_pow,Real.sq_sqrt hn'.le]
        ring

  have hlt : |(1-2*a)*t| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hp : |√n-(√(S+t^2)-t)| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hd').1,(abs_le.mp hd').2]
  have hy : |w-(1-2*a)*t*(√(S+t^2)-t)| ≤ 5*V := by
    rw [show w-(1-2*a)*t*(√(S+t^2)-t) =
        w-(1-2*a)*t*√n+(1-2*a)*t*(√n-(√(S+t^2)-t)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hlt hp (abs_nonneg _) zero_le_one]
  calc
    _ ≤ (5*V/(√n/2))^2 := by
      rw [←sq_abs,abs_div,abs_of_pos hh']
      gcongr
    _ = _ := by
      rw [div_pow,div_pow,Real.sq_sqrt hn'.le]
      ring

theorem plane_scale (hn : 1 ≤ n) :
    9*((n^((2:ℝ)/5))^2/(n*√n)) + 100*((n^((1:ℝ)/5))^2/n) ≤ 109*n^(-(3:ℝ)/5) := by
  have hn' := zero_lt_one.trans_le hn
  rw [←Real.rpow_mul_natCast hn'.le,←Real.rpow_mul_natCast hn'.le,
    Real.sqrt_eq_rpow]
  have hpow : n* n^((1:ℝ)/2) = n^(1+(1:ℝ)/2) := by
    rw [Real.rpow_add hn',Real.rpow_one]
  rw [hpow,← Real.rpow_sub hn']
  have hpow' : n^((1:ℝ)/5*↑(2:ℕ))/n = n^((1:ℝ)/5*↑(2:ℕ)-1) := by
    rw [Real.rpow_sub hn',Real.rpow_one]
  rw [hpow',show (1:ℝ)/5*↑(2:ℕ)-1= -3/5 by norm_num]
  linarith only [Real.rpow_le_rpow_of_exponent_le hn
    (show (2:ℝ)/5*↑(2:ℕ)-(1+1/2) ≤ -3/5 by norm_num)]

end CommonGeneratorThresholds
