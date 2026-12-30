module

public import CommonGeneratorThresholds.ThreeGain

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

variable {x y z p q S d u c E D b G V r a C A M P K t v Z w : ℝ}

/-- The positive solution to the short-edge boundary equation. -/
theorem shortLimit_identity (a : ℝ) (hs : 0 < x+y) (ht : 0 ≤ t) :
    ∃ v : ℝ, 0 < v ∧ v ≤ √(x+y) ∧ √(x+y)-t ≤ v ∧
      2*v*t = x+y-v^2 ∧
      v^2 * shortLimit a (x+y) (x-a*(x+y)) t = x*y := by
  let v := √(x+y+t^2)-t
  have hv : 0 < v := by
    unfold v
    rw [sub_pos, lt_sqrt ht]
    linarith only [hs]
  have he : 2*v*t = x+y-v^2 := by
    unfold v
    linarith only [sq_sqrt (show 0 ≤ x+y+t^2 by positivity)]
  refine ⟨v,hv,?_,?_,he,?_⟩
  · rw [le_sqrt hv.le hs.le]
    linarith only [he, mul_nonneg hv.le ht]
  · exact sub_le_sub (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t))) le_rfl
  have hb : √(1+t^2/(x+y)) = √(x+y+t^2)/√(x+y) := by
    rw [← sqrt_div (by positivity)]
    congr 1
    field_simp
  have he' : v*(√(1+t^2/(x+y))+t/√(x+y)) = √(x+y) := by
    rw [hb, ← add_div, ← mul_div_assoc, div_eq_iff (by positivity),
      mul_self_sqrt hs.le]
    unfold v
    linarith only [sq_sqrt (show 0 ≤ x+y+t^2 by positivity)]
  rw [shortLimit,rootBoundary,mul_left_comm,← mul_pow,he',sq_sqrt hs.le]
  field_simp
  ring


theorem shortLimit_iff (a : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 ≤ t) :
    gain x y z ≤ t^2 ↔ z ≤ shortLimit a (x+y) (x-a*(x+y)) t := by
  obtain ⟨v,hv,_,_,he,hb⟩ := shortLimit_identity a (add_pos hx hy) ht
  let u := √(x*y/z)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2*z = x*y := by
    unfold u
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hz.ne']
  have hg := signedGain_spec hx hy hz hu hu'
  rw [← sqrt_le_sqrt_iff (by positivity), signedGain_clip hx hy hz, sqrt_sq ht,
    max_le_iff, and_iff_left ht]
  have e : 2*u*(t-signedGain x y z) = (u-v)*(u+v+2*t) := by linarith only [hg,he]
  constructor
  · intro h
    have hle : v ≤ u := by
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < u+v+2*t)
      rw [← e]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
    rw [hb, ← hu']
    gcongr
  · intro h
    have hle : v ≤ u := by
      rw [← sq_le_sq₀ hv.le hu.le]
      apply le_of_mul_le_mul_right _ hz
      rw [hu', ← hb]
      gcongr
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*u)
    rw [e]
    exact mul_nonneg (sub_nonneg.mpr hle) (by positivity)


theorem near_geometry (hA : 0 < A) (hC : 0 < C) (_hw : 0 < w) (hw' : w ≤ 1)
    (hr : 4 ≤ r) (hAr : 2 ≤ A*r) (hCr : 2*C ≤ A^2*r^2)
    (hs : x+y ≤ r^2) (hs' : r^2 ≤ 2*(x+y)) (hx : A*r^2 ≤ x) (hy : A*r^2 ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : 0 ≤ shortLimit a (x+y) (x-a*(x+y)) t-z)
    (hz' : shortLimit a (x+y) (x-a*(x+y)) t-z ≤ C*w/r) :
    0 < z ∧ z ≤ x ∧ z ≤ y ∧ signedGain x y z ≤ t ∧
      t - signedGain x y z ≤ (16*C/A^2)*w/r^2 := by
  have hr' : 0 < r := by linarith only [hr]
  have hx' := lt_of_lt_of_le (by positivity) hx
  have hy' := lt_of_lt_of_le (by positivity) hy
  have hs0 := add_pos hx' hy'
  obtain ⟨v,hv,hvd,hdv,he,hb⟩ := shortLimit_identity a hs0 ht
  let Z := shortLimit a (x+y) (x-a*(x+y)) t
  change v^2*Z = x*y at hb
  change 0 ≤ Z-z at hz
  change Z-z ≤ C*w/r at hz'
  have hvr : v ≤ r := hvd.trans ((sqrt_le_iff).mpr ⟨hr'.le,hs⟩)
  have hrv : r ≤ 4*v := by
    have h : r ≤ 2*√(x+y) := by
      rw [← sq_le_sq₀ hr'.le (by positivity),mul_pow,sq_sqrt hs0.le]
      linarith only [hs',hs0]
    linarith only [h,hr,ht',hdv]
  have hvt : 2*v*t ≤ A*r^2 := by
    calc
      _ ≤ 2*r*1 := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hAr hr'.le]
  have hxl : x ≤ v^2 := by linarith only [he,hvt,hy]
  have hyl : y ≤ v^2 := by linarith only [he,hvt,hx]
  have hZ : A^2*r^2 ≤ Z := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
    rw [hb]
    calc
      _ ≤ r^2*(A^2*r^2) := by gcongr
      _ = A*r^2*(A*r^2) := by ring
      _ ≤ _ := by gcongr
  have hgap : Z-z ≤ C := by
    refine hz'.trans ((div_le_iff₀ hr').mpr ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [hw',hr]) hC.le
  have hzl : A^2*r^2 ≤ 2*z := by linarith only [hZ,hCr,hgap]
  have hz0 : 0 < z := by linarith only [hZ,hCr,hgap,hC]
  refine ⟨hz0,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
    linarith only [hb, mul_le_mul_of_nonneg_left (sub_nonneg.mp hz) (sq_nonneg v),
      mul_le_mul_of_nonneg_left hyl hx'.le]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
    linarith only [hb, mul_le_mul_of_nonneg_left (sub_nonneg.mp hz) (sq_nonneg v),
      mul_le_mul_of_nonneg_right hxl hy'.le]
  let u := √(x*y/z)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2*z = x*y := by
    unfold u
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hz0.ne']
  have hg := signedGain_spec hx' hy' hz0 hu hu'
  have e : 2*u*(t-signedGain x y z) = (u-v)*(u+v+2*t) := by linarith only [hg,he]
  have huv : v ≤ u := by
    rw [← sq_le_sq₀ hv.le hu.le]
    apply le_of_mul_le_mul_right _ hz0
    rw [hu', ← hb]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hz) (sq_nonneg _)
  have htv : t ≤ v := by linarith only [hrv,ht',hr]
  have hu'v : u-v ≤ 8*C/A^2*w/r^2 := by
    have hi : (u^2-v^2)*z*r ≤ r^2*C*w := by
      rw [show (u^2-v^2)*z = v^2*(Z-z) by linarith only [hu',hb], mul_assoc]
      exact le_trans (mul_le_mul (by gcongr : v^2 ≤ r^2) ((le_div_iff₀ hr').mp hz')
        (mul_nonneg hz hr'.le) (sq_nonneg r)) (by ring_nf; exact le_rfl)
    have hj : (u-v)*(r/4)*(A^2*r^2/2)*r ≤ r^2*C*w := by
      refine le_trans ?_ hi
      rw [sq_sub_sq,mul_comm (u+v)]
      have hv' : r/4 ≤ u+v := by linarith only [hu,hrv]
      have hz'' : A^2*r^2/2 ≤ z := by linarith only [hzl]
      gcongr
    field_simp
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr')
    linarith only [hj]
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*u)
    rw [e]
    exact mul_nonneg (sub_nonneg.mpr huv) (by positivity)
  · have hle : t - signedGain x y z ≤ 2*(u-v) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*u)
      rw [e]
      have h : u+v+2*t ≤ 4*u := by linarith only [huv,htv]
      linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr huv)]
    refine hle.trans ((mul_le_mul_of_nonneg_left hu'v (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    exact le_of_eq (by ring)


theorem GainShift.near_energy (h : GainShift x y z p q S d u c E D b G V)
    (hr : 0 < r) (hA : 0 < A) (hs : S ≤ r^2) (hx : A*r^2 ≤ x) (hy : A*r^2 ≤ y)
    (hxy : |x-splitRatio p q * S| ≤ C*r) :
    (E-c)*r^2 ≤ ((√p+√q)^2*C^2+p*q)/(2*A^2) := by
  have he := sub_nonneg.mpr h.lower
  have hq := h.hq
  have hp := h.hp
  have hxy' : (x-splitRatio p q * S)^2 ≤ (C*r)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hxy)).mpr hxy
  have hl : A^2*r^4 ≤ x*y := by
    rw [show A^2*r^4 = A*r^2*(A*r^2) by ring]
    have hx' := h.hx
    gcongr
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith only [h.center,mul_le_mul_of_nonneg_left hxy' (sq_nonneg (√p+√q)),
    mul_le_mul_of_nonneg_left hs (mul_pos hp hq).le,
    mul_le_mul_of_nonneg_left hl he]

theorem near_model_error {L R : ℝ} (hr : 1 ≤ r) (hw : 0 < w) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (h : t-G ≤ L*w/r^2) :
    t+R*t/(2*r^2)-(G+R*G/(2*r^2)) ≤ (1+R)*L*w/r^2 := by
  have hr' : 0 < r := by linarith only [hr]
  have hm : R/(2*r^2) ≤ R := by
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hR (by nlinarith only [hr])
  calc
    _ = (1+R/(2*r^2))*(t-G) := by ring
    _ ≤ (1+R)*(L*w/r^2) := by
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+R/(2*r^2))).trans
        (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hm) (by positivity))
    _ = _ := by ring

theorem GainShift.near_lower {J L : ℝ} (h : GainShift x y z p q S d u c E D b G V)
    (hr : 1 ≤ r) (hw : 0 < w) (hw' : 1 ≤ r*w) (hC : 0 < C) (hL : 0 < L) (hJ : 0 < J)
    (hM : M = 1+(p+q)+c+J) (hd : 1 ≤ d) (hdr : d ≤ r) (hrd : r ≤ 2*d)
    (hgap : r^2-S ≤ C*r*w) (he : (E-c)*r^2 ≤ J)
    (ht : t ≤ 1) (hdis : t-G ≤ L*w/r^2) (hGt : G ≤ t) :
    t-c/r+(p+q)*t/(2*r^2) - ((1+(p+q))*L + 2*c*C + 2*J + 80*M^3)*w/r^2 ≤ max V 0 := by
  have hr' : 0 < r := by linarith only [hr]
  have hb := h.hd
  have hc := h.hc
  have hR := add_pos h.hp h.hq
  have hM1 : 1 ≤ M := by linarith only [hM,hR,hc,hJ]
  have hM' : 0 < M := by linarith only [hM1]
  have hRM : p+q ≤ M := by linarith only [hM,hc,hJ]
  have he' : E ≤ M := by
    have hle : E-c ≤ (E-c)*r^2 := le_mul_of_one_le_right (sub_nonneg.mpr h.lower)
      (one_le_pow₀ hr)
    linarith only [hle,he,hM,hR]
  have hg := near_model_error hr hw hR.le hL.le hdis
  rcases le_total G 0 with hG | hG
  · have hG' : G+(p+q)*G/(2*r^2) ≤ 0 := by
      exact add_nonpos hG (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hR.le hG) (by positivity))
    refine le_trans ?_ (le_max_right _ _)
    have hc0 : 0 < c/r := by positivity
    have hp0 : 0 < (2*c*C + 2*J + 80*M^3)*w/r^2 := by positivity
    ring_nf at hg hG' hc0 hp0 ⊢
    linarith only [hg,hG',hc0,hp0]
  have hf : G-E/d+(p+q)*G/(2*d^2)-10*M^3/(d^2*d) ≤ V := by
    have hi := (abs_le.mp (h.second_bound hM1 hd hG (hGt.trans (ht.trans hM1)) he' hRM)).2
    rw [← h.square] at hi
    field_simp
    linarith only [hi]
  have h0 : r-d ≤ C*w := by
    apply le_of_mul_le_mul_right _ hr'
    rw [← h.square] at hgap
    linarith only [hgap,mul_le_mul_of_nonneg_right hdr hb.le]
  have h1 : c/d - c/r ≤ 2*c*C*w/r^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h0 hr'.le,
      mul_le_mul_of_nonneg_right hrd (mul_pos hC hw).le]
  have h2 : (E-c)/d ≤ 2*J*w/r^2 := by
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_left hw' hJ.le,
      mul_le_mul_of_nonneg_right hrd (mul_pos hJ hw).le]
  have h3 : 10*M^3/(d^2*d) ≤ 80*M^3*w/r^2 := by
    field_simp
    apply le_of_mul_le_mul_left _ hr'
    have hi : r^3 ≤ (2*d)^3 := by gcongr
    linarith only [hi,mul_le_mul_of_nonneg_right hw' (pow_nonneg hb.le 3)]
  have h4 : (p+q)*G/(2*r^2) ≤ (p+q)*G/(2*d^2) := by gcongr
  refine le_trans ?_ (le_max_left _ _)
  ring_nf at hf hg h1 h2 h3 h4 ⊢
  linarith only [hf,hg,h1,h2,h3,h4]


theorem shortLimit_nonneg_iff (a : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    gain x y z ≤ t^2 ↔ z ≤ shortLimit a (x+y) (x-a*(x+y)) t := by
  rcases hz.eq_or_lt with he | hz
  · subst z
    obtain ⟨v,hv,_,_,_,hb⟩ := shortLimit_identity a (add_pos hx hy) ht
    have hZ : 0 < shortLimit a (x+y) (x-a*(x+y)) t :=
      pos_of_mul_pos_right (hb.symm ▸ mul_pos hx hy : 0 < v^2 * _) (sq_nonneg v)
    simp [gain, hZ.le, sq_nonneg]
  exact shortLimit_iff a hx hy hz ht

theorem near_balance (hA : 0 < A) (hC : 0 < C) (hw : w ≤ 1)
    (ha : 4*A ≤ a) (ha' : 4*A ≤ 1-a)
    (hr : 4 ≤ r) (hr' : 2*C ≤ r) (hAr : C ≤ A*r)
    (hs : r^2 - S ≤ C*r*w) (hx : |x-a*S| ≤ C*r) :
    r^2 ≤ 2*S ∧ A*r^2 ≤ x ∧ A*r^2 ≤ S-x ∧ 1 ≤ √S ∧ r ≤ 2*√S := by
  have hr0 : 0 < r := by linarith only [hr]
  have hs' : r^2 ≤ 2*S := by
    linarith only [hs,mul_le_mul_of_nonneg_right hr' hr0.le,
      mul_le_mul_of_nonneg_left hw (mul_pos hC hr0).le]
  have hs0 : 1 ≤ S := by nlinarith only [hs',hr]
  have hs1 : 0 < S := by linarith only [hs0]
  have h1 := mul_le_mul_of_nonneg_right hAr hr0.le
  have h2 := mul_le_mul_of_nonneg_left hs' hA.le
  refine ⟨hs',?_,?_,one_le_sqrt.mpr hs0,?_⟩
  · linarith only [h1,h2,(abs_le.mp hx).1,mul_le_mul_of_nonneg_right ha hs1.le]
  · linarith only [h1,h2,(abs_le.mp hx).2,mul_le_mul_of_nonneg_right ha' hs1.le]
  · rw [← sq_le_sq₀ hr0.le (by positivity), mul_pow, sq_sqrt hs1.le]
    linarith only [hs1,hs']

theorem near_real_gain {L J : ℝ} (hp : 0 < p) (hq : 0 < q) (hA : 0 < A) (hC : 0 < C)
    (hw : 0 < w) (hw' : w ≤ 1) (hwr : 1 ≤ r*w) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 4*A ≤ splitRatio p q) (ha' : 4*A ≤ 1-splitRatio p q)
    (hr : 4 ≤ r) (hr' : 2*C ≤ r) (hAr : C ≤ A*r) (hAr' : 2 ≤ A*r) (hCr : 2*C ≤ A^2*r^2)
    (hL : L = 16*C/A^2) (hJ : J = ((√p+√q)^2*C^2+p*q)/(2*A^2))
    (hM : M = 1+(p+q)+√(p*q)+J)
    (hK : K = (1+(p+q))*L + 2*√(p*q)*C + 2*J + 80*M^3)
    (hs : 0 ≤ r^2 - S) (hs' : r^2 - S ≤ C*r*w)
    (hx : |x-splitRatio p q * S| ≤ C*r)
    (hz : 0 ≤ shortLimit (splitRatio p q) S (x-splitRatio p q * S) t-z)
    (hz' : shortLimit (splitRatio p q) S (x-splitRatio p q * S) t-z ≤ C*w/r) :
    0 < z ∧ z ≤ x ∧ z ≤ S-x ∧ gain x (S-x) z ≤ t^2 ∧
    t - √(p*q)/r + (p+q)*t/(2*r^2) - K*w/r^2 ≤ √(gain (x+p) (S-x+q) z) := by
  have hr0 : 0 < r := by linarith only [hr]
  obtain ⟨hs2,hx',hy',hd,hrd⟩ := near_balance hA hC hw' ha ha' hr hr' hAr hs' hx
  have hsum : x+(S-x) = S := by ring
  have hx0 := lt_of_lt_of_le (by positivity) hx'
  have hy0 := lt_of_lt_of_le (by positivity) hy'
  obtain ⟨hz0,hzx,hzy,hGt,hdis⟩ := near_geometry (x := x) (y := S-x) (z := z)
    (a := splitRatio p q) hA hC hw hw' hr hAr' hCr (by rw [hsum]; exact sub_nonneg.mp hs)
    (by rwa [hsum]) hx' hy' ht ht' (by rwa [hsum]) (by rwa [hsum])
  refine ⟨hz0, hzx, hzy, ?_, ?_⟩
  · rw [shortLimit_iff (splitRatio p q) hx0 hy0 hz0 ht, hsum]
    exact sub_nonneg.mp hz
  obtain ⟨u,E,D,b,h⟩ := gain_shift_identity hz0 hzx hzy hp hq
  rw [hsum] at h
  have hdr : √S ≤ r := (sqrt_le_iff).mpr ⟨hr0.le,sub_nonneg.mp hs⟩
  have he : (E-√(p*q))*r^2 ≤ J := hJ.symm ▸ h.near_energy hr0 hA (sub_nonneg.mp hs) hx' hy' hx
  have hL0 : 0 < L := by rw [hL]; positivity
  have hJ0 : 0 < J := by rw [hJ]; positivity
  rw [signedGain_clip (by positivity) (by positivity) hz0, hK]
  rw [← hL] at hdis
  exact h.near_lower (by linarith only [hr]) hw hwr hC hL0 hJ0 hM hd hdr hrd hs' he ht' hdis hGt


theorem near_powers {n ε : ℝ} (hn : 1 ≤ n) (he : 0 ≤ ε) (he' : ε ≤ 1/2) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ 1 ≤ √n*w ∧
      n^((1:ℝ)/2-ε) = √n*w ∧ n^(-(1:ℝ)/2-ε) = w/√n ∧ n^(-(1:ℝ)-ε) = w/n := by
  have hn0 : 0 < n := by linarith only [hn]
  have h1 : n^((1:ℝ)/2-ε) = √n*n^(-ε) := by
    rw [sqrt_eq_rpow, sub_eq_add_neg, Real.rpow_add hn0]
  refine ⟨n^(-ε), by positivity, Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith),
    h1 ▸ Real.one_le_rpow hn (sub_nonneg.mpr he'), h1, ?_, ?_⟩
  · rw [sqrt_eq_rpow, show -(1:ℝ)/2-ε = -ε-1/2 by ring, Real.rpow_sub hn0]
  · rw [show -(1:ℝ)-ε = -ε-1 by ring, Real.rpow_sub hn0, Real.rpow_one]

theorem near_nat_cast {x : ℤ} (h : 0 ≤ (x:ℝ)) : (x.toNat:ℝ) = x := by
  have hx : 0 ≤ x := by exact_mod_cast h
  exact_mod_cast Int.toNat_of_nonneg hx

set_option maxHeartbeats 700000 in
theorem near_to_gain {p q : ℕ} (hq : 0 < q) (hp : q ≤ p)
    {ε C : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      NearCandidate (splitRatio p q) ε C n t →
      ∃ x y z : ℕ, z ≤ x ∧ z ≤ y ∧ x+y ≤ n ∧ gain x y z ≤ t^2 ∧
        rootModel p q n t - K*(n:ℝ)^(-1-ε) ≤ √(gain ((x:ℝ)+p) ((y:ℝ)+q) z) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (hq.trans_le hp)
  have ha : 0 < splitRatio p q := by unfold splitRatio; positivity
  have ha' : 0 < 1-splitRatio p q := by
    unfold splitRatio
    rw [sub_pos,div_lt_iff₀ (by positivity),one_mul]
    exact lt_add_of_pos_right _ (sqrt_pos.mpr hq')
  obtain ⟨A,hA,ha1,ha2⟩ : ∃ A : ℝ, 0 < A ∧ 4*A ≤ splitRatio p q ∧
      4*A ≤ 1-splitRatio p q := by
    refine ⟨min (splitRatio p q) (1-splitRatio p q)/4, by positivity, ?_, ?_⟩
    · linarith only [min_le_left (splitRatio p q) (1-splitRatio p q)]
    · linarith only [min_le_right (splitRatio p q) (1-splitRatio p q)]
  obtain ⟨L,hL⟩ : ∃ L : ℝ, L = 16*C/A^2 := ⟨_,rfl⟩
  obtain ⟨J,hJ⟩ : ∃ J : ℝ, J = ((√(p:ℝ)+√q)^2*C^2+(p:ℝ)*q)/(2*A^2) := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M = 1+((p:ℝ)+q)+√((p:ℝ)*q)+J := ⟨_,rfl⟩
  obtain ⟨K,hK⟩ : ∃ K : ℝ, K = (1+((p:ℝ)+q))*L + 2*√((p:ℝ)*q)*C + 2*J + 80*M^3 :=
    ⟨_,rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hJ' : 0 < J := by rw [hJ]; positivity
  have hM' : 0 < M := by rw [hM]; positivity
  have hK' : 0 < K := by rw [hK]; positivity
  refine ⟨K,hK',?_⟩
  have htend : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), htend.eventually (eventually_ge_atTop 4),
    htend.eventually (eventually_ge_atTop (2*C)), htend.eventually (eventually_ge_atTop (C/A)),
    htend.eventually (eventually_ge_atTop (2/A))] with n hn hr hr' hAr hAr'
  intro t ht ht' hnear
  obtain ⟨S,x,z,hs,hs',hx,hz,hz'⟩ := hnear
  obtain ⟨w,hw,hw',hwr,h1,h2,h3⟩ := near_powers (by exact_mod_cast hn : 1 ≤ (n:ℝ)) he he'
  rw [h1, ← mul_assoc] at hs'
  rw [h2, ← mul_div_assoc] at hz'
  have h4 : C ≤ A*√n := by rw [mul_comm]; exact (div_le_iff₀ hA).mp hAr
  have h5 : 2 ≤ A*√n := by rw [mul_comm]; exact (div_le_iff₀ hA).mp hAr'
  have h6 : 2*C ≤ A^2*(√n)^2 := by
    rw [← mul_pow]
    linarith only [mul_le_mul h5 h4 hC.le (by positivity)]
  have hr2 : (√n)^2 = (n:ℝ) := sq_sqrt (by positivity)
  rw [← hr2] at hs hs'
  rw [sqrt_sq (sqrt_nonneg _)] at hs'
  obtain ⟨hz0,hzx,hzy,hg,hout⟩ := near_real_gain hp' hq' hA hC hw hw' hwr ht ht'.le
    ha1 ha2 hr hr' h4 h5 h6 hL hJ hM hK hs hs' hx hz hz'
  have hx' := near_nat_cast (hz0.le.trans hzx)
  have hy' := near_nat_cast (x := S-x) (by rw [Int.cast_sub]; exact hz0.le.trans hzy)
  have hz'' := near_nat_cast hz0.le
  rw [Int.cast_sub] at hy'
  rw [hr2] at hs hout
  refine ⟨x.toNat,(S-x).toNat,z.toNat,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (z.toNat:ℝ) ≤ x.toNat by rwa [hz'',hx'])
  · exact_mod_cast (show (z.toNat:ℝ) ≤ (S-x).toNat by rwa [hz'',hy'])
  · exact_mod_cast (show (x.toNat:ℝ)+(S-x).toNat ≤ n by rw [hx',hy']; linarith only [hs])
  · rwa [hz'',hx',hy']
  · rw [hz'',hx',hy',rootModel,h3,← mul_div_assoc]
    exact hout

end CommonGeneratorThresholds
