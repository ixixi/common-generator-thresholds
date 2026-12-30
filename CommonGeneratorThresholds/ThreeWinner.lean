module

public import CommonGeneratorThresholds.ThreeGain

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

variable {x y z p q S d u c E D b G V r a C A M P K : ℝ}

/-- Bounds on the budget factor, scale and energy of a near-maximizer. -/
theorem GainShift.winner_estimate (h : GainShift x y z p q S d u c E D b G V)
    (hr : 1 ≤ r) (hdr : d ≤ r) (hd : 1 ≤ d) (ha : 1 ≤ a)
    (hV : 0 < V) (hG : G ≤ a) (hcoarse : q ≤ 4*d*(G-V))
    (hC : 0 < C) (hpre : a*(G-V)*r^2 ≤ c*r+C)
    (hA : A = 4*(c+C)/q)
    (hM : M = 1+(p+q)+A+2*((c+C)+(p+q)*A))
    (hP : P = C+2*M^3*A) :
    r ≤ A*d ∧ E ≤ M ∧ a*E*r ≤ c*d + P := by
  have hq := h.hq
  have hc := h.hc
  have hh := h.hd
  have he := h.hc.trans_le h.lower
  have ha' : 0 < a := by linarith only [ha]
  have hr' : 0 < r := by linarith only [hr]
  have hA' : 0 < A := by rw [hA]; positivity
  have hR := add_pos h.hp h.hq
  have hM' : 0 < M := by rw [hM]; positivity
  have hΔ : 0 < G-V := pos_of_mul_pos_right (hq.trans_le hcoarse) (by positivity)
  have hg : 0 < G := by linarith only [hΔ,hV]
  have hpre' : a*(G-V)*r ≤ c+C := by
    apply le_of_mul_le_mul_right _ hr'
    linarith only [hpre, mul_le_mul_of_nonneg_left hr hC.le]
  have hcommon : a*r ≤ A*d := by
    apply le_of_mul_le_mul_right _ hq
    rw [hA]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hcoarse (mul_pos ha' hr').le,
      mul_le_mul_of_nonneg_left hpre' hh.le]
  have hrd : r ≤ A*d := by linarith only [hcommon,mul_le_mul_of_nonneg_right ha hr'.le]
  have haA : a ≤ A := by
    apply le_of_mul_le_mul_right _ hh
    exact (mul_le_mul_of_nonneg_left hdr ha'.le).trans hcommon
  have hbase : u*E ≤ S*(G-V)+(p+q)*G := by
    linarith only [h.shift, mul_le_mul_of_nonneg_left h.hD (mul_pos h.hs hV).le]
  have hscaled : S*(G-V) ≤ (c+C)*d := by
    have h0 : (G-V)*d ≤ c+C := by
      calc
        _ ≤ a*(G-V)*r := mul_le_mul (le_mul_of_one_le_left hΔ.le ha) hdr hh.le
          (mul_pos ha' hΔ).le
        _ ≤ _ := hpre'
    rw [← h.square]
    linarith only [mul_le_mul_of_nonneg_right h0 hh.le]
  have hEM : E ≤ M := by
    have h1 : (p+q)*G ≤ (p+q)*A*d := by
      refine le_trans (mul_le_mul_of_nonneg_left (hG.trans haA) hR.le) ?_
      exact le_mul_of_one_le_right (by positivity) hd
    have h2 : E ≤ 2*((c+C)+(p+q)*A) := by
      apply le_of_mul_le_mul_left _ hh
      linarith only [h1, hbase, hscaled, mul_le_mul_of_nonneg_right h.d_le he.le]
    linarith only [h2,hM,hA',hR]
  refine ⟨hrd,hEM,?_⟩
  have haM : a ≤ M := by
    linarith only [haA, hM, hR, hC, hc, mul_pos hR hA']
  have hRM : p+q ≤ M := by
    linarith only [hM, hC, hc, hA', mul_pos hR hA']
  have hcost : a*((p+q)+E)*G*r ≤ 2*M^3*A*d := by
    have hgM := hG.trans haM
    calc
      _ ≤ M*(M+M)*M*(A*d) := by gcongr
      _ = _ := by ring
  have hfirst : d*E ≤ S*(G-V)+((p+q)+E)*G := by
    linarith only [hbase, mul_nonneg (h.error hg.le).1 he.le]
  have hmain : S*(a*(G-V)*r^2) ≤ d*r*(c*d+C) := by
    refine le_trans (mul_le_mul_of_nonneg_left hpre h.hs.le) ?_
    rw [← h.square]
    linarith only [mul_le_mul_of_nonneg_left hdr (mul_pos hh hC).le]
  apply le_of_mul_le_mul_right _ (mul_pos hh hr')
  rw [hP]
  linarith only [hmain, mul_le_mul_of_nonneg_right hcost hr'.le,
    mul_le_mul_of_nonneg_right hfirst (mul_pos ha' (sq_pos_of_pos hr')).le]

theorem GainShift.winner_upper {t : ℝ} (h : GainShift x y z p q S d u c E D b G V)
    (hM : 1 ≤ M) (hd : 1 ≤ d) (hG : 0 ≤ G) (hGt : G ≤ t) (ht : t ≤ 1)
    (hE : E ≤ M) (hR : p+q ≤ M) (hc : p+q ≤ c*d)
    (hdr : d ≤ r) (hr : r ≤ A*d) (hK : 10*M^3*A^3 ≤ K) :
    V ≤ t - c/r + (p+q)*t/(2*r^2) + K/(r^2*r) := by
  have hd' := h.hd
  have hr' := hd'.trans_le hdr
  have hA : 0 < A := pos_of_mul_pos_left (hr'.trans_le hr) hd'.le
  have hM' : 0 < M := by linarith only [hM]
  have hR' := add_pos h.hp h.hq
  have hc' := h.hc
  have h0 : V ≤ t-c/d+(p+q)*t/(2*d^2)+10*M^3/(d^2*d) := by
    have h1 := (abs_le.mp (h.second_bound hM hd hG (hGt.trans (ht.trans hM)) hE hR)).1
    rw [← h.square] at h1
    field_simp
    linarith only [h1,mul_le_mul_of_nonneg_right h.lower (sq_nonneg d),
      mul_le_mul_of_nonneg_right hGt (pow_nonneg hd'.le 3),
      mul_le_mul_of_nonneg_left hGt (mul_pos hR' hd').le]
  refine h0.trans (add_le_add ?_ ?_)
  · have h1 : (p+q)*t*(r+d) ≤ 2*c*d*r := by
      calc
        _ ≤ (p+q)*1*(r+r) := by gcongr
        _ ≤ c*d*1*(r+r) := by gcongr
        _ = _ := by ring
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hdr)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 10*M^3*((A*d)^2*(A*d)) := by gcongr
      _ = 10*M^3*A^3*(d^2*d) := by ring
      _ ≤ _ := by gcongr


theorem GainShift.local_real (h : GainShift x y z p q S d u c E D b G V)
    (hp : 1 ≤ p) (hG : 0 < G) (hG' : G ≤ 1) (hdr : d ≤ r)
    (hE : E*r ≤ c*d+P) (hK : 2 ≤ K) (hP : 2*P ≤ K*c) (hPK : 2*P ≤ K^2) :
    r^2-S ≤ K*r ∧ |x-splitRatio p q * S|^2 ≤ K^2*(r^2*r) ∧
    0 < z-x*y/S ∧ z-x*y/S ≤ K*r := by
  have hr := h.hd.trans_le hdr
  have hd := h.hd
  have hs := h.hs
  have hc := h.hc
  have hu := h.hu
  have hz := h.hz
  have hx := h.hx
  have hy := h.hy
  have hs' : S ≤ r^2 := h.square ▸ ((sq_le_sq₀ hd.le hr.le).mpr hdr)
  have hz' : (z-x*y/S)*S = 2*u*G*z := by
    rw [h.initial, sub_mul, div_mul_cancel₀ _ hs.ne']
    linarith only [h.usq]
  have hxy : x*y ≤ r^2*r^2 := by
    have hx' : x ≤ r^2 := by linarith only [hs', h.sum, hy]
    have hy' : y ≤ r^2 := by linarith only [hs', h.sum, hx]
    gcongr
  refine ⟨?_,?_,?_,?_⟩
  · have ha : 2*(r-d)*c ≤ K*c := by
      linarith only [hE, hP, mul_le_mul_of_nonneg_right h.lower hr.le]
    apply le_of_mul_le_mul_right _ hc
    rw [← h.square]
    linarith only [mul_le_mul_of_nonneg_right ha hr.le, mul_nonneg hc.le (sq_nonneg (r-d))]
  · have hL : 1 ≤ (√p+√q)^2 := by
      exact one_le_pow₀ (by linarith only [one_le_sqrt.mpr hp, sqrt_nonneg q])
    have hl : (x-splitRatio p q * S)^2 ≤ 2*(E-c)*(x*y) := by
      linarith only [h.center, mul_le_mul_of_nonneg_right hL (sq_nonneg (x-splitRatio p q * S)),
        mul_pos (mul_pos h.hp h.hq) hs]
    have hlt : 2*(E-c)*r ≤ K^2 := by
      linarith only [hE, hPK, mul_le_mul_of_nonneg_left hdr hc.le]
    rw [sq_abs]
    apply le_of_mul_le_mul_right _ hr
    calc
      _ ≤ 2*(E-c)*r*(x*y) := by linarith only [mul_le_mul_of_nonneg_right hl hr.le]
      _ ≤ K^2*(r^2*r^2) := mul_le_mul hlt hxy (mul_pos hx hy).le (sq_nonneg K)
      _ = _ := by ring
  · apply pos_of_mul_pos_left _ hs.le
    rw [hz']
    positivity
  · have hú : u ≤ r := by
      rw [← sq_le_sq₀ hu.le hr.le]
      linarith only [h.initial, hs',mul_pos hu hG]
    have hzs : z ≤ S := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
      rw [h.usq]
      linarith only [mul_le_mul_of_nonneg_left h.long hs.le, sq_nonneg (x-y),
        congrArg (fun a : ℝ => a^2) h.sum, mul_pos hx hy]
    apply le_of_mul_le_mul_right _ hs
    rw [hz']
    calc
      _ ≤ K*r*1*S := by gcongr
      _ = _ := by ring

theorem winner_scale {n : ℕ} :
    ((n:ℝ)^((3:ℝ)/4))^2 = (n:ℝ)*√n := by
  rw [← Real.rpow_mul_natCast (by positivity), sqrt_eq_rpow,
    show (3:ℝ)/4*(↑(2:ℕ)) = 1+1/2 by norm_num]
  rcases n.eq_zero_or_pos with hn | hn
  · subst n
    norm_num
  rw [Real.rpow_add (by positivity), Real.rpow_one]


set_option maxHeartbeats 600000 in
theorem winner_local {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (t H : ℝ) (x y z k : ℕ),
      0 ≤ t → t < 1 → 0 < H → t - √((p:ℝ)*q)/√n - C/n ≤ H →
      z ≤ y → y ≤ x → x+y+k ≤ n → gain x y z ≤ (k:ℝ)+t^2 →
      (k:ℝ)+H^2 ≤ gain ((x:ℝ)+p) ((y:ℝ)+q) z →
      k = 0 ∧ H ≤ rootModel p q n t + K / (n*√n) ∧
      LocalCandidate (splitRatio p q) K n x y z := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp' : (q:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 := hq'.trans_le hp'
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  let c := √((p:ℝ)*q)
  let R : ℝ := (p:ℝ)+q
  obtain ⟨A,hAd⟩ : ∃ A : ℝ, A = 4*(c+C)/(q:ℝ) := ⟨_,rfl⟩
  obtain ⟨M,hMd⟩ : ∃ M : ℝ, M = 1+R+A+2*((c+C)+R*A) := ⟨_,rfl⟩
  obtain ⟨P,hPd⟩ : ∃ P : ℝ, P = C+2*M^3*A := ⟨_,rfl⟩
  obtain ⟨K,hKd⟩ : ∃ K : ℝ, K = 2+2*P/c+2*P+10*M^3*A^3 := ⟨_,rfl⟩
  have hc : 0 < c := by unfold c; positivity
  have hR : 0 < R := by unfold R; positivity
  have hA : 0 < A := by rw [hAd]; positivity
  have hM : 0 < M := by rw [hMd]; positivity
  have hP : 0 < P := by rw [hPd]; positivity
  have hK : 0 < K := by rw [hKd]; positivity
  have hK2 : 2 ≤ K := by rw [hKd]; linarith only [show 0 < 2*P/c by positivity, hP,
    show 0 < 10*M^3*A^3 by positivity]
  have hKc : 2*P ≤ K*c := by
    rw [← div_le_iff₀ hc]
    rw [hKd]
    linarith only [hP,show 0 < 10*M^3*A^3 by positivity]
  have hKP : 2*P ≤ K^2 := by
    have h0 : 2*P ≤ K := by
      rw [hKd]
      linarith only [show 0 < 2*P/c by positivity, show 0 < 10*M^3*A^3 by positivity]
    nlinarith only [hK2,h0]
  have hK' : 10*M^3*A^3 ≤ K := by
    rw [hKd]
    linarith only [show 0 < 2*P/c by positivity, hP]
  refine ⟨K, hK, ?_⟩
  have htend : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually (eventually_ge_atTop 1),
    htend.eventually (eventually_gt_atTop (3*P/c)),
    htend.eventually (eventually_ge_atTop (R*A/c))] with n hn hn' hn''
  intro t H x y z k ht ht' hH hnear hzy hyx hxy hG hV
  have hz : 0 < (z:ℝ) := by
    have h : 0 < z := by
      by_contra! hz
      have : z = 0 := by omega
      subst z
      simp [gain] at hV
      linarith only [hV, Nat.cast_nonneg (α := ℝ) k, sq_pos_of_pos hH]
    exact_mod_cast h
  have hy : (z:ℝ) ≤ y := by exact_mod_cast hzy
  have hx : (y:ℝ) ≤ x := by exact_mod_cast hyx
  have hx' := hz.trans_le (hy.trans hx)
  have hy' := hz.trans_le hy
  have hs : (x:ℝ)+y ≤ n := by exact_mod_cast (show x+y ≤ n by omega)
  have hd : 1 ≤ √((x:ℝ)+y) := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ x+y by
    have : 0 < z := by exact_mod_cast hz
    omega))
  have hdr := sqrt_le_sqrt hs
  have hmon := gain_shift_mono hz.le (hy.trans hx) hy hp0.le hq'.le
  have hv : 0 < gain ((x:ℝ)+p) ((y:ℝ)+q) z :=
    lt_of_lt_of_le (by positivity) hV
  have hg := hv.trans_le hmon
  obtain ⟨hsg,hg'⟩ := signedGain_pos hz (hy.trans hx) hy hg
  obtain ⟨hsv,hv'⟩ := signedGain_pos hz (show (z:ℝ) ≤ x+(p:ℝ) by linarith only [hy,hx,hp0])
    (show (z:ℝ) ≤ y+(q:ℝ) by linarith only [hy,hq']) hv
  obtain ⟨u,E,D,b,h⟩ := gain_shift_identity hz (hy.trans hx) hy hp0 hq'
  rw [← hsg, ← hsv] at h
  let G := √(gain x y z)
  let V := √(gain ((x:ℝ)+p) ((y:ℝ)+q) z)
  let d := √((x:ℝ)+y)
  let r := √(n:ℝ)
  let a := √((k:ℝ)+1)
  have hr : 0 < r := by change 1 ≤ r at hn; exact lt_of_lt_of_le zero_lt_one hn
  have hr2 : r^2 = n := sq_sqrt (by positivity)
  have ha : 1 ≤ a := one_le_sqrt.mpr (by simp)
  have hG' : G^2 ≤ k+t^2 := by unfold G; rwa [sq_sqrt hg.le]
  have hV' : k+H^2 ≤ V^2 := by unfold V; rwa [sq_sqrt hv.le]
  have hGG : 0 < G := sqrt_pos.mpr hg
  have hVV : 0 < V := sqrt_pos.mpr hv
  have hle : V ≤ G := sqrt_le_sqrt hmon
  have hGa : G ≤ a := by
    unfold a
    rw [le_sqrt hGG.le (by positivity)]
    nlinarith only [hG', (sq_le_sq₀ ht zero_le_one).mpr ht'.le]
  have hbu := root_budget (Nat.cast_nonneg _) ht ht'.le hH hVV.le hle hG' hV'
  have hpre : a*(G-V)*r^2 ≤ c*r+C := by
    change t-c/r-C/(n:ℝ) ≤ H at hnear
    rw [← hr2] at hnear
    field_simp at hnear
    linarith only [hnear, mul_le_mul_of_nonneg_right hbu (sq_nonneg r)]
  have hco : (q:ℝ) ≤ 4*d*(G-V) := by
    refine (gain_shift_coarse hz hy hx hq' hp' hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [show √(2:ℝ) ≤ 2 by rw [sqrt_le_iff]; norm_num] : 2*√2 ≤ 4)
      (sqrt_nonneg _)) (sub_nonneg.mpr hle)
  obtain ⟨hrd,hEM,he⟩ := h.winner_estimate hn hdr hd ha hVV hGa hco hC hpre
    hAd hMd hPd
  have hk : k = 0 := by
    by_contra hk
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have ha' : 4/3 ≤ a := by
      unfold a
      rw [le_sqrt (by norm_num) (by positivity)]
      linarith only [hk']
    have hcost : 4/3*c*r ≤ a*E*r :=
      mul_le_mul_of_nonneg_right (mul_le_mul ha' h.lower hc.le (by positivity)) hr.le
    have hs' : 3*P < r*c := (div_lt_iff₀ hc).mp hn'
    linarith only [hs',hcost,he,mul_le_mul_of_nonneg_left hdr hc.le]
  subst k
  simp only [a, Nat.cast_zero, zero_add, Real.sqrt_one, one_mul] at he hG' hV'
  have hGt : G ≤ t := (sq_le_sq₀ hGG.le ht).mp hG'
  have hHV : H ≤ V := (sq_le_sq₀ hH.le hVV.le).mp hV'
  have hM1 : 1 ≤ M := by rw [hMd]; linarith only [hR,hA,hc,hC,mul_pos hR hA]
  have hMR : R ≤ M := by rw [hMd]; linarith only [hA,hc,hC,mul_pos hR hA]
  have hcd : R ≤ c*d := by
    apply le_of_mul_le_mul_right _ hA
    linarith only [(div_le_iff₀ hc).mp hn'',mul_le_mul_of_nonneg_left hrd hc.le]
  have hupper := h.winner_upper hM1 hd hGG.le hGt ht'.le hEM hMR hcd hdr hrd hK'
  change V ≤ t-c/r+R*t/(2*r^2)+K/(r^2*r) at hupper
  rw [hr2] at hupper
  obtain ⟨hl,hw,hz0,hz1⟩ := h.local_real hp1 hGG (hGt.trans ht'.le) hdr he hK2 hKc hKP
  rw [hr2] at hl hw
  refine ⟨rfl,hHV.trans hupper,hl,?_,hz0,hz1⟩
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), mul_pow, winner_scale]
  exact hw

end CommonGeneratorThresholds
