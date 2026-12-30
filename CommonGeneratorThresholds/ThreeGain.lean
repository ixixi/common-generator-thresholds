module

public import CommonGeneratorThresholds.ThreeTarget

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

theorem gain_shift_mono {x y z p q : ℝ} (hz : 0 ≤ z) (hx : z ≤ x) (hy : z ≤ y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : gain (x+p) (y+q) z ≤ gain x y z := by
  rcases hz.eq_or_lt with hz | hz
  · subst z
    simp [gain]
  have hx' := hz.trans_le hx
  have hy' := hz.trans_le hy
  have hm : (x+p+(y+q))*z-(x+p)*(y+q) ≤ (x+y)*z-x*y := by
    nlinarith only [mul_le_mul_of_nonneg_left hx hq, mul_le_mul_of_nonneg_left hy hp,
      mul_nonneg hp hq]
  unfold gain
  gcongr <;> linarith

def signedGain (x y z : ℝ) : ℝ := ((x+y)*z-x*y)/(2*√(x*y)*√z)

theorem signedGain_clip {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    √(gain x y z) = max (signedGain x y z) 0 := by
  rw [sqrt_gain hx.le hy.le hz.le, ← max_div_div_right (by positivity), zero_div]
  rfl

theorem signedGain_spec {x y z u : ℝ} (_hx : 0 < x) (_hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (hu' : u^2*z = x*y) :
    2*u*signedGain x y z = x+y-u^2 := by
  have h : √(x*y) = u*√z := by
    rw [← hu', sqrt_mul (sq_nonneg u), sqrt_sq hu.le]
  unfold signedGain
  rw [h, show 2 * (u*√z) * √z = 2*u*z by rw [mul_assoc, mul_assoc, mul_self_sqrt hz.le, mul_assoc]]
  field_simp
  linarith only [hu']

/-- The quantities in the exact shift formula.  Here E includes the product
term and b is S times the increase of the denominator ratio. -/
structure GainShift (x y z p q S d u c E D b G V : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hp : 0 < p
  hq : 0 < q
  hs : 0 < S
  sum : S = x+y
  hd : 0 < d
  square : d^2 = S
  hu : 0 < u
  usq : u^2*z = x*y
  long : S ≤ 2*u^2
  hc : 0 < c
  cost : c = √(p*q)
  lower : c ≤ E
  energy : 2*E*(x*y) = p*y^2+q*x^2+p*q*S
  hD : 1 ≤ D
  denom : S*(D^2-1) = p+q+2*E
  hb : 0 ≤ b
  ratio : b = S*(D-1)
  initial : 2*u*G = S-u^2
  shift : S*D*V = (S+(p+q))*G-u*E

set_option maxHeartbeats 800000 in
theorem gain_shift_identity {x y z p q : ℝ} (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ u E D b : ℝ, GainShift x y z p q (x+y) (√(x+y)) u (√(p*q)) E D b
      (signedGain x y z) (signedGain (x+p) (y+q) z) := by
  have hx' := hz.trans_le hx
  have hy' := hz.trans_le hy
  have hs : 0 < x+y := by positivity
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℝ, 0 < u ∧ u^2*z = x*y := by
    refine ⟨√(x*y/z), by positivity, ?_⟩
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hz.ne']
  obtain ⟨E, hE⟩ : ∃ E : ℝ, 2*E*(x*y) = p*y^2+q*x^2+p*q*(x+y) := by
    refine ⟨(p*y^2+q*x^2+p*q*(x+y))/(2*x*y), ?_⟩
    field_simp
  have he : √(p*q) ≤ E := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(x*y))
    rw [sqrt_mul hp.le]
    have ha := sq_nonneg (√p*y-√q*x)
    rw [sub_sq, mul_pow, mul_pow, sq_sqrt hp.le, sq_sqrt hq.le] at ha
    linarith only [hE, ha, show 0 < p*q*(x+y) by positivity]
  obtain ⟨D, hD, hD'⟩ : ∃ D : ℝ, 1 ≤ D ∧ D^2*(x*y) = (x+p)*(y+q) := by
    refine ⟨√((x+p)*(y+q)/(x*y)), ?_, ?_⟩
    · rw [one_le_sqrt, le_div_iff₀ (by positivity), one_mul]
      gcongr <;> linarith
    · rw [sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hd : (x+y)*(D^2-1) = p+q+2*E := by
    apply mul_right_cancel₀ (show x*y ≠ 0 by positivity)
    linear_combination (x+y)*hD' - hE
  have ha := signedGain_spec hx' hy' hz hu hu'
  refine ⟨u, E, D, (x+y)*(D-1), hx', hy', hz, hp, hq, hs, rfl, by positivity, sq_sqrt hs.le,
    hu, hu', ?_, by positivity, rfl, he, hE, hD, hd, mul_nonneg hs.le (sub_nonneg.mpr hD),
    rfl, ha, ?_⟩
  · apply le_of_mul_le_mul_right _ hz
    nlinarith only [hu', mul_le_mul_of_nonneg_left hy hx'.le,
      mul_le_mul_of_nonneg_left hx hy'.le]
  have hw := signedGain_spec (show 0 < x+p by positivity) (show 0 < y+q by positivity)
    hz (show 0 < D*u by exact mul_pos (by linarith) hu)
    (by rw [mul_pow, mul_assoc, hu', hD'])
  apply mul_left_cancel₀ (show 2*u ≠ 0 by positivity)
  linear_combination (x+y)*hw - (x+y+(p+q))*ha - u^2*hd


variable {x y z p q S d u c E D b G V : ℝ}

theorem signedGain_pos {x y z : ℝ} (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y)
    (h : 0 < gain x y z) :
    √(gain x y z) = signedGain x y z ∧ 0 < signedGain x y z := by
  have hs := signedGain_clip (hz.trans_le hx) (hz.trans_le hy) hz
  have hp := sqrt_pos.mpr h
  rw [hs, lt_max_iff] at hp
  have ht := hp.resolve_right (lt_irrefl _)
  exact ⟨hs.trans (max_eq_left ht.le), ht⟩

theorem GainShift.d_le (h : GainShift x y z p q S d u c E D b G V) : d ≤ 2*u := by
  rw [← sq_le_sq₀ h.hd.le (mul_nonneg (by norm_num) h.hu.le)]
  nlinarith only [h.square, h.long, sq_nonneg u]

theorem GainShift.den (h : GainShift x y z p q S d u c E D b G V) :
    (D+1)*b = p+q+2*E := by
  rw [h.ratio, ← h.denom]
  ring

theorem GainShift.error (h : GainShift x y z p q S d u c E D b G V) (hg : 0 ≤ G) :
    0 ≤ u-d+G ∧ (u-d+G)*d ≤ G^2 := by
  have hr : 0 ≤ u-d+G := by
    have h' : d ≤ u+G := by
      rw [← sq_le_sq₀ h.hd.le (add_nonneg h.hu.le hg)]
      nlinarith only [h.initial, h.square, sq_nonneg G]
    linarith only [h']
  exact ⟨hr, by nlinarith only [h.initial, h.square, sq_nonneg (u-d+G)]⟩

theorem GainShift.second (h : GainShift x y z p q S d u c E D b G V) :
    (S+b)*(G-V) = E*d - (p+q)*G/2 + E*(u-d+G) - (D-1)*b*G/2 := by
  linear_combination -h.shift + (G/2)*h.den - V*h.ratio

theorem GainShift.center (h : GainShift x y z p q S d u c E D b G V) :
    (√p+√q)^2*(x-splitRatio p q * S)^2 + p*q*S = 2*(E-c)*(x*y) := by
  have hp := h.hp
  have hq := h.hq
  have he : (√p+√q)*(x-splitRatio p q * S) = √q*x-√p*y := by
    rw [h.sum, splitRatio]
    field_simp
    ring
  rw [← mul_pow, he, sub_sq, mul_pow, mul_pow, sq_sqrt hp.le, sq_sqrt hq.le,
    h.cost, sqrt_mul hp.le]
  linarith only [h.energy]

theorem GainShift.equal_lower (h : GainShift x y z q q S d u c E D b G V) :
    2*q ≤ S*(D-1) := by
  have hq := h.hq
  have hs := h.hs
  have hxy := mul_pos h.hx h.hy
  have he : 4*q^2 ≤ 2*S*(E-q) := by
    apply le_of_mul_le_mul_right _ hxy
    have hm : 0 ≤ S*q*(x-y)^2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hm' : 0 ≤ q^2*(S^2-4*x*y) :=
      mul_nonneg (sq_nonneg _) (by rw [h.sum]; nlinarith only [sq_nonneg (x-y)])
    linarith only [hm, hm', congrArg (fun r : ℝ => S*r) h.energy]
  have hd : 0 < D := by linarith only [h.hD]
  have ha : S+2*q ≤ S*D := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    linarith only [he, congrArg (fun r : ℝ => S*r) h.denom]
  linarith only [ha]

theorem gain_shift_coarse (hz : 0 < z) (hy : z ≤ y) (hx : y ≤ x)
    (hq : 0 < q) (hp : q ≤ p) (hv : 0 < gain (x+p) (y+q) z) :
    q ≤ (2*√2)*√(x+y)*(√(gain x y z) - √(gain (x+p) (y+q) z)) := by
  have hy' := hz.trans_le hy
  have hx' := hy'.trans_le hx
  have hs : 0 < x+y := by positivity
  have hmono : gain (x+p) (y+q) z ≤ gain (x+q) (y+q) z := by
    simpa only [add_zero, show x+q+(p-q) = x+p by ring] using
      gain_shift_mono hz.le (show z ≤ x+q by linarith) (show z ≤ y+q by linarith)
        (sub_nonneg.mpr hp) (le_refl (0:ℝ))
  have hvq := hv.trans_le hmono
  have hg := hvq.trans_le (gain_shift_mono hz.le (hy.trans hx) hy hq.le hq.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left (sqrt_le_sqrt hmono)
    (√(gain x y z))) (by positivity : 0 ≤ (2*√2)*√(x+y)))
  obtain ⟨hg', hG⟩ := signedGain_pos hz (hy.trans hx) hy hg
  obtain ⟨hv', hV⟩ := signedGain_pos hz (show z ≤ x+q by linarith) (show z ≤ y+q by linarith) hvq
  rw [hg', hv']
  obtain ⟨u,E,D,b,h⟩ := gain_shift_identity hz (hy.trans hx) hy hq hq
  have he : q ≤ E := by simpa only [sqrt_mul_self hq.le] using h.lower
  have hsmall : q < y := by
    have hw : (x+q)*(y+q) < (x+q+(y+q))*z := by
      by_contra! hle
      rw [gain, max_eq_right (sub_nonpos.mpr hle)] at hvq
      norm_num at hvq
    have hw' := hw.trans_le (mul_le_mul_of_nonneg_left hy (by positivity))
    nlinarith only [hw', mul_le_mul_of_nonneg_left hx hq.le, hy', hq]
  have hd : D ≤ 2 := by
    have hpos := h.hD
    have hbound : 2*E ≤ 3*(x+y)-2*q := by
      apply le_of_mul_le_mul_right _ (mul_pos hx' hy')
      rw [h.energy]
      have hi : (x+q)*(y+q) ≤ 2*x*(2*y) := by gcongr <;> linarith
      linarith only [mul_le_mul_of_nonneg_left hi hs.le]
    by_contra! hgt
    have hh : 4 < D^2 := by nlinarith only [hgt]
    linarith only [hbound, h.denom, mul_lt_mul_of_pos_left hh hs]
  have heq : u*q ≤ (x+y)*D*(signedGain x y z-signedGain (x+q) (y+q) z) := by
    linarith only [h.shift, mul_le_mul_of_nonneg_left he h.hu.le,
      mul_le_mul_of_nonneg_right h.equal_lower hG.le]
  have hgq : 0 ≤ signedGain x y z-signedGain (x+q) (y+q) z := by
    rw [← hg', ← hv']
    exact sub_nonneg.mpr (sqrt_le_sqrt (gain_shift_mono hz.le (hy.trans hx) hy hq.le hq.le))
  apply le_of_mul_le_mul_left _ h.hd
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hs.le) hgq
  have hh : √(x+y) ≤ √2*u := by
    rw [← sq_le_sq₀ h.hd.le (mul_nonneg (sqrt_nonneg _) h.hu.le), mul_pow, sq_sqrt hs.le,
      sq_sqrt (by norm_num)]
    exact h.long
  rw [← mul_assoc, ← mul_assoc, mul_comm (√(x+y)) (2*√2), mul_assoc (2*√2),
    mul_self_sqrt hs.le]
  linarith only [mul_le_mul_of_nonneg_left (heq.trans ht) (sqrt_nonneg 2),
    mul_le_mul_of_nonneg_right hh hq.le]


theorem root_budget {k t H G V : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hH : 0 < H) (hV : 0 ≤ V) (hGV : V ≤ G) (hG : G^2 ≤ k+t^2)
    (hv : k+H^2 ≤ V^2) : √(k+1)*(G-V) ≤ t-H := by
  have hle : H ≤ t := by
    rw [← sq_le_sq₀ hH.le ht]
    linarith only [hv, hG, (sq_le_sq₀ hV (hV.trans hGV)).mpr hGV]
  have hu {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : √(k+1)*s ≤ √(k+s^2) := by
    rw [le_sqrt (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs (by norm_num)).mpr hs') hk]
  have hlow : √(k+H^2) ≤ V := by rw [sqrt_le_iff]; exact ⟨hV,hv⟩
  have hhigh : G ≤ √(k+t^2) := by rw [le_sqrt (hV.trans hGV) (by positivity)]; exact hG
  apply le_of_mul_le_mul_right _ (show 0 < t+H by positivity)
  calc
    _ = (G-V)*(√(k+1)*t+√(k+1)*H) := by ring
    _ ≤ (√(k+t^2)-√(k+H^2))*(√(k+t^2)+√(k+H^2)) :=
      mul_le_mul (sub_le_sub hhigh hlow) (add_le_add (hu ht ht') (hu hH.le (hle.trans ht')))
        (by positivity) ((sub_nonneg.mpr hGV).trans (sub_le_sub hhigh hlow))
    _ = _ := by rw [mul_comm, ← sq_sub_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]; ring


/-- Uniform second-order estimate, before clipping the shifted value.
The scaled loss uses E = (L + pq S/(xy))/2. -/
theorem GainShift.second_bound {M : ℝ} (h : GainShift x y z p q S d u c E D b G V)
    (hM : 1 ≤ M) (hd : 1 ≤ d) (hG : 0 ≤ G) (hG' : G ≤ M)
    (hE : E ≤ M) (hR : p+q ≤ M) :
    |(S*(G-V) - (E*d-(p+q)*G/2))*d| ≤ 10*M^3 := by
  have he := (h.hc.trans_le h.lower).le
  have hm : 0 < M := by linarith only [hM]
  have hb := h.hb
  have hu := h.hd
  have hr := add_pos h.hp h.hq
  have hs := h.hs
  have hb' : b ≤ 3*M := by
    linarith only [h.den, mul_le_mul_of_nonneg_right h.hD hb, hR, hE, hb]
  have ha : S*E*(u-d+G) ≤ M^3*d := by
    calc
      _ = E*((u-d+G)*d)*d := by rw [← h.square]; ring
      _ ≤ M*(M^2)*d := mul_le_mul_of_nonneg_right (mul_le_mul hE
        ((h.error hG).2.trans ((sq_le_sq₀ hG hm.le).mpr hG'))
        (mul_nonneg (h.error hG).1 hu.le) hm.le) hu.le
      _ = _ := by ring
  have hi : b^2*G ≤ 9*M^3*d := by
    calc
      _ ≤ (3*M)^2*M*1 := by rw [mul_one]; gcongr
      _ ≤ (3*M)^2*M*d := by gcongr
      _ = _ := by ring
  have hj : b*E*d ≤ 3*M^3*d := by
    calc
      _ ≤ 3*M*M*d := by gcongr
      _ = 3*M^2*d := by ring
      _ ≤ _ := by gcongr; norm_num
  have hk : b*(p+q)*G ≤ 3*M^3*d := by
    calc
      _ ≤ 3*M*M*M*1 := by rw [mul_one]; gcongr
      _ ≤ 3*M*M*M*d := by gcongr
      _ = _ := by ring
  have heq : (S+b)*(S*(G-V)-(E*d-(p+q)*G/2)) =
      S*E*(u-d+G)-b^2*G/2-b*E*d+b*(p+q)*G/2 := by
    linear_combination S*h.second + b*G/2*h.ratio
  have haux : |(S+b)*(S*(G-V)-(E*d-(p+q)*G/2))| ≤ 10*M^3*d := by
    rw [heq, abs_le]
    have aa := mul_nonneg (mul_nonneg hs.le he) (h.error hG).1
    have bb : 0 ≤ b^2*G := by positivity
    have cc : 0 ≤ b*E*d := by positivity
    have dd : 0 ≤ b*(p+q)*G := by positivity
    constructor <;> linarith only [ha, hi, hj, hk, aa, bb, cc, dd, show 0 < M^3*d by positivity]
  apply le_of_mul_le_mul_left _ hs
  rw [abs_mul, abs_of_pos hu, ← mul_assoc]
  rw [abs_mul, abs_of_pos (by positivity : 0 < S+b)] at haux
  calc
    _ ≤ (10*M^3*d)*d := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (show S ≤ S+b by linarith) (abs_nonneg _)).trans haux) hu.le
    _ = _ := by rw [← h.square]; ring

end CommonGeneratorThresholds
