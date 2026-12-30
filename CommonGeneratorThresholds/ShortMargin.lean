module

public import CommonGeneratorThresholds.ThreeResults

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter MeasureTheory

variable {A a C r x y z t v Z : ℝ}

theorem margin_side (hA : 0 < A) (hr : 0 < r) (hv : 0 < v) (hvr : v ≤ r)
    (hx : A*r^2 ≤ x) (hAr : 4 ≤ A*r)
    (ht : t ≤ 1) (he : 2*v*t = x+y-v^2) (hb : v^2*Z = x*y) :
    A^2*r^2/2 ≤ x-Z := by
  have h0 : 2*v*t ≤ A*r^2/2 := by
    calc
      _ ≤ 2*v*1 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hAr hr.le,hvr]
  have h1 : A*r^2/2 ≤ v^2-y := by linarith only [h0,he,hx]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  calc
    _ ≤ r^2*(A^2*r^2/2) := by gcongr
    _ = A*r^2*(A*r^2/2) := by ring
    _ ≤ x*(v^2-y) := mul_le_mul hx h1 (by positivity) (lt_of_lt_of_le (by positivity) hx).le
    _ = v^2*(x-Z) := by linarith only [hb]

/-- The estimate retains the actual gap, including zero. -/
theorem margin_loss (hA : 0 < A) (hr : 0 < r) (hv : 0 < v) (hvr : v ≤ r)
    (hrv : r ≤ 4*v) (ht : 0 ≤ t) (htv : t ≤ v)
    (hx : 0 < x) (hy : 0 < y) (he : 2*v*t = x+y-v^2) (hb : v^2*Z = x*y)
    (hz : z ≤ Z) (hzl : A^2*r^2/2 ≤ z) :
    0 ≤ t - √(gain x y z) ∧ t - √(gain x y z) ≤ 16*(Z-z)/(A^2*r) := by
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hzl
  let u := √(x*y/z)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2*z = x*y := by
    unfold u
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hz0.ne']
  have hg := signedGain_spec hx hy hz0 hu hu'
  have e : 2*u*(t-signedGain x y z) = (u-v)*(u+v+2*t) := by linarith only [hg,he]
  have huv : v ≤ u := by
    rw [← sq_le_sq₀ hv.le hu.le]
    apply le_of_mul_le_mul_right _ hz0
    rw [hu', ← hb]
    gcongr
  have hdiff : u-v ≤ 8*(Z-z)/(A^2*r) := by
    have hj : (u-v)*(r/4)*(A^2*r^2/2) ≤ r^2*(Z-z) := by
      have hv' : r/4 ≤ u+v := by linarith only [hu,hrv]
      have hu0 := sub_nonneg.mpr huv
      have hv0 := sub_nonneg.mpr hz
      calc
        _ ≤ (u-v)*(u+v)*z := by gcongr
        _ = v^2*(Z-z) := by linarith only [hu',hb]
        _ ≤ _ := by gcongr
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    linarith only [hj]
  rw [signedGain_clip hx hy hz0]
  constructor
  · refine sub_nonneg.mpr (max_le ?_ ht)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*u)
    rw [e]
    exact mul_nonneg (sub_nonneg.mpr huv) (by positivity)
  · have hle : t - signedGain x y z ≤ 2*(u-v) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*u)
      rw [e]
      have h : u+v+2*t ≤ 4*u := by linarith only [huv,htv]
      linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr huv)]
    exact (sub_le_sub_left (le_max_left _ _) t).trans (hle.trans (by
      exact (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)))


def ShortBounds (A n x y z t Z : ℝ) : Prop :=
  A^2*n ≤ Z ∧ A^2*n/2 ≤ x-Z ∧ A^2*n/2 ≤ y-Z ∧
    A^2*n/2 ≤ z ∧ 0 < z ∧ z ≤ Z ∧ Z < x ∧ Z < y ∧ z < x ∧ z < y ∧
    0 ≤ t - √(gain x y z) ∧ t - √(gain x y z) ≤ 16*(Z-z)/(A^2*√n)

theorem short_margin (hA : 0 < A) (hr : 4 ≤ r) (hAr : 4 ≤ A*r)
    (hs : x+y ≤ r^2) (hs' : r^2 ≤ 2*(x+y)) (hx : A*r^2 ≤ x) (hy : A*r^2 ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hZ : Z = shortLimit a (x+y) (x-a*(x+y)) t)
    (hz : z ≤ Z) (hz' : Z-z ≤ A^2*r^2/2) :
    ShortBounds A (r^2) x y z t Z := by
  have hr' : 0 < r := by linarith only [hr]
  have hx' := lt_of_lt_of_le (by positivity) hx
  have hy' := lt_of_lt_of_le (by positivity) hy
  have hs0 := add_pos hx' hy'
  obtain ⟨v,hv,hvd,hdv,he,hb⟩ := shortLimit_identity a hs0 ht
  rw [← hZ] at hb
  have hvr : v ≤ r := hvd.trans ((sqrt_le_iff).mpr ⟨hr'.le,hs⟩)
  have hrv : r ≤ 4*v := by
    have h : r ≤ 2*√(x+y) := by
      rw [← sq_le_sq₀ hr'.le (by positivity),mul_pow,sq_sqrt hs0.le]
      linarith only [hs',hs0]
    linarith only [h,hr,ht',hdv]
  have hZ0 : A^2*r^2 ≤ Z := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
    rw [hb]
    calc
      _ ≤ r^2*(A^2*r^2) := by gcongr
      _ = A*r^2*(A*r^2) := by ring
      _ ≤ _ := by gcongr
  have hzl : A^2*r^2/2 ≤ z := by linarith only [hZ0,hz']
  have hxZ := margin_side hA hr' hv hvr hx hAr ht' he hb
  have hyZ := margin_side (x := y) (y := x) hA hr' hv hvr hy hAr ht'
    (by rwa [add_comm]) (by rwa [mul_comm y x])
  have half : 0 < A^2*r^2/2 := by positivity
  have hx1 := sub_pos.mp (half.trans_le hxZ)
  have hy1 := sub_pos.mp (half.trans_le hyZ)
  refine ⟨hZ0,hxZ,hyZ,hzl,half.trans_le hzl,hz,hx1,hy1,hz.trans_lt hx1,hz.trans_lt hy1,?_⟩
  rw [sqrt_sq hr'.le]
  exact margin_loss hA hr' hv hvr hrv ht (by linarith only [ht',hr,hrv]) hx' hy'
    he hb hz hzl


def marginFactor (a : ℝ) := min a (1-a)/4

theorem marginFactor_pos (ha : 0 < a) (ha' : a < 1) : 0 < marginFactor a := by
  unfold marginFactor
  exact div_pos (lt_min ha (sub_pos.mpr ha')) (by norm_num)

/-- Uniform for every choice in the rounded region, even if the gap is zero.
The margin and loss constants only depend on the chosen ratio. -/
theorem near_margin (ha : 0 < a) (ha' : a < 1) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ t S x z ε : ℝ, 0 ≤ ε → ε ≤ 1/2 → 0 ≤ t → t ≤ 1 →
      0 ≤ (n:ℝ)-S → (n:ℝ)-S ≤ C*n^((1:ℝ)/2-ε) → |x-a*S| ≤ C*√n →
      0 ≤ shortLimit a S (x-a*S) t - z →
      shortLimit a S (x-a*S) t - z ≤ C*n^(-(1:ℝ)/2-ε) →
      ShortBounds (marginFactor a) n x (S-x) z t (shortLimit a S (x-a*S) t) := by
  let A := marginFactor a
  have hA : 0 < A := marginFactor_pos ha ha'
  have ha1 : 4*A ≤ a := by
    unfold A marginFactor
    linarith only [min_le_left a (1-a)]
  have ha2 : 4*A ≤ 1-a := by
    unfold A marginFactor
    linarith only [min_le_right a (1-a)]
  have htend : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), htend.eventually (eventually_ge_atTop 4),
    htend.eventually (eventually_ge_atTop (2*C)), htend.eventually (eventually_ge_atTop (C/A)),
    htend.eventually (eventually_ge_atTop (4/A))] with n hn hr hr' hAr hAr'
  intro t S x z ε he he' ht ht' hs hs' hx hz hz'
  obtain ⟨w,hw,hw',_,h1,h2,_⟩ := near_powers (by exact_mod_cast hn : 1 ≤ (n:ℝ)) he he'
  rw [h1, ← mul_assoc] at hs'
  rw [h2, ← mul_div_assoc] at hz'
  have h4 : C ≤ A*√n := by rw [mul_comm]; exact (div_le_iff₀ hA).mp hAr
  have h5 : 4 ≤ A*√n := by rw [mul_comm]; exact (div_le_iff₀ hA).mp hAr'
  have h6 : 2*C ≤ A^2*(√n)^2 := by
    rw [← mul_pow]
    linarith only [mul_le_mul h5 h4 hC.le (by positivity),hC]
  have hr2 : (√n)^2 = (n:ℝ) := sq_sqrt (by positivity)
  rw [← hr2] at hs hs'
  rw [sqrt_sq (sqrt_nonneg _)] at hs'
  obtain ⟨hs2,hx',hy',_,_⟩ := near_balance hA hC hw' ha1 ha2 hr hr' h4 hs' hx
  have hsum : x+(S-x) = S := by ring
  have hrem : C*w/√n ≤ C := (div_le_iff₀ (by linarith only [hr] : 0 < √(n:ℝ))).mpr
    (mul_le_mul_of_nonneg_left (by linarith only [hr,hw']) hC.le)
  rw [← hr2]
  exact short_margin (a := a) hA hr h5 (by rw [hsum]; exact sub_nonneg.mp hs)
    (by rwa [hsum]) hx' hy' ht ht' (by rw [hsum]) (sub_nonneg.mp hz)
    (hz'.trans (hrem.trans (by linarith only [h6])))


def MarginCandidate (a ε C : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  ∃ S x z : ℤ,
    0 ≤ (n:ℝ)-S ∧ (n:ℝ)-S ≤ C*n^((1:ℝ)/2-ε) ∧
    |(x:ℝ)-a*S| ≤ C*√n ∧
    0 ≤ shortLimit a S (x-a*S) t - z ∧
    shortLimit a S (x-a*S) t - z ≤ C*n^(-(1:ℝ)/2-ε) ∧
    ShortBounds (marginFactor a) n x ((S:ℝ)-x) z t (shortLimit a S (x-a*S) t)

theorem near_margin_candidate (ha : 0 < a) (ha' : a < 1) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ t ε : ℝ, 0 ≤ ε → ε ≤ 1/2 → 0 ≤ t → t ≤ 1 →
      NearCandidate a ε C n t → MarginCandidate a ε C n t := by
  filter_upwards [near_margin ha ha' hC] with n h
  rintro t ε he he' ht ht' ⟨S,x,z,hs,hs',hx,hz,hz'⟩
  exact ⟨S,x,z,hs,hs',hx,hz,hz',h t S x z ε he he' ht ht' hs hs' hx hz hz'⟩

theorem tangent_margin {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) :
    0 < marginFactor (splitRatio p q) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      MarginCandidate (splitRatio p q) 0 C n t := by
  obtain ⟨ha,ha',_⟩ := tangent_ratio (Nat.cast_pos (α:=ℝ) |>.mpr (hq.trans_le hp))
    (Nat.cast_pos.mpr hq)
  obtain ⟨C,hC,h⟩ := tangent_crossing hq hp
  refine ⟨marginFactor_pos ha ha',C,hC,?_⟩
  filter_upwards [h,near_margin_candidate ha ha' hC] with n hn hm
  exact fun t ht ht' => hm t 0 le_rfl (by norm_num) ht ht'.le (hn t ht ht')

theorem frequent_margin {ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (h : FrequentCandidates a ε)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ E : Set ℝ, E ⊆ Set.Icc u v ∧ c ≤ volume.real E ∧
      ∀ t ∈ E, MarginCandidate a ε C n t := by
  obtain ⟨C,c,hC,hc,hF⟩ := h u v hu huv hv
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hF,near_margin_candidate ha ha' hC] with n hn hm
  obtain ⟨E,hE,hsize,hpts⟩ := hn
  refine ⟨E,hE,hsize,fun t ht => ?_⟩
  exact hm t ε he he' (hu.le.trans (hE ht).1) ((hE ht).2.trans hv.le) (hpts t ht)

end CommonGeneratorThresholds
