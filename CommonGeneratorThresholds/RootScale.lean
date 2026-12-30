module

public import CommonGeneratorThresholds.JumpWindow
public import CommonGeneratorThresholds.ThreeIntegration
public import CommonGeneratorThresholds.ThreeWinner
public import CommonGeneratorThresholds.ThreeNear
public import CommonGeneratorThresholds.TangentCrossing

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

variable {t θ c K H a R d : ℝ}

omit [DecidableEq ι] [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem ThreeMass.nearGain (h : ThreeMass I m p q) : NearGain p q :=
  fun he he' hc => near_to_gain h.positive.2.2.1 h.order he he' hc

omit [DecidableEq ι] [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem ThreeMass.tangent (h : ThreeMass I m p q) : Tangent p q :=
  tangent_crossing h.positive.2.2.1 h.order

omit [DecidableEq ι] [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem ThreeMass.winner (h : ThreeMass I m p q) : Winner p q :=
  winner_local h.positive.2.2.1 h.order

def RootBand (H c K : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  0 ≤ H ∧ t-c/√n-K/n ≤ H ∧ (0 < H → H ≤ t-c/√n+K/n)

theorem ThreeLaw.root_bands (h : ThreeLaw I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      RootBand (rootHeight I p q n t) √((p:ℝ)*q) K n t := by
  have h₀ := h.weights
  obtain ⟨C,hC,hc⟩ := h.lower_model h₀.nearGain h₀.tangent
  obtain ⟨D,hD,hd⟩ := h.upper_model h₀.nearGain h₀.tangent h₀.winner
  refine ⟨C+D+((p:ℝ)+q),by positivity,?_⟩
  filter_upwards [hc,hd,eventually_ge_atTop 1] with n hc hd hn t ht ht'
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hdd : D/((n:ℝ)*√n) ≤ D/n := by
    apply div_le_div_of_nonneg_left hD.le (by positivity)
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hn')
  have hr : ((p:ℝ)+q)*t/(2*n) ≤ ((p:ℝ)+q)/n := by
    apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
    exact mul_le_of_le_one_right (by positivity) ht'.le
  refine ⟨Real.sqrt_nonneg _,?_,?_⟩
  · have hl := hc t ht ht'
    unfold rootModel at hl
    rw [add_div,add_div]
    linarith [show 0 ≤ ((p:ℝ)+q)*t/(2*n) by positivity,show 0 ≤ D/n by positivity,
      show 0 ≤ ((p:ℝ)+q)/n by positivity]
  intro hH
  have hu := hd t ht ht' hH
  unfold rootModel at hu
  rw [add_div,add_div]
  linarith [show 0 ≤ C/n by positivity]


theorem RootBand.leading (h : RootBand H c K n t) (hK : 0 ≤ K) :
    |H-max (t-c/√n) 0| ≤ K/n := by
  obtain ⟨hH,hl,hu⟩ := h
  rw [abs_le]

  constructor
  · have hll : max (t-c/√n) 0 ≤ H+K/n :=
      max_le (by linarith) (by positivity)
    linarith
  rcases hH.eq_or_lt with he|he
  · linarith [le_max_right (t-c/√n) 0,show 0 ≤ K/n by positivity]
  linarith [hu he,le_max_left (t-c/√n) 0]

theorem spread_square {X Y b : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (h : |X-Y| ≤ d)
    (hu : Y ≤ b) : |X^2-Y^2| ≤ d*(2*b+d) := by
  rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  exact mul_le_mul h (by linarith [(abs_le.mp h).2]) (by positivity) ((abs_nonneg _).trans h)

theorem RootBand.deficit (h : RootBand H c K n t) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (ht : t < 1) (ht' : 0 ≤ t) (hn : (1:ℝ) ≤ n) :
    |t^2-H^2-2*(t*(c/√n))| ≤ (K*(2+K)+c^2)/n := by
  have h₀ : 0 ≤ c/√n := by positivity
  have hu : max (t-c/√n) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have he := spread_square h.1 (le_max_right _ _) (h.leading hK) hu
  have hd : K/n ≤ K := div_le_self hK hn
  have he' : |H^2-(max (t-c/√n) 0)^2| ≤ K*(2+K)/n := by
    rw [mul_div_right_comm]
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hx : (c/√n)^2=c^2/n := by rw [div_pow,Real.sq_sqrt (by positivity)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp he'
  rw [add_div,abs_le]
  rcases le_total 0 (t-c/√n) with hv|hv
  · rw [max_eq_left hv] at h₁ h₂
    constructor <;> nlinarith [sq_nonneg (c/√n)]
  rw [max_eq_right hv] at h₁ h₂
  constructor <;> nlinarith [sq_nonneg (t-c/√n),mul_nonneg ht' (neg_nonneg.mpr hv)]


theorem RootBand.layer {V r : ℝ} (h : RootBand H c K n (√(r/n))) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hv : r ≤ V) (hn : (1:ℝ) ≤ n) :
    |H^2-(max (√r-c) 0)^2/n| ≤ K*(2*√V+K)/(n*√n) := by
  have hh := h.leading hK
  have hn' := zero_lt_one.trans_le hn
  rw [Real.sqrt_div hr,←sub_div,← zero_div (√n),max_div_div_right (Real.sqrt_nonneg _)] at hh
  have hv' : max (√r-c) 0 ≤ √V :=
    max_le ((sub_le_self _ hc).trans (Real.sqrt_le_sqrt hv)) (Real.sqrt_nonneg _)
  have hu := spread_square h.1 (by positivity) hh (div_le_div_of_nonneg_right hv' (by positivity))
  rw [div_pow,Real.sq_sqrt hn'.le] at hu
  refine hu.trans ?_
  have hd : K/n ≤ K/√n := div_le_div_of_nonneg_left hK (by positivity)
    (by nlinarith [Real.sq_sqrt hn'.le])
  calc
    _ ≤ K/n*(2*(√V/√n)+K/√n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring


theorem scaled_shift {x : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hn : (1:ℝ) ≤ n)
    (hx : 0 ≤ x) (hs : |x-c/√n| ≤ K/n) :
    |x^2-c^2/n| ≤ K*(2*c+K)/(n*√n) := by
  have hd : K/n ≤ K/√n := div_le_div_of_nonneg_left hK (by positivity)
    (by nlinarith [Real.sq_sqrt (zero_le_one.trans hn)])
  have h := spread_square hx (by positivity) hs (le_refl _)
  rw [div_pow,Real.sq_sqrt (zero_le_one.trans hn)] at h
  refine h.trans ?_
  calc
    _ ≤ K/n*(2*(c/√n)+K/√n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem plateau_bracket {F : ℝ → ℝ} (hf : Monotone F)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : F (n+u) = F n) (hh : F n < F (n+v)) :
    u ≤ plateauLength F n ∧ plateauLength F n ≤ v := by
  let T := {t : ℝ | 0 ≤ t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → F (n+s) = F n}
  have hu' : u ∈ T := ⟨hu,fun s hs hs' =>
    le_antisymm ((hf (add_le_add_right hs' (n:ℝ))).trans hl.le)
      (hf (le_add_of_nonneg_right hs))⟩
  have hv' : v ∈ upperBounds T := by
    intro x hx
    exact le_of_not_gt (fun hx' => hh.ne (hx.2 _ hv hx'.le).symm)
  exact ⟨le_csSup ⟨v,hv'⟩ hu',csSup_le ⟨u,hu'⟩ hv'⟩

theorem ThreeLaw.plateau_at (h : ThreeLaw I m p q) (hK : 0 < K) (hn : (1:ℝ) ≤ n)
    (hn' : 2*m ≤ n) (hc : c^2 = (p:ℝ)*q) (hc' : 0 < c)
    (hr : c+2*K < √n)
    (hb : ∀ t : ℝ, 0 ≤ t → t < 1 → RootBand (rootHeight I p q n t) c K n t) :
    |plateauLength (phiValue I) n - (p:ℝ)*q/n| ≤ (2*K)*(2*c+2*K)/(n*√n) := by
  let x := max (c/√n-2*(K/n)) 0
  let y := c/√n+2*(K/n)
  have hn'' := zero_lt_one.trans_le hn
  have hk : 0 < K/n := by positivity
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := by unfold y; positivity
  have hx' : x ≤ y := by unfold x y; exact max_le (by linarith) hy
  have hy' : y < 1 := by
    have hd : K/n ≤ K/√n := div_le_div_of_nonneg_left hK.le (by positivity)
      (by nlinarith [Real.sq_sqrt hn''.le])
    have hs := (div_lt_one (by positivity : 0 < √n)).mpr hr
    rw [add_div,mul_div_assoc] at hs
    unfold y
    linarith

  have he₀ : phiValue I (n+x^2) = phiValue I n := by
    rcases hx.eq_or_lt with he|he
    · simp [←he]
    have hx'' : x = c/√n-2*(K/n) :=
      max_eq_left (by by_contra! hl; exact he.ne (max_eq_right hl.le).symm)
    have hb' := hb x hx (hx'.trans_lt hy')
    have hz : rootHeight I p q n x = 0 := by
      refine hb'.1.eq_or_lt.resolve_right (fun hp => ?_) |>.symm
      linarith only [hb'.2.2 hp,hx'',hk,hp]
    rw [h.large hn']
    have hz' := h.height_sq n x
    rw [hz] at hz'
    linarith only [hz']
  have he₁ : phiValue I n < phiValue I (n+y^2) := by
    have hp := (hb y hy hy').2.1
    have hp' : 0 < rootHeight I p q n y := by unfold y at hp ⊢; linarith
    rw [h.large hn']
    linarith only [sq_pos_of_pos hp',h.height_sq n y]
  obtain ⟨hl,hu⟩ := plateau_bracket (phiValue_mono I) (sq_nonneg _) (sq_nonneg _) he₀ he₁
  rw [← hc,abs_le]
  have h₁ : |x-c/√n| ≤ 2*(K/n) := by
    unfold x
    have hz : 0 ≤ c/√n := by positivity
    rw [abs_le]

    constructor
    · linarith [le_max_left (c/√n-2*(K/n)) 0]
    · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by positivity))
  have h₂ : |y-c/√n| ≤ 2*(K/n) := by
    unfold y
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  rw [←mul_div_assoc] at h₁ h₂

  constructor

  · linarith only [hl,(abs_le.mp (scaled_shift hc'.le (by positivity) hn hx h₁)).1]
  · linarith only [hu,(abs_le.mp (scaled_shift hc'.le (by positivity) hn hy h₂)).2]


theorem phase_leading (Z : SpectralInput) (h : ThreeMass I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      |rootHeight I p q n t-max (t-√((p:ℝ)*q)/√n) 0| ≤ K/n := by
  obtain ⟨K,hK,hk⟩ := (three_law Z h).root_bands
  exact ⟨K,hK,hk.mono fun _ h t ht ht' => (h t ht ht').leading hK.le⟩

theorem phase_plateau (Z : SpectralInput) (h : ThreeMass I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |plateauLength (phiValue I) n - (p:ℝ)*q/n| ≤ K/(n*√n) := by
  have hl := three_law Z h
  obtain ⟨K,hK,hk⟩ := hl.root_bands
  let c := √((p:ℝ)*q)
  have hq : 0 < (q:ℝ) := by exact_mod_cast h.positive.2.2.1
  have hp : 0 < (p:ℝ) := hq.trans_le (Nat.cast_le.mpr h.order)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨2*K*(2*c+2*K),by positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((c+2*K)^2)
  filter_upwards [hk,eventually_ge_atTop N,eventually_ge_atTop 1,
    eventually_ge_atTop (2*m)] with n hk hn hn₁ hn₂
  exact hl.plateau_at hK (by exact_mod_cast hn₁) hn₂ (Real.sq_sqrt (by positivity)) hc
    (Real.lt_sqrt_of_sq_lt (hN.trans_le (Nat.cast_le.mpr hn))) hk


theorem phase_linear (Z : SpectralInput) (h : ThreeMass I m p q) {u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*n ≤ ((jumpWindow I n u v).ncard:ℝ) := by
  simpa only [add_zero,Real.rpow_one] using
    (three_law Z h).window_lower h.nearGain h.tangent h.winner le_rfl (by norm_num)
      h.tangent.interval hu huv hv

theorem phase_deficit (Z : SpectralInput) (h : ThreeMass I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      |(n:ℝ)+((p:ℝ)+q)+θ-phiValue I (n+θ)-2*√((p:ℝ)*q*θ/n)| ≤ K/n := by
  have hl := three_law Z h
  obtain ⟨K,hK,hk⟩ := hl.root_bands
  refine ⟨K*(2+K)+√((p:ℝ)*q)^2,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with n hk hn θ hθ hθ'
  have hu : √θ < 1 := by rw [Real.sqrt_lt hθ zero_le_one]; simpa using hθ'
  have hh := (hk √θ (by positivity) hu).deficit hK.le (Real.sqrt_nonneg _) hu (by positivity)
    (by exact_mod_cast hn)
  rw [hl.height_sq,Real.sq_sqrt hθ] at hh
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 ≤ (p:ℝ)*q)]
  convert hh using 2
  ring


theorem phase_boundary (Z : SpectralInput) (h : ThreeMass I m p q) {V : ℝ} (hv : 0 ≤ V) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ V →
      |phiValue I (n+r/n)-n-((p:ℝ)+q)-(max (√r-√((p:ℝ)*q)) 0)^2/n| ≤ K/(n*√n) := by
  have hl := three_law Z h
  obtain ⟨K,hK,hk⟩ := hl.root_bands
  obtain ⟨N,hN⟩ := exists_nat_gt V
  refine ⟨K*(2*√V+K),by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1,eventually_ge_atTop N] with n hk hn hn' r hr hr'
  have hn'' : 0 < (n:ℝ) := hv.trans_lt (hN.trans_le (Nat.cast_le.mpr hn'))
  have hr'' : √(r/n) < 1 := by
    rw [Real.sqrt_lt (by positivity) zero_le_one,one_pow,div_lt_one hn'']
    exact hr'.trans_lt (hN.trans_le (Nat.cast_le.mpr hn'))
  have he := (hk √(r/n) (by positivity) hr'').layer hK.le
    (Real.sqrt_nonneg _) hr hr' (by exact_mod_cast hn)
  rwa [hl.height_sq,Real.sq_sqrt (by positivity : 0 ≤ r/n)] at he

theorem phase_count_upper (Z : SpectralInput) (h : ThreeMass I m p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ((phiJumps I n).ncard:ℝ) ≤ C * (n:ℝ)^((7:ℝ)/4) :=
  (three_law Z h).jump_upper h.nearGain h.tangent h.winner

end CommonGeneratorThresholds
