module

public import CommonGeneratorThresholds.TangentPath

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

theorem tangent_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < splitRatio p q ∧ splitRatio p q < 1 ∧
      p*(1-splitRatio p q)^2 = q*(splitRatio p q)^2 := by
  unfold splitRatio
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [sqrt_pos.mpr hq]),?_⟩
  rw [show 1-√p/(√p+√q)=√q/(√p+√q) by field_simp; ring,
    div_pow,div_pow,sq_sqrt hq.le,sq_sqrt hp.le]
  ring

/-- The affine part of the boundary is constant on the chosen integral path. -/
theorem tangent_direction {a p q : ℝ} (he : p*(1-a)^2 = q*a^2)
    (n η j t : ℝ) :
    shortLimit a (n-(p-q)*j) (η-(p-a*(p-q))*j) t =
      boundaryCurve (a*(1-a)*n+(1-2*a)*η) (n-(p-q)*j) (η-(p-a*(p-q))*j) t := by
  have h : a*(1-a)*(n-(p-q)*j)+(1-2*a)*(η-(p-a*(p-q))*j) =
      a*(1-a)*n+(1-2*a)*η := by
    linarith only [congrArg (fun x => x*j) he]
  rw [shortLimit,h,boundaryCurve]
  ring

theorem tangent_amplitude {a N η : ℝ} (ha : 0 < a) (ha' : a < 1) (hn : 1 ≤ N)
    (hη : η ∈ Set.Icc (-1:ℝ) 0) :
    |a*(1-a)*N^2+(1-2*a)*η| ≤ 2*N^2 := by
  refine (abs_add_le _ _).trans ?_
  have h : 0 ≤ a*(1-a) := mul_nonneg ha.le (sub_nonneg.mpr ha'.le)
  have h' : a*(1-a) ≤ 1 := by nlinarith [sq_nonneg a]
  have h₁ : |1-2*a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |η| ≤ 1 := abs_le.mpr ⟨hη.1,hη.2.trans zero_le_one⟩
  rw [abs_of_nonneg (mul_nonneg h (sq_nonneg N)),abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg N),mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one]

theorem tangent_budget {n : ℕ} {a C N D b K M t : ℝ} {p q : ℕ}
    (hN : N = √n) (hn : 1 ≤ N) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 < a) (ha' : a < 1) (he : (p:ℝ)*(1-a)^2 = (q:ℝ)*a^2)
    (hD : D = (p:ℝ)-q) (hd : 0 ≤ D) (hb : 1 ≤ b) (hb' : b = p-a*D)
    (hK : 0 ≤ K) (hK' : 48*(D*(K+1))+27 ≤ K^2) (hM : M = 1+b*(K+1))
    (hl : 2*(D*(K+1)) ≤ N)
    (hC : D*(K+1) ≤ C) (hC' : M ≤ C)
    (hC'' : 48*D+100*D*M^2+52*M*b ≤ C) :
    NearCandidate a 0 C n t := by
  have hn' : 0 < N := by linarith
  have hs : N^2 = n := hN ▸ Real.sq_sqrt (Nat.cast_nonneg _)
  let x₀ := ⌊a*(n:ℝ)⌋
  let η := (x₀:ℝ)-a*(n:ℝ)
  have hη : η ∈ Set.Icc (-1:ℝ) 0 :=
    ⟨by unfold η x₀; linarith [Int.lt_floor_add_one (a*(n:ℝ))],sub_nonpos.mpr (Int.floor_le _)⟩
  obtain ⟨j,z,hj,hw,h₀,h₁⟩ :=
    tangent_path hn ht ht' (tangent_amplitude ha ha' hn hη) hη hd hb hK hK' hM hl
  rw [hs] at h₀ h₁
  let S : ℤ := n-((p:ℤ)-q)*j
  let x : ℤ := x₀-(p:ℤ)*j
  have hS : (S:ℝ) = n-D*j := by unfold S; push_cast; rw [hD]
  have hx : (x:ℝ)-a*S = η-b*j := by
    rw [hS,hb']; unfold x η; push_cast; ring
  have hz : shortLimit a S (x-a*S) t =
      boundaryCurve (a*(1-a)*n+(1-2*a)*η) (n-D*j) (η-b*j) t := by
    rw [hx,hS,hb',hD]
    exact tangent_direction he _ _ _ _
  refine ⟨S,x,z,?_,?_,?_,by rwa [hz],?_⟩
  · rw [hS,sub_sub_cancel]; positivity
  · rw [hS,sub_sub_cancel,sub_zero,← sqrt_eq_rpow,← hN]
    exact (mul_le_mul_of_nonneg_left hj hd).trans (by
      linarith only [mul_le_mul_of_nonneg_right hC hn'.le])
  · rw [hx,← hN]
    exact hw.trans (mul_le_mul_of_nonneg_right hC' hn'.le)
  rw [hz,sub_zero,neg_div,Real.rpow_neg (by positivity),← sqrt_eq_rpow,← hN,← div_eq_mul_inv]
  exact (le_div_iff₀ hn').mpr (h₁.trans hC'')

/-- Integral tangent directions give a one-sided approximation uniformly in t,
including t = 0 and the direction of constant total size when p = q. -/
theorem tangent_crossing {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      NearCandidate (splitRatio p q) 0 C n t := by
  let a := splitRatio p q
  let D := (p:ℝ)-q
  let b := (p:ℝ)-a*D
  let K := 100*(D+1)
  let M := 1+b*(K+1)
  obtain ⟨ha,ha',he⟩ := tangent_ratio (Nat.cast_pos (α:=ℝ) |>.mpr (hq.trans_le hp))
    (Nat.cast_pos.mpr hq)
  have hd : 0 ≤ D := sub_nonneg.mpr (Nat.cast_le.mpr hp)
  have hb : 1 ≤ b := by
    have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h₂ : a*D ≤ D := mul_le_of_le_one_left hd ha'.le
    unfold b; unfold D at *; linarith only [h₁,h₂]
  have hk : 0 ≤ K := by unfold K; positivity
  have hK : 48*(D*(K+1))+27 ≤ K^2 := by unfold K; nlinarith [sq_nonneg D]
  let C := max 1 (max (D*(K+1)) (max M (48*D+100*D*M^2+52*M*b)))
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  have hn : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop (2*(D*(K+1))))] with n hn' hl
  intro t ht ht'
  exact tangent_budget (N:=√n) rfl hn' ht ht'.le ha ha' he rfl hd hb rfl hk hK rfl hl
    (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

end CommonGeneratorThresholds
