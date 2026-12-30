module

public import CommonGeneratorThresholds.FourQuota

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

variable {L T a b c d e f g u v w : ℝ}

theorem quota_singleton_scale (hL : 0 < L) (ht : 1 < T) (hw : w ∈ Set.Icc 0 L) :
    4*L*cutQuota L w*(T-cutQuota L w) ≤ w*T^2 := by
  obtain ⟨hb,hb',he⟩ := cut_quota hL hw.1 hw.2
  have h : 0 ≤ T-(1+T)*cutQuota L w := by
    linarith only [ht,mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ 1+T)]
  linarith only [congrArg (fun x => x*T^2) he,
    mul_nonneg (mul_nonneg (mul_nonneg hL.le hb) (sub_nonneg.mpr ht.le)) h]

theorem quota_pair_scale (hL : 0 < L) (ht : 1 < T) (hw : w ∈ Set.Icc 0 L)
    (hu : cutQuota L w + u ≤ 1) (hv : cutQuota L w + v ≤ 1) (he : u+v = T) :
    w*T^2 < 4*L*u*v := by
  obtain ⟨_,hb',hd⟩ := cut_quota hL hw.1 hw.2
  have h := mul_pos (sub_pos.mpr ht) (show 0 < 1-cutQuota L w by linarith)
  have hh := mul_pos (show 0 < u-T*cutQuota L w by linarith)
    (show 0 < v-T*cutQuota L w by linarith)
  linarith only [mul_pos hL hh,congrArg (fun x => x*T^2) hd,
    congrArg (fun x => L*T*cutQuota L w*x) he]

/-- The sum over the three balanced cuts equals the sum of the four degrees.
Scaling the quotas by their sum compares both sides directly. -/
theorem four_quota (hL : 0 < L)
    (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L)
    (hc : c ∈ Set.Icc 0 L) (hd : d ∈ Set.Icc 0 L)
    (he : e ∈ Set.Icc 0 L) (hf : f ∈ Set.Icc 0 L) (hg : g ∈ Set.Icc 0 L)
    (ht : a+b+c+d=e+f+g)
    (he₁ : cutQuota L e + (cutQuota L a + cutQuota L b) ≤ 1)
    (he₂ : cutQuota L e + (cutQuota L c + cutQuota L d) ≤ 1)
    (hf₁ : cutQuota L f + (cutQuota L a + cutQuota L c) ≤ 1)
    (hf₂ : cutQuota L f + (cutQuota L b + cutQuota L d) ≤ 1)
    (hg₁ : cutQuota L g + (cutQuota L a + cutQuota L d) ≤ 1)
    (hg₂ : cutQuota L g + (cutQuota L b + cutQuota L c) ≤ 1) :
    cutQuota L a + cutQuota L b + cutQuota L c + cutQuota L d ≤ 1 := by
  by_contra! h
  have h₁ := quota_pair_scale hL h he he₁ he₂ (by ring)
  have h₂ := quota_pair_scale hL h hf hf₁ hf₂ (by ring)
  have h₃ := quota_pair_scale hL h hg hg₁ hg₂ (by ring)
  linarith only [quota_singleton_scale hL h ha,quota_singleton_scale hL h hb,
    quota_singleton_scale hL h hc,quota_singleton_scale hL h hd,h₁,h₂,h₃,
    congrArg (fun x => x*(cutQuota L a + cutQuota L b + cutQuota L c + cutQuota L d)^2) ht]

/-- Fill a side as close to one half as the residual mass allows. Each side
then has mass at most one half or receives zero additional mass. -/
theorem quota_margin (ht : 0 ≤ T) (hs : u+v+T=1) (he : e ≤ 1/2)
    (hu : e+u ≤ 1) (hv : e+v ≤ 1) :
    ∃ t, 0 ≤ t ∧ t ≤ T ∧ e ≤ u+t ∧ e ≤ v+(T-t) ∧
    (t=0 ∨ u+t ≤ 1/2) ∧ (t=T ∨ v+(T-t) ≤ 1/2) := by
  refine ⟨min T (max 0 (1/2-u)),?_⟩
  rcases le_total (1/2-u) 0 with h|h
  · rw [max_eq_left h,min_eq_right ht]
    exact ⟨le_rfl,ht,by linarith,by linarith,Or.inl rfl,Or.inr (by linarith)⟩
  rw [max_eq_right h]
  rcases le_total T (1/2-u) with h'|h'
  · rw [min_eq_left h']
    exact ⟨ht,le_rfl,by linarith,by linarith,Or.inr (by linarith),Or.inl rfl⟩
  rw [min_eq_right h']
  exact ⟨h,h',by linarith,by linarith,Or.inr (by linarith),Or.inr (by linarith)⟩

/-- Simultaneous realizability for the two crossing cuts AC|BD and AD|BC. -/
theorem quota_coupling (ha : a ∈ Set.Icc (0:ℝ) (1/2)) (hb : b ∈ Set.Icc (0:ℝ) (1/2))
    (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hd : d ∈ Set.Icc (0:ℝ) (1/2))
    (ht : a+b+c+d ≤ 1) (hf : f ≤ 1/2) (hg : g ≤ 1/2)
    (hf₁ : f+(a+c) ≤ 1) (hf₂ : f+(b+d) ≤ 1)
    (hg₁ : g+(a+d) ≤ 1) (hg₂ : g+(b+c) ≤ 1) :
    ∃ A B C D : ℝ, A+B+C+D=1 ∧
      A ∈ Set.Icc a (1/2) ∧ B ∈ Set.Icc b (1/2) ∧ C ∈ Set.Icc c (1/2) ∧
      D ∈ Set.Icc d (1/2) ∧ f ≤ A+C ∧ f ≤ B+D ∧ g ≤ A+D ∧ g ≤ B+C := by
  let T := 1-(a+b+c+d)
  have ht' : 0 ≤ T := sub_nonneg.mpr ht
  obtain ⟨t,ht₀,ht₁,tf,tf',lt,rt⟩ := quota_margin ht' (by unfold T; ring) hf hf₁ hf₂
  obtain ⟨s,hs₀,hs₁,sg,sg',_,_⟩ := quota_margin ht' (by unfold T; ring) hg hg₁ hg₂
  let x := max 0 (t+s-T)
  have hx₀ : 0 ≤ x := le_max_left _ _
  have hx₁ : t+s-T ≤ x := le_max_right _ _
  have hx₂ : x ≤ t := max_le ht₀ (by linarith)
  have hx₃ : x ≤ s := max_le hs₀ (by linarith)
  refine ⟨a+x,b+(T-t-s+x),c+(t-x),d+(s-x),by unfold T; ring,⟨by linarith,?_⟩,
    ⟨by linarith,?_⟩,⟨by linarith,?_⟩,⟨by linarith,?_⟩,
    by linarith,by linarith,by linarith,by linarith⟩
  · rcases lt with h|h <;> linarith [ha.2,hc.1]
  · rcases rt with h|h <;> linarith [hb.2,hd.1]
  · rcases lt with h|h <;> linarith [hc.2,ha.1]
  rcases rt with h|h <;> linarith [hd.2,hb.1]

theorem four_mass (hL : 0 < L)
    (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L)
    (hc : c ∈ Set.Icc 0 L) (hd : d ∈ Set.Icc 0 L)
    (he : e ∈ Set.Icc 0 L) (hf : f ∈ Set.Icc 0 L) (hg : g ∈ Set.Icc 0 L)
    (ht : a+b+c+d=e+f+g)
    (he₁ : cutQuota L e + (cutQuota L a + cutQuota L b) ≤ 1)
    (he₂ : cutQuota L e + (cutQuota L c + cutQuota L d) ≤ 1)
    (hf₁ : cutQuota L f + (cutQuota L a + cutQuota L c) ≤ 1)
    (hf₂ : cutQuota L f + (cutQuota L b + cutQuota L d) ≤ 1)
    (hg₁ : cutQuota L g + (cutQuota L a + cutQuota L d) ≤ 1)
    (hg₂ : cutQuota L g + (cutQuota L b + cutQuota L c) ≤ 1) :
    ∃ A B C D : ℝ, A+B+C+D=1 ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧
      a ≤ 4*L*A*(B+C+D) ∧ b ≤ 4*L*B*(A+C+D) ∧ c ≤ 4*L*C*(A+B+D) ∧
      d ≤ 4*L*D*(A+B+C) ∧ f ≤ 4*L*(A+C)*(B+D) ∧ g ≤ 4*L*(A+D)*(B+C) := by
  have h := four_quota hL ha hb hc hd he hf hg ht he₁ he₂ hf₁ hf₂ hg₁ hg₂
  have card {x : ℝ} (hx : x ∈ Set.Icc 0 L) : cutQuota L x ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨(cut_quota hL hx.1 hx.2).1,(cut_quota hL hx.1 hx.2).2.1⟩
  obtain ⟨A,B,C,D,hS,hA,hB,hC,hD,f₁,f₂,g₁,g₂⟩ := quota_coupling
    (card ha) (card hb) (card hc) (card hd) h (card hf).2 (card hg).2 hf₁ hf₂ hg₁ hg₂
  refine ⟨A,B,C,D,hS,(card ha).1.trans hA.1,(card hb).1.trans hB.1,
    (card hc).1.trans hC.1,(card hd).1.trans hD.1,
    cut_quota_bound hL ha.1 ha.2 hA.1 ?_ (by linarith),
    cut_quota_bound hL hb.1 hb.2 hB.1 ?_ (by linarith),
    cut_quota_bound hL hc.1 hc.2 hC.1 ?_ (by linarith),
    cut_quota_bound hL hd.1 hd.2 hD.1 ?_ (by linarith),
    cut_quota_bound hL hf.1 hf.2 f₁ f₂ (by linarith),
    cut_quota_bound hL hg.1 hg.2 g₁ g₂ (by linarith)⟩
  · linarith [hA.1,hA.2]
  · linarith [hB.1,hB.2]
  · linarith [hC.1,hC.2]
  linarith [hD.1,hD.2]

end CommonGeneratorThresholds
