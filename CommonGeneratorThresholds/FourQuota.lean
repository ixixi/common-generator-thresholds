module

public import CommonGeneratorThresholds.FourMetric

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real

/-- The smaller root of the cut constraint. -/
def cutQuota (L w : ℝ) : ℝ := (1 - √(1 - w / L)) / 2

variable {L w a b c d e f u v T : ℝ}

theorem cut_quota (hL : 0 < L) (hw : 0 ≤ w) (hw' : w ≤ L) :
    0 ≤ cutQuota L w ∧ cutQuota L w ≤ 1/2 ∧
    w = 4 * L * cutQuota L w * (1 - cutQuota L w) := by
  have hd := div_le_one_of_le₀ hw' hL.le
  have hs := Real.sq_sqrt (sub_nonneg.mpr hd)
  have he : L * (w / L) = w := by field_simp
  unfold cutQuota
  refine ⟨?_,by linarith [Real.sqrt_nonneg (1 - w / L)],?_⟩
  · have hh : √(1 - w / L) ≤ 1 := Real.sqrt_le_one.mpr (by
      exact sub_le_self _ (div_nonneg hw hL.le))
    linarith
  linarith only [congrArg (fun t => L*t) hs,he]

theorem cut_quota_strict (hL : 0 < L) (hw : w < L) : cutQuota L w < 1/2 := by
  unfold cutQuota
  have hh := Real.sqrt_pos.2 (sub_pos.mpr ((div_lt_one hL).2 hw))
  linarith

theorem cut_quota_bound (hL : 0 < L) (hw : 0 ≤ w) (hw' : w ≤ L)
    (hu : cutQuota L w ≤ u) (hv : cutQuota L w ≤ v) (ht : u+v = 1) :
    w ≤ 4*L*u*v := by
  rw [(cut_quota hL hw hw').2.2]
  have hh := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  rw [show v = 1-u by linarith] at hh ⊢
  linarith only [mul_nonneg hL.le hh]

/-- Evaluate the triangle with product weights when the first vertex has largest mass. -/
theorem product_triangle_top (Z : SpectralInput) (hL : 0 < L) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hab : b ≤ a) (hac : c ≤ a)
    (hu : a ≤ 1/2) (ht : a+b+c = 1) :
    Z.psi (4*L*a*b) (4*L*a*c) (4*L*b*c) = L := by
  rw [Z.triangle_value _ _ _ (by positivity)
    ((mul_le_mul_of_nonneg_left hac (by positivity : 0 ≤ 4*L*b)).trans_eq (by ring))
    (by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab
      (by positivity : 0 ≤ 4*L)) hc.le)]
  have he : (4*L*a*b+4*L*a*c)*(4*L*b*c)-4*L*a*b*(4*L*a*c) =
      16*L^2*a*b*c*(1-2*a) := by rw [show c = 1-a-b by linarith]; ring
  rw [he,max_eq_left (mul_nonneg (by positivity) (by linarith))]
  field_simp
  rw [show c = 1-a-b by linarith]
  ring

theorem product_triangle (Z : SpectralInput) (hL : 0 < L) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (ha' : a ≤ 1/2) (hb' : b ≤ 1/2)
    (hc' : c ≤ 1/2) (ht : a+b+c = 1) :
    Z.psi (4*L*a*b) (4*L*a*c) (4*L*b*c) = L := by
  have hbtop (hba : a ≤ b) (hbc : c ≤ b) :
      Z.psi (4*L*a*b) (4*L*a*c) (4*L*b*c) = L := by
    rw [← Z.rotate (4*L*b*c) (4*L*a*b) (4*L*a*c) (by positivity) (by positivity)
      (by positivity),show 4*L*a*b = 4*L*b*a by ring,show 4*L*a*c = 4*L*c*a by ring]
    exact product_triangle_top Z hL hb hc ha hbc hba hb' (by linarith)
  have hctop (hca : a ≤ c) (hcb : b ≤ c) :
      Z.psi (4*L*a*b) (4*L*a*c) (4*L*b*c) = L := by
    rw [Z.rotate _ _ _ (by positivity) (by positivity) (by positivity),
      show 4*L*a*c = 4*L*c*a by ring,show 4*L*b*c = 4*L*c*b by ring]
    exact product_triangle_top Z hL hc ha hb hca hcb hc' (by linarith)
  rcases le_total a b with h|h
  · rcases le_total c b with h'|h'
    · exact hbtop h h'
    exact hctop (h.trans h') h'
  rcases le_total a c with h'|h'
  · exact hctop h' (h.trans h')
  exact product_triangle_top Z hL ha hb hc h h' ha' ht

/-- A three-partition satisfies its three simultaneous quota constraints. -/
theorem triangle_quota (Z : SpectralInput) (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hp : Z.psi a b c ≤ L) :
    cutQuota L (a+b) + cutQuota L (a+c) + cutQuota L (b+c) ≤ 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := triangle_degrees Z ha hb hc
  let F (t : ℝ) :=
    cutQuota L (t*(a+b)) + cutQuota L (t*(a+c)) + cutQuota L (t*(b+c))
  have hf : Continuous F := by unfold F cutQuota; fun_prop
  have h0 : F 0 = 0 := by simp [F,cutQuota]
  by_contra! h
  have h1 : 1 < F 1 := by simpa [F] using h
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show (1:ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨by linarith,h1.le⟩)
  have ht0 : 0 < t := ht.lt_of_ne (by rintro rfl; linarith)
  have ht1 : t < 1 := ht'.lt_of_ne (by rintro rfl; linarith)
  let r (x : ℝ) := cutQuota L (t*x)
  change r (a+b) + r (a+c) + r (b+c) = 1 at he
  have card (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ L) :
      r x < 1/2 ∧ x = 4*(L/t)*r x*(1-r x) := by
    have hlt : t*x < L :=
      (mul_le_mul_of_nonneg_left hx' ht).trans_lt (mul_lt_of_lt_one_left hL ht1)
    refine ⟨cut_quota_strict hL hlt,?_⟩
    have hd : t*x = 4*L*r x*(1-r x) := (cut_quota hL (by positivity) hlt.le).2.2
    field_simp
    linarith only [hd]
  obtain ⟨hu,du⟩ := card (a+b) (by positivity) (h₁.trans hp)
  obtain ⟨hv,dv⟩ := card (a+c) (by positivity) (h₂.trans hp)
  obtain ⟨hw,dw⟩ := card (b+c) (by positivity) (h₃.trans hp)
  have hh := product_triangle Z (div_pos hL ht0)
    (show 0 < r (a+b) by linarith) (show 0 < r (a+c) by linarith)
    (show 0 < r (b+c) by linarith) hu.le hv.le hw.le he
  have hu' := congrArg (fun x => 4*(L/t)*r (a+b)*x) he
  have hv' := congrArg (fun x => 4*(L/t)*r (a+c)*x) he
  have hw' := congrArg (fun x => 4*(L/t)*r (b+c)*x) he
  rw [show 4*(L/t)*r (a+b)*r (a+c) = a by linarith only [du,dv,dw,hu',hv',hw'],
      show 4*(L/t)*r (a+b)*r (b+c) = b by linarith only [du,dv,dw,hu',hv',hw'],
      show 4*(L/t)*r (a+c)*r (b+c) = c by linarith only [du,dv,dw,hu',hv',hw']] at hh
  exact (lt_div_iff₀ ht0 |>.mpr (mul_lt_of_lt_one_right hL ht1)).not_ge (hh ▸ hp)

end CommonGeneratorThresholds
