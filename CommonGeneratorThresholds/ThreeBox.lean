module

public import CommonGeneratorThresholds.ThreeTarget

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

namespace ThreeBox

abbrev Vec := Fin 3 → ℝ

def dot (a x : Vec) : ℝ := a 0*x 0 + a 1*x 1 + a 2*x 2

def sqLen (x : Vec) := dot x x

variable {a b c x v : Vec} {L : AddSubgroup Vec}

theorem dot_comm (a x : Vec) : dot a x = dot x a := by unfold dot; ring

theorem dot_sub (a x v : Vec) : dot a (x-v) = dot a x - dot a v := by
  simp only [dot,Pi.sub_apply]
  ring

theorem dot_smul (a x : Vec) (t : ℝ) : dot a (t • x) = t*dot a x := by
  simp only [dot,Pi.smul_apply, smul_eq_mul]
  ring

theorem sqLen_coord (x : Vec) (i : Fin 3) : (x i)^2 ≤ sqLen x := by
  unfold sqLen dot
  fin_cases i <;> norm_num <;> nlinarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

theorem sqLen_nonneg (x : Vec) : 0 ≤ sqLen x :=
  (sq_nonneg _).trans (sqLen_coord x 0)

theorem sqLen_pos (hx : x ≠ 0) : 0 < sqLen x := by
  by_contra! h
  apply hx
  funext i
  change x i = 0
  nlinarith only [sqLen_coord x i,h]

theorem sqLen_smul (a : Vec) (t : ℝ) : sqLen (t • a) = t^2*sqLen a := by
  rw [sqLen,dot_smul,dot_comm,dot_smul,sqLen]
  ring

theorem vec_bound {R : ℝ} (h : sqLen x ≤ R^2) (hr : 0 ≤ R) (i : Fin 3) : |x i| ≤ R := by
  rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
  exact (sqLen_coord x i).trans h

def cross (a b : Vec) : Vec := ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]

theorem cross_orthogonal (a b : Vec) : dot (cross a b) a = 0 ∧ dot (cross a b) b = 0 := by
  constructor <;> simp [dot,cross] <;> ring

theorem cross_length (a b : Vec) : sqLen (cross a b) = sqLen a*sqLen b-(dot a b)^2 := by
  simp [sqLen,dot,cross]
  ring

theorem cross_triple (a b c : Vec) :
    cross (cross a b) c = dot a c • b - dot b c • a := by
  funext i
  fin_cases i <;> simp [cross,dot] <;> ring

theorem perp_exists (a : Vec) : ∃ b : Vec, b ≠ 0 ∧ dot b a = 0 := by
  by_cases h : a 0 = 0
  · exact ⟨![1,0,0], by intro hh; simpa using congrFun hh 0, by simp [dot,h]⟩
  refine ⟨![-a 1,a 0,0],?_,by simp [dot]; ring⟩
  intro hh
  exact h (by simpa using congrFun hh 1)

/-- Orthogonality to three nonzero mutually perpendicular directions forces zero. -/
theorem third_zero (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : dot a b = 0) (hac : dot a c = 0) (hbc : dot b c = 0)
    (hax : dot a x = 0) (hbx : dot b x = 0) (hcx : dot c x = 0) : x = 0 := by
  have he : 0 < sqLen (cross a b) := by
    rw [cross_length,hab,zero_pow (by decide),sub_zero]
    exact mul_pos (sqLen_pos ha) (sqLen_pos hb)
  have h1 : cross (cross a b) c = 0 := by simp [cross_triple,hac,hbc]
  have h2 : cross (cross a b) x = 0 := by simp [cross_triple,hax,hbx]
  have h3 : dot (cross a b) c ≠ 0 := by
    intro h0
    have hi := cross_length (cross a b) c
    rw [h1,h0,zero_pow (by decide),sub_zero,show sqLen 0 = 0 by simp [sqLen,dot]] at hi
    exact (mul_pos he (sqLen_pos hc)).ne hi
  have h4 := cross_triple (cross a b) x c
  rw [h2,dot_comm x c,hcx,zero_smul,sub_zero,show cross 0 c = 0 by
    funext i; fin_cases i <;> simp [cross]] at h4
  exact (smul_eq_zero.mp h4.symm).resolve_left h3

/-- Orthogonal projection perpendicular to a. -/
def proj (a : Vec) : Vec →+ Vec where
  toFun x := x - (dot a x/sqLen a) • a
  map_zero' := by simp [dot]
  map_add' x y := by
    have h : dot a (x+y) = dot a x + dot a y := by simp only [dot,Pi.add_apply]; ring
    rw [h,add_div,add_smul]
    abel

theorem proj_orthogonal (ha : a ≠ 0) (x : Vec) : dot a (proj a x) = 0 := by
  change dot a (x - (dot a x/sqLen a) • a) = 0
  rw [dot_sub,dot_smul,← sqLen, div_mul_cancel₀ _ (sqLen_pos ha).ne',sub_self]

theorem proj_preserve (ha : dot v a = 0) (x : Vec) : dot v (proj a x) = dot v x := by
  change dot v (x - (dot a x/sqLen a) • a) = _
  rw [dot_sub,dot_smul,ha,mul_zero,sub_zero]

theorem proj_self (ha : a ≠ 0) : proj a a = 0 := by
  change a - (sqLen a/sqLen a) • a = 0
  rw [div_self (sqLen_pos ha).ne',one_smul,sub_self]

theorem proj_round (ha : a ≠ 0) (x : Vec) :
    ∃ k : ℤ, sqLen (x-k • a) ≤ sqLen (proj a x) + sqLen a/4 := by
  let t := dot a x/sqLen a
  let k := ⌊t+1/2⌋
  have hk : |t-(k:ℝ)| ≤ 1/2 := by
    unfold k
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le (t+1/2),Int.lt_floor_add_one (t+1/2)]
  have hi : (t-(k:ℝ))^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hk
  refine ⟨k, ?_⟩
  have he : x-k • a = proj a x - ((k:ℝ)-t) • a := by
    change x-k • a = (x-t • a)-((k:ℝ)-t) • a
    rw [sub_smul,Int.cast_smul_eq_zsmul]
    abel
  rw [he]
  have h : ∀ (y : Vec) (s : ℝ), dot a y = 0 → sqLen (y-s • a) = sqLen y+s^2*sqLen a := by
    intro y s hy
    rw [sqLen,dot_sub,dot_comm,dot_sub,dot_smul,dot_comm y a,hy,dot_smul,dot_comm _ a,
      dot_sub,hy,dot_smul,sqLen,sqLen]
    ring
  rw [h _ _ (proj_orthogonal ha x)]
  linarith only [mul_le_mul_of_nonneg_right hi (sqLen_nonneg a)]


def FiniteBalls (L : AddSubgroup Vec) : Prop :=
  ∀ R : ℝ, {x : Vec | x ∈ L ∧ sqLen x ≤ R}.Finite

def Shortest (L : AddSubgroup Vec) (a : Vec) : Prop :=
  a ∈ L ∧ a ≠ 0 ∧ ∀ x ∈ L, x ≠ 0 → sqLen a ≤ sqLen x

def DualGap (L : AddSubgroup Vec) : Prop :=
  ∀ v : Vec, (∀ x ∈ L, ∃ k : ℤ, dot v x = k) → sqLen v ≤ 4 → v = 0

theorem shortest_exists (hL : FiniteBalls L) (h : ∃ x ∈ L, x ≠ 0) : ∃ a, Shortest L a := by
  obtain ⟨x,hx,hx'⟩ := h
  let T := {y : Vec | (y ∈ L ∧ sqLen y ≤ sqLen x) ∧ y ≠ 0}
  have ht : T.Finite := (hL (sqLen x)).subset (fun y hy => hy.1)
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image T sqLen ht ⟨x,⟨hx,le_rfl⟩,hx'⟩
  refine ⟨a,ha.1.1,ha.2,?_⟩
  intro v hv hv'
  rcases le_total (sqLen x) (sqLen v) with hi|hi
  · exact ha.1.2.trans hi
  · exact hmin v ⟨⟨hv,hi⟩,hv'⟩

/-- Rounding along a single direction provides a bounded lift. -/
theorem bounded_lift (ha : a ∈ L) (ha' : a ≠ 0) (hx : x ∈ L.map (proj a)) :
    ∃ y ∈ L, proj a y = x ∧ sqLen y ≤ sqLen x + sqLen a/4 := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨k,hk⟩ := proj_round ha' y
  refine ⟨y-k • a, L.sub_mem hy (L.zsmul_mem ha k),?_,hk⟩
  rw [map_sub,map_zsmul,proj_self ha',smul_zero,sub_zero]

theorem finite_projection (hL : FiniteBalls L) (ha : a ∈ L) (ha' : a ≠ 0) :
    FiniteBalls (L.map (proj a)) := by
  intro R
  apply ((hL (R+sqLen a/4)).image (proj a)).subset
  intro x hx
  obtain ⟨y,hy,he,hi⟩ := bounded_lift ha ha' hx.1
  exact ⟨y,⟨hy, hi.trans (add_le_add hx.2 le_rfl)⟩,he⟩

theorem shortest_step (h : Shortest L a) (hb : Shortest (L.map (proj a)) b) :
    3*sqLen a ≤ 4*sqLen b := by
  obtain ⟨x,hx,he,hi⟩ := bounded_lift h.1 h.2.1 hb.1
  have hx' : x ≠ 0 := by
    intro hx0
    apply hb.2.1
    rw [← he,hx0,map_zero]
  linarith only [h.2.2 _ hx hx',hi]

theorem lift_approx {R : ℝ} (ha : a ∈ L) (ha' : a ≠ 0)
    (hx : ∃ y ∈ L.map (proj a), sqLen (proj a x-y) ≤ R) :
    ∃ y ∈ L, sqLen (x-y) ≤ R+sqLen a/4 := by
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hx
  obtain ⟨k,hk⟩ := proj_round ha' (x-y)
  refine ⟨y+k • a,L.add_mem hy (L.zsmul_mem ha k),?_⟩
  rw [← sub_sub]
  rw [map_sub] at hk
  exact hk.trans (add_le_add he le_rfl)

theorem support (h : DualGap L) (hv : v ≠ 0) : ∃ x ∈ L, dot v x ≠ 0 := by
  by_contra! h0
  have hv' := sqLen_pos hv
  have hs : 0 < sqLen v+1 := by positivity
  have hi : sqLen ((sqLen v+1)⁻¹ • v) ≤ 4 := by
    rw [sqLen_smul,inv_pow,inv_mul_le_iff₀ (by positivity)]
    nlinarith only [hv',sq_nonneg (sqLen v)]
  have hj := h ((sqLen v+1)⁻¹ • v) (by
    intro x hx
    refine ⟨0,?_⟩
    rw [dot_comm,dot_smul,dot_comm x v,h0 x hx,mul_zero,Int.cast_zero]) hi
  exact hv ((smul_eq_zero.mp hj).resolve_left (by positivity))

theorem first_direction (h : DualGap L) (hL : FiniteBalls L) : ∃ a, Shortest L a := by
  obtain ⟨x,hx,hne⟩ := support (v := ![1,0,0]) h (by intro e; simpa using congrFun e 0)
  exact shortest_exists hL ⟨x,hx,by intro e; apply hne; simp [dot,e]⟩

theorem second_direction (h : DualGap L) (hL : FiniteBalls L) (ha : Shortest L a) :
    ∃ b, Shortest (L.map (proj a)) b ∧ dot a b = 0 := by
  obtain ⟨v,hv,hva⟩ := perp_exists a
  obtain ⟨x,hx,hne⟩ := support h hv
  have hne' : proj a x ≠ 0 := by
    intro he
    apply hne
    rw [← proj_preserve hva x,he]
    simp [dot]
  obtain ⟨b,hb⟩ := shortest_exists (finite_projection hL ha.1 ha.2.1)
    ⟨proj a x,⟨x,hx,rfl⟩,hne'⟩
  refine ⟨b,hb,?_⟩
  obtain ⟨y,_,rfl⟩ := hb.1
  exact proj_orthogonal ha.2.1 y

theorem third_direction (h : DualGap L) (hL : FiniteBalls L) (ha : Shortest L a)
    (hb : Shortest (L.map (proj a)) b) (hab : dot a b = 0) :
    ∃ c, Shortest ((L.map (proj a)).map (proj b)) c ∧ dot a c = 0 ∧ dot b c = 0 := by
  have hv : cross a b ≠ 0 := by
    intro h0
    have he := cross_length a b
    rw [h0,hab,zero_pow (by decide),sub_zero,show sqLen 0 = 0 by simp [sqLen,dot]] at he
    exact (mul_pos (sqLen_pos ha.2.1) (sqLen_pos hb.2.1)).ne he
  obtain ⟨x,hx,hne⟩ := support h hv
  have hne' : proj b (proj a x) ≠ 0 := by
    intro he
    apply hne
    rw [← proj_preserve (cross_orthogonal a b).1 x,
      ← proj_preserve (cross_orthogonal a b).2 (proj a x),he]
    simp [dot]
  have hf := finite_projection (finite_projection hL ha.1 ha.2.1) hb.1 hb.2.1
  obtain ⟨c,hc⟩ := shortest_exists hf
    ⟨proj b (proj a x),⟨proj a x,⟨x,hx,rfl⟩,rfl⟩,hne'⟩
  refine ⟨c,hc,?_⟩
  obtain ⟨_,⟨y,_,rfl⟩,rfl⟩ := hc.1
  exact ⟨(proj_preserve hab _).trans (proj_orthogonal ha.2.1 y),proj_orthogonal hb.2.1 _⟩


theorem projection_end (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : dot a b = 0) (hac : dot a c = 0) (hbc : dot b c = 0) (x : Vec) :
    proj c (proj b (proj a x)) = 0 := by
  apply third_zero ha hb hc hab hac hbc
  · rw [proj_preserve hac,proj_preserve hab,proj_orthogonal ha]
  · rw [proj_preserve hbc,proj_orthogonal hb]
  · exact proj_orthogonal hc _

/-- The last projected group is cyclic, by rounding and minimality. -/
theorem shortest_multiple (hc : Shortest L c) (hx : x ∈ L) (he : proj c x = 0) :
    ∃ k : ℤ, x = k • c := by
  obtain ⟨k,hk⟩ := proj_round hc.2.1 x
  refine ⟨k,sub_eq_zero.mp ?_⟩
  by_contra hne
  have hi := hc.2.2 _ (L.sub_mem hx (L.zsmul_mem hc.1 k)) hne
  rw [he,show sqLen 0 = 0 by simp [sqLen,dot]] at hk
  linarith only [hk,hi,sqLen_pos hc.2.1]

theorem last_dual (ha : Shortest L a) (hb : Shortest (L.map (proj a)) b)
    (hc : Shortest ((L.map (proj a)).map (proj b)) c)
    (hab : dot a b = 0) (hac : dot a c = 0) (hbc : dot b c = 0) :
    ∀ x ∈ L, ∃ k : ℤ, dot ((sqLen c)⁻¹ • c) x = k := by
  intro x hx
  have hmem : proj b (proj a x) ∈ (L.map (proj a)).map (proj b) :=
    ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨k,hk⟩ := shortest_multiple hc hmem
    (projection_end ha.2.1 hb.2.1 hc.2.1 hab hac hbc x)
  have hca := (dot_comm c a).trans hac
  have hcb := (dot_comm c b).trans hbc
  refine ⟨k,?_⟩
  rw [dot_comm,dot_smul,dot_comm x c,← proj_preserve hca x,
    ← proj_preserve hcb (proj a x), hk,← Int.cast_smul_eq_zsmul ℝ,dot_smul,← sqLen]
  have hpos := sqLen_pos hc.2.1
  field_simp

theorem last_length (h : DualGap L)
    (ha : Shortest L a) (hb : Shortest (L.map (proj a)) b)
    (hc : Shortest ((L.map (proj a)).map (proj b)) c)
    (hab : dot a b = 0) (hac : dot a c = 0) (hbc : dot b c = 0) :
    4*sqLen c < 1 := by
  have hpos := sqLen_pos hc.2.1
  by_contra! hi
  have hq : sqLen ((sqLen c)⁻¹ • c) ≤ 4 := by
    rw [sqLen_smul]
    field_simp
    linarith only [hi]
  have hz := h _ (last_dual ha hb hc hab hac hbc) hq
  exact hc.2.1 ((smul_eq_zero.mp hz).resolve_left (by positivity))

/-- Every translate contains a lattice point. The estimate is in the
Euclidean metric and the hypothesis only uses the dual Euclidean ball. -/
theorem translated_ball (hL : FiniteBalls L) (h : DualGap L) (x : Vec) :
    ∃ y ∈ L, sqLen (x-y) < 37/144 := by
  obtain ⟨a,ha⟩ := first_direction h hL
  obtain ⟨b,hb,hab⟩ := second_direction h hL ha
  obtain ⟨c,hc,hac,hbc⟩ := third_direction h hL ha hb hab
  have h1 := shortest_step ha hb
  have h2 := shortest_step hb hc
  have h3 := last_length h ha hb hc hab hac hbc
  have h0 : ∃ y ∈ ((L.map (proj a)).map (proj b)).map (proj c),
      sqLen (proj c (proj b (proj a x))-y) ≤ 0 := by
    refine ⟨0,zero_mem _,?_⟩
    rw [projection_end ha.2.1 hb.2.1 hc.2.1 hab hac hbc x,sub_zero]
    simp [sqLen,dot]
  obtain ⟨y,hy,he⟩ := lift_approx ha.1 ha.2.1
    (lift_approx hb.1 hb.2.1 (lift_approx hc.1 hc.2.1 h0))
  exact ⟨y,hy,by linarith only [he,h1,h2,h3]⟩

theorem translated_box (hL : FiniteBalls L) (h : DualGap L) (x : Vec) :
    ∃ y ∈ L, ∀ i : Fin 3, |y i-x i| ≤ 1 := by
  obtain ⟨y,hy,hs⟩ := translated_ball hL h x
  refine ⟨y,hy,fun i => ?_⟩
  rw [abs_sub_comm]
  exact vec_bound (x := x-y) (by linarith only [hs]) zero_le_one i

end ThreeBox
end CommonGeneratorThresholds
