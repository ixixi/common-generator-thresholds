module

public import CommonGeneratorThresholds.LocalCount

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

variable {t H C ε : ℝ}

def rootHeight (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    (p q n : ℕ) (t : ℝ) :=
  √(phiValue I (n+t^2)-n-((p:ℝ)+q))

def NearGain (p q : ℕ) : Prop :=
  ∀ {ε C : ℝ}, 0 ≤ ε → ε ≤ 1/2 → 0 < C →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      NearCandidate (splitRatio p q) ε C n t →
      ∃ x y z : ℕ, z ≤ x ∧ z ≤ y ∧ x+y ≤ n ∧ gain x y z ≤ t^2 ∧
        rootModel p q n t - K*(n:ℝ)^(-1-ε) ≤ √(gain ((x:ℝ)+p) ((y:ℝ)+q) z)

def Tangent (p q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
    NearCandidate (splitRatio p q) 0 C n t

def Winner (p q : ℕ) : Prop :=
  ∀ C : ℝ, 0 < C →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (t H : ℝ) (x y z k : ℕ),
      0 ≤ t → t < 1 → 0 < H → t - √((p:ℝ)*q)/√n - C/n ≤ H →
      z ≤ y → y ≤ x → x+y+k ≤ n → gain x y z ≤ (k:ℝ)+t^2 →
      (k:ℝ)+H^2 ≤ gain ((x:ℝ)+p) ((y:ℝ)+q) z →
      k = 0 ∧ H ≤ rootModel p q n t + K / (n*√n) ∧
      LocalCandidate (splitRatio p q) K n x y z

theorem ThreeLaw.height_sq (h : ThreeLaw I m p q) (n : ℕ) (t : ℝ) :
    (rootHeight I p q n t)^2 = phiValue I (n+t^2)-n-((p:ℝ)+q) := by
  apply Real.sq_sqrt
  have hv := (h.base n).trans (phiValue_mono I (le_add_of_nonneg_right (sq_nonneg t)))
  linarith

theorem ThreeLaw.gain_lower (h : ThreeLaw I m p q) (hx : z ≤ x) (hy : z ≤ y)
    (hn : x+y ≤ n) (hg : gain x y z ≤ t^2) :
    √(gain ((x:ℝ)+p) ((y:ℝ)+q) z) ≤ rootHeight I p q n t := by
  have hw : (x:ℝ)+y+↑(n-(x+y):ℕ) = n := by
    rw [Nat.cast_sub hn,Nat.cast_add]
    ring
  have hv := (max_le_iff.mp (h.lower (show 0 ≤ (n:ℝ)+t^2 by positivity)
    hx hy (f:=n-(x+y)) (by rw [hw]; exact add_le_add_right hg _))).2
  rw [hw,shifted] at hv
  exact Real.sqrt_le_sqrt (by linarith)

theorem ThreeLaw.lower_model (h : ThreeLaw I m p q) (g : NearGain p q) (a : Tangent p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      rootModel p q n t - C/n ≤ rootHeight I p q n t := by
  obtain ⟨D,hD,hd⟩ := a
  obtain ⟨K,hK,hk⟩ := g (le_refl 0) (by norm_num) hD
  refine ⟨K,hK,?_⟩
  filter_upwards [hd,hk] with n hd hk t ht ht'
  obtain ⟨x,y,z,hx,hy,hn,hg,hb⟩ := hk t ht ht' (hd t ht ht')
  simpa only [sub_zero,Real.rpow_neg_one,div_eq_mul_inv] using hb.trans (h.gain_lower hx hy hn hg)


/-- Localization applies to every maximizing assignment, including ties. -/
def OptimalAt (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    (p q n : ℕ) (t : ℝ) (x y z f : ℕ) : Prop :=
  z ≤ y ∧ y ≤ x ∧ (x:ℝ)+y+f+gain x y z ≤ n+t^2 ∧
    phiValue I (n+t^2) = (x:ℝ)+y+f+((p:ℝ)+q)+shifted p q x y z

theorem ThreeLaw.optimum (h : ThreeLaw I m p q) (hn : 2*m ≤ n) (ht : 0 ≤ t) (ht' : t < 1)
    (hv : 0 < rootHeight I p q n t) : ∃ x y z f : ℕ, OptimalAt I p q n t x y z f := by
  rcases h.alternative (by positivity : 0 ≤ (n:ℝ)+t^2) with he|hw
  · rw [three_floor (sq_nonneg _) (by nlinarith) n,h.large hn] at he
    have hw := h.height_sq n t
    exact False.elim ((sq_pos_of_pos hv).not_ge (by linarith))
  exact hw

theorem ThreeLaw.localize (h : ThreeLaw I m p q) (g : NearGain p q) (a : Tangent p q)
    (w : Winner p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 < rootHeight I p q n t → ∀ x y z f : ℕ, OptimalAt I p q n t x y z f →
      x+y+f = n ∧ rootHeight I p q n t ≤ rootModel p q n t + K/(n*√n) ∧
      LocalCandidate (splitRatio p q) K n x y z := by
  obtain ⟨C,hC,hc⟩ := h.lower_model g a
  obtain ⟨K,hK,hk⟩ := w C hC
  refine ⟨K,hK,?_⟩
  filter_upwards [hc,hk] with n hc hk t ht ht' hv x y z f ho
  obtain ⟨hy,hx,htau,he⟩ := ho
  have hb := input_weight_le htau
  rw [three_floor (sq_nonneg _) (by nlinarith) n] at hb
  have hr := hc t ht ht'
  unfold rootModel at hr
  let k := n-(x+y+f)
  have hk' : (k:ℝ) = n-((x:ℝ)+y+f) := by simp [k,Nat.cast_sub hb]
  have hhigh : (k:ℝ)+(rootHeight I p q n t)^2 ≤ gain ((x:ℝ)+p) ((y:ℝ)+q) z := by
    rw [h.height_sq,he,hk',shifted]
    exact le_of_eq (by ring)
  obtain ⟨hk0,hbnd,hl⟩ := hk t _ x y z k ht ht' hv (by
    have hu : 0 ≤ ((p:ℝ)+q)*t/(2*n) := by positivity
    linarith) hy hx (by unfold k; omega) (by linarith) hhigh
  exact ⟨by unfold k at hk0; omega,hbnd,hl⟩

theorem ThreeLaw.upper_model (h : ThreeLaw I m p q) (g : NearGain p q) (a : Tangent p q)
    (w : Winner p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 < rootHeight I p q n t → rootHeight I p q n t ≤ rootModel p q n t + K/(n*√n) := by
  obtain ⟨K,hK,hk⟩ := h.localize g a w
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,eventually_ge_atTop (2*m)] with n hk hn t ht ht' hv
  obtain ⟨x,y,z,f,ho⟩ := h.optimum hn ht ht' hv
  exact (hk t ht ht' hv x y z f ho).2.1


theorem ThreeLaw.jump_upper (h : ThreeLaw I m p q) (g : NearGain p q) (a : Tangent p q)
    (w : Winner p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ((phiJumps I n).ncard:ℝ) ≤ C * (n:ℝ)^((7:ℝ)/4) := by
  obtain ⟨K,hK,hk⟩ := h.localize g a w
  refine ⟨(2*K+1)^3,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with n hk hn
  refine event_box_count (a:=splitRatio p q) hK.le hn ?_
  rintro s ⟨hs,hv,hj⟩
  let t := √(s-n)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : (n:ℝ)+t^2 = s := by rw [Real.sq_sqrt (sub_nonneg.mpr hs.le)]; ring
  have ht' : t < 1 := by nlinarith
  have hf : ⌊s⌋₊ = n := by
    conv_lhs => rw [← he]
    exact three_floor (sq_nonneg _) (by nlinarith) _
  obtain ⟨x,y,z,f,hy,hx,he',hu⟩ := h.jump_entry hj (by rw [hf]; exact hs)
  have hr : 0 < rootHeight I p q n t := by
    rw [rootHeight,he]
    obtain ⟨_,c,hc,hb⟩ := hj
    exact Real.sqrt_pos.mpr (by linarith only [h.base n,hb n (Nat.cast_nonneg n) hs,hc])
  obtain ⟨hb,_,hl⟩ := hk t ht ht' hr x y z f ⟨hy,hx,by rw [he]; exact he'.le,by rwa [he]⟩
  have hb' : (x:ℝ)+y+f = n := by exact_mod_cast hb
  exact ⟨x,y,z,by omega,hl,by rw [← hb',he']⟩

end CommonGeneratorThresholds
