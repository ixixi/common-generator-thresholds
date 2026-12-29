module

public import CommonGeneratorThresholds.UnitStar

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {Z : SpectralInput} {i j k : ι} {m R : ℕ} {s : ℝ}

theorem three_maximum (Z : SpectralInput) (hd : Triple i j k) (hb : leaves I = {i,j,k})
    (hs : 0 ≤ s) :
    ∃ (x y z f : ℕ) (i j k : ι) (p : Profile (Option ι)),
      z ≤ y ∧ y ≤ x ∧ Triple i j k ∧ leaves I = {i,j,k} ∧ p ∈ Z.points (Option ι) ∧
      (x:ℝ)+y+f+gain x y z ≤ s ∧
      Phi I hs = tripleCost (onLeaves p) i j k x y z f + starPrice p (mass I) ∧
      (z = 0 → Phi I hs ≤ Phi I (Nat.cast_nonneg ⌊s⌋₊)) := by
  have : Nontrivial ι := ⟨i,j,hd.ij⟩
  obtain ⟨J,d,e,w,hw,ht,he⟩ := phi_witness I hs
  obtain ⟨x,y,z,f,hy,hx,u,v,t,h,hb',hp⟩ := sorted_triple hd hb hw
  obtain ⟨p,hp',hv⟩ := (price_of_star Z hw).1
  dsimp only at hp hv
  have he' := triple_tau Z h hw.1 hp
  rw [Z.triangle_value _ _ _ (by positivity) (by exact_mod_cast hy.trans hx)
    (by exact_mod_cast hy)] at he'
  change tau w = (x:ℝ) + y + gain x y z + f at he'
  refine ⟨x,y,z,f,u,v,t,p,hy,hx,h,hb',hp',by linarith,?_,?_⟩
  · rw [he,← hv,hp]
  intro hz
  have ha : tau w = ((x+y+f:ℕ):ℝ) := by simpa [hz,gain] using he'
  rw [he]
  refine star_le_phi _ hw (ha.le.trans ?_)
  exact Nat.cast_le.mpr (Nat.le_floor (ha.ge.trans ht))

omit [DecidableEq ι] [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem sorted_decrement (h : Triple i j k) (hb : leaves I = {i,j,k})
    {p : Profile (Option ι)} (hp : p ∈ Z.points (Option ι))
    (H : Spokes (leaves I) (mass I) m R)
    {x y z f n : ℝ} (hm : 1 ≤ (m:ℝ)) (hr : 2*(m:ℝ) ≤ R)
    (hn : 3*(m:ℝ) ≤ n) (hx : y ≤ x) (hy : z ≤ y) (hz : 1 ≤ z) (hf : 0 ≤ f) :
    tripleCost (onLeaves p) i j k x y z f + starPrice p (mass I) ≤
    max (n+R) (x+y+f+gain (x-1) (y-1) (z-1)+R) := by
  have hu := triple_budget h hb hp (x:=x-1) (y:=y-1) (z:=z-1)
    (by linarith) (by linarith) (by linarith) hf
  let u := (x-1)+(y-1)+gain (x-1) (y-1) (z-1)+f
  have h0 : 0 ≤ u := by
    have hg := gain_nonneg (x:=x-1) (y:=y-1) (z:=z-1)
      (by linarith) (by linarith) (by linarith)
    unfold u; linarith
  have h' := residual_star h hb hp H hm hr h0 hn
  rw [star_decrement,show u+R+2 = x+y+f+gain (x-1) (y-1) (z-1)+R by unfold u; ring] at h'
  have hc := (unit_spokes h hb hp).1
  unfold u at h'
  unfold tripleCost pairCost at hu ⊢
  unfold pairCost at hc
  linarith only [hu,h',hc]


theorem sharp_bounds (Z : SpectralInput) (h : Lightest I i m R)
    (hd : Triple i j k) (hb : leaves I = {i,j,k}) :
    SharpJumpBounds (phiValue I) m R := by
  intro n hn θ hθ h1
  have hj : j ∈ leaves I := by simp [hb]
  have hk : k ∈ leaves I := by simp [hb]
  have hb' : (leaves I).Nontrivial := ⟨j,hj,k,hk,hd.jk⟩
  have H := light_spokes h hb'
  have hs := add_nonneg (Nat.cast_nonneg (α:=ℝ) n) hθ
  rw [phiValue_eq I hs]
  have hn' : 3*(m:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right ..) hn)
  have hr : 2*(m:ℝ) ≤ R := by exact_mod_cast (two_spare h hd hj hk).2
  have hm : 1 ≤ (m:ℝ) := by
    have hm' : 0 < m := Nat.cast_pos.mp H.pos
    exact_mod_cast hm'
  obtain ⟨x,y,z,f,u,v,t,p,hy,hx,hd',hb'',hp,ht,he,hz⟩ := three_maximum Z hd hb hs
  by_cases hz0 : z = 0
  · have hu := hz hz0
    have hfloor : ⌊(n:ℝ) + θ⌋₊ = n := Nat.floor_eq_iff hs |>.mpr ⟨by linarith,by linarith⟩
    rw [hfloor,
      phi_envelope_integer Z h hb',envelope_large H.pos hr (by linarith)] at hu
    linarith [sq_nonneg (max (Real.sqrt θ - 1/(4*Real.sqrt n)) 0)]
  have h0 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hX : (y:ℝ) ≤ x := by exact_mod_cast hx
  have hY : (z:ℝ) ≤ y := by exact_mod_cast hy
  rw [he]
  refine (sorted_decrement hd' hb'' hp H hm hr hn' hX hY h0 (Nat.cast_nonneg f)).trans
    (max_le (le_add_of_nonneg_right (sq_nonneg _)) ?_)
  have hg := gain_nonneg (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg (α:=ℝ) y)
    (Nat.cast_nonneg (α:=ℝ) z)
  have hlt : x+y+f < n+1 := by
    exact_mod_cast (show (x:ℝ)+y+f < (n:ℝ)+1 by linarith)
  have hle : (x:ℝ)+y+f ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ hlt
  have ha := gain_budget h0 hY hX (le_add_of_nonneg_right (Nat.cast_nonneg f)) hθ hle ht
  linarith only [ha]

end CommonGeneratorThresholds
