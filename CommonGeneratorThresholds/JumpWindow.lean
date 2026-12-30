module

public import CommonGeneratorThresholds.ThreeHeight
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Real MeasureTheory
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

variable {u v t δ a b c ε : ℝ}

def jumpWindow (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (n : ℕ) (u v : ℝ) :=
  {s : ℝ | (n:ℝ)+u < s ∧ s < (n:ℝ)+v ∧ IsPhiJump I s}

theorem window_finite (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (n : ℕ) (u v : ℝ) : (jumpWindow I n u v).Finite :=
  (phi_jumps_finite I ((n:ℝ)+v)).subset fun _ h => ⟨h.2.2,h.2.1.le⟩

theorem window_subset (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (n : ℕ) (hu : 0 ≤ u) (hv : v ≤ 1) :
    (jumpWindow I n u v).ncard ≤ (phiJumps I n).ncard :=
  Set.ncard_le_ncard (fun _ h => ⟨by linarith [h.1],by linarith [h.2.1],h.2.2⟩)
    (phiJumps_finite I n)

theorem window_representatives (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (n : ℕ) (hu : 0 ≤ u) (v : ℝ) :
    ∃ T : Finset ℝ, T.card ≤ (jumpWindow I n u v).ncard+1 ∧
      ∀ s : ℝ, (n:ℝ)+u ≤ s → s < (n:ℝ)+v → ∃ r ∈ T, phiValue I r = phiValue I s := by
  let hw := window_finite I n u v
  let T := insert ((n:ℝ)+u) hw.toFinset
  refine ⟨T,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hw]
    exact Finset.card_insert_le _ _
  intro s hs hs'
  let V := T.filter (· ≤ s)
  have hi : (n:ℝ)+u ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hs⟩
  have hn : V.Nonempty := ⟨_,hi⟩
  obtain ⟨hv,hle⟩ := Finset.mem_filter.mp (V.max'_mem hn)
  refine ⟨_,hv,(phiValue_mono I hle).eq_or_lt.resolve_right ?_⟩
  intro hlt
  have hb := V.le_max' _ hi
  obtain ⟨r,hr,hr',hj⟩ := phi_jump_between I (le_trans (by positivity) hb) hle hlt
  have hm : r ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
    (hw.mem_toFinset.mpr ⟨hb.trans_lt hr,hr'.trans_lt hs',hj⟩),hr'⟩
  exact hr.not_ge (V.le_max' r hm)


theorem root_model_interval {z : ℝ} (h : |z - rootModel p q n t| ≤ δ) :
    t ∈ Set.Icc ((z+√((p:ℝ)*q)/√n)/(1+((p:ℝ)+q)/(2*n))-δ)
                 ((z+√((p:ℝ)*q)/√n)/(1+((p:ℝ)+q)/(2*n))+δ) := by
  let d := ((p:ℝ)+q)/(2*n)
  have hd : 0 ≤ d := by unfold d; positivity
  have hh : 0 < 1+d := by positivity
  have hv : rootModel p q n t = (1+d)*t-√((p:ℝ)*q)/√n := by
    unfold rootModel d
    ring
  rw [hv,abs_le] at h
  have hδ : 0 ≤ δ := by linarith
  constructor
  · apply sub_le_iff_le_add.mpr
    exact (div_le_iff₀ hh).mpr (by nlinarith)
  apply sub_le_iff_le_add.mp
  exact (le_div_iff₀ hh).mpr (by nlinarith)

theorem window_measure {E : Set ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ)
    (hE : ∀ t ∈ E, u ≤ t^2 ∧ t^2 < v ∧ |rootHeight I p q n t - rootModel p q n t| ≤ δ) :
    volume.real E ≤ (((jumpWindow I n u v).ncard:ℝ)+1)*(2*δ) := by
  obtain ⟨T,hT,hrep⟩ := window_representatives I n hu v
  let y (r : ℝ) := (√(phiValue I r-n-((p:ℝ)+q))+√((p:ℝ)*q)/√n)/(1+((p:ℝ)+q)/(2*n))
  let B (r : ℝ) := Set.Icc (y r-δ) (y r+δ)
  have he : E ⊆ ⋃ r ∈ T, B r := by
    intro t ht
    obtain ⟨ha,hb,hg⟩ := hE t ht
    obtain ⟨r,hr,he⟩ := hrep ((n:ℝ)+t^2) (by linarith) (by linarith)
    refine Set.mem_iUnion₂.mpr ⟨r,hr,?_⟩
    unfold B y
    rw [he]
    exact root_model_interval hg
  have hfin : volume (⋃ r ∈ T, B r) ≠ ⊤ := by
    unfold B
    exact measure_biUnion_ne_top T.finite_toSet (fun _ _ => isCompact_Icc.measure_lt_top.ne)
  refine (measureReal_mono he hfin).trans
    ((measureReal_biUnion_finset_le T B).trans ?_)
  have hv (r : ℝ) : volume.real (B r) = 2*δ := by
    unfold B
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  simp only [hv,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)


theorem length_to_count {C : ℝ} {J : ℕ} (hc : 0 < c) (hC : 0 < C) (he : 0 ≤ ε)
    (hn : (1:ℝ) ≤ n) (hn' : 4*C/c ≤ (n:ℝ))
    (h : c ≤ ((J:ℝ)+1)*(2*(C*(n:ℝ)^(-1-ε)))) :
    c/(4*C)*(n:ℝ)^(1+ε) ≤ (J:ℝ) := by
  have hn'' := zero_lt_one.trans_le hn
  rw [show -1-ε=-(1+ε) by ring,Real.rpow_neg hn''.le] at h
  have hd : (n:ℝ) ≤ (n:ℝ)^(1+ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (show (1:ℝ) ≤ 1+ε by linarith)
  have h' : c*(n:ℝ)^(1+ε) ≤ ((J:ℝ)+1)*(2*C) := by
    rw [← le_div_iff₀ (by positivity : 0 < (n:ℝ)^(1+ε))]
    simpa only [mul_assoc,div_eq_mul_inv] using h
  have h'' := (div_le_iff₀ hc).mp (hn'.trans hd)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 4*C)]
  linarith


theorem error_exponent {K C : ℝ} (hK : 0 < K) (hC : 0 < C) (he : ε ≤ 1/2)
    (hn : (1:ℝ) ≤ n) :
    K/((n:ℝ)*√n) ≤ (K+C)*(n:ℝ)^(-1-ε) := by
  have hn' := zero_lt_one.trans_le hn
  rw [show -1-ε=-(1+ε) by ring,Real.rpow_neg hn'.le,←div_eq_mul_inv,
    Real.sqrt_eq_rpow]
  have h := Real.rpow_le_rpow_of_exponent_le hn (show (1:ℝ)+ε ≤ 1+1/2 by linarith)
  rw [Real.rpow_add hn' 1 (1/2),Real.rpow_one] at h
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) h


theorem ThreeLaw.window_lower (h : ThreeLaw I m p q) (g : NearGain p q) (a₀ : Tangent p q)
    (w : Winner p q) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (ha : FrequentCandidates (splitRatio p q) ε) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^(1+ε) ≤ (jumpWindow I n u v).ncard := by
  obtain ⟨a,hua,hav⟩ := exists_between (Real.sqrt_lt_sqrt hu.le huv)
  obtain ⟨b,hab,hbv⟩ := exists_between hav
  have ha' := (Real.sqrt_pos.mpr hu).trans hua
  have hb' : b < 1 := hbv.trans (by
    rw [Real.sqrt_lt (hu.trans huv).le zero_le_one]
    simpa using hv)
  obtain ⟨C,c,hC,hc,hf⟩ := ha a b ha' hab hb'
  obtain ⟨D,hD,hd⟩ := g he he' hC
  obtain ⟨K,hK,hk⟩ := h.upper_model g a₀ w
  refine ⟨c/(4*(K+D)),by positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(K+D)/c)
  obtain ⟨M,hM⟩ := exists_nat_gt ((√((p:ℝ)*q)/a)^2)
  filter_upwards [hf,hd,hk,eventually_ge_atTop N,eventually_ge_atTop M,
    eventually_ge_atTop 1] with n hf hd hk hn hm hn'
  have hn'' : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hroot : √((p:ℝ)*q)/√n < a := by
    rw [div_lt_iff₀ (by positivity)]
    have hv := Real.lt_sqrt_of_sq_lt (hM.trans_le (Nat.cast_le.mpr hm))
    rw [div_lt_iff₀ ha'] at hv
    rwa [mul_comm a]
  obtain ⟨E,hE,hc',hg⟩ := hf
  apply length_to_count hc (add_pos hK hD) he hn'' (hN.le.trans (Nat.cast_le.mpr hn))
  refine hc'.trans (window_measure (p:=p) (q:=q) hu.le (by positivity) ?_)
  intro t ht
  obtain ⟨hat,htb⟩ := hE ht
  have ht₀ := ha'.le.trans hat
  have ht₁ := htb.trans_lt hb'
  refine ⟨by nlinarith [Real.sq_sqrt hu.le,Real.sqrt_nonneg u],
    by nlinarith [Real.sq_sqrt (hu.trans huv).le],abs_le.mpr ⟨?_,?_⟩⟩

  · obtain ⟨x,y,z,hx,hy,hn,hg,hl⟩ := hd t ht₀ ht₁ (hg t ht)
    have hlow := hl.trans (h.gain_lower hx hy hn hg)
    have hc : D*(n:ℝ)^(-1-ε) ≤ (K+D)*(n:ℝ)^(-1-ε) := by gcongr; linarith
    linarith only [hlow,hc]
  have hmodel : 0 ≤ rootModel p q n t := by
    exact add_nonneg (sub_nonneg.mpr (hroot.le.trans hat)) (by positivity)
  refine le_trans ?_ (error_exponent hK hD he' hn'')
  by_cases hp : 0 < rootHeight I p q n t
  · linarith only [hk t ht₀ ht₁ hp]
  exact (sub_nonpos.mpr ((not_lt.mp hp).trans hmodel)).trans (by positivity)

theorem Tangent.interval {p q : ℕ} (a : Tangent p q) :
    FrequentCandidates (splitRatio p q) 0 := by
  obtain ⟨C,hC,h⟩ := a
  intro u v hu huv hv
  refine ⟨C,v-u,hC,sub_pos.mpr huv,?_⟩
  filter_upwards [h] with n h
  exact ⟨Set.Icc u v,Set.Subset.rfl,(Real.volume_real_Icc_of_le huv.le).ge,
    fun t ht => h t (hu.le.trans ht.1) (ht.2.trans_lt hv)⟩

end CommonGeneratorThresholds
