module

public import CommonGeneratorThresholds.AssignmentPairs

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

/-- The two short cases stop the transfer when all triple mass is gone or
when the two long pair weights sum to twice the minimum spoke. -/
theorem sorted_three_upper {ι : Type} [Fintype ι] {i j k : ι} {Z : SpectralInput}
    {r : Profile (Option ι)} {m p q a b c x y z f : ℝ}
    (hd : Triple i j k) (hr : r ∈ Z.points (Option ι))
    (H : AssignmentSpokes m p q a b c) (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (hf : 0 ≤ f) :
    fourPrice r i j k a b c x y z + f * onLeaves r {i,j,k} ≤
      max (envelope m (p+q) (x+y+f)) (x+y+f+(p+q)+gain (x+p) (y+q) z) := by
  have hm := H.pos
  have hp := H.long
  have hq := H.order
  have hR : 2*m ≤ p+q := by linarith
  have hg := gain_nonneg (x:=x+p) (y:=y+q) (by linarith) (by linarith) hz
  have h₁ : onLeaves r {i,j,k} ≤ 1 := (Z.bounds hr _).2
  rcases le_total (2*m) (x+y) with hl|hs
  · have h := sorted_pair_upper hd hr H hz hy hx
    rw [envelope_large hm hR hl,max_eq_right (by linarith only [hg])] at h
    exact le_max_of_le_right (by linarith only [h,mul_le_of_le_one_right hf h₁])
  apply le_max_of_le_left
  rcases le_total (x+y+f) (2*m) with hB|hB
  · have ht := triangle_transfer hd hr a b c x y z f (by positivity : 0 ≤ f/2)
    have hu := short_pair_upper hd hr H (z:=z+f/2) (y:=y+f/2) (x:=x+f/2)
      (by positivity) (by linarith) (by linarith) (by linarith)
    rw [show x+f/2+(y+f/2) = x+y+f by ring] at hu
    rw [show f-2*(f/2) = 0 by ring,zero_mul,add_zero] at ht
    exact ht.trans hu
  let d := (2*m-(x+y))/2
  have hd₀ : 0 ≤ d := by unfold d; linarith
  have hd₁ : 0 ≤ f-2*d := by unfold d; linarith
  have hd₂ : x+d+(y+d) = 2*m := by unfold d; ring
  have ht := triangle_transfer hd hr a b c x y z f hd₀
  have hu := short_pair_upper hd hr H (z:=z+d) (y:=y+d) (x:=x+d)
    (by positivity) (by linarith) (by linarith) hd₂.le
  rw [envelope_large hm hR hd₂.ge] at hu
  rw [envelope_large hm hR hB]
  linarith only [ht,hu,mul_le_of_le_one_right hd₁ h₁]

theorem three_mass_sum {ι : Type} [Fintype ι] {I : ι → Type} [∀ i, Fintype (I i)]
    {i j k : ι} (hd : Triple i j k) (he : leaves I = {i,j,k}) (v : ι → ℝ) :
    ∑ t, mass I t*v t = mass I i*v i + mass I j*v j + mass I k*v k := by
  rw [← mark_sum hd he (fun t => mass I t*v t)]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ leaves I
  · simp [mark,ht]
  simp [mass_zero ht]

/-- The labeling of the spokes and the labeling of the sorted pair weights
are independent. Alphabet positions with zero mass are retained. -/
theorem best_assignment_upper (Z : SpectralInput) {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : ι → Type} [∀ i, Fintype (I i)] {l a b i j k : ι} {m p q x y z f : ℕ}
    (h : Lightest I l m (p+q)) (ht : Triple l a b) (hs : leaves I = {l,a,b})
    (ha : mass I a = p) (hb : mass I b = q) (hqp : q ≤ p)
    (hd : Triple i j k) (he : leaves I = {i,j,k}) {r : Profile (Option ι)}
    (hr : r ∈ Z.points (Option ι)) (hy : z ≤ y) (hx : y ≤ x) :
    tripleCost (onLeaves r) i j k x y z f + starPrice r (mass I) ≤
      max (envelope m ((p:ℝ)+q) ((x:ℝ)+y+f))
        ((x:ℝ)+y+f+((p:ℝ)+q)+gain ((x:ℝ)+p) ((y:ℝ)+q) z) := by
  have hm : 0 < (m:ℝ) := h.weight ▸ mass_pos h.active
  have hq : (m:ℝ) ≤ q := hb ▸ h.lower b (by simp [hs])
  have hp : (q:ℝ) ≤ p := by exact_mod_cast hqp
  have hm' (v : ι) (hv : v ∈ leaves I) : mass I v ∈ Set.Icc (m:ℝ) p := by
    refine ⟨h.lower v hv,?_⟩
    rw [hs,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · rw [h.weight]; exact hq.trans hp
    · exact ha.le
    exact hb.le.trans hp
  have htot : mass I i + mass I j + mass I k = (m:ℝ) + ((p:ℝ)+q) := by
    have heq := (three_mass_sum hd he (fun _ => 1)).symm.trans
      (three_mass_sum ht hs (fun _ => 1))
    simpa only [mul_one,h.weight,ha,hb,add_assoc] using heq
  have H : AssignmentSpokes m p q (mass I i) (mass I j) (mass I k) :=
    ⟨hm,hq,hp,hm' _ (by simp [he]),hm' _ (by simp [he]),hm' _ (by simp [he]),htot⟩
  refine le_trans (le_of_eq ?_) (sorted_three_upper hd hr H (Nat.cast_nonneg z)
    (Nat.cast_le.mpr hy) (Nat.cast_le.mpr hx) (Nat.cast_nonneg f))
  rw [starPrice,three_mass_sum hd he]
  simp only [tripleCost,pairCost,fourPrice,onLeaves,Set.image_insert_eq,Set.image_singleton]
  ring

end CommonGeneratorThresholds
