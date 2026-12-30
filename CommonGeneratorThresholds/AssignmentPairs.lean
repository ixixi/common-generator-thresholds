module

public import CommonGeneratorThresholds.ThreeDominance

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

variable {ι : Type} [Fintype ι] {i j k : ι} {Z : SpectralInput}
  {r : Profile (Option ι)} {m p q a b c x y z f : ℝ}

/-- Only the bounds and the sum of the three spoke weights are needed. -/
structure AssignmentSpokes (m p q a b c : ℝ) : Prop where
  pos : 0 < m
  order : m ≤ q
  long : q ≤ p
  first : a ∈ Set.Icc m p
  second : b ∈ Set.Icc m p
  third : c ∈ Set.Icc m p
  total : a+b+c=m+(p+q)

/-- A common bound for all three center mergers and all three leaf mergers. -/
theorem sorted_pair_upper (hd : Triple i j k) (hr : r ∈ Z.points (Option ι))
    (H : AssignmentSpokes m p q a b c) (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) :
    fourPrice r i j k a b c x y z ≤
      max (envelope m (p+q) (x+y)) (x+y+(p+q)+gain (x+p) (y+q) z) := by
  obtain ⟨hm,hq,hp,⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩,ht⟩ := H
  have hq₀ := hm.le.trans hq
  have hp₀ := hq₀.trans hp
  have hy₀ := hz.trans hy
  have hx₀ := hy₀.trans hx
  have ha₀ := hm.le.trans ha
  have hb₀ := hm.le.trans hb
  have hc₀ := hm.le.trans hc
  have hr₀ : m ≤ p+q := by linarith
  have hψ : Z.psi (x+p) (y+q) z = x+y+(p+q)+gain (x+p) (y+q) z := by
    rw [Z.triangle_value _ _ _ hz (by linarith) (by linarith)]
    unfold gain; ring
  rw [← hψ]
  apply four_bound hd hr ha₀ hb₀ hc₀ hx₀ hy₀ hz
  · apply le_max_of_le_right
    apply triangle_majorized Z (by positivity) (by positivity) hz (by positivity) (by positivity) hz
      <;> linarith
  · apply le_max_of_le_right
    apply triangle_majorized Z (by positivity) (by positivity) hy₀ (by positivity) (by positivity) hz
      <;> linarith
  · apply le_max_of_le_right
    apply triangle_majorized Z (by positivity) (by positivity) hx₀ (by positivity) (by positivity) hz
      <;> linarith
  · exact le_max_of_le_left (triangle_endpoint Z hm hr₀ (by linarith) hc ht
      (by positivity) (by linarith))
  · exact le_max_of_le_left (triangle_endpoint Z hm hr₀ (by linarith) hb (by linarith)
      (by positivity) (by linarith))
  exact le_max_of_le_left (triangle_endpoint Z hm hr₀ (by linarith) ha (by linarith)
    (by positivity) le_rfl)

/-- Moving twice d out of the triple and adding d to each pair does not reduce the price. -/
theorem triangle_transfer (hd : Triple i j k) (hr : r ∈ Z.points (Option ι))
    (a b c x y z f : ℝ) {d : ℝ} (hd₀ : 0 ≤ d) :
    fourPrice r i j k a b c x y z + f * onLeaves r {i,j,k} ≤
      fourPrice r i j k a b c (x+d) (y+d) (z+d) + (f-2*d) * onLeaves r {i,j,k} := by
  have h := mul_le_mul_of_nonneg_left (triangle_cut_price hr hd) hd₀
  simp only [onLeaves,Set.image_insert_eq,Set.image_singleton,fourPrice] at h ⊢
  linarith only [h]

theorem short_shift_zero (hm : 0 < m) (hq : m ≤ q) (hp : q ≤ p)
    (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) (hs : x+y ≤ 2*m) :
    gain (x+p) (y+q) z = 0 := by
  have h₁ : y ≤ q := by linarith
  have h₂ := mul_le_mul h₁ (h₁.trans hp) (hz.trans hy) (hm.le.trans hq)
  have h₃ := mul_nonneg (hm.le.trans hq) (sub_nonneg.mpr hx)
  have h₄ := mul_le_mul_of_nonneg_left hy (show 0 ≤ x+p+(y+q) by linarith)
  rw [gain,max_eq_right (by linarith only [h₂,h₃,h₄])]
  simp

/-- When both long pairs fit below the transition, the envelope alone suffices. -/
theorem short_pair_upper (hd : Triple i j k) (hr : r ∈ Z.points (Option ι))
    (H : AssignmentSpokes m p q a b c) (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (hs : x+y ≤ 2*m) :
    fourPrice r i j k a b c x y z ≤ envelope m (p+q) (x+y) := by
  have h := sorted_pair_upper hd hr H hz hy hx
  rw [short_shift_zero H.pos H.order H.long hz hy hx hs,add_zero] at h
  have hm := H.pos
  have hp := H.long
  have hq := H.order
  have hR : m ≤ p+q := by linarith
  have hS : 0 ≤ x+y := by linarith
  refine h.trans (max_le le_rfl ?_)
  rw [← envelope_triangle Z.psi Z.rotate Z.triangle_value hm hR hS,add_comm (x+y)]
  exact (triangle_degrees Z hm.le (hm.le.trans hR) hS).2.2

end CommonGeneratorThresholds
