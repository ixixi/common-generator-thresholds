module

public import CommonGeneratorThresholds.FourMaximum

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

variable {a b c A B C u v w m p q x y z : ℝ}

/-- Summation by parts in decreasing order of prices. -/
theorem three_ordered_price (hw : 0 ≤ w) (hv : w ≤ v) (hu : v ≤ u)
    (h₁ : a ≤ A) (h₂ : a+b ≤ A+B) (h₃ : a+b+c ≤ A+B+C) :
    a*u+b*v+c*w ≤ A*u+B*v+C*w := by
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hv),mul_le_mul_of_nonneg_right h₃ hw]

/-- The price order is arbitrary. Check the partial sums for every possible order. -/
theorem triangle_majorized (Z : SpectralInput) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (ha' : a ≤ A) (hb' : b ≤ A) (hc' : c ≤ A)
    (hab : a+b ≤ A+B) (hac : a+c ≤ A+B) (hbc : b+c ≤ A+B) (ht : a+b+c ≤ A+B+C) :
    Z.psi a b c ≤ Z.psi A B C := by
  obtain ⟨r,hr,h⟩ := (Z.triangle a b c ha hb hc).1
  let u := r {none,some false}
  let v := r {none,some true}
  let w := r {some false,some true}
  have hu : 0 ≤ u := (Z.bounds hr _).1
  have hv : 0 ≤ v := (Z.bounds hr _).1
  have hw : 0 ≤ w := (Z.bounds hr _).1
  have price {X Y W : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hW : 0 ≤ W) :
      X*u+Y*v+W*w ≤ Z.psi X Y W := (Z.triangle X Y W hX hY hW).2 ⟨r,hr,rfl⟩
  rw [← h]
  change a*u+b*v+c*w ≤ _
  have uvw := price hA hB hC
  have vuw := price hB hA hC
  have wuv := price hB hC hA
  have vwu := price hC hA hB
  have uwv := price hA hC hB
  have wvu := price hC hB hA
  rw [triangle_flip Z hB hA hC] at vuw
  rw [← Z.rotate _ _ _ hA hB hC] at wuv
  rw [Z.rotate _ _ _ hC hA hB] at vwu
  rw [← Z.rotate _ _ _ hB hA hC,triangle_flip Z hB hA hC] at uwv
  rw [Z.rotate _ _ _ hC hB hA,triangle_flip Z hB hA hC] at wvu
  rcases le_total v u with h₁|h₁
  · rcases le_total w v with h₂|h₂
    · exact (three_ordered_price hw h₂ h₁ ha' hab ht).trans uvw
    rcases le_total w u with h₃|h₃
    · linarith only [three_ordered_price hv h₂ h₃ ha' hac
        (show a+c+b ≤ A+B+C by linarith only [ht]),uwv]
    linarith only [three_ordered_price hv h₁ h₃ hc' (show c+a ≤ A+B by linarith only [hac])
      (show c+a+b ≤ A+B+C by linarith only [ht]),wuv]
  rcases le_total w u with h₂|h₂
  · linarith only [three_ordered_price hw h₂ h₁ hb' (show b+a ≤ A+B by linarith only [hab])
      (show b+a+c ≤ A+B+C by linarith only [ht]),vuw]
  rcases le_total w v with h₃|h₃
  · linarith only [three_ordered_price hu h₂ h₃ hb' hbc
      (show b+c+a ≤ A+B+C by linarith only [ht]),vwu]
  linarith only [three_ordered_price hu h₁ h₃ hc' (show c+b ≤ A+B by linarith only [hbc])
    (show c+b+a ≤ A+B+C by linarith only [ht]),wvu]

/-- If the first two weights have fixed sum, the two extreme assignments suffice. -/
theorem triangle_endpoint (Z : SpectralInput) {R S : ℝ}
    (hm : 0 < m) (hr : m ≤ R) (ha : m ≤ a) (hb : m ≤ b)
    (ht : a+b=m+R) (hc : 0 ≤ c) (hs : c ≤ S) :
    Z.psi a b c ≤ envelope m R S := by
  have hR := hm.le.trans hr
  have hS := hc.trans hs
  rw [← envelope_triangle Z.psi Z.rotate Z.triangle_value hm hr hS]
  obtain ⟨r,hp,h⟩ := (Z.triangle a b c (hm.le.trans ha) (hm.le.trans hb) hc).1
  have h₁ := (Z.triangle m R S hm.le hR hS).2 ⟨r,hp,rfl⟩
  have h₂ := (Z.triangle R m S hR hm.le hS).2 ⟨r,hp,rfl⟩
  rw [triangle_flip Z hR hm.le hS] at h₂
  dsimp only [pairCost] at h h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right hs (Z.bounds hp {some false,some true}).1
  rcases le_total (r {none,some false}) (r {none,some true}) with h₄|h₄
  · linarith only [h,h₁,h₃,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h₄),
      congrArg (fun t => t*r {none,some true}) ht]
  linarith only [h,h₂,h₃,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h₄),
    congrArg (fun t => t*r {none,some false}) ht]

end CommonGeneratorThresholds
