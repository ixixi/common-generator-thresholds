module

public import CommonGeneratorThresholds.ThreeBox

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

namespace ThreeBox

def skew (U V E a l A : ℝ) (S x z : ℤ) : Vec :=
  ![(S:ℝ)/U,((x:ℝ)-a*S)/V,((z:ℝ)-A*S-l*(x-a*S))/E]

def shear (U V E a l A : ℝ) : AddSubgroup Vec where
  carrier := {v | ∃ S x z : ℤ, v = skew U V E a l A S x z}
  zero_mem' := by
    refine ⟨0,0,0,?_⟩
    funext i
    fin_cases i <;> simp [skew]
  add_mem' := by
    rintro _ _ ⟨S,x,z,rfl⟩ ⟨T,y,w,rfl⟩
    refine ⟨S+T,x+y,z+w,?_⟩
    funext i
    fin_cases i <;> simp [skew] <;> ring
  neg_mem' := by
    rintro _ ⟨S,x,z,rfl⟩
    refine ⟨-S,-x,-z,?_⟩
    funext i
    fin_cases i <;> simp [skew] <;> ring

variable {U V E : ℝ}

theorem pairing_finite (v : Vec) (R : ℝ) :
    {k : ℤ | ∃ x : Vec, sqLen x ≤ R ∧ dot v x = k}.Finite := by
  let B := ⌈sqLen v + R⌉
  apply (Set.finite_Icc (-B) B).subset
  rintro k ⟨x,hx,he⟩
  have h₁ : sqLen v+sqLen x-2*dot v x ≥ 0 := by
    have h := sqLen_nonneg (v-x)
    simp only [sqLen,dot,Pi.sub_apply] at h ⊢
    linarith only [h]
  have h₂ : sqLen v+sqLen x+2*dot v x ≥ 0 := by
    have h := sqLen_nonneg (v+x)
    simp only [sqLen,dot,Pi.add_apply] at h ⊢
    linarith only [h]
  have hB : sqLen v + R ≤ (B:ℝ) := Int.le_ceil _
  have hl : -(B:ℝ) ≤ k := by linarith only [hx,h₁,h₂,hB,he]
  have hu : (k:ℝ) ≤ B := by linarith only [hx,h₁,h₂,hB,he]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem shear_finite (hu : 0 < U) (hv : 0 < V) (he : 0 < E) (a l A : ℝ) :
    FiniteBalls (shear U V E a l A) := by
  intro R
  have hS := pairing_finite ![U,0,0] R
  have hx := pairing_finite ![a*U,V,0] R
  have hz := pairing_finite ![A*U,l*V,E] R
  apply ((hS.prod (hx.prod hz)).image
    (fun m : ℤ × ℤ × ℤ => skew U V E a l A m.1 m.2.1 m.2.2)).subset
  rintro _ ⟨⟨S,x,z,rfl⟩,hs⟩
  refine ⟨(S,x,z),⟨⟨_,hs,?_⟩,⟨_,hs,?_⟩,⟨_,hs,?_⟩⟩,rfl⟩
  all_goals simp [dot,skew]; field_simp
  all_goals ring

theorem dual_coordinates (hu : 0 < U) (hv : 0 < V) (he : 0 < E) (a l A : ℝ)
    (v : Vec) (h : ∀ x ∈ shear U V E a l A, ∃ k : ℤ, dot v x = k) :
    ∃ d j k : ℤ, v 2 = (d:ℝ)*E ∧ v 1 = ((j:ℝ)+l*d)*V ∧
      v 0 = ((k:ℝ)+a*j+A*d)*U := by
  obtain ⟨d,hd⟩ := h (skew U V E a l A 0 0 1) ⟨0,0,1,rfl⟩
  obtain ⟨j,hj⟩ := h (skew U V E a l A 0 1 0) ⟨0,1,0,rfl⟩
  obtain ⟨k,hk⟩ := h (skew U V E a l A 1 0 0) ⟨1,0,0,rfl⟩
  have h0 : v 2/E = d := by
    rw [← hd]
    simp [dot,skew]
    ring
  have h1 : v 1/V - l*(v 2/E) = j := by
    rw [← hj]
    simp [dot,skew]
    ring
  have h2 : v 0/U - a*(v 1/V) + (l*a-A)*(v 2/E) = k := by
    rw [← hk]
    simp [dot,skew]
    ring
  refine ⟨d,j,k,(div_eq_iff he.ne').mp h0,(div_eq_iff hv.ne').mp ?_,
    (div_eq_iff hu.ne').mp ?_⟩
  · rw [← h0]
    linarith only [h1]
  · rw [← h0,← h1]
    linarith only [h2]

theorem integer_zero {d : ℤ} (hu : 2 < U) (hd : |(d:ℝ)| *U ≤ 2) : d = 0 := by
  by_contra h
  have hi : 1 ≤ |(d:ℝ)| := by
    exact_mod_cast (show 1 ≤ |d| by have := abs_pos.mpr h; omega)
  linarith only [hu,hd,mul_le_mul_of_nonneg_right hi (show 0 ≤ U by linarith only [hu])]

theorem shear_gap (hu : 2 < U) (hv : 2 < V) (he : 0 < E)
    (a l A : ℝ)
    (hex : ∀ d j k : ℤ, 1 ≤ d → (d:ℝ)*E ≤ 2 →
      |(j:ℝ) + l*d| *V ≤ 2 → 2 < |(k:ℝ) + a*j + A*d| *U) :
    DualGap (shear U V E a l A) := by
  intro v h hs
  have hu' : 0 < U := by linarith only [hu]
  have hv' : 0 < V := by linarith only [hv]
  obtain ⟨d,j,k,hd,hj,hk⟩ := dual_coordinates hu' hv' he a l A v h
  have hb := vec_bound (x := v) (R := 2) (by linarith only [hs]) (by norm_num)
  have hd' := hb 2
  have hj' := hb 1
  have hk' := hb 0
  rw [hd] at hd'
  rw [hj,abs_mul,abs_of_pos hv'] at hj'
  rw [hk,abs_mul,abs_of_pos hu'] at hk'
  have hd0 : d = 0 := by
    rcases lt_trichotomy d 0 with hd0|hd0|hd0
    · have h1 : ((-d:ℤ):ℝ)*E ≤ 2 := by
        rw [Int.cast_neg]
        linarith only [(abs_le.mp hd').1]
      have h2 : |((-j:ℤ):ℝ)+l*(-d:ℤ)| *V ≤ 2 := by
        rw [Int.cast_neg,Int.cast_neg,mul_neg,← neg_add,abs_neg]
        exact hj'
      have h3 := hex (-d) (-j) (-k) (by omega) h1 h2
      rw [Int.cast_neg,Int.cast_neg,Int.cast_neg,mul_neg,mul_neg,← neg_add,← neg_add,abs_neg] at h3
      exact (h3.not_ge hk').elim
    · exact hd0
    · exact ((hex d j k (by omega) ((abs_le.mp hd').2) hj').not_ge hk').elim
  subst d
  simp only [Int.cast_zero,mul_zero,add_zero] at hj'
  have hj0 := integer_zero hv hj'
  subst j
  simp only [Int.cast_zero,mul_zero,add_zero] at hk'
  have hk0 := integer_zero hu hk'
  subst k
  funext i
  fin_cases i <;> simp [hd,hj,hk]


end ThreeBox

open ThreeBox

/-- One-sided approximation to the affine graph in a translated box. -/
theorem box_rounding {U V E : ℝ} (hu : 2 < U) (hv : 2 < V) (he : 0 < E)
    (a l A : ℝ)
    (hex : ∀ d j k : ℤ, 1 ≤ d → (d:ℝ)*E ≤ 2 →
      |(j:ℝ) + l*d| *V ≤ 2 → 2 < |(k:ℝ) + a*j + A*d| *U)
    (S₀ w₀ Z₀ : ℝ) :
    ∃ S x z : ℤ, |(S:ℝ)-S₀| ≤ U ∧ |(x:ℝ)-a*S-w₀| ≤ V ∧
      2*E ≤ Z₀+A*(S-S₀)+l*(x-a*S-w₀)-z ∧
      Z₀+A*(S-S₀)+l*(x-a*S-w₀)-z ≤ 4*E := by
  have hu' : 0 < U := by linarith only [hu]
  have hv' : 0 < V := by linarith only [hv]
  let t : Vec := ![S₀/U,w₀/V,(Z₀-A*S₀-l*w₀-3*E)/E]
  obtain ⟨_,⟨S,x,z,rfl⟩,hi⟩ := translated_box (shear_finite hu' hv' he a l A)
    (shear_gap hu hv he a l A hex) t
  have h0 : |(S:ℝ)/U-S₀/U| ≤ 1 := hi 0
  have h1 : |((x:ℝ)-a*S)/V-w₀/V| ≤ 1 := hi 1
  have h2 : |((z:ℝ)-A*S-l*(x-a*S))/E-(Z₀-A*S₀-l*w₀-3*E)/E| ≤ 1 := hi 2
  rw [← sub_div,abs_div,abs_of_pos hu',div_le_iff₀ hu',one_mul] at h0
  rw [← sub_div,abs_div,abs_of_pos hv',div_le_iff₀ hv',one_mul] at h1
  rw [← sub_div,abs_div,abs_of_pos he,div_le_iff₀ he,one_mul,abs_le] at h2
  exact ⟨S,x,z,h0,h1,by linarith only [h2.2],by linarith only [h2.1]⟩

end CommonGeneratorThresholds
