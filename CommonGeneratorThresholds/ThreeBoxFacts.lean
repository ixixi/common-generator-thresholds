module

public import CommonGeneratorThresholds.ThreeBoxRounding

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

namespace ThreeBox

theorem Shortest.primitive {L : AddSubgroup Vec} {a x : Vec} (h : Shortest L a)
    (hx : x ∈ L) (k : ℤ) (hk : k • x = a) : |k| = 1 := by
  have hx0 : x ≠ 0 := by
    intro he
    apply h.2.1
    rw [← hk,he,smul_zero]
  have hk0 : k ≠ 0 := by
    intro he
    apply h.2.1
    rw [← hk,he,zero_smul]
  have hs := h.2.2 _ hx hx0
  rw [← hk,← Int.cast_smul_eq_zsmul ℝ,sqLen_smul] at hs
  have hi : |(k:ℝ)| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
    apply le_of_mul_le_mul_right _ (sqLen_pos hx0)
    rwa [one_mul]
  have huz : |k| ≤ 1 := by exact_mod_cast hi
  have := abs_pos.mpr hk0
  omega

def CubeGap (L : AddSubgroup Vec) : Prop :=
  ∀ v : Vec, (∀ x ∈ L, ∃ k : ℤ, dot v x = k) → (∀ i : Fin 3, |v i| ≤ 2) → v = 0

theorem CubeGap.dual {L : AddSubgroup Vec} (h : CubeGap L) : DualGap L := by
  intro v hv hq
  exact h v hv (vec_bound (by linarith only [hq]) (by norm_num))

theorem translated_cube {L : AddSubgroup Vec} (hL : FiniteBalls L) (h : CubeGap L) (x : Vec) :
    ∃ y ∈ L, ∀ i : Fin 3, |y i - x i| ≤ 1 := translated_box hL h.dual x

variable {U V E : ℝ}

theorem shear_dual_iff (hu : 0 < U) (hv : 0 < V) (he : 0 < E) (a l A : ℝ) (v : Vec) :
    (∀ x ∈ shear U V E a l A, ∃ k : ℤ, dot v x = k) ↔
    ∃ d j k : ℤ, v 2 = (d:ℝ)*E ∧ v 1 = ((j:ℝ)+l*d)*V ∧
      v 0 = ((k:ℝ)+a*j+A*d)*U := by
  refine ⟨dual_coordinates hu hv he a l A v, ?_⟩
  rintro ⟨d,j,k,h2,h1,h0⟩ _ ⟨S,x,z,rfl⟩
  refine ⟨k*S+j*x+d*z,?_⟩
  simp [dot,skew,h0,h1,h2]
  field_simp
  ring

theorem dual_box_iff (hu : 2 < U) (hv : 2 < V) (he : 0 < E) (a l A : ℝ) :
    CubeGap (shear U V E a l A) ↔
    ∀ d j k : ℤ, 1 ≤ d → (d:ℝ)*E ≤ 2 →
      |(j:ℝ)+l*d| * V ≤ 2 → 2 < |(k:ℝ)+a*j+A*d| * U := by
  have hu' : 0 < U := by linarith only [hu]
  have hv' : 0 < V := by linarith only [hv]
  constructor
  · intro h d j k hd hd' hj
    by_contra! hk
    let v : Vec := ![((k:ℝ)+a*j+A*d)*U, ((j:ℝ)+l*d)*V,(d:ℝ)*E]
    have hmem := (shear_dual_iff hu' hv' he a l A v).mpr ⟨d,j,k,rfl,rfl,rfl⟩
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hz := h v hmem (by
      intro i
      fin_cases i
      · change |((k:ℝ)+a*j+A*d)*U| ≤ 2
        rwa [abs_mul,abs_of_pos hu']
      · change |((j:ℝ)+l*d)*V| ≤ 2
        rwa [abs_mul,abs_of_pos hv']
      · change |(d:ℝ)*E| ≤ 2
        rwa [abs_of_pos (mul_pos hd0 he)])
    exact (mul_pos hd0 he).ne' (congrFun hz 2)
  intro hex v h hs
  obtain ⟨d,j,k,hd,hj,hk⟩ := dual_coordinates hu' hv' he a l A v h
  have hd' := hs 2
  have hj' := hs 1
  have hk' := hs 0
  rw [hd] at hd'
  rw [hj,abs_mul,abs_of_pos hv'] at hj'
  rw [hk,abs_mul,abs_of_pos hu'] at hk'
  have hd0 : d = 0 := by
    rcases lt_trichotomy d 0 with hd0|hd0|hd0
    · have h1 : ((-d:ℤ):ℝ)*E ≤ 2 := by
        rw [Int.cast_neg]
        linarith only [(abs_le.mp hd').1]
      have h2 : |((-j:ℤ):ℝ)+l*(-d:ℤ)| * V ≤ 2 := by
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
end CommonGeneratorThresholds
