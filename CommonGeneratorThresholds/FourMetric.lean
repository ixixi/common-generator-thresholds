module

public import CommonGeneratorThresholds.UnitStar

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open scoped Classical

variable {ι : Type} [Fintype ι] {Z : SpectralInput} {r : Profile ι} {i j k : ι}

/-- The two unit edges of a path meet every nontrivial cut. -/
theorem path_price {p : Profile (Option Bool)} (hp : p ∈ Z.points (Option Bool)) :
    1 ≤ p {none,some false} + p {none,some true} := by
  let W (u v : Option Bool) : ℝ := if u = none ∨ v = none then 1 else 0
  have hn (u v) : 0 ≤ W u v := by unfold W; split <;> norm_num
  have hs (u v) : W u v = W v u := by simp [W,or_comm]
  have single (U V : Finset (Option Bool)) (u v) (hu : u ∈ U) (hv : v ∈ V) :
      W u v ≤ ∑ i ∈ U, ∑ j ∈ V, W i j :=
    (Finset.single_le_sum (f := W u) (fun j _ => hn _ j) hv).trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ V, W i j)
        (fun i _ => Finset.sum_nonneg (fun j _ => hn i j)) hu)
  have h := Z.cut hp W hn hs 1 (by norm_num) (by
    rintro U ⟨u,hu⟩ ⟨v,hv⟩
    by_cases hm : none ∈ U
    · simpa [W] using single _ _ none v hm hv
    simpa [W] using single _ _ u none hu (Finset.mem_compl.mpr hm))
  simp only [Fintype.sum_option,Fintype.sum_bool,W,Set.insert_eq_of_mem (Set.mem_singleton _),
    Z.singleton hp,Set.pair_comm (some true) none,Set.pair_comm (some false) none] at h
  norm_num at h
  linarith

/-- The restriction may have zero scale. -/
theorem pair_triangle (hr : r ∈ Z.points ι) (h : Triple i j k) :
    r {j,k} ≤ r {i,j} + r {i,k} := by
  let e := triEmb h
  obtain ⟨p,hp,he⟩ := Z.subset hr e
  have h₁ := he {none,some false}
  have h₂ := he {none,some true}
  have h₃ := he {some false,some true}
  simp only [Set.image_insert_eq,Set.image_singleton] at h₁ h₂ h₃
  change r {e (some false),e (some true)} ≤ r {e none,e (some false)} + r {e none,e (some true)}
  rw [h₁,h₂,h₃,← mul_add]
  exact mul_le_mul_of_nonneg_left ((Z.bounds hp _).2.trans (path_price hp)) (Z.bounds hr _).1

/-- The unit triangle gives the factor two used to redistribute a triple edge. -/
theorem triangle_cut_price {p : Profile (Option ι)} (hp : p ∈ Z.points (Option ι))
    (h : Triple i j k) :
    2 * onLeaves p {i,j,k} ≤
      onLeaves p {i,j} + onLeaves p {i,k} + onLeaves p {j,k} := by
  have H : Spokes {i,j,k} (mark {i,j,k}) 1 2 := by
    refine ⟨⟨i,by simp,j,by simp,h.ij⟩,by norm_num,by norm_num,?_,?_,?_⟩
    · intro u hu; simp [mark,hu]
    · intro u hu; simp [mark,hu]
    rw [mark_total h rfl]; norm_num
  have hc := active_cut H hp
  rw [mark_quad h rfl hp,pairCost] at hc
  linarith

/-- The three pair sums of weights are cut lower bounds for the exponent. -/
theorem triangle_degrees (Z : SpectralInput) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : a+b ≤ Z.psi a b c ∧ a+c ≤ Z.psi a b c ∧ b+c ≤ Z.psi a b c := by
  have main {u v w : ℝ} (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) :
      u+v ≤ Z.psi u v w := by
    rw [Z.triangle_value _ _ _ hw hu hv]
    exact le_add_of_nonneg_right (gain_nonneg (hw.trans hu) (hw.trans hv) hw)
  have h₁ := Z.rotate a b c ha hb hc
  have h₂ := Z.rotate b c a hb hc ha
  rcases le_total c b with hcb|hbc
  · rcases le_total c a with hca|hac
    · have hm := main hc hca hcb
      exact ⟨hm,by linarith,by linarith⟩
    have hm := main ha (hac.trans hcb) hac
    exact ⟨by linarith,by linarith,by linarith⟩
  rcases le_total b a with hba|hab
  · have hm := main hb hbc hba
    exact ⟨by linarith,by linarith,by linarith⟩
  have hm := main ha hab (hab.trans hbc)
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Together with cyclic invariance this gives all six permutations. -/
theorem triangle_flip (Z : SpectralInput) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : Z.psi a b c = Z.psi b a c := by
  have swap {u v w : ℝ} (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) :
      Z.psi u v w = Z.psi v u w := by
    rw [Z.triangle_value _ _ _ hw hu hv,Z.triangle_value _ _ _ hw hv hu,
      add_comm u v,mul_comm u v,show 4*u*v*w = 4*v*u*w by ring]
  rcases le_total c b with hcb|hbc
  · rcases le_total c a with hca|hac
    · exact swap hc hca hcb
    rw [Z.rotate a b c ha hb hc,← Z.rotate c b a hc hb ha]
    exact swap ha (hac.trans hcb) hac
  rcases le_total b a with hba|hab
  · rw [← Z.rotate c a b hc ha hb,Z.rotate b a c hb ha hc]
    exact swap hb hbc hba
  rw [Z.rotate a b c ha hb hc,← Z.rotate c b a hc hb ha]
  exact swap ha hab (hab.trans hbc)

end CommonGeneratorThresholds
