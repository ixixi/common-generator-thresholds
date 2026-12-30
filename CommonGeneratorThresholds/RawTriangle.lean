module

public import CommonGeneratorThresholds.ZhouLaws

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open scoped Classical

theorem ZhouLaws.profile_compact (Z : ZhouLaws) (ι : Type) [Fintype ι] [Nontrivial ι] :
    IsCompact (rawProfiles ι) := by
  let F (P : RawPoint ι) (S : Set ι) := P.eval (sharedBit S)
  let G (x : Set ι → ℝ) (S : Set ι) := if S.Nonempty then Real.logb 2 (x S) else 0
  have h : IsCompact (Set.range F) :=
    Z.compact (I:=fun _ : ι => Bool) (fun S : Set ι => sharedBit S)
  have hg : ContinuousOn G (Set.range F) := by
    apply continuousOn_pi.mpr
    intro S
    by_cases hS : S.Nonempty
    · simp only [G,ite_eq_left hS]
      apply (continuous_apply S).continuousOn.logb
      rintro _ ⟨P,rfl⟩
      exact (P.bit_pos hS).ne'
    simp only [G,ite_eq_right hS]
    exact continuousOn_const
  rw [raw_profiles_eq,show Set.range (RawPoint.profile (ι:=ι)) = G '' Set.range F by
    rw [← Set.range_comp]; rfl]
  exact h.image_of_continuousOn hg

theorem ZhouLaws.profile_max (Z : ZhouLaws) {ι : Type} [Fintype ι] [Nontrivial ι]
    (f : Profile ι → ℝ) (hf : Continuous f) :
    IsGreatest (f '' rawProfiles ι) (sSup (f '' rawProfiles ι)) := by
  apply ((Z.profile_compact ι).image hf).isGreatest_sSup
  rw [raw_profiles_eq]
  obtain ⟨P⟩ := Z.point_exists ι
  exact ⟨_,P.profile,⟨P,rfl⟩,rfl⟩

theorem ZhouLaws.triangle_max (Z : ZhouLaws) (a b c : ℝ) :
    IsGreatest ((fun p => pairCost p none (some false) (some true) a b c) ''
      rawProfiles (Option Bool)) (rawTriangle a b c) := by
  have h := Z.profile_max (ι:=Option Bool)
    (fun p => pairCost p none (some false) (some true) a b c) (by unfold pairCost; fun_prop)
  rw [raw_profiles_eq,← Set.range_comp] at h ⊢
  exact h

def cycleThree : Option Bool → Option Bool
  | none => some true
  | some false => none
  | some true => some false

theorem ZhouLaws.triangle_cycle_le (Z : ZhouLaws) (a b c : ℝ) :
    rawTriangle a b c ≤ rawTriangle b c a := by
  have h := (Z.triangle_max a b c).1
  rw [raw_profiles_eq] at h
  obtain ⟨_,⟨P,rfl⟩,hp⟩ := h
  obtain ⟨Q,hq⟩ := Z.group_profile P cycleThree (by
    rintro (_|(_|_))
    · exact ⟨some false,rfl⟩
    · exact ⟨some true,rfl⟩
    exact ⟨none,rfl⟩)
  have hu := (Z.triangle_max b c a).2
  rw [raw_profiles_eq] at hu
  refine le_trans (le_of_eq ?_) (hu ⟨Q.profile,⟨Q,rfl⟩,rfl⟩)
  rw [← hp]
  simp only [pairCost,hq,Set.image_insert_eq,Set.image_singleton,cycleThree,
    Set.pair_comm (some true) none,Set.pair_comm (some true) (some false)]
  ring

theorem ZhouLaws.triangle_cycle (Z : ZhouLaws) (a b c : ℝ) :
    rawTriangle a b c = rawTriangle b c a :=
  le_antisymm (Z.triangle_cycle_le a b c)
    ((Z.triangle_cycle_le b c a).trans (Z.triangle_cycle_le c a b))

theorem ZhouLaws.triangle_swap_le (Z : ZhouLaws) (a b c : ℝ) :
    rawTriangle a b c ≤ rawTriangle b a c := by
  have h := (Z.triangle_max a b c).1
  rw [raw_profiles_eq] at h
  obtain ⟨_,⟨P,rfl⟩,hp⟩ := h
  obtain ⟨Q,hq⟩ := Z.group_profile P (Option.map Bool.not) (by
    rintro (_|(_|_))
    · exact ⟨none,rfl⟩
    · exact ⟨some true,rfl⟩
    exact ⟨some false,rfl⟩)
  have hu := (Z.triangle_max b a c).2
  rw [raw_profiles_eq] at hu
  refine le_trans (le_of_eq ?_) (hu ⟨Q.profile,⟨Q,rfl⟩,rfl⟩)
  rw [← hp]
  simp [pairCost,hq,Set.pair_comm (some true) (some false)]
  ring

theorem ZhouLaws.triangle_value (Z : ZhouLaws) {a b c : ℝ} (hc : 0 ≤ c)
    (ha : c ≤ a) (hb : c ≤ b) :
    rawTriangle a b c = a + b + (max ((a+b)*c-a*b) 0)^2 / (4*a*b*c) := by
  have h {x y : ℝ} (h₁ : c ≤ y) (h₂ : y ≤ x) :
      rawTriangle x y c = x+y+(max ((x+y)*c-x*y) 0)^2/(4*x*y*c) := by
    rw [Z.ordered hc h₁ h₂]
    split
    · rename_i h; simp [h]
    rfl
  rcases le_total b a with h₁|h₁
  · exact h hb h₁
  rw [le_antisymm (Z.triangle_swap_le a b c) (Z.triangle_swap_le b a c),h ha h₁,
    add_comm b a,mul_comm b a,show 4*b*a*c=4*a*b*c by ring]

end CommonGeneratorThresholds
