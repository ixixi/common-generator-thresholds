module

public import CommonGeneratorThresholds.FourBound

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open scoped Classical

variable {ι : Type} [Fintype ι] {i j k : ι} {a b c x y z : ℝ}

/-- Merge the center with i, or merge j with k. Both objectives are attained. -/
theorem four_group (Z : SpectralInput) (hd : Triple i j k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Z.psi (x+b) (y+c) z ∈ (fun p => fourPrice p i j k a b c x y z) '' Z.points (Option ι) ∧
    Z.psi (b+c) a (x+y) ∈ (fun p => fourPrice p i j k a b c x y z) '' Z.points (Option ι) := by
  constructor
  · obtain ⟨q,hq,he⟩ := (Z.triangle (x+b) (y+c) z (by positivity) (by positivity) hz).1
    let g (v : Option ι) := v.elim none (triMap i j)
    have hg : Function.Surjective g := by
      intro u
      obtain ⟨v,hv⟩ := tri_map_surjective hd u
      exact ⟨some v,hv⟩
    refine ⟨_,Z.group hq g hg,Eq.trans ?_ he⟩
    simp [fourPrice,g,triMap,hd.ij.symm,hd.ik.symm,hd.jk.symm,Z.singleton hq,pairCost]
    ring
  obtain ⟨q,hq,he⟩ := (Z.triangle (b+c) a (x+y) (by positivity) ha (by positivity)).1
  let g (v : Option ι) := v.elim none (fun u => some (decide (u=i)))
  have hg : Function.Surjective g := by
    rintro (_|(_|_))
    · exact ⟨none,rfl⟩
    · exact ⟨some j,by simp [g,hd.ij.symm]⟩
    exact ⟨some i,by simp [g]⟩
  refine ⟨_,Z.group hq g hg,Eq.trans ?_ he⟩
  simp [fourPrice,g,hd.ij.symm,hd.ik.symm,Z.singleton hq,pairCost,
    Set.pair_comm (some true) (some false)]
  ring

/-- No edges outside the four distinguished vertices are charged. -/
theorem four_maximum (Z : SpectralInput) (hd : Triple i j k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    IsGreatest ((fun p => fourPrice p i j k a b c x y z) '' Z.points (Option ι))
      (max (max (Z.psi (x+b) (y+c) z) (Z.psi (b+c) a (x+y)))
        (max (max (Z.psi (x+a) (z+c) y) (Z.psi (a+c) b (x+z)))
          (max (Z.psi (y+a) (z+b) x) (Z.psi (a+b) c (y+z))))) := by
  let S := (fun p => fourPrice p i j k a b c x y z) '' Z.points (Option ι)
  have mem {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) : max u v ∈ S := by
    rcases le_total u v with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  constructor
  · obtain ⟨h₁,h₆⟩ := four_group Z hd ha hb hc hx hy hz
    obtain ⟨h₂,h₅⟩ := four_group Z (show Triple j i k from ⟨hd.ij.symm,hd.jk,hd.ik⟩)
      hb ha hc hx hz hy
    obtain ⟨h₃,h₄⟩ := four_group Z (show Triple k i j from ⟨hd.ik.symm,hd.jk.symm,hd.ij⟩)
      hc ha hb hy hz hx
    have hu : (fun p => fourPrice p j i k b a c x z y) =
        fun p => fourPrice p i j k a b c x y z :=
      funext fun p => (four_swap_first p i j k a b c x y z).symm
    have hv : (fun p => fourPrice p k i j c a b y z x) =
        fun p => fourPrice p i j k a b c x y z := by
      funext p
      rw [four_swap_first p k i j,four_swap_last p i k j]
    rw [hu] at h₂ h₅
    rw [hv] at h₃ h₄
    exact mem (mem h₁ h₆) (mem (mem h₂ h₅) (mem h₃ h₄))
  rintro _ ⟨p,hp,rfl⟩
  apply four_bound hd hp ha hb hc hx hy hz
  all_goals solve
    | exact le_max_of_le_left (le_max_left _ _)
    | exact le_max_of_le_left (le_max_right _ _)
    | exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
    | exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    | exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    | exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

end CommonGeneratorThresholds
