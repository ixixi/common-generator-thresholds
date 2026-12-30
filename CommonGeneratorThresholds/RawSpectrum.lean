module

public import CommonGeneratorThresholds.RawTriangle

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem ZhouLaws.profile_copositive (Z : ZhouLaws) (P : RawPoint ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) : 2*quadPrice P.profile a ≤ (∑ i, a i)^2 := by
  have h := Z.copositive P a ha
  have e : ∑ i, ∑ j, a i * (1-2*P.profile {i,j}) * a j =
      (∑ i, a i)^2 - 2*quadPrice P.profile a := by
    rw [sq,Finset.sum_mul,quadPrice,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact sub_nonneg.mp (e ▸ h)

theorem ordered_price_twice [LinearOrder ι] (P : RawPoint ι) {W : ι → ι → ℝ}
    (hs : ∀ i j, W i j = W j i) :
    2*orderedPrice W P.profile = ∑ i, ∑ j, W i j * P.profile {i,j} := by
  let A i j := if i < j then W i j * P.profile {i,j} else 0
  change 2*(∑ i, ∑ j, A i j) = _
  rw [two_mul,show (∑ i, ∑ j, A i j)+(∑ i, ∑ j, A i j) =
    (∑ i, ∑ j, A i j)+(∑ i, ∑ j, A j i) by rw [Finset.sum_comm (f:=A)]]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [A,h,not_lt_of_ge h.le]
  · simp [A,P.profile_singleton]
  simp [A,h,not_lt_of_ge h.le,hs j i,Set.pair_comm j i]

theorem ZhouLaws.profile_cut (Z : ZhouLaws) [LinearOrder ι] (P : RawPoint ι)
    (W : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (t : ℝ) (ht : 0 ≤ t)
    (hc : ∀ U : Finset ι, U.Nonempty → Uᶜ.Nonempty → t ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j) :
    2*t ≤ ∑ i, ∑ j, W i j * P.profile {i,j} := by
  let V i j := if i=j then 0 else W i j
  have hn (i j) : 0 ≤ V i j := by unfold V; split; exact le_rfl; exact hw _ _
  have hv (i j) : V i j = V j i := by
    by_cases h : i=j
    · subst j; rfl
    simp [V,h,Ne.symm h,hs i j]
  have hd (i) : V i i = 0 := by simp [V]
  have ha (U : Finset ι) (hu : U.Nonempty) (hv : Uᶜ.Nonempty) :
      t ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, V i j := by
    refine (hc U hu hv).trans_eq (Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl fun j hj => ?_)
    exact (ite_eq_right (show i≠j from fun h => (Finset.mem_compl.mp hj) (h ▸ hi))).symm
  rw [← ordered_price_twice P hs]
  have he : orderedPrice V P.profile = orderedPrice W P.profile := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [V,h,h.ne]
    simp [h]
  rw [← he]
  let := P.vertices
  obtain ⟨d,hm,htd⟩ := (Z.graph V hn hv hd t ht).mp ha
  exact mul_le_mul_of_nonneg_left (htd.trans (hm.2 ⟨P,rfl⟩)) (by norm_num)

/-- Assemble the price interface from the general cited laws. -/
def zhou_spectral (Z : ZhouLaws) : SpectralInput where
  points := rawProfiles
  psi := rawTriangle
  bounds := by
    intro ι _ p hp
    rw [raw_profiles_eq] at hp
    obtain ⟨P,rfl⟩ := hp
    exact P.profile_bounds
  one := by
    intro ι _ p hp
    rw [raw_profiles_eq] at hp
    obtain ⟨P,rfl⟩ := hp
    exact P.profile_full
  singleton := by
    intro ι _ p hp
    rw [raw_profiles_eq] at hp
    obtain ⟨P,rfl⟩ := hp
    exact P.profile_singleton
  dual := fun _ hw => Z.dual_bits hw
  subset := by
    intro ι κ _ _ _ p hp e
    rw [raw_profiles_eq] at hp ⊢
    obtain ⟨P,rfl⟩ := hp
    obtain ⟨Q,hQ⟩ := Z.subset_profile P e
    exact ⟨Q.profile,⟨Q,rfl⟩,hQ⟩
  group := by
    intro ι κ _ _ q hq g hg
    rw [raw_profiles_eq] at hq ⊢
    obtain ⟨P,rfl⟩ := hq
    obtain ⟨Q,hQ⟩ := Z.group_profile P g hg
    exact ⟨Q,funext hQ⟩
  copositive := by
    intro ι _ p hp
    rw [raw_profiles_eq] at hp
    obtain ⟨P,rfl⟩ := hp
    exact Z.profile_copositive P
  cut := by
    intro ι _ d _ p hp W hw hs t ht hc
    rw [raw_profiles_eq] at hp
    obtain ⟨P,rfl⟩ := hp
    let lo : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    have e : d = lo.toDecidableEq := Subsingleton.elim _ _
    subst d
    exact Z.profile_cut P W hw hs t ht hc
  triangle := fun a b c _ _ _ => Z.triangle_max a b c
  rotate := fun a b c _ _ _ => Z.triangle_cycle a b c
  triangle_value := fun _ _ _ hc ha hb => Z.triangle_value hc ha hb

end CommonGeneratorThresholds
