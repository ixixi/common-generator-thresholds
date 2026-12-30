module

public import CommonGeneratorThresholds.Phase

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

/-- The active leaves in order of increasing spoke multiplicity are i, k, j. -/
structure ThreeMass {ι : Type} [Fintype ι] (I : ι → Type) [∀ i, Fintype (I i)]
    (m p q : ℕ) : Prop where
  order : q ≤ p
  data : ∃ i j k, Lightest I i m (p+q) ∧ Triple i j k ∧
    leaves I = {i,j,k} ∧ mass I j = p ∧ mass I k = q

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)]
    {m p q : ℕ} {Z : SpectralInput}

theorem three_mass_exists (hb : (leaves I).ncard = 3) : ∃ m p q, ThreeMass I m p q := by
  obtain ⟨i,m,R,h⟩ := lightest_exists (I:=I)
    ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hc : 1 < (leaves I \ {i}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem h.active]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Set.one_lt_ncard_iff_nontrivial.mp hc
  have hd : Triple i j k := ⟨Ne.symm hj.2,Ne.symm hk.2,hjk⟩
  have he : leaves I = {i,j,k} := by
    symm
    apply Set.eq_of_subset_of_ncard_le
    · exact Set.insert_subset h.active (Set.insert_subset hj.1 (Set.singleton_subset_iff.mpr hk.1))
    · rw [hb,Set.ncard_eq_three.mpr ⟨i,j,k,hd.ij,hd.ik,hd.jk,rfl⟩]
    · exact Set.toFinite _
  let p := Fintype.card (I j) - 1
  let q := Fintype.card (I k) - 1
  have hsum : (∑ t, mass I t) = ∑ t ∈ ({i,j,k} : Finset ι), mass I t := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    exact mass_zero (by simpa [he] using hv)
  rw [Finset.sum_insert (by simp [hd.ij,hd.ik]),Finset.sum_pair hd.jk,h.sum,h.weight] at hsum
  have hR : R = p+q := by
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_add]
    exact add_left_cancel hsum
  rcases le_total q p with hq|hp
  · exact ⟨m,p,q,hq,i,j,k,hR ▸ h,hd,he,rfl,rfl⟩
  exact ⟨m,q,p,hp,i,k,j,(hR.trans (Nat.add_comm p q)) ▸ h,
    ⟨hd.ik,hd.ij,hd.jk.symm⟩,by rw [he,Set.pair_comm j k],rfl,rfl⟩

omit [DecidableEq ι] in
theorem ThreeMass.positive (h : ThreeMass I m p q) :
    0 < m ∧ m ≤ q ∧ 0 < q ∧ 2*m ≤ p+q := by
  obtain ⟨i,j,k,hi,_,he,_,hk⟩ := h.data
  have h1 := mass_pos hi.active
  have h2 := hi.lower k (by simp [he])
  rw [hi.weight] at h1
  rw [hk] at h2
  have := h.order
  have hm := Nat.cast_pos.mp h1
  have hq := Nat.cast_le.mp h2
  omega

omit [DecidableEq ι] in
theorem ThreeMass.nontrivial (h : ThreeMass I m p q) :
    (leaves I).Nontrivial := by
  obtain ⟨i,j,k,hi,hd,he,_⟩ := h.data
  exact ⟨i,hi.active,j,by simp [he],hd.ij⟩

theorem assigned_first (Z : SpectralInput) {i j k : ι} (h : Lightest I i m (p+q))
    (hd : Triple i j k) (he : leaves I = {i,j,k}) (x y z f : ℕ) :
    envelope m ((p:ℝ)+q) ((x:ℝ)+y+f) ≤
      tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) := by
  have : Nonempty ι := ⟨i⟩
  have hw := triple_graph_allowed hd h.active (by simp [he]) (by simp [he]) x y z f
  have H := light_spokes h ⟨i,h.active,j,by simp [he],hd.ij⟩
  let g := fun t : Option ι => t.map (fun a => decide (a ≠ i))
  have hi : g (some i) = some false := by simp [g]
  have hj (t : ι) (ht : t ≠ i) : g (some t) = some true := by simp [g,ht]
  have hg : Function.Surjective g := by
    rintro (_|(_|_))
    · exact ⟨none,rfl⟩
    · exact ⟨some i,hi⟩
    exact ⟨some j,hj j hd.ij.symm⟩
  rw [← Nat.cast_add, ← envelope_triangle Z.psi Z.rotate Z.triangle_value H.pos H.le
    (show (0:ℝ) ≤ (x:ℝ)+y+f by positivity)]
  obtain ⟨r,hr,hv⟩ := (Z.triangle m (p+q:ℕ) ((x:ℝ)+y+f)
    (by positivity) (by positivity) (by positivity)).1
  have hu := (price_of_star Z hw).2 ⟨_,Z.group hr _ hg,rfl⟩
  dsimp only at hv hu
  rw [triple_graph_price,split_star h g rfl hi hj] at hu
  rw [← hv]
  refine le_trans (le_of_eq ?_) hu
  have hj' := hj j hd.ij.symm
  have hk' := hj k hd.ik.symm
  simp only [tripleCost,onLeaves,pairCost,Set.image_insert_eq,Set.image_singleton,hi,hj',hk',
    Set.insert_eq_of_mem (Set.mem_singleton _),Z.singleton hr]
  ring

theorem assigned_second (Z : SpectralInput) {i j k : ι} (h : Lightest I i m (p+q))
    (hd : Triple i j k) (he : leaves I = {i,j,k}) (ha : mass I j = p)
    {x y z : ℕ} (hx : z ≤ x) (hy : z ≤ y) (f : ℕ) :
    (x:ℝ)+y+f+((p:ℝ)+q)+gain ((x:ℝ)+p) ((y:ℝ)+q) z ≤
      tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) := by
  have hu := grouped_graph_lower Z h hd (by simp [he]) (by simp [he]) x y z f
  rw [ha,Nat.cast_add,add_sub_cancel_left,
    Z.triangle_value _ _ _ (by positivity) (by exact_mod_cast (show z ≤ x+p by omega)) (by exact_mod_cast (show z ≤ y+q by omega))] at hu
  unfold gain
  linarith only [hu]

end CommonGeneratorThresholds
