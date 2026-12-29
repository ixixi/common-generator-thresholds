module

public import CommonGeneratorThresholds.Copositive

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {I : ι → Type} [∀ i, Fintype (I i)] {i j : ι} {m R : ℕ}

def leaves (I : ι → Type) [∀ i, Fintype (I i)] : Set ι :=
  {i | 1 < Fintype.card (I i)}

def mass (I : ι → Type) [∀ i, Fintype (I i)] (i : ι) : ℝ :=
  ((Fintype.card (I i) - 1 : ℕ) : ℝ)

structure Lightest (I : ι → Type) [∀ i, Fintype (I i)] (i : ι) (m R : ℕ) : Prop where
  active : i ∈ leaves I
  weight : mass I i = m
  lower : ∀ j ∈ leaves I, (m:ℝ) ≤ mass I j
  sum : ∑ j, mass I j = (m:ℝ) + R

omit [Fintype ι] [DecidableEq ι] in
theorem mass_zero (h : i ∉ leaves I) : mass I i = 0 := by
  simp [mass,Nat.sub_eq_zero_of_le (not_lt.mp h)]

omit [Fintype ι] [DecidableEq ι] in
theorem mass_pos (h : i ∈ leaves I) : 0 < mass I i := by
  unfold mass
  exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)

omit [DecidableEq ι] in
theorem lightest_exists (h : (leaves I).Nonempty) :
    ∃ i m R, Lightest I i m R := by
  let v (i) := Fintype.card (I i) - 1
  let U := (leaves I).toFinset
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image U v ⟨j,by simpa [U]⟩
  refine ⟨i,v i,(∑ j, v j) - v i,by simpa [U] using hi,rfl,?_,?_⟩
  · intro k hk
    exact Nat.cast_le.mpr (hm k (by simpa [U]))
  have hv := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change ∑ j, (v j : ℝ) = _
  rw [← Nat.cast_sum,← Nat.cast_add,Nat.add_sub_of_le hv]

omit [Fintype ι] [DecidableEq ι] in
theorem leaves_other (hb : (leaves I).Nontrivial) (i : ι) : ∃ j ∈ leaves I, j ≠ i := by
  obtain ⟨x,hx,y,hy,h⟩ := hb
  by_cases he : x = i
  · exact ⟨y,hy,he ▸ h.symm⟩
  exact ⟨x,hx,he⟩
theorem light_spokes (h : Lightest I i m R) (hb : (leaves I).Nontrivial) :
    Spokes (leaves I) (mass I) m R := by
  have hp := mass_pos h.active
  rw [h.weight] at hp
  refine ⟨hb,hp,?_,h.lower,fun _ => mass_zero,h.sum⟩
  obtain ⟨j,hj,hji⟩ := leaves_other hb i
  have hl := Finset.sum_le_univ_sum_of_nonneg (s := {i,j}) (f := mass I)
    (by intro k; unfold mass; positivity)
  rw [Finset.sum_pair hji.symm,h.sum,h.weight] at hl
  linarith [h.lower j hj]

/-- The singleton cut at a lightest active leaf attains the minimum. -/
theorem lightest_cut (h : Lightest I i m R) (hb : (leaves I).Nontrivial) :
    let U : Finset (leaves I) := {⟨i,h.active⟩}
    let W (V : Finset (leaves I)) := ∑ a ∈ V, ∑ b ∈ Vᶜ, mass I a.val * mass I b.val
    U.Nonempty ∧ Uᶜ.Nonempty ∧ W U = (m : ℝ)*R ∧
      ∀ V, V.Nonempty → Vᶜ.Nonempty → W U ≤ W V := by
  intro U W
  let v (j : leaves I) := mass I j.val
  have S := light_spokes h hb
  have ht : ∑ j, v j = (m : ℝ) + R := (active_sum _ S.off).trans S.total
  have hU : ∑ j ∈ U, v j = (m : ℝ) := by simp [U,v,h.weight]
  have hV : ∑ j ∈ Uᶜ, v j = (R : ℝ) := by
    have he := (Finset.sum_add_sum_compl U v).trans ht
    rw [hU] at he
    exact add_left_cancel he
  have he : W U = (m : ℝ)*R := by
    change ∑ a ∈ U, ∑ b ∈ Uᶜ, v a * v b = _
    simp_rw [← Finset.mul_sum,← Finset.sum_mul,hU,hV]
  obtain ⟨j,hj,hji⟩ := leaves_other hb i
  refine ⟨Finset.singleton_nonempty _,⟨⟨j,hj⟩,?_⟩,he,?_⟩
  · exact Finset.mem_compl.mpr (fun e => hji (congrArg Subtype.val (Finset.mem_singleton.mp e)))
  rw [he]
  exact product_cut_lower S.pos (fun x => S.min x x.property) ht

theorem price_of_star (Z : SpectralInput) [Nonempty ι]
    {w : J → ι → Prop} (hw : Allowed I w) :
    IsGreatest ((fun p => edgePrice (onLeaves p) w + starPrice p (mass I)) ''
      Z.points (Option ι)) (tau (starEdges (StarCount I) w)) := by
  have h := spectral_tau Z (star_shared (StarCount I) hw.1)
  simp only [star_price,StarCount,Fintype.card_fin] at h
  exact h

variable [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] {s : ℝ}

theorem phi_witness (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (hs : 0 ≤ s) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (w : J → ι → Prop),
    Allowed I w ∧ tau w ≤ s ∧ Phi I hs = tau (starEdges (StarCount I) w) := by
  obtain ⟨z,M,hg,ht⟩ := (phi_spec I hs).1
  obtain ⟨ha,he,hp,_⟩ := graph_of_group hg
  exact ⟨_,inferInstance,inferInstance,_,ha,he,ht.trans hp⟩

theorem star_le_phi (hs : 0 ≤ s) {w : J → ι → Prop} (hw : Allowed I w) (ht : tau w ≤ s) :
    tau (starEdges (StarCount I) w) ≤ Phi I hs := by
  let z := fun i => Classical.arbitrary (I i)
  obtain ⟨M,hg,hp,_⟩ := graph_realized z hw ht
  exact hp.ge.trans ((phi_spec I hs).2 z M hg)

end CommonGeneratorThresholds
