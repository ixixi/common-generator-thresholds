module

public import CommonGeneratorThresholds.Lightest
public import CommonGeneratorThresholds.KruskalArithmetic

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {I : ι → Type} [∀ i, Fintype (I i)] {i j : ι} {m R : ℕ}
  {p : Profile (Option ι)} {Z : SpectralInput} {s : ℝ}

omit [DecidableEq ι] in
theorem spoke_envelope {a : ι → ℝ} {B : Set ι} {b c : ℝ}
    (H : Spokes B a b c) (hp : p ∈ Z.points (Option ι)) (hs : 0 ≤ s) :
    starPrice p a + s * onLeaves p B ≤ envelope b c s :=
  envelope_upper H.pos H.le hs (Z.bounds hp _).1 (Z.bounds hp _).2 (star_cut_bound H hp)

theorem active_budget [Nontrivial ι] (hp : p ∈ Z.points (Option ι))
    (hb : (leaves I).Nontrivial) {w : J → ι → Prop} (hw : Allowed I w) (ht : tau w ≤ s) :
    edgePrice (onLeaves p) w ≤ s * onLeaves p (leaves I) := by
  obtain ⟨q,hq,he⟩ := active_prices Z hp hb
  have hl := ((spectral_tau Z hw.1).2 ⟨q,hq,rfl⟩).trans ht
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (Z.bounds hp _).1)
  unfold edgePrice
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => he (w j) (fun k hk => hw.2 j k hk)

omit [DecidableEq ι] in
theorem split_star {q : Profile (Option Bool)} (h : Lightest I i m R)
    (f : Option ι → Option Bool) (hn : f none = none) (hi : f (some i) = some false)
    (hj : ∀ j, j ≠ i → f (some j) = some true) :
    starPrice (fun S => q (f '' S)) (mass I) =
      (m:ℝ)*q {none,some false} + R*q {none,some true} := by
  let v (j) := mass I j * q {none,some true}
  have hv : ∑ j, v j = ((m:ℝ)+R)*q {none,some true} := by
    rw [← h.sum,Finset.sum_mul]
  have he : starPrice (fun S => q (f '' S)) (mass I) - ∑ j, v j =
      (m:ℝ)*q {none,some false} - m*q {none,some true} := by
    unfold starPrice
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [v,h.weight,hi,hn]
    · intro j _ hji
      simp [v,hj j hji,hn]
    simp
  rw [hv] at he
  linarith

variable [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

theorem phi_envelope_upper (Z : SpectralInput) (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (hs : 0 ≤ s) :
    Phi I hs ≤ envelope m R s := by
  have ⟨x,_,y,_,hxy⟩ := hb
  have : Nontrivial ι := ⟨x,y,hxy⟩
  obtain ⟨J,d,e,w,hw,ht,he⟩ := phi_witness I hs
  obtain ⟨p,hp,hv⟩ := (price_of_star Z hw).1
  dsimp only at hv
  rw [he,← hv,add_comm]
  exact (add_le_add le_rfl (active_budget hp hb hw ht)).trans
    (spoke_envelope (light_spokes h hb) hp hs)


omit [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem weighted_shared (Z : SpectralInput) (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (hs : 0 ≤ s) :
    IsGreatest ((fun p => starPrice p (mass I) + s * onLeaves p (leaves I)) ''
      Z.points (Option ι)) (envelope m R s) := by
  have H := light_spokes h hb
  refine ⟨?_,?_⟩
  case refine_2 =>
    rintro _ ⟨p,hp,rfl⟩
    exact spoke_envelope H hp hs
  let f := fun x : Option ι => x.map (fun j => decide (j ≠ i))
  obtain ⟨j,hj,hji⟩ := leaves_other hb i
  have hi : f (some i) = some false := by simp [f]
  have hk : ∀ k, k ≠ i → f (some k) = some true := by intro k hki; simp [f,hki]
  have hf : Function.Surjective f := by
    rintro (_|(_|_))
    · exact ⟨none,rfl⟩
    · exact ⟨some i,hi⟩
    exact ⟨some j,hk j hji⟩
  have hB : f '' (some '' leaves I) = {some false,some true} := by
    rw [Set.image_image]
    ext t
    constructor
    · rintro ⟨k,_,rfl⟩
      by_cases he : k = i
      · simp [he,hi]
      simp [hk k he]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl)
    · exact ⟨i,h.active,hi⟩
    exact ⟨j,hj,hk j hji⟩
  rw [← envelope_triangle Z.psi Z.rotate Z.triangle_value H.pos H.le hs]
  obtain ⟨q,hq,hv⟩ := (Z.triangle m R s (by positivity) (by positivity) hs).1
  refine ⟨_,Z.group hq f hf,?_⟩
  dsimp only
  rw [split_star h f rfl hi hk,onLeaves,hB]
  exact hv

theorem phi_envelope_lower (Z : SpectralInput) (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (hs : 0 ≤ s) {r : ℕ} (hr : (r:ℝ) ≤ s) :
    envelope m R r ≤ Phi I hs := by
  let w : Fin r → ι → Prop := fun _ => leaves I
  have hw : Allowed I w := ⟨fun _ => leaves_other hb,fun _ _ hi => hi⟩
  have ht : tau w ≤ s := by
    rw [full_leg_tau (w := w) i (fun _ => h.active) (fun _ => leaves_other hb i),Fintype.card_fin]
    exact hr
  obtain ⟨p,hp,hv⟩ := (weighted_shared Z h hb (Nat.cast_nonneg r)).1
  have ht' := (price_of_star Z hw).2 ⟨_,hp,rfl⟩
  dsimp only at ht' hv
  simp only [edgePrice,w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht'
  rw [← hv,add_comm]
  exact ht'.trans (star_le_phi hs hw ht)

theorem phi_envelope_integer (Z : SpectralInput) (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (r : ℕ) :
    Phi I (Nat.cast_nonneg r) = envelope m R r :=
  le_antisymm (phi_envelope_upper Z h hb _) (phi_envelope_lower Z h hb _ le_rfl)

theorem phi_envelope (Z : SpectralInput) (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (hs : 0 ≤ s) :
    envelope m R ⌊s⌋₊ ≤ Phi I hs ∧ Phi I hs ≤ envelope m R s :=
  ⟨phi_envelope_lower Z h hb hs (Nat.floor_le hs),phi_envelope_upper Z h hb hs⟩


theorem spectral_rectangular (Z : SpectralInput) (m r R : ℕ) :
    omegaQ m r R = Z.psi m R r := by
  have h := spectral_tau Z (star_shared (dimensions m R) (parallel_shared (Fin r)))
  have he (p : Profile (Option Bool)) :
      edgePrice p (rectangular m r R) = pairCost p none (some false) (some true) m R r := by
    have hi (j : Fin r) :
        some '' (parallel (Fin r) j) = ({some false,some true} : Set (Option Bool)) := by
      ext x
      change (∃ k, True ∧ some k = x) ↔ x = some false ∨ x = some true
      cases x with
      | none => simp
      | some k => cases k <;> simp
    rw [rectangular,star_price]
    simp only [edgePrice,onLeaves,hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,starPrice,Fintype.sum_bool,dimensions_card,pairCost]
    simp
    ring
  change IsGreatest ((fun p => edgePrice p (rectangular m r R)) '' _) (omegaQ m r R) at h
  simp_rw [he] at h
  exact h.unique (Z.triangle _ _ _ (by positivity) (by positivity) (by positivity))

theorem integer_threshold (Z : SpectralInput) (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (r : ℕ) :
    Phi I (Nat.cast_nonneg r) = omegaQ m r R := by
  have H := light_spokes h hb
  rw [phi_envelope_integer Z h hb,spectral_rectangular Z,
    envelope_triangle Z.psi Z.rotate Z.triangle_value H.pos H.le (Nat.cast_nonneg r)]


theorem strict_saving (Z : SpectralInput) (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (hs : 0 < s) :
    Phi I hs.le < (∑ j, mass I j) + s := by
  have H := light_spokes h hb
  rw [h.sum]
  exact (phi_envelope_upper Z h hb hs.le).trans_lt (envelope_saving H.pos H.le hs)

theorem two_active_floor (hb : leaves I = {i,j}) (hs : 0 ≤ s) :
    Phi I hs = Phi I (Nat.cast_nonneg ⌊s⌋₊) := by
  apply le_antisymm
  · obtain ⟨J,d,e,w,hw,ht,he⟩ := phi_witness I hs
    have ha (t) : w t i := by
      obtain ⟨k,hk,hkj⟩ := hw.1 t j
      have hm : k ∈ leaves I := hw.2 _ _ hk
      rw [hb,Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      exact (hm.resolve_right hkj) ▸ hk
    have hw' := full_leg_tau (w:=w) i ha (fun t => hw.1 t i)
    rw [he]
    apply star_le_phi _ hw
    rw [hw'] at ht ⊢
    exact Nat.cast_le.mpr (Nat.le_floor ht)
  obtain ⟨J,d,e,w,hw,ht,he⟩ := phi_witness I (Nat.cast_nonneg ⌊s⌋₊)
  rw [he]
  exact star_le_phi hs hw (ht.trans (Nat.floor_le hs))

theorem at_most_one (hs : 0 ≤ s) (hb : (leaves I).Subsingleton) :
    Phi I hs = ∑ i, mass I i := by
  obtain ⟨z,M,hg,ht⟩ := (phi_spec I hs).1
  have ha := (graph_of_group hg).1
  rw [ht]
  refine empty_star z M ⟨fun t => ?_⟩
  obtain ⟨k,hk⟩ := allowed_incident ha t
  obtain ⟨l,hl,hne⟩ := ha.1 t k
  exact hne (hb (ha.2 _ _ hl) (ha.2 _ _ hk))

end CommonGeneratorThresholds
