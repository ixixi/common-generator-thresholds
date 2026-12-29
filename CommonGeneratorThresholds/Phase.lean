module

public import CommonGeneratorThresholds.BinaryThree

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {i : ι} {m R : ℕ} {s θ : ℝ}

theorem phase_integer (Z : SpectralInput) (h : Lightest I i m R)
    (hb : 2 ≤ (leaves I).ncard) (r : ℕ) :
    phiValue I r = omegaQ m r R ∧ phiValue I r = envelope m R r := by
  have he := Set.one_lt_ncard_iff_nontrivial.mp hb
  rw [phiValue_eq I (Nat.cast_nonneg r)]
  exact ⟨integer_threshold Z h he r,phi_envelope_integer Z h he r⟩

theorem phase_two (hb : (leaves I).ncard = 2) (hs : 0 ≤ s) :
    phiValue I s = phiValue I ⌊s⌋₊ ∧ (IsPhiJump I s → s = (⌊s⌋₊:ℝ)) := by
  obtain ⟨x,y,_,he⟩ := Set.ncard_eq_two.mp hb
  have h : phiValue I s = phiValue I ⌊s⌋₊ := by
    rw [phiValue_eq I hs,phiValue_eq I (Nat.cast_nonneg _),two_active_floor he hs]
  refine ⟨h,?_⟩
  rintro ⟨_,c,hc,ha⟩
  by_contra h'
  have hh := ha _ (Nat.cast_nonneg _) (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm h'))
  exact hc.not_ge (h.le.trans hh)

theorem phase_bounds (Z : SpectralInput) (h : Lightest I i m R)
    (hb : 3 ≤ (leaves I).ncard) : JumpBounds (phiValue I) m R ∧
    ((leaves I).ncard = 3 → SharpJumpBounds (phiValue I) m R) := by
  have hc : 1 < (leaves I \ {i}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem h.active]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Set.one_lt_ncard_iff_nontrivial.mp hc
  have hd : Triple i j k := ⟨Ne.symm hj.2,Ne.symm hk.2,hjk⟩
  refine ⟨fractional_bounds Z h hd hj.1 hk.1,fun he => ?_⟩
  apply sharp_bounds Z h hd
  symm
  apply Set.eq_of_subset_of_ncard_le
  · exact Set.insert_subset h.active (Set.insert_subset hj.1 (Set.singleton_subset_iff.mpr hk.1))
  · rw [he,Set.ncard_eq_three.mpr ⟨i,j,k,hd.ij,hd.ik,hd.jk,rfl⟩]
  · exact Set.toFinite _

theorem phase_many (Z : SpectralInput) (h : Lightest I i m R)
    (hb : 3 ≤ (leaves I).ncard) :
    (∀ n : ℕ, max 10 (2*m) ≤ n → ⌈√n/(2*((R:ℝ)+3))⌉₊ - 1 ≤ (phiJumps I n).ncard) ∧
    (∀ᶠ n : ℕ in atTop, √n/(4*((R:ℝ)+3)) ≤ ((phiJumps I n).ncard:ℝ)) ∧
    ∀ᶠ t : ℝ in atTop, 0 ≤ t+R-phiValue I t ∧
      t+R-phiValue I t ≤ 3*((R:ℝ)+3)/√t := by
  have hh := (phase_bounds Z h hb).1
  exact ⟨fun _ hn => many_jumps hh hn,many_jumps_growth hh,jump_asymptotic hh⟩

theorem phase_sharp (Z : SpectralInput) (h : Lightest I i m R)
    (hb : (leaves I).ncard = 3) :
    (∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ n : ℕ in atTop,
      √θ/(4*√n) ≤ (n:ℝ)+R+θ-phiValue I (n+θ) ∧
      (n:ℝ)+R+θ-phiValue I (n+θ) ≤ 2*((R:ℝ)+3)/√n) ∧
    ∀ᶠ n : ℕ in atTop, 1/(16*(n:ℝ)) ≤ plateauLength (phiValue I) n ∧
      plateauLength (phiValue I) n ≤ ((R:ℝ)+3)^2/n := by
  obtain ⟨hh,hu⟩ := phase_bounds Z h hb.ge
  refine ⟨fun _ ha hb' => ?_,initial_plateau hh (hu hb)⟩
  filter_upwards [sharp_deficit hh (hu hb) ha hb'] with n hn
  exact ⟨hn.1.trans hn.2.1,hn.2.2⟩

theorem phase_binary (Z : SpectralInput) (hb : (leaves I).ncard = 3)
    (h2 : ∀ u ∈ leaves I, Fintype.card (I u) = 2) :
    IsLeast {s : ℝ | IsPhiJump I s ∧ s ≠ (⌊s⌋₊:ℝ)} (9/2) ∧
    phiValue I 4 = 6 ∧ phiValue I (9/2) = 49/8 ∧
    ∀ n : ℕ, 4 ≤ n → ∃ r : ℝ, (n:ℝ) < r ∧ r ≤ n + 1/2 ∧ IsPhiJump I r := by
  obtain ⟨u,v,t,h1,h3,h4,hb'⟩ := Set.ncard_eq_three.mp hb
  have hh := binary_three_input Z ⟨h1,h3,h4⟩ hb' h2
  obtain ⟨_,_,_,_,ha,he⟩ := early_table_cells hh
  exact ⟨first_fractional hh,ha _ le_rfl (by norm_num),he _ le_rfl (by norm_num),
    fun _ hn => early_half_jump hh hn⟩

end CommonGeneratorThresholds
