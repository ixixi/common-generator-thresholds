module

public import CommonGeneratorThresholds.Application

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Topology
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {s a b : ℝ}

/-- Total extension for statements about continuity. -/
def phiValue (s : ℝ) : ℝ := Phi I (s := max s 0) (le_max_right _ _)

theorem phiValue_eq (hs : 0 ≤ s) : phiValue I s = Phi I hs := by
  simp [phiValue, max_eq_left hs]

theorem phiValue_mono : Monotone (phiValue I) := by
  intro a b hab
  obtain ⟨z, m, hg, he⟩ := (phi_spec I (le_max_right a 0)).1
  unfold phiValue
  rw [he]
  exact (phi_spec I (le_max_right b 0)).2 z m ⟨hg.1, hg.2.trans (max_le_max hab le_rfl)⟩

/-- An actual upward gap from all earlier values on the nonnegative axis. -/
def IsPhiJump (s : ℝ) : Prop :=
  0 < s ∧ ∃ c : ℝ, c < phiValue I s ∧ ∀ t : ℝ, 0 ≤ t → t < s → phiValue I t ≤ c

theorem phi_jumps_finite (b : ℝ) : {s : ℝ | IsPhiJump I s ∧ s ≤ b}.Finite := by
  refine ((groups_finite I b).image
    (fun a : GroupData I => tau (incidenceGraph a.1 a.2))).subset ?_
  rintro s ⟨⟨hs, c, hc, hsmall⟩, hb⟩
  obtain ⟨z, m, hg, he⟩ := (phi_spec I hs.le).1
  rw [phiValue_eq I hs.le, he] at hc
  refine ⟨(z, m), ⟨hg.1, hg.2.trans hb⟩, hg.2.antisymm ?_⟩
  by_contra! ht
  let r := max (tau (incidenceGraph z m)) 0
  have hr : 0 ≤ r := le_max_right _ _
  have h := hsmall r hr (max_lt ht hs)
  rw [phiValue_eq I hr] at h
  exact hc.not_ge (((phi_spec I hr).2 z m ⟨hg.1, le_max_left _ _⟩).trans h)

/-- Minimize the input threshold among the finitely many witnesses beating the old value. -/
theorem phi_jump_between (ha : 0 ≤ a) (hab : a ≤ b) (h : phiValue I a < phiValue I b) :
    ∃ r : ℝ, a < r ∧ r ≤ b ∧ IsPhiJump I r := by
  have hb := ha.trans hab
  let T := (groups_finite I b).toFinset.filter
    (fun u : GroupData I => phiValue I a < tau (plusGraph u.1 u.2))
  have hT : T.Nonempty := by
    obtain ⟨z, m, hg, he⟩ := (phi_spec I hb).1
    rw [phiValue_eq I hb, he] at h
    exact ⟨(z, m), Finset.mem_filter.mpr ⟨(groups_finite I b).mem_toFinset.mpr hg, h⟩⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image T
    (fun u : GroupData I => tau (incidenceGraph u.1 u.2)) hT
  obtain ⟨hu', hV⟩ := Finset.mem_filter.mp hu
  have hg := (groups_finite I b).mem_toFinset.mp hu'
  let r := tau (incidenceGraph u.1 u.2)
  have hr : a < r := by
    by_contra! hra
    rw [phiValue_eq I ha] at hV
    exact hV.not_ge ((phi_spec I ha).2 u.1 u.2 ⟨hg.1, hra⟩)
  have hr' := ha.trans_lt hr
  refine ⟨r, hr, hg.2, hr', phiValue I a, ?_, ?_⟩
  · rw [phiValue_eq I hr'.le]
    exact hV.trans_le ((phi_spec I hr'.le).2 u.1 u.2 ⟨hg.1, le_rfl⟩)
  intro t ht ht'
  by_contra! hgt
  obtain ⟨z, m, hv, he⟩ := (phi_spec I ht).1
  rw [phiValue_eq I ht, he] at hgt
  have hv' : (z, m) ∈ T := Finset.mem_filter.mpr
    ⟨(groups_finite I b).mem_toFinset.mpr ⟨hv.1, hv.2.trans (ht'.le.trans hg.2)⟩, hgt⟩
  exact ht'.not_ge ((hmin _ hv').trans hv.2)

theorem phi_right_constant (hs : 0 ≤ s) :
    ∃ b : ℝ, s < b ∧ ∀ t : ℝ, s ≤ t → t < b → phiValue I t = phiValue I s := by
  let T := insert (s+1) ((phi_jumps_finite I (s+1)).toFinset.filter (s < ·))
  have h1 : s+1 ∈ T := Finset.mem_insert_self _ _
  have hT : T.Nonempty := ⟨_, h1⟩
  let b := T.min' hT
  have hb : s < b := by
    rcases Finset.mem_insert.mp (T.min'_mem hT) with he | h
    · change s < T.min' hT
      rw [he]
      linarith
    exact (Finset.mem_filter.mp h).2
  refine ⟨b, hb, ?_⟩
  intro t ht ht'
  refine le_antisymm ?_ (phiValue_mono I ht)
  by_contra! h
  obtain ⟨r, hr, hr', hj⟩ := phi_jump_between I hs ht h
  have hrb : r < b := hr'.trans_lt ht'
  have hrT : r ∈ T := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨(phi_jumps_finite I (s+1)).mem_toFinset.mpr ⟨hj, hrb.le.trans (T.min'_le _ h1)⟩, hr⟩)
  exact hrb.not_ge (T.min'_le _ hrT)

theorem phi_right_continuous (hs : 0 ≤ s) :
    ContinuousWithinAt (phiValue I) (Set.Ici s) s := by
  obtain ⟨b, hb, he⟩ := phi_right_constant I hs
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ico_mem_nhdsGE hb] with t ht
  exact he t ht.1 ht.2

/-- Only jumps strictly inside the unit interval are counted. -/
def phiJumps (n : ℕ) : Set ℝ := {s : ℝ | (n:ℝ) < s ∧ s < (n:ℝ)+1 ∧ IsPhiJump I s}

theorem phiJumps_finite (n : ℕ) : (phiJumps I n).Finite :=
  (phi_jumps_finite I ((n:ℝ)+1)).subset fun _ h => ⟨h.2.2, h.2.1.le⟩

theorem phi_jump_spacing {n : ℕ} {J : ℕ} {d : ℝ}
    (hd : 0 < d) (hJ : (J:ℝ)*d < 1)
    (hstep : ∀ k : ℕ, k < J →
      phiValue I (n+(k:ℝ)*d) < phiValue I (n+((k:ℝ)+1)*d)) :
    J ≤ (phiJumps I n).ncard := by
  have h (k : Fin J) : ∃ r : ℝ, (n:ℝ)+(k.val:ℝ)*d < r ∧
      r ≤ (n:ℝ)+((k.val:ℝ)+1)*d ∧ IsPhiJump I r := by
    refine phi_jump_between I (by positivity) ?_ (hstep _ k.isLt)
    nlinarith
  choose r hr using h
  have hmem (k : Fin J) : r k ∈ phiJumps I n := by
    have hle : (k.val:ℝ)+1 ≤ J := by exact_mod_cast k.isLt
    refine ⟨(le_add_of_nonneg_right (by positivity)).trans_lt (hr k).1, ?_, (hr k).2.2⟩
    exact (hr k).2.1.trans_lt (add_lt_add_right
      ((mul_le_mul_of_nonneg_right hle hd.le).trans_lt hJ) _)
  have hmono : StrictMono r := by
    intro i j hij
    have hle : (i.val:ℝ)+1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    exact (hr i).2.1.trans_lt ((add_le_add_right
      (mul_le_mul_of_nonneg_right hle hd.le) _).trans_lt (hr j).1)
  simpa using Set.ncard_le_ncard_of_injOn (s := Set.univ) r
    (fun k _ => hmem k) hmono.injective.injOn (phiJumps_finite I n)

theorem phi_jump_count {n : ℕ} {R δ : ℝ} (hδ : 0 < δ)
    (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (n:ℝ)+R+θ-δ ≤ phiValue I (n+θ) ∧ phiValue I (n+θ) ≤ (n:ℝ)+R+θ) :
    ⌈1/δ⌉₊ - 1 ≤ (phiJumps I n).ncard := by
  let J := ⌈1/δ⌉₊ - 1
  change J ≤ _
  by_cases hJ : J = 0
  · rw [hJ]
    exact Nat.zero_le _
  have hpos : 0 < (J:ℝ) := by positivity
  have hsmall : (J:ℝ) < 1/δ := Nat.lt_ceil.mp (by unfold J at *; omega)
  have hd : δ < 1/(J:ℝ) := by
    rw [lt_div_iff₀ hpos, mul_comm]
    exact (lt_div_iff₀ hδ).mp hsmall
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hd
  have hd' := hδ.trans hd₁
  have htop : (J:ℝ)*d < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hpos).mp hd₂
  refine phi_jump_spacing I hd' htop ?_
  intro k hk
  have hle : (k:ℝ)+1 ≤ J := by exact_mod_cast hk
  have ht := (mul_le_mul_of_nonneg_right hle hd'.le).trans_lt htop
  have h₁ := (h ((k:ℝ)*d) (by positivity) (by nlinarith)).2
  have h₂ := (h (((k:ℝ)+1)*d) (by positivity) ht.le).1
  linarith

theorem phi_jump_count_closed {n : ℕ} {R δ : ℝ} (hδ : 0 < δ)
    (h : ∀ θ : ℝ, ∀ hθ : 0 ≤ θ, θ ≤ 1 →
      (n:ℝ)+R+θ-δ ≤ Phi I (add_nonneg (Nat.cast_nonneg n) hθ) ∧
      Phi I (add_nonneg (Nat.cast_nonneg n) hθ) ≤ (n:ℝ)+R+θ) :
    ⌈1/δ⌉₊ - 1 ≤ (phiJumps I n).ncard := by
  apply phi_jump_count I (R := R) hδ
  intro θ hθ h1
  rw [phiValue_eq I (add_nonneg (Nat.cast_nonneg n) hθ)]
  exact h θ hθ h1

end CommonGeneratorThresholds
