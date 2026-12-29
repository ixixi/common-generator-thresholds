module

public import CommonGeneratorThresholds.Lower
public import CommonGeneratorThresholds.Relative

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {n : ℕ} {z : ∀ i, I i} {m : (∀ i, I i) → ℕ} {s : ℝ}

def slotBudget (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) :=
  2 * (Fintype.card (Tickets m ⊕ Sigma (Extras z)) + 1)

omit [Nonempty ι] in
theorem slotBudget_eq (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) :
    slotBudget z m = 2 * ((∑ v, m v) + (∑ i, (Fintype.card (I i) - 1)) + 1) := by
  simp only [slotBudget,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,extras_card]

theorem lower_group (hg : (z,m) ∈ groups I s) (hn : slotBudget z m ≤ n) :
    starRank z m (n / slotBudget z m) ≤ wordCost.{u} I n ((n:ℝ)^s) ∧
    starRank z m n ≤ starRank z m (2 * slotBudget z m) * wordCost.{u} I n ((n:ℝ)^s) := by
  let B := slotBudget z m
  have hp : 0 < B := by unfold B slotBudget; positivity
  have hn' : 0 < n := hp.trans_le hn
  obtain ⟨hq,hs⟩ := width_floor hp hn
  have hc : Fintype.card ((Tickets m ⊕ Sigma (Extras z)) × Fin (n/B)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
    exact (Nat.mul_le_mul_left _ (show Fintype.card (Tickets m ⊕ Sigma (Extras z)) ≤ B
      by unfold B slotBudget; omega)).trans (Nat.div_mul_le_self n B)
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le hc
  let d : Fin (n/B) := ⟨0,hq⟩
  let r : Fin (2*B) := ⟨0,by positivity⟩
  have hh := star_slices_lower.{u} E d hn' hg
  have hw := star_incident (Extras z) (incident hg.1)
  have hr : 0 < 2*slotBudget z m := by change 0 < 2*B; positivity
  rw [starRank,dite_eq_left (show 0 < n / slotBudget z m from hq),starRank,dite_eq_left hn',starRank,dite_eq_left hr]
  exact ⟨hh,(width_mul ℚ hw _ r d (by simpa only [Fintype.card_fin] using hs)).trans
    (Nat.mul_le_mul_left _ hh)⟩

variable (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

omit [∀ i, Nonempty (I i)] in
theorem empty_group (z : ∀ i, I i) (hs : 0 ≤ s) : (z,0) ∈ groups I s := by
  have hg : shared z (M := Tickets (0 : (∀ i, I i) → ℕ)) Sigma.fst :=
    fun j => Fin.elim0 j.2
  exact ⟨hg,(incidence_tau_bounds hg).2.trans (by simpa)⟩

theorem groups_nonempty (hs : 0 ≤ s) : (groups_finite I s).toFinset.Nonempty :=
  ⟨_,(groups_finite I s).mem_toFinset.mpr (empty_group I (fun _ => Classical.arbitrary _) hs)⟩

abbrev GroupData (I : ι → Type) := (∀ i, I i) × ((∀ i, I i) → ℕ)

def maxRank (s : ℝ) (n : ℕ) :=
  (groups_finite I s).toFinset.sup fun a : GroupData I => starRank a.1 a.2 n

def Phi (hs : 0 ≤ s) :=
  (groups_finite I s).toFinset.sup' (groups_nonempty I hs) (fun a : GroupData I => tau (plusGraph a.1 a.2))

theorem phi_spec (hs : 0 ≤ s) :
    (∃ (z : ∀ i, I i) (m : (∀ i, I i) → ℕ), (z,m) ∈ groups I s ∧ Phi I hs = tau (plusGraph z m)) ∧
    ∀ (z : ∀ i, I i) (m : (∀ i, I i) → ℕ), (z,m) ∈ groups I s → tau (plusGraph z m) ≤ Phi I hs := by
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup' (groups_nonempty I hs)
    (fun a : GroupData I => tau (plusGraph a.1 a.2))
  unfold Phi
  exact ⟨⟨a.1,a.2,(groups_finite I s).mem_toFinset.mp ha,he⟩,fun z m hm =>
    Finset.le_sup' (fun a : GroupData I => tau (plusGraph a.1 a.2)) ((groups_finite I s).mem_toFinset.mpr hm)⟩

theorem polynomial_cost_bounds (s : ℝ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      maxRank I s n ≤ C * wordCost.{u} I n ((n:ℝ)^s) ∧
      wordCost.{u} I n ((n:ℝ)^s) ≤ C * maxRank I s n := by
  let T := (groups_finite I s).toFinset
  let C₁ := T.sup fun a : GroupData I => starRank a.1 a.2 (2 * slotBudget a.1 a.2)
  let C₂ := ∑ a ∈ T, rank (broadcast false (plusGraph a.1 a.2) ℚ)
  let C := C₁ + C₂ + 1
  let N := T.sup fun a : GroupData I => slotBudget a.1 a.2
  refine ⟨C,by unfold C; omega,?_⟩
  filter_upwards [eventually_ready.{u} I s,eventually_ge_atTop N] with n hn hN
  constructor
  · unfold maxRank
    apply Finset.sup_le
    intro a ha
    have h : slotBudget a.1 a.2 ≤ N := Finset.le_sup (f := fun b : GroupData I => slotBudget b.1 b.2) ha
    have ha' : a ∈ groups I s := (groups_finite I s).mem_toFinset.mp ha
    have hh := lower_group.{u} (z := a.1) (m := a.2) (s := s)
      ha' (h.trans hN)
    have hc : starRank a.1 a.2 (2*slotBudget a.1 a.2) ≤ C₁ :=
      Finset.le_sup (f := fun b : GroupData I => starRank b.1 b.2 (2*slotBudget b.1 b.2)) ha
    exact hh.2.trans (Nat.mul_le_mul_right _ (hc.trans (by unfold C; omega)))
  refine (word_price_upper hn).trans (le_trans ?_
    (Nat.mul_le_mul_right _ (show C₂ ≤ C by unfold C; omega)))
  unfold C₂
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a ha => Nat.mul_le_mul_left _
    (Finset.le_sup (f := fun b : GroupData I => starRank b.1 b.2 n) ha)

theorem max_rank_rate (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^Phi I hs ≤ (maxRank I s n : ℝ) ∧
      (maxRank I s n : ℝ) ≤ (n:ℝ)^(Phi I hs + ε) := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ a ∈ groups I s,
      (n:ℝ)^tau (plusGraph a.1 a.2) ≤ (starRank a.1 a.2 n : ℝ) ∧
        (starRank a.1 a.2 n : ℝ) ≤ (n:ℝ)^(tau (plusGraph a.1 a.2) + ε) := by
    apply (groups_finite I s).eventually_all.mpr
    intro a ha
    obtain ⟨N,hN⟩ := width_rank_rate (star_incident (Extras a.1) (incident ha.1)) hε
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h
    have hh := hN (Fin n) ⟨0,h⟩ (by simpa)
    rw [starRank,dite_eq_left (show 0 < n from h)]
    simpa only [Fintype.card_fin] using hh
  filter_upwards [he,eventually_ge_atTop 1] with n hn h1
  obtain ⟨⟨z,m,hg,ht⟩,hmax⟩ := phi_spec I hs
  constructor
  · rw [ht]
    exact (hn (z,m) hg).1.trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun a : GroupData I => starRank a.1 a.2 n) ((groups_finite I s).mem_toFinset.mpr hg)))
  obtain ⟨a,ha,h⟩ := Finset.exists_max_image _ (fun a : GroupData I => starRank a.1 a.2 n) (groups_nonempty I hs)
  have hb := (groups_finite I s).mem_toFinset.mp ha
  have hh : maxRank I s n ≤ starRank a.1 a.2 n := Finset.sup_le h
  exact (Nat.cast_le.mpr hh).trans ((hn a hb).2.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (add_le_add_left (hmax _ _ hb) _)))

theorem absorb_constant {f g : ℕ → ℕ} {r : ℝ} (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, g n ≤ C * f n ∧ f n ≤ C * g n)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n:ℝ)^r ≤ (g n:ℝ) ∧ (g n:ℝ) ≤ (n:ℝ)^(r+ε))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(r-ε) ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ (n:ℝ)^(r+ε) := by
  obtain ⟨N,hN⟩ := eventual_power C (half_pos hε)
  filter_upwards [h,hr _ (half_pos hε),eventually_ge_atTop N,eventually_ge_atTop 1] with n hf hg hn h1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hc := (hN n hn).le
  constructor
  · rw [Real.rpow_sub (by positivity),div_le_iff₀ (by positivity),mul_comm]
    have he : (g n:ℝ) ≤ C * (f n:ℝ) := by exact_mod_cast hf.1
    exact hg.1.trans (he.trans (mul_le_mul_of_nonneg_right
      (hc.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))) (by positivity)))
  have he : (f n:ℝ) ≤ C * (g n:ℝ) := by exact_mod_cast hf.2
  refine he.trans ((mul_le_mul hc hg.2 (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (by positivity),show ε/2 + (r + ε/2) = r+ε by ring]

theorem polynomial_cost_rate (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(Phi I hs - ε) ≤ (wordCost.{u} I n ((n:ℝ)^s) : ℝ) ∧
      (wordCost.{u} I n ((n:ℝ)^s) : ℝ) ≤ (n:ℝ)^(Phi I hs + ε) := by
  obtain ⟨C,_,hC⟩ := polynomial_cost_bounds.{u} I s
  exact absorb_constant (g := maxRank I s) (f := fun n => wordCost.{u} I n ((n:ℝ)^s))
    C hC (fun _ => max_rank_rate I hs) hε

theorem simultaneous_rate :
    ∃ B : ∀ n : ℕ, OrderedBasis (fun i => Fin n → I i),
      (∀ n, Competitive (fullFamily.{u} I n) (B n)) ∧
      ∀ (s : ℝ) (hs : 0 ≤ s) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
        (n:ℝ)^(Phi I hs - ε) ≤ (prefixCost (fullFamily.{u} I n) (B n) ((n:ℝ)^s) : ℝ) ∧
        (prefixCost (fullFamily.{u} I n) (B n) ((n:ℝ)^s) : ℝ) ≤ (n:ℝ)^(Phi I hs + ε) := by
  obtain ⟨B,hB⟩ := word_order.{u} I
  refine ⟨B,hB,fun s hs ε hε => ?_⟩
  obtain ⟨C,_,hC⟩ := polynomial_cost_bounds.{u} I s
  refine absorb_constant (g := maxRank I s)
    (f := fun n => prefixCost (fullFamily.{u} I n) (B n) ((n:ℝ)^s)) (4*C) ?_
    (fun _ => max_rank_rate I hs) hε
  filter_upwards [hC,eventually_ge_atTop 1] with n hn h1
  obtain ⟨hl,hu,_⟩ := (hB n).2 ((n:ℝ)^s) (Real.one_le_rpow (by exact_mod_cast h1) hs)
  exact ⟨hn.1.trans (Nat.mul_le_mul (by omega) hl),hu.le.trans
    ((Nat.mul_le_mul_left 4 hn.2).trans_eq (mul_assoc _ _ _).symm)⟩

end CommonGeneratorThresholds
