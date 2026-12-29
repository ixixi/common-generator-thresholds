module

public import CommonGeneratorThresholds.Hull

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Module
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)]
  {A : Family.{u} I} {t : ℝ}

theorem full_prefix (A : Family.{u} I) (B : OrderedBasis I) (t : ℝ) :
    universalSpan A t (initial B (Fintype.card (∀ i, I i))) := by
  intro K _ _ X _ _
  refine ((ordered_transfer B K).2 X).symm ▸ ?_
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨B j,Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩,rfl⟩,rfl⟩)

def prefixCost (A : Family.{u} I) (B : OrderedBasis I) (t : ℝ) : ℕ :=
  Nat.find (show ∃ n : ℕ, universalSpan A t (initial B n) from ⟨_,full_prefix A B t⟩)

theorem prefix_spec (A : Family.{u} I) (B : OrderedBasis I) (t : ℝ) :
    universalSpan A t (initial B (prefixCost A B t)) := by
  unfold prefixCost
  exact Nat.find_spec (show ∃ n : ℕ, universalSpan A t (initial B n) from ⟨_,full_prefix A B t⟩)

theorem prefix_le {B : OrderedBasis I} {n : ℕ} (h : universalSpan A t (initial B n)) :
    prefixCost A B t ≤ n := Nat.find_min' _ h

theorem price_le_prefix {B : OrderedBasis I} (hp : ∀ j, rank (B j) = 1) (t : ℝ) :
    price A t ≤ prefixCost A B t := by
  refine (price_le ?_ (prefix_spec A B t)).trans (initial_card B _)
  intro y hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact hp j

theorem initial_optimal (A : Family.{u} I) (t : ℝ) :
    ∃ B : OrderedBasis I, (∀ j, rank (B j) = 1) ∧ prefixCost A B t = price A t := by
  obtain ⟨S,hp,hs,hc⟩ := price_spec A t
  obtain ⟨B,hB,he⟩ := ordered_basis.{u} (fun _ => S) (monotone_const) (fun _ => hp) 0
  refine ⟨B,hB,le_antisymm (le_trans (prefix_le ?_) hc.le) (price_le_prefix hB _)⟩
  exact fun K _ _ X hX hx => he 0 le_rfl K (hs K X hX hx)

theorem price_bound (A : Family.{u} I) (t : ℝ) : price A t ≤ Fintype.card (∀ i, I i) := by
  obtain ⟨B,_,he⟩ := initial_optimal A t
  exact he.ge.trans (prefix_le (full_prefix A B t))

/-- The dimension determines a member of this chain uniquely. -/
theorem hull_dim_le {a b : ℝ} (h : finrank ℚ (hull A a) ≤ finrank ℚ (hull A b)) :
    hull A a ≤ hull A b := by
  rcases le_total a b with hab|hab
  · exact hull_mono _ hab
  exact (Submodule.eq_of_le_of_finrank_le (hull_mono _ hab) h).ge

theorem chain_size (A : Family.{u} I) :
    (Set.range (hull A)).Finite ∧
    (Set.range (hull A)).ncard ≤ Fintype.card (∀ i, I i) + 1 := by
  let D := Fintype.card (∀ i, I i)
  let f := fun U : Submodule ℚ ((∀ i, I i) → ℚ) => finrank ℚ U
  have hf : Set.MapsTo f (Set.range (hull A)) (Set.Iic D) := by
    intro V _
    simpa [f,D,Set.mem_Iic] using V.finrank_le
  have hi : Set.InjOn f (Set.range (hull A)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    exact le_antisymm (hull_dim_le h.le) (hull_dim_le h.ge)
  refine ⟨Set.Finite.of_injOn hf hi (Set.finite_Iic D),?_⟩
  have he : Set.Iic D = (Finset.range (D+1) : Set ℕ) := by ext; simp
  have hh := Set.ncard_le_ncard_of_injOn f hf hi (Set.finite_Iic D)
  rw [he,Set.ncard_coe_finset,Finset.card_range] at hh
  exact hh

theorem budget_cover (A : Family.{u} I) {b : ℕ} (hb : price A 1 ≤ b) :
    ∃ S : Finset ((∀ i, I i) → ℚ), S.card ≤ b ∧ (∀ y ∈ S, rank y = 1) ∧
      ∀ t : ℝ, price A t ≤ b → universalSpan A t S := by
  let T := hull A '' {t | price A t ≤ b}
  have hf : T.Finite := (chain_size A).1.subset (Set.image_subset_range _ _)
  obtain ⟨_,⟨r,hr,rfl⟩,hmax⟩ := T.exists_max_image
    (fun V => finrank ℚ V) hf ⟨_,1,hb,rfl⟩
  obtain ⟨S,hp,hs,hc⟩ := price_spec A r
  exact ⟨S,hc.le.trans hr,hp,fun t ht => hull_le.mp
    ((hull_dim_le (hmax _ ⟨t,ht,rfl⟩)).trans (hull_le.mpr hs))⟩

theorem geometric_budget (m j : ℕ) :
    (∑ k ∈ Finset.range (j+1), 2^k*m) + m = 2^(j+1)*m := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [Finset.sum_range_succ,pow_succ 2 (j+1)]
    rw [add_right_comm,ih]
    ring

theorem budget_index {m a d : ℕ} (hm : 0 < m) (ha : m ≤ a) (hd : a ≤ d) :
    ∃ j ≤ d, a ≤ 2^j*m ∧ 2^(j+1)*m ≤ 4*a ∧ (a = m → j = 0) := by
  have he : ∃ j : ℕ, a ≤ 2^j*m :=
    ⟨d,hd.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm))⟩
  let j := Nat.find he
  have hmin (k : ℕ) (hk : a ≤ 2^k*m) : j ≤ k := Nat.find_min' he hk
  refine ⟨j,hmin d (hd.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm))),
    Nat.find_spec he,?_,fun h => Nat.eq_zero_of_le_zero (hmin 0 (by simp [h]))⟩
  cases hj : j with
  | zero => simp; omega
  | succ k =>
    have h : 2^k*m < a := lt_of_not_ge fun h => by have := hmin k h; omega
    rw [pow_succ,pow_succ]
    nlinarith

def Competitive (A : Family.{u} I) (B : OrderedBasis I) : Prop :=
  (∀ j, rank (B j) = 1) ∧ ∀ t : ℝ, 1 ≤ t →
    price A t ≤ prefixCost A B t ∧ prefixCost A B t < 4 * price A t ∧
    (price A t = price A 1 → prefixCost A B t = price A 1)

/-- A single order works even when the family changes at a nonattained cut. -/
theorem ordered_competitive (A : Family.{u} I) (hm : 0 < price A 1) :
    ∃ B, Competitive A B := by
  let m := price A 1
  let d := Fintype.card (∀ i, I i)
  choose T ht hp hs using fun j : ℕ => budget_cover A
    (show price A 1 ≤ 2^j*m from Nat.le_mul_of_pos_left _ (by positivity))
  let S := fun j : ℕ => (Finset.range (j+1)).biUnion T
  have hmono : Monotone S := fun _ _ h => Finset.biUnion_subset_biUnion_of_subset_left T
    (Finset.range_mono (Nat.succ_le_succ h))
  have hpure (j) : ∀ y ∈ S j, rank y = 1 := by
    intro y hy
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hy
    exact hp k y hk
  obtain ⟨B,hB,h⟩ := ordered_basis.{u} S hmono hpure d
  refine ⟨B,hB,fun t ht1 => ?_⟩
  obtain ⟨j,hj,ha,hb,h0⟩ := budget_index hm (price_mono A ht1) (price_bound A t)
  have hle : prefixCost A B t ≤ (S j).card := by
    apply prefix_le
    intro K _ _ X hX hx
    exact h j hj K (rationalSpan_mono K (Finset.subset_biUnion_of_mem T
      (Finset.mem_range.mpr (Nat.lt_succ_self j))) (hs j t ha K X hX hx))
  have hh : prefixCost A B t + m ≤ 2^(j+1)*m := by
    rw [← geometric_budget]
    exact Nat.add_le_add_right (hle.trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun k _ => ht k)))) _
  have hl := price_le_prefix (A := A) hB t
  refine ⟨hl,lt_of_lt_of_le (Nat.lt_add_of_pos_right hm) (hh.trans hb),?_⟩
  intro he
  rw [h0 he] at hh
  unfold m at hh
  simp only [zero_add,pow_one] at hh
  omega

end CommonGeneratorThresholds
