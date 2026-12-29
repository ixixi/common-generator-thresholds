module

public import CommonGeneratorThresholds.Order

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)]
  {A : Family.{u} I} {t : ℝ}

theorem price_positive [Nonempty (∀ i, I i)] (A : Family.{u} I)
    (hA : ∀ (K : Type u) [Field K] [CharZero K], (fun _ => (1:K)) ∈ A K) :
    1 ≤ price A 1 := by
  let K := ULift.{u} ℚ
  let _ : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
  let X := fun _ : ∀ i, I i => (1:K)
  have hx : X ≠ 0 := fun h =>
    one_ne_zero (α := K) (congrFun h (Classical.arbitrary (∀ i, I i)))
  have hl : 1 ≤ rank X := Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp hx)
  have hu : rank X ≤ 1 := rank_le ⟨fun _ => 1,fun _ _ _ => 1,fun _ => by simp [X]⟩
  obtain ⟨S,hp,hs,hc⟩ := price_spec A 1
  exact hl.trans ((rank_in_span K S hp
    (hs K X (hA K) ((asymptotic_le_rank _).trans (by exact_mod_cast hu)))).trans_eq hc)

theorem prefix_mono {B : OrderedBasis I} {a b : ℕ} (hab : a ≤ b) :
    initial B a ⊆ initial B b :=
  Finset.image_mono B (Finset.monotone_filter_right _ (fun _ _ hh => hh.trans_le hab))

theorem price_of_near {B : OrderedBasis I} {q : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (hp : ∀ j, rank (B j) = 1)
    (hn : ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, I i) → K),
      X ∈ A K → nearPrefix B q δ X) (t : ℝ) :
    (price A t : ℝ) ≤ q * t^(1+δ) ∨ t < 1 := by
  by_cases h : t < 1
  · exact Or.inr h
  left
  let m := ⌊(q:ℝ) * t^(1+δ)⌋₊
  have hs : universalSpan A t (initial B m) := by
    intro K _ _ X hX hx
    obtain ⟨k,hk,_,hc⟩ := hn K X hX
    have hm : k ≤ m := Nat.le_floor (hc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (asymptotic_nonneg _) hx (by positivity)) (by positivity)))
    exact rationalSpan_mono K (prefix_mono hm) hk
  have ht : 0 < t := zero_lt_one.trans_le (not_lt.mp h)
  refine (Nat.cast_le.mpr ((price_le ?_ hs).trans (initial_card _ _))).trans (Nat.floor_le (by positivity))
  intro y hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact hp j

theorem relative_prefix {B : OrderedBasis I} (hb : Competitive A B) {q j : ℕ} {δ : ℝ}
    (hj : 0 < j)
    (hl : ∀ t : ℝ, 1 ≤ t → t < 2^j → price A t = price A 1)
    (hc : ∀ t : ℝ, 1 ≤ t → (price A t : ℝ) ≤ q * t^(1+δ))
    (K : Type u) [Field K] [CharZero K] (X : (∀ i, I i) → K) (hX : X ∈ A K) :
    nearPrefix B q (δ + 2 / j) X := by
  by_cases hz : X = 0
  · subst X
    refine ⟨0,Submodule.zero_mem _,(rank_zero_iff _).mpr rfl |>.le,?_⟩
    rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (asymptotic_nonneg _) _)
  let a := asymptoticRank X
  have ha : 1 ≤ a := one_le_asymptotic hz
  have hx := prefix_spec A B a K X hX le_rfl
  refine ⟨prefixCost A B a,hx,(rank_in_span _ _ ?_ hx).trans (initial_card _ _),?_⟩
  · intro y hy
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    exact hb.1 k
  have hh := hb.2 a ha
  change _ ≤ q * a ^ (1 + (δ + 2 / j))
  rw [← add_assoc,Real.rpow_add (by positivity),← mul_assoc]
  by_cases he : a < 2^j
  · rw [hh.2.2 (hl a ha he),← hl a ha he]
    exact (hc _ ha).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow ha (by positivity)))
  have hj' : (j:ℝ) ≠ 0 := by positivity
  have he' : (4:ℝ) ≤ a ^ (2 / (j:ℝ)) := calc
    _ = ((2:ℝ)^j)^(2/(j:ℝ)) := by
      rw [← Real.rpow_natCast_mul (by norm_num),mul_div_cancel₀ _ hj']
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (not_lt.mp he) (by positivity)
  have hp : (prefixCost A B a : ℝ) ≤ 4 * (price A a : ℝ) := by exact_mod_cast hh.2.1.le
  rw [mul_comm] at hp
  exact hp.trans (mul_le_mul (hc _ ha) he' (by positivity) (by positivity))

variable [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] {n : ℕ}

def Low (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (n j : ℕ) :=
  ∀ (p : ∀ i, Sym (I i) n) (K : Type u) [Field K] [CharZero K] (X : (∀ i, Content (p i)) → K),
    contentInvariant p X → asymptoticRank X < 2^j → ∃ a, X = fun _ => a

def cutIndex (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (n : ℕ) :=
  Nat.findGreatest (Low.{u} I n) n

theorem cutIndex_growth (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (j : ℕ) : ∀ᶠ n in atTop, j ≤ cutIndex.{u} I n ∧
      Low.{u} I n (cutIndex.{u} I n) := by
  obtain ⟨N,hN⟩ := bounded_constant.{u} I j
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop j] with n hn hj
  have he : Low.{u} I n j := hN n hn
  exact ⟨Nat.le_findGreatest hj he,Nat.findGreatest_spec hj he⟩

theorem adjusted_decay (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] {δ : ℕ → ℝ} (h : decays δ) :
    decays (fun n => δ n + 2 / cutIndex.{u} I n) := by
  refine ⟨fun n => add_pos_of_pos_of_nonneg (h.1 _) (by positivity),fun ε hε => ?_⟩
  obtain ⟨l,hl⟩ := h.2 _ (half_pos hε)
  obtain ⟨r,hr⟩ := exists_nat_gt (2 / (ε/2))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop l,cutIndex_growth.{u} I r] with n hn hj
  have ht := hr.trans_le (Nat.cast_le.mpr hj.1)
  have hp : 0 < (cutIndex.{u} I n : ℝ) := lt_trans (by positivity) ht
  rw [div_lt_iff₀ (by positivity),mul_comm] at ht
  exact (add_le_add (hl n hn) (div_le_iff₀ hp |>.mpr ht.le)).trans_eq (add_halves ε)

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem block_one (p : ∀ i, Sym (I i) n) :
    1 ≤ price (blockFamily.{u} p) 1 := by
  have : Nonempty (∀ i, Content (p i)) := ⟨fun i => ⟨rep _,profile_rep _⟩⟩
  exact price_positive _ (fun _ _ _ _ _ => rfl)

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem block_low {j : ℕ} (h : Low.{u} I n j) (p : ∀ i, Sym (I i) n)
    (ht : 1 ≤ t) (ht' : t < 2^j) :
    price (blockFamily.{u} p) t = 1 := by
  let v := fun _ : ∀ i, Content (p i) => (1:ℚ)
  have hp : rank v = 1 := by
    have hne : v ≠ 0 := fun he =>
      one_ne_zero (α := ℚ) (congrFun he (fun i => ⟨rep _,profile_rep _⟩))
    exact le_antisymm (rank_le ⟨fun _ => 1,fun _ _ _ => 1,fun _ => by simp [v]⟩)
      (Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp hne))
  refine le_antisymm ((price_le (S := {v}) ?_ ?_).trans_eq (Finset.card_singleton _))
    ((block_one p).trans (price_mono _ ht))
  · simpa using hp
  intro K _ _ X hX hx
  obtain ⟨a,rfl⟩ := h p K X hX (hx.trans_lt ht')
  have he : (fun _ : ∀ i, Content (p i) => a) = a • (algebraMap ℚ K ∘ v) := by ext; simp [v]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,Finset.mem_singleton_self _,rfl⟩)

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem word_price_lower (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (n : ℕ) (ht : 1 ≤ t) : wordCount I n ≤ wordCost.{u} I n t := by
  obtain ⟨S,_,hs,hc⟩ := price_spec (fullFamily.{u} I n) t
  let K := ULift.{u} ℚ
  let _ : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
  let T := S.image fun X => algebraMap ℚ K ∘ X
  refine (word_lower T (fun X hX hx => ?_)).trans (Finset.card_image_le.trans_eq hc)
  unfold T
  rw [Finset.coe_image]
  exact hs K X hX (hx.trans ht)

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem word_block_bound (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (n : ℕ) (t : ℝ) :
    wordCost.{u} I n t ≤ ∑ p : ∀ i, Sym (I i) n, price (blockFamily.{u} p) t := by
  choose S hp hs hc using fun p : ∀ i, Sym (I i) n => price_spec (blockFamily.{u} p) t
  let T := Finset.univ.biUnion fun p => (S p).image (pad p)
  refine (price_le (S := T) ?_ ?_).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun p _ => Finset.card_image_le.trans_eq (hc p))))
  · intro y hy
    obtain ⟨p,_,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (pad_ranks _ _).1.trans (hp p x hx)
  intro K _ _ X hX hx
  rw [pad_sum X]
  refine Submodule.sum_mem _ fun p _ => rationalSpan_mono K
    (Finset.subset_biUnion_of_mem _ (Finset.mem_univ p))
    (pad_cover p (hs p K _ ?_ ((asymptotic_pull X _).trans hx)))
  exact fun σ x => hX σ (fun i => (x i).val)

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem word_low {j : ℕ} (h : Low.{u} I n j) (ht : 1 ≤ t) (ht' : t < 2^j) :
    wordCost.{u} I n t = wordCount I n := by
  refine le_antisymm ((word_block_bound I n t).trans ?_) (word_price_lower _ _ ht)
  simp only [fun p => block_low h p ht ht', Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one,wordCount,le_refl]

omit [Nonempty ι] [∀ i, DecidableEq (I i)] in
theorem word_order (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] :
    ∃ B : ∀ n : ℕ, OrderedBasis (fun i => Fin n → I i),
      ∀ n, Competitive (fullFamily.{u} I n) (B n) := by
  have h (n : ℕ) : ∃ B, Competitive (fullFamily.{u} I n) B :=
    ordered_competitive _ (price_positive _ (fun _ _ _ _ _ => rfl))
  exact Classical.axiomOfChoice h

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem block_order (p : ∀ i, Sym (I i) n) :
    ∃ B, Competitive (blockFamily.{u} p) B :=
  ordered_competitive _ (block_one p)

/-- Every competitive basis enjoys the original relative estimate, with a
common vanishing exponent loss. -/
theorem competitive_words (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] :
    ∃ δ : ℕ → ℝ, decays δ ∧ ∀ᶠ n in atTop, ∀ B, Competitive (fullFamily.{u} I n) B →
      ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin n → I i) → K),
        Invariant X → nearPrefix B (wordCount I n) (δ n) X := by
  obtain ⟨δ,hd,l,h⟩ := ordered_words.{u} I
  refine ⟨_, adjusted_decay.{u} I hd, ?_⟩
  filter_upwards [eventually_ge_atTop l,cutIndex_growth.{u} I 1] with n hn hj
  obtain ⟨B₀,hp,h₀⟩ := h n hn
  intro B hB K _ _ X hX
  refine relative_prefix hB hj.1 ?_ ?_ K X hX
  · intro t ht ht'
    exact (word_low hj.2 ht ht').trans (word_low hj.2 le_rfl (ht.trans_lt ht')).symm
  intro t ht
  exact (price_of_near (A := fullFamily.{u} I n) (hd.1 n).le hp h₀ t).resolve_right ht.not_gt

theorem competitive_blocks (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] :
    ∃ δ : ℕ → ℝ, decays δ ∧ ∀ᶠ n in atTop, ∀ (p : ∀ i, Sym (I i) n) B,
      Competitive (blockFamily.{u} p) B →
      ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Content (p i)) → K),
        contentInvariant p X → nearPrefix B 1 (δ n) X := by
  obtain ⟨δ,hd,l,h⟩ := ordered_content.{u} I
  refine ⟨_, adjusted_decay.{u} I hd, ?_⟩
  filter_upwards [eventually_ge_atTop l,cutIndex_growth.{u} I 1] with n hn hj
  intro p B hB K _ _ X hX
  obtain ⟨B₀,hp,h₀⟩ := h n hn p
  refine relative_prefix hB hj.1 ?_ ?_ K X hX
  · intro t ht ht'
    exact (block_low hj.2 p ht ht').trans (block_low hj.2 p le_rfl (ht.trans_lt ht')).symm
  intro t ht
  exact (price_of_near (A := blockFamily.{u} p) (hd.1 n).le hp h₀ t).resolve_right ht.not_gt

end CommonGeneratorThresholds
