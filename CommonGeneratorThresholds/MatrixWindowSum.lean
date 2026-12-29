module

public import CommonGeneratorThresholds.MatrixWindowOrder

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical
universe u

variable {L : Type} [Fintype L] {f : L → ℕ} {b : L → Bool → ℕ}
    {I : Bool → Type} [∀ i, Fintype (I i)] {n : ℕ} {K : Type*} [Field K]
    (D : SchurData I n f b) {s t : ℝ}


abbrev schurBlock (b : L → Bool → ℕ) (f : L → ℕ) (l : L) (p : ∀ i, Fin (b l i)) :=
  schurUnit ℚ f (b := b) ⟨l,p⟩

/-- Removing the zero coordinates of a single summand gives the ordinary
matrix multiplication tensor, in its original indexing convention. -/
theorem schur_block_rank (b : L → Bool → ℕ) (f : L → ℕ) (l : L) :
    rank (sliceFamily (schurBlock b f l)) = multRank (b l false) (f l) (b l true) := by
  let P := fun i => Fin (b l i)
  let V := fun i => P i × Fin (f l)
  let g : ∀ i, augmented V (∀ i, P i) i → augmented (SchurLeg f b) (∀ i, P i) i
    | none => id
    | some _ => fun x => ⟨l,x⟩
  let X := sliceFamily (schurBlock b f l)
  have hg (i) : Function.Injective (g i) := by
    cases i
    · exact Function.injective_id
    intro x y h
    simpa [g] using h
  have hs (x) (h : X x ≠ 0) : ∃ y : ∀ i, augmented V (∀ i, P i) i, (fun i => g i (y i)) = x := by
    change schurUnit ℚ f (b := b) ⟨l,x none⟩ (fun i => x (some i)) ≠ 0 at h
    unfold schurUnit at h
    split at h
    · rename_i hj
      obtain ⟨j,hj⟩ := hj
      let y : ∀ i, augmented V (∀ i, P i) i
        | none => x none
        | some i => (x none i,j)
      refine ⟨y,funext fun i => ?_⟩
      cases i with
      | none => rfl
      | some i => exact (congrFun hj i).symm
    exact (h rfl).elim
  have he : pull X g = multiplication ℚ P (Fin (f l)) := by
    funext y
    let c : SchurCell b := ⟨l,y none⟩
    let d : SchurCell b := ⟨l,fun i => (y (some i)).1⟩
    let j := fun i => (y (some i)).2
    change schurUnit ℚ f c (schurPlace d j) =
      joint P (equalityMatrix ℚ (Fin (f l))) (y none) (fun i => y (some i))
    rw [schur_evaluate]
    simp [joint,c,d,j]
  change rank X = _
  rw [← (restrict_support X g hg hs).1,he,multRank_eq]
  simp [P]

include D in
theorem schur_block_lower (l : L) (hl : (f l : ℝ) ≤ t) :
    multRank (b l false) (f l) (b l true) ≤ wordCost.{u} I n t := by
  rw [schur_price D,← schur_block_rank b f l]
  exact slice_pull _ _ (fun p => (⟨⟨l,p⟩,hl⟩ : AllowedCell b f t)) (fun _ => id) (fun _ => rfl)

include D in
theorem schur_growth_upper (s t : ℝ) :
    wordCost.{u} I n t ≤ wordCost.{u} I n s +
      ∑ l, if s < (f l : ℝ) ∧ (f l : ℝ) ≤ t then multRank (b l false) (f l) (b l true) else 0 := by
  let A := Finset.univ.filter fun l => s < (f l : ℝ) ∧ (f l : ℝ) ≤ t
  let V (r : ℝ) : AllowedCell b f r → _ := fun c => schurUnit ℚ f c.val
  obtain ⟨T,⟨hp,ht⟩,hc⟩ := cover_of_slices (V s)
  choose S hS using fun l => cover_of_slices (schurBlock b f l)
  let U := T ∪ A.biUnion S
  have hu : Covers (Submodule.span ℚ (Set.range (V t))) U := by
    constructor
    · intro y hy
      rcases Finset.mem_union.mp hy with h|h
      · exact hp _ h
      obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp h
      exact (hS l).1.1 _ hl
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    by_cases h : (f c.val.1 : ℝ) ≤ s
    · apply Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_union_left (s₁ := T)))
      exact ht (Submodule.subset_span ⟨⟨c.val,h⟩,rfl⟩)
    have ha : c.val.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h,c.property⟩
    have hs : S c.val.1 ⊆ U := fun _ hx => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨_,ha,hx⟩)
    apply Submodule.span_mono (Finset.coe_subset.mpr hs)
    exact (hS c.val.1).1.2 (Submodule.subset_span ⟨c.val.2,rfl⟩)
  rw [schur_price D,schur_price D,← Finset.sum_filter]
  apply (rank_of_slices_le (V t) U hu).trans
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add hc ((Finset.card_biUnion_le).trans (Finset.sum_le_sum ?_))
  exact fun l _ => (hS l).2.trans_eq (schur_block_rank b f l)

omit [Fintype L] in
theorem multRank_outer_zero (a j c : ℕ) (h : a = 0 ∨ c = 0) : multRank a j c = 0 := by
  unfold multRank
  apply (rank_zero_iff _).mpr
  funext x
  rcases h with h|h
  · have ha : Fin a := x none false
    exact (Nat.not_lt_zero _ (ha.isLt.trans_eq h)).elim
  have hc : Fin c := x none true
  exact (Nat.not_lt_zero _ (hc.isLt.trans_eq h)).elim

include D in
theorem schur_support_upper (t : ℝ) :
    wordCost.{u} I n t ≤
      ∑ l ∈ Finset.univ.filter (fun l => (f l : ℝ) ≤ t ∧ ∀ i, 0 < b l i),
        multRank (b l false) (f l) (b l true) := by
  have h0 : wordCost.{u} I n 0 = 0 := by
    rw [schur_price D]
    apply (rank_zero_iff _).mpr
    funext x
    exact ((D.positive (x none).val.1).ne' (Nat.cast_nonpos.mp (x none).property)).elim
  have h := schur_growth_upper.{u} D 0 t
  rw [h0,zero_add] at h
  refine h.trans_eq ?_
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  have hp : (0:ℝ) < f l := Nat.cast_pos.mpr (D.positive l)
  by_cases hs : ∀ i, 0 < b l i
  · simp [hp,hs]
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  have hz : b l false = 0 ∨ b l true = 0 := by
    cases i
    · exact Or.inl (Nat.eq_zero_of_le_zero hi)
    exact Or.inr (Nat.eq_zero_of_le_zero hi)
  simp [multRank_outer_zero _ _ _ hz]

theorem second_degree_real (hn : 9 ≤ n) :
    (secondDegree n : ℝ) = (n : ℝ) * (n-3 : ℝ) / 2 := by
  have he : 2 ∣ n * (n-3) := by
    by_cases h : 2 ∣ n
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ n-3) _
  have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.div_mul_cancel he)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_ofNat] at h
  exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr h

/-- A quadratic lower bound for the exact second transition. -/
theorem second_degree_third {N : ℕ} (hn : 9 ≤ N) :
    (N : ℝ)^2 / 3 ≤ (secondDegree N : ℝ) := by
  rw [second_degree_real hn]
  have h : (9 : ℝ) ≤ N := by exact_mod_cast hn
  nlinarith

/-- The entire closed power range lies strictly below the second transition. -/
theorem sharp_window {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^(2-ε) < (secondDegree N : ℝ) := by
  obtain ⟨M,hM⟩ := eventual_power 3 hε
  filter_upwards [eventually_ge_atTop 9, eventually_ge_atTop M] with N hn hm
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_sub hp,Real.rpow_two]
  exact (div_lt_div_of_pos_left (by positivity) (by norm_num) (hM N hm)).trans_le
    (second_degree_third hn)

/-- For fixed alphabets a single basis attains the costs at all real
thresholds in the power range, including its upper endpoint. -/
theorem sharp_power_order [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    (HS : MatrixSpectrumInput) (hd : ∀ i, 1 < Fintype.card (I i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∃ B : OrderedBasis (fun i => Fin N → I i), (∀ j, rank (B j) = 1) ∧
        ∀ t : ℝ, 1 ≤ t → t ≤ (N : ℝ)^(2-ε) →
          t < (secondDegree N : ℝ) ∧
          prefixCost (fullFamily.{u} I N) B t = wordCost.{u} I N t ∧
          wordCost.{u} I N t = firstFormula I N t := by
  filter_upwards [eventually_ge_atTop 9,
    eventually_ge_atTop (min (Fintype.card (I false)) (Fintype.card (I true)) + 2),
    sharp_window hε] with N hn hu hw
  cases N with
  | zero => omega
  | succ h =>
    obtain ⟨B,hB,hcost⟩ := (sharp_transition.{u} HS hn hd hu).1
    exact ⟨B,hB,fun t ht htop => ⟨htop.trans_lt hw,hcost t ht (htop.trans_lt hw)⟩⟩

end CommonGeneratorThresholds
