module

public import CommonGeneratorThresholds.MultiWindowFirstBlock

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Requests Equiv Module
open scoped Classical
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h n : ℕ} {t : ℝ}
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {Z : ∀ i, Reference (I i) h}

omit [DecidableEq ι] in
theorem no_marks (hh : 3 ≤ h) (ht : t < (h:ℝ)) {q : Label Z} (ha : Admissible t q) :
    marks q = ∅ := by
  apply Finset.card_eq_zero.mp
  by_contra he
  obtain ⟨hne,hb⟩ := ha
  refine (hb.trans_lt ht).not_ge ?_
  simp only [degree,he,hne,ite_false]
  split_ifs
  · exact le_rfl
  · exact (beta_bounds hh).1
  exact Nat.cast_le.mpr (Nat.le_succ _)

omit [DecidableEq ι] in
theorem window_low (hh : 3 ≤ h) (ht : t < (h:ℝ))
    {X : (∀ i, Fin (h+1) → I i) → K} (hx : X ∈ window K Z t)
    {x y : ∀ i, Fin (h+1) → I i} (he : ∀ i, profile (x i) = profile (y i)) :
    X x = X y := by
  unfold window at hx
  induction hx using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨q,rfl⟩ := hX
    have hm := no_marks hh ht q.property
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    have hi : i ∉ marks q.val := by simp [hm]
    cases hs : q.val i with
    | inl p => simp [factor,he i]
    | inr u => simp [marks,hs] at hi
  | zero => rfl
  | add X Y _ _ hx hy => exact congrArg₂ (· + ·) hx hy
  | smul c X _ hx => exact congrArg (c • ·) hx

theorem invariant_low [∀ i, Nonempty (I i)] [CharZero K]
    (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) {p : ∀ i, Sym (I i) (h+1)}
    {X : (∀ i, Content (p i)) → K} (hi : contentInvariant p X) (hx : asymptoticRank X < h) :
    ∃ a, X = fun _ => a := by
  have hp : asymptoticRank (pad p X) < (h:ℝ) := by rwa [(pad_ranks p X).2]
  have hu : (h:ℝ) < secondDegree (h+1) :=
    Nat.cast_lt.mpr (lt_trans (Nat.lt_succ_self h) (second_degree_gt hn))
  have hm := window_contains (fun i => references (I i) h) HS hn hd
    (hp.trans hu) (pad_invariant p hi) le_rfl
  let y : ∀ i, Content (p i) := fun i => ⟨rep _,profile_rep _⟩
  refine ⟨X y,funext fun x => ?_⟩
  exact (congrFun (unpad p X) x).symm.trans
    ((window_low (by omega) hp hm (x := fun i => (x i).val) (y := fun i => (y i).val)
      (fun i => (x i).property.trans (y i).property.symm)).trans (congrFun (unpad p X) y))

theorem block_constant_price (p : ∀ i, Sym (I i) n) (ht : 1 ≤ t)
    (hl : ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Content (p i)) → K),
      contentInvariant p X → asymptoticRank X ≤ t → ∃ a, X = fun _ => a) :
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
  obtain ⟨a,rfl⟩ := hl K X hX hx
  have he : (fun _ : ∀ i, Content (p i) => a) = a • (algebraMap ℚ K ∘ v) := by ext; simp [v]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,Finset.mem_singleton_self _,rfl⟩)

theorem single_block_price {p : ∀ i, Sym (I i) n} (hp : ¬ mixedPair p) (ht : 1 ≤ t) :
    price (blockFamily.{u} p) t = 1 :=
  block_constant_price p ht (fun _ _ _ _ hi _ => single_orbit hp hi)

theorem low_block_price [∀ i, Nonempty (I i)] (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (p : ∀ i, Sym (I i) (h+1))
    (ht : 1 ≤ t) (hu : t < (h:ℝ)) : price (blockFamily.{u} p) t = 1 :=
  block_constant_price p ht (fun _ _ _ _ hi hx => invariant_low HS hn hd hi (hx.trans_lt hu))

end CommonGeneratorThresholds.Multi
