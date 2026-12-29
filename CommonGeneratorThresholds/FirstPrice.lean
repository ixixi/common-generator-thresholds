module

public import CommonGeneratorThresholds.FirstSpace

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u
variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] {h n : ℕ} {t : ℝ} (Z : ∀ i, Reference (I i) h)

def firstFormula (I : Bool → Type) [∀ i, Fintype (I i)] (n : ℕ) (t : ℝ) :=
  let a := Fintype.card (I false)
  let b := Fintype.card (I true)
  contents n a * contents n b +
    if ((n-1:ℕ):ℝ) ≤ t then multRank (letters n a) (n-1) (letters n b) else 0

theorem word_count_two (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (n : ℕ) :
    wordCount I n = contents n (Fintype.card (I false)) * contents n (Fintype.card (I true)) := by
  rw [wordCount,Fintype.card_pi,Fintype.prod_bool,card_contents,card_contents,mul_comm]

include Z in
theorem first_formula (t : ℝ) :
    firstFormula I (h+1) t = wordCount I (h+1) +
      if (h:ℝ) ≤ t then rank (multiplication ℚ (Marked Z) (Fin h)) else 0 := by
  rw [word_count_two,multRank_eq,Fintype.card_fin]
  simp only [firstFormula,Marked,card_extra,Nat.add_sub_cancel]

include Z in
theorem first_order (hn : Ready.{u} I 2 (h+1)) :
    ∃ B : OrderedBasis (fun i => Fin (h+1) → I i), (∀ j, rank (B j) = 1) ∧
      ∀ t : ℝ, 1 ≤ t → t < (firstWidth I (h+1) : ℝ)^2 →
        prefixCost (fullFamily.{u} I (h+1)) B t = wordCost.{u} I (h+1) t ∧
        wordCost.{u} I (h+1) t = firstFormula I (h+1) t := by
  let C := Finset.univ.image (constantUnit (I := I) (n := h+1) ℚ)
  have hC : C.card ≤ wordCount I (h+1) := Finset.card_image_le.trans (by simp [wordCount])
  have hcp (y) (hy : y ∈ C) : rank y = 1 := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    have he := constant_rank Z ℚ p
    rw [two_rank] at he
    exact_mod_cast he
  obtain ⟨T,⟨hp,hs⟩,hc⟩ := cover_of_slices (centered ℚ Z)
  have hT : T.card ≤ rank (multiplication ℚ (Marked Z) (Fin h)) :=
    hc.trans (assemble_upper (P := Blocks I h) (R := Marked Z) (J := Fin h)
      (W := fun i => Fin (h+1) → I i) (fun i => coordMap ℚ i (Z i)))
  let S (j : ℕ) := if j = 0 then C else C ∪ T
  have hmono : Monotone S := by
    intro a b hab
    unfold S
    split_ifs <;> first | exact Finset.Subset.refl _ | exact Finset.subset_union_left | omega
  have hpure (j) : ∀ y ∈ S j, rank y = 1 := by
    intro y hy
    unfold S at hy
    split at hy
    · exact hcp y hy
    exact (Finset.mem_union.mp hy).elim (hcp y) (hp y)
  obtain ⟨B,hB,hb⟩ := ordered_basis.{u} S hmono hpure 1
  refine ⟨B,hB,fun t ht ht' => ?_⟩
  have hl : firstFormula I (h+1) t ≤ wordCost.{u} I (h+1) t := by
    rw [first_formula Z]
    split_ifs with hh
    · exact first_lower Z ht hh
    rw [add_zero]
    exact word_price_lower _ _ ht
  let j : ℕ := if (h:ℝ) ≤ t then 1 else 0
  have hj : j ≤ 1 := by unfold j; split <;> omega
  have hcard : (S j).card ≤ firstFormula I (h+1) t := by
    rw [first_formula Z]
    by_cases hh : (h:ℝ) ≤ t
    · simpa only [j,S,hh,ite_true,one_ne_zero,ite_false] using
        (Finset.card_union_le C T).trans (Nat.add_le_add hC hT)
    simpa [j,S,hh] using hC
  have hs' : universalSpan (fullFamily.{u} I (h+1)) t (S j) := by
    apply first_cover Z hn ht'
    · intro p
      have he : constantUnit ℚ p ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ p)
      apply Submodule.subset_span
      exact hmono (Nat.zero_le j) (show constantUnit ℚ p ∈ S 0 from he)
    intro hh r
    have he : T ⊆ S j := by simp [S,j,hh]
    exact Submodule.span_mono (Finset.coe_subset.mpr he) (hs (Submodule.subset_span
      (Set.mem_range_self (f := centered ℚ Z) r)))
  have hu : prefixCost (fullFamily.{u} I (h+1)) B t ≤ firstFormula I (h+1) t :=
    (prefix_le (n := (S j).card) (fun K _ _ X hi hx =>
      hb j hj K (hs' K X hi hx))).trans hcard
  have hm := price_le_prefix (A := fullFamily.{u} I (h+1)) hB t
  exact ⟨le_antisymm (hu.trans hl) hm,le_antisymm (hm.trans hu) hl⟩

theorem first_transition (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] :
    ∀ᶠ n in atTop, ∃ B : OrderedBasis (fun i => Fin n → I i), (∀ j, rank (B j) = 1) ∧
      ∀ t : ℝ, 1 ≤ t → t < (firstWidth I n : ℝ)^2 →
        prefixCost (fullFamily.{u} I n) B t = wordCost.{u} I n t ∧
        wordCost.{u} I n t = firstFormula I n t := by
  filter_upwards [eventually_ready.{u} I 2,eventually_ge_atTop 1] with n hn h
  cases n
  · omega
  exact first_order (fun i => references _ _) hn

end CommonGeneratorThresholds
