module

public import CommonGeneratorThresholds.MatrixWindowSharp

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical
universe u

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {h : ℕ} {K : Type*} [Field K] [CharZero K] {t : ℝ} (Z : ∀ i, Reference (I i) h)

include Z in
/-- A single order covers both stages. The comparison uses only the
rational hull at each threshold. -/
theorem sharp_order (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1) :
    ∃ B : OrderedBasis (fun i => Fin (h+1) → I i), (∀ j, rank (B j) = 1) ∧
      ∀ t : ℝ, 1 ≤ t → t < (secondDegree (h+1) : ℝ) →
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
    rw [← hull_le,sharp_hull Z HS hn hu ht ht',Submodule.span_le,firstList_test]
    constructor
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

theorem sharp_transition (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, 1 < Fintype.card (I i))
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1) :
    (∃ B : OrderedBasis (fun i => Fin (h+1) → I i), (∀ j, rank (B j) = 1) ∧
      ∀ t : ℝ, 1 ≤ t → t < (secondDegree (h+1) : ℝ) →
        prefixCost (fullFamily.{u} I (h+1)) B t = wordCost.{u} I (h+1) t ∧
        wordCost.{u} I (h+1) t = firstFormula I (h+1) t) ∧
    (∀ s : ℝ, s < (h : ℝ) → wordCost.{u} I (h+1) s < wordCost.{u} I (h+1) h) ∧
    (∀ s : ℝ, s < (secondDegree (h+1) : ℝ) →
      wordCost.{u} I (h+1) s < wordCost.{u} I (h+1) (secondDegree (h+1))) := by
  let z (i) := references (I i) h
  have hh : 1 ≤ h := by omega
  obtain ⟨L,_,f,b,⟨D⟩,⟨E⟩⟩ := HS I (h+1) hn
  refine ⟨sharp_order z HS hn hu,fun s hs => ?_,fun _ hs => sharp_jump D E hn hd hs⟩
  rw [schur_strict D hs.le]
  have hm := E.standard_degree.trans (Nat.add_sub_cancel h 1)
  refine ⟨E.standard,by rw [hm]; exact hs,by rw [hm],fun i => ?_⟩
  rw [(specht_multiplicity E i).2,← card_extra (z i)]
  exact Fintype.card_pos_iff.mpr (extra_nonempty _ (hd i) hh)

theorem sharp_binary_recovery (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) = 2) :
    wordCost.{u} I (h+1) h = (h+2)^2 + multRank h h h ∧
    wordCost.{u} I (h+1) (h+1) = wordCost.{u} I (h+1) h ∧
    wordCost.{u} I (h+1) h - (h+2)^2 = multRank h h h := by
  have hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1 := by
    rw [hd,hd]; omega
  obtain ⟨_,_,he⟩ := sharp_order.{u} (fun i => references (I i) h) HS hn hu
  have hw : (h:ℝ)+1 < (secondDegree (h+1) : ℝ) := by exact_mod_cast second_degree_gt hn
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have ha := (he h hh (by linarith)).2.trans (binary_formula hd h le_rfl)
  have hb := (he (h+1) (by linarith) hw).2.trans (binary_formula hd h (by linarith))
  exact ⟨ha,hb.trans ha.symm,by rw [ha,Nat.add_sub_cancel_left]⟩

end CommonGeneratorThresholds
