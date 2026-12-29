module

public import CommonGeneratorThresholds.MatrixWindowDegree

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical
universe u

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {h : ℕ} {K : Type*} [Field K] [CharZero K] {t : ℝ} (Z : ∀ i, Reference (I i) h)

omit [∀ i, Nonempty (I i)] in
theorem morph_injective (hh : 0 < h) : Function.Injective (morph ℚ Z) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨A,B⟩ he
  have hr := morph_rank Z (K := ℚ) (A,B)
  rw [he,(rank_zero_iff _).mpr rfl] at hr
  change 0 = rank A + h * rank B at hr
  have hx := Nat.eq_zero_of_add_eq_zero_right hr.symm
  have hy := (mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hr.symm)).resolve_left hh.ne'
  exact Prod.ext ((rank_zero_iff A).mp hx) ((rank_zero_iff B).mp hy)

theorem morph_dimension (hh : 0 < h) :
    finrank ℚ (LinearMap.range (morph ℚ Z)) =
      contents (h+1) (Fintype.card (I false)) * contents (h+1) (Fintype.card (I true)) +
      letters (h+1) (Fintype.card (I false)) * letters (h+1) (Fintype.card (I true)) := by
  rw [LinearMap.finrank_range_of_inj (morph_injective Z hh),finrank_prod,
    finrank_pi,finrank_pi,Fintype.card_pi,Fintype.card_pi,Fintype.prod_bool,Fintype.prod_bool]
  simp only [Blocks,Marked,card_contents,card_extra]
  ring

omit [∀ i, Nonempty (I i)] in
theorem morph_span (hh : (h : ℝ) ≤ t) :
    Submodule.span ℚ (firstList ℚ Z t : Set _) = LinearMap.range (morph ℚ Z) := by
  apply le_antisymm
  · rw [Submodule.span_le,firstList_test]
    exact ⟨fun p => ⟨_,morph_left Z _ p⟩,fun _ _ => ⟨_,rfl⟩⟩
  let S := Submodule.span ℚ (firstList ℚ Z t : Set ((∀ i, Fin (h+1) → I i) → ℚ))
  have hs := (firstList_test Z (t := t) S).mp (fun _ hy => Submodule.subset_span hy)
  rintro _ ⟨Y,rfl⟩
  have hp (p) : morph ℚ Z (elem ℚ p,0) ∈ S := by rw [morph_left]; exact hs.1 p
  exact assemble_le _ S hp (hs.2 hh) Y

theorem sharp_hull (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1)
    (ht : 1 ≤ t) (ht' : t < (secondDegree (h+1) : ℝ)) :
    hull (fullFamily.{u} I (h+1)) t = Submodule.span ℚ (firstList ℚ Z t : Set _) := by
  obtain ⟨L,_,f,b,⟨D⟩,⟨E⟩⟩ := HS I (h+1) hn
  symm
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (first_in_hull Z ht))
  rw [sharp_dimension D E hn hu ht ht',Nat.add_sub_cancel]
  by_cases hh : (h : ℝ) ≤ t
  · rw [ite_eq_left hh,morph_span Z hh,morph_dimension Z (by omega)]
  have he : (firstList ℚ Z t : Set _) = Set.range (constantUnit (I := I) (n := h+1) ℚ) := by
    simp [firstList,hh]
  rw [ite_eq_right hh,add_zero,he,finrank_span_eq_card (constants_independent _ _)]
  exact (word_count_two I (h+1)).symm.le

theorem sharp_space (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1)
    (ht : 1 ≤ t) (ht' : t < (secondDegree (h+1) : ℝ))
    {X : (∀ i, Fin (h+1) → I i) → K} (hi : Invariant X) (hx : asymptoticRank X ≤ t) :
    X ∈ Submodule.span K (firstList K Z t : Set _) := by
  have hS := (hull_le (A := fullFamily I (h+1)) (t := t)
    (S := firstList ℚ Z t)).mp (sharp_hull Z HS hn hu ht ht').le
  have hx' : X ∈ rationalSpan K (firstList ℚ Z t) := hS K X hi hx
  refine Submodule.span_mono ?_ hx'
  rintro _ ⟨y,hy,rfl⟩
  let : DecidableEq ℚ := fun a b => Classical.propDecidable (a = b)
  change algebraMap ℚ K ∘ y ∈ firstList K Z t
  rcases Finset.mem_union.mp hy with hy|hy
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    rw [cast_constant]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  split at hy
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hy
    rw [cast_centered]
    apply Finset.mem_union_right
    rw [ite_eq_left (by assumption)]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  simp at hy

theorem sharp_normal (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (_hd : ∀ i, 1 < Fintype.card (I i))
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1)
    {X : (∀ i, Fin (h+1) → I i) → K} (hi : Invariant X)
    (hx : asymptoticRank X < (secondDegree (h+1) : ℝ)) :
    ∃ Y, morph K Z Y = X := by
  have hh : (h : ℝ) < secondDegree (h+1) :=
    Nat.cast_lt.mpr (lt_trans (Nat.lt_succ_self _) (second_degree_gt hn))
  have ht : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hs := sharp_space Z HS hn hu (ht.trans (le_max_left _ (asymptoticRank X)))
    (max_lt hh hx) hi (le_max_right _ _)
  change X ∈ LinearMap.range (morph K Z)
  refine (Submodule.span_le.mpr ?_) hs
  rw [firstList_test]
  exact ⟨fun p => ⟨_,morph_left Z _ p⟩,fun _ _ => ⟨_,rfl⟩⟩

theorem sharp_witness (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, 1 < Fintype.card (I i))
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1) :
    ∃ X, Invariant X ∧ rank X = secondDegree (h+1) ∧ X ∉ LinearMap.range (morph ℚ Z) := by
  obtain ⟨L,_,f,b,⟨D⟩,⟨E⟩⟩ := HS I (h+1) hn
  have hh : (h : ℝ) < secondDegree (h+1) :=
    Nat.cast_lt.mpr (lt_trans (Nat.lt_succ_self _) (second_degree_gt hn))
  have he : hull (fullFamily.{0} I (h+1)) h = LinearMap.range (morph ℚ Z) :=
    (sharp_hull Z HS hn hu (by exact_mod_cast (show 1 ≤ h by omega)) hh).trans (morph_span Z le_rfl)
  have hj := sharp_jump.{0} D E hn hd hh
  have hw : ∃ c : AllowedCell b f (secondDegree (h+1)), schurSlice D _ c ∉
      hull (fullFamily.{0} I (h+1)) h := by
    by_contra! hc
    have hl : hull (fullFamily.{0} I (h+1)) (secondDegree (h+1)) ≤
        hull (fullFamily.{0} I (h+1)) h := by
      rw [schur_hull D]
      apply Submodule.span_le.mpr
      rintro _ ⟨c,rfl⟩
      exact hc c
    have h := le_antisymm hl (hull_mono _ hh.le)
    unfold wordCost price at hj
    rw [h] at hj
    exact lt_irrefl _ hj
  obtain ⟨c,hc⟩ := hw
  have hgt : h < f c.val.1 := by
    by_contra! hle
    rw [schur_hull D] at hc
    exact hc (Submodule.subset_span ⟨⟨c.val,Nat.cast_le.mpr hle⟩,rfl⟩)
  rw [he] at hc
  refine ⟨_,schur_witness D c.val,?_,hc⟩
  have he' : f c.val.1 = secondDegree (h+1) := by
    have hl : f c.val.1 ≤ secondDegree (h+1) := Nat.cast_le.mp c.property
    rcases E.degrees c.val.1 with h1|h1|h1 <;> omega
  exact ((embedding _ (fun i => (D.coord i).symm.toLinearMap)
    (fun i => (D.coord i).symm.injective)).1.trans (schur_unit_rank ℚ f c.val)).trans he'

end CommonGeneratorThresholds
