module

public import CommonGeneratorThresholds.Projection

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u
variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {h n : ℕ} {K : Type u} [Field K] [CharZero K] {t : ℝ}
    (Z : ∀ i, Reference (I i) h)

theorem constants_independent (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (n : ℕ) : LinearIndependent ℚ (constantUnit (I := I) (n := n) ℚ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have he := congrFun hc (fun i => rep (p i))
  simpa [Finset.sum_apply,constantUnit,profile_rep] using he

omit [∀ i, Fintype (I i)] in
theorem cast_constant (K : Type*) [Field K] [CharZero K] (p : ∀ i, Sym (I i) n) :
    algebraMap ℚ K ∘ constantUnit ℚ p = constantUnit K p := by
  funext x
  simp only [Function.comp_apply,constantUnit]
  split <;> simp

def firstList (K : Type*) [Field K] (Z : ∀ i, Reference (I i) h) (t : ℝ) :=
  (Finset.univ.image (constantUnit (I := I) (n := h+1) K)) ∪
    if (h:ℝ) ≤ t then Finset.univ.image (centered K Z) else ∅

omit [CharZero K] in
theorem firstList_test (S : Submodule K ((∀ i, Fin (h+1) → I i) → K)) :
    (firstList K Z t : Set ((∀ i, Fin (h+1) → I i) → K)) ⊆ (S : Set _) ↔
      (∀ p : ∀ i, Blocks I h i, constantUnit K p ∈ S) ∧ ((h:ℝ) ≤ t → ∀ r, centered K Z r ∈ S) := by
  constructor
  · intro hs
    refine ⟨fun p => hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))),
      fun hh r => hs (Finset.mem_union_right _ ?_)⟩
    rw [ite_eq_left hh]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  rintro ⟨hp,hr⟩ y hy
  rcases Finset.mem_union.mp hy with hy|hy
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    exact hp p
  split at hy
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hy
    exact hr (by assumption) r
  simp at hy

variable [∀ i, Nonempty (I i)]

theorem first_contains (hn : Ready.{u} I 2 (h+1)) (ht : t < (firstWidth I (h+1) : ℝ)^2)
    (S : Submodule K ((∀ i, Fin (h+1) → I i) → K))
    (hp : ∀ p : ∀ i, Blocks I h i, constantUnit K p ∈ S) (hr : (h:ℝ) ≤ t → ∀ r, centered K Z r ∈ S)
    {X : (∀ i, Fin (h+1) → I i) → K} (hi : Invariant X) (hx : asymptoticRank X ≤ t) :
    X ∈ S := by
  obtain ⟨⟨A,D⟩,rfl⟩ := first_normal Z hn hi (hx.trans_lt ht)
  have hp' (p) : morph K Z (elem K p,0) ∈ S := by rw [morph_left]; exact hp p
  by_cases hh : (h:ℝ) ≤ t
  · exact assemble_le _ S hp' (hr hh) _
  have hd : D = 0 := by
    by_contra hne
    have hd : 1 ≤ rank D := Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp hne)
    rw [two_rank,morph_rank] at hx
    exact hh ((Nat.cast_le.mpr ((Nat.le_mul_of_pos_right h hd).trans (Nat.le_add_left _ _))).trans hx)
  rw [hd]
  exact assemble_first_le _ S hp' _

theorem first_space (K : Type u) [Field K] [CharZero K] (hn : Ready.{u} I 2 (h+1))
    (ht : 1 ≤ t) (ht' : t < (firstWidth I (h+1) : ℝ)^2) :
    Submodule.span K {X : (∀ i, Fin (h+1) → I i) → K | Invariant X ∧ asymptoticRank X ≤ t} =
      Submodule.span K (firstList K Z t : Set _) := by
  refine le_antisymm (Submodule.span_le.mpr fun X hx => ?_) (Submodule.span_le.mpr ?_)
  · have hs := (firstList_test Z (t := t) (Submodule.span K (firstList K Z t : Set _))).mp
      (fun _ hy => Submodule.subset_span hy)
    exact first_contains Z hn ht' _ hs.1 hs.2 hx.1 hx.2
  rw [firstList_test]
  exact ⟨fun p => Submodule.subset_span ⟨constant_invariant _ _, (constant_rank Z K p).le.trans ht⟩,
    fun hh r => Submodule.subset_span ⟨centered_invariant _ _ _,(centered_rank Z K r).le.trans hh⟩⟩

theorem first_cover (hn : Ready.{u} I 2 (h+1)) (ht' : t < (firstWidth I (h+1) : ℝ)^2)
    (S : Finset ((∀ i, Fin (h+1) → I i) → ℚ))
    (hp : ∀ p : ∀ i, Blocks I h i, constantUnit ℚ p ∈ Submodule.span ℚ (S : Set _))
    (hr : (h:ℝ) ≤ t → ∀ r, centered ℚ Z r ∈ Submodule.span ℚ (S : Set _)) :
    universalSpan (fullFamily.{u} I (h+1)) t S := by
  intro K _ _ X hi hx
  exact first_contains Z hn ht' _ (fun p => cast_constant K p ▸ rational_extend K (hp p))
    (fun hh r => cast_centered Z K r ▸ rational_extend K (hr hh r)) hi hx

omit [∀ i, Nonempty (I i)] in
theorem first_in_hull (ht : 1 ≤ t) :
    (firstList ℚ Z t : Set ((∀ i, Fin (h+1) → I i) → ℚ)) ⊆ (hull (fullFamily.{u} I (h+1)) t : Set _) := by
  rw [firstList_test]
  refine ⟨fun p => of_lift ((constant_rank Z ℚ p).le.trans ht) ?_,
    fun hh r => of_lift ((centered_rank Z ℚ r).le.trans hh) ?_⟩
  · intro K _ _; rw [cast_constant]; exact constant_invariant _ _
  intro K _ _; rw [cast_centered]; exact centered_invariant _ _ _

theorem first_hull (hn : Ready.{u} I 2 (h+1)) (ht : 1 ≤ t)
    (ht' : t < (firstWidth I (h+1) : ℝ)^2) :
    hull (fullFamily.{u} I (h+1)) t = Submodule.span ℚ (firstList ℚ Z t : Set _) := by
  have hs := (firstList_test Z (t := t) (Submodule.span ℚ (firstList ℚ Z t : Set _))).mp
    (fun _ hy => Submodule.subset_span hy)
  exact le_antisymm (hull_le.mpr (first_cover Z hn ht' _ hs.1 hs.2))
    (Submodule.span_le.mpr (first_in_hull Z ht))

omit [∀ i, Nonempty (I i)] in
theorem first_lower (ht : 1 ≤ t) (hh : (h:ℝ) ≤ t) :
    wordCount I (h+1) + rank (multiplication ℚ (Marked Z) (Fin h)) ≤
      wordCost.{u} I (h+1) t := by
  obtain ⟨S,hp,hs,hc⟩ := price_spec (fullFamily.{u} I (h+1)) t
  have hu := ((firstList_test Z (t := t) _).mp (first_in_hull.{u} Z ht))
  obtain ⟨π,hz,hv,hr⟩ := undo_first (P := Blocks I h) (R := Marked Z) (J := Fin h)
    (W := fun i => Fin (h+1) → I i) (fun i => coordMap ℚ i (Z i))
    (fun i => coord_injective _ _ _)
  have hz' (p : ∀ i, Blocks I h i) : π (constantUnit ℚ p) = 0 := by rw [← morph_left Z]; exact hz p
  have he : (fun r => π (centered ℚ Z r)) = joint (Marked Z) (equalityMatrix ℚ (Fin h)) := funext hv
  have hl := separated_cover _ _ π (constants_independent I (h+1)) hz' hr S hp
    (fun p => hull_le.mpr hs (hu.1 p)) (fun r => hull_le.mpr hs (hu.2 hh r))
  rw [he,hc] at hl
  exact hl

end CommonGeneratorThresholds
