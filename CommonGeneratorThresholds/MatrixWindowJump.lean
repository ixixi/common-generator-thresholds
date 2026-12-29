module

public import CommonGeneratorThresholds.MatrixWindowHull

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical
universe u

variable {L : Type} [Fintype L] {f : L → ℕ} {b : L → Bool → ℕ}
    {I : Bool → Type} [∀ i, Fintype (I i)] {n : ℕ} {K : Type*} [Field K]
    (D : SchurData I n f b) {s t : ℝ}

theorem schur_independent (hf : ∀ l, 0 < f l) :
    LinearIndependent ℚ (schurUnit ℚ f (b := b)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha c
  have he := congrFun ha (schurPlace (f := f) c (fun _ => ⟨0,hf _⟩))
  simpa [Finset.sum_apply,schur_evaluate,equalityMatrix] using he

theorem schur_count (b : L → Bool → ℕ) (p : L → Prop) [DecidablePred p] :
    Fintype.card {c : SchurCell b // p c.1} =
      ∑ l, if p l then b l false * b l true else 0 := by
  rw [Fintype.card_subtype]
  have he := Finset.natCast_card_filter (R := ℕ) (fun c : SchurCell b => p c.1) Finset.univ
  rw [Nat.cast_id,Fintype.sum_sigma] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : p l <;> simp [h,Fintype.card_pi,mul_comm]

include D in
theorem schur_dimension (t : ℝ) :
    finrank ℚ (hull (fullFamily.{u} I n) t) =
      ∑ l, if (f l : ℝ) ≤ t then b l false * b l true else 0 := by
  have hi : LinearIndependent ℚ (schurSlice D t) := by
    apply LinearIndependent.of_comp
      (applyLinear (fun i => (D.coord i).toLinearMap))
    have he : applyLinear (fun i => (D.coord i).toLinearMap) ∘ schurSlice D t =
        schurUnit ℚ f ∘ (Subtype.val : AllowedCell b f t → SchurCell b) := by
      funext c
      exact schur_expand (fun i => (D.coord i).symm) _
    rw [he]
    exact (schur_independent D.positive).comp _ Subtype.val_injective
  rw [schur_hull D,finrank_span_eq_card hi]
  exact schur_count _ (fun l => (f l : ℝ) ≤ t)

/-- Erase rows of later summands. -/
def schurMask (b : L → Bool → ℕ) (f : L → ℕ) (s : ℝ) :
    ((∀ i, SchurLeg f b i) → ℚ) →ₗ[ℚ] ((∀ i, SchurLeg f b i) → ℚ) where
  toFun Y x := if (f (x false).1 : ℝ) ≤ s then Y x else 0
  map_add' _ _ := by funext x; simp; split <;> simp
  map_smul' _ _ := by funext x; simp

theorem schur_mask_rank (s : ℝ) (X : (∀ i, SchurLeg f b i) → ℚ) :
    rank (schurMask b f s X) ≤ rank X := by
  obtain ⟨a,u,hu⟩ := rank_spec X
  refine rank_le ⟨a,fun k i x => if i = true ∨ (f x.1 : ℝ) ≤ s then u k i x else 0,fun x => ?_⟩
  by_cases h : (f (x false).1 : ℝ) ≤ s <;> simp [schurMask,h,hu]

omit [Fintype L] in
theorem schur_mask_unit (s : ℝ) (c : SchurCell b) :
    schurMask b f s (schurUnit ℚ f c) =
      if (f c.1 : ℝ) ≤ s then schurUnit ℚ f c else 0 := by
  funext x
  by_cases h : ∃ j, x = schurPlace (f := f) c (fun _ => j)
  · obtain ⟨j,rfl⟩ := h
    by_cases he : (f c.1 : ℝ) ≤ s <;> simp [schurMask,he,schurPlace]
  by_cases he : (f c.1 : ℝ) ≤ s <;> simp [schurMask,schurUnit,h,he]

include D in
theorem schur_growth (hst : s ≤ t) :
    wordCost.{u} I n s + (∑ l, if s < (f l : ℝ) ∧ (f l : ℝ) ≤ t then b l false * b l true else 0)
      ≤ wordCost.{u} I n t := by
  let V (r : ℝ) : AllowedCell b f r → _ := fun c => schurUnit ℚ f c.val
  let p := fun l => s < (f l : ℝ) ∧ (f l : ℝ) ≤ t
  let U := fun c : {c : SchurCell b // p c.1} => schurUnit ℚ f c.val
  have hi : LinearIndependent ℚ U := (schur_independent D.positive).comp _ Subtype.val_injective
  have hz (c) : schurMask b f s (U c) = 0 := by
    rw [show U c = schurUnit ℚ f c.val from rfl,schur_mask_unit,ite_eq_right c.property.1.not_ge]
  obtain ⟨S,⟨hp,hs⟩,hc⟩ := cover_of_slices (V t)
  have hu (c) : U c ∈ Submodule.span ℚ (S : Set _) :=
    hs (Submodule.subset_span ⟨⟨c.val,c.property.2⟩,rfl⟩)
  have hv (c) : V s c ∈ Submodule.span ℚ (S : Set _) :=
    hs (Submodule.subset_span ⟨⟨c.val,c.property.trans hst⟩,rfl⟩)
  have he : (fun c => schurMask b f s (V s c)) = V s := by
    funext c
    exact (schur_mask_unit s c.val).trans (ite_eq_left c.property)
  have h := (separated_cover U (V s) _ hi hz (schur_mask_rank _) S hp hu hv).trans hc
  rw [he,schur_count b p,add_comm] at h
  rw [schur_price D,schur_price D]
  exact h

include D in
theorem schur_strict (hst : s ≤ t) :
    wordCost.{u} I n s < wordCost.{u} I n t ↔
      ∃ l, s < (f l : ℝ) ∧ (f l : ℝ) ≤ t ∧ ∀ i, 0 < b l i := by
  constructor
  · intro hh
    by_contra hn
    have he : hull (fullFamily.{u} I n) s = hull (fullFamily.{u} I n) t := by
      apply le_antisymm (hull_mono _ hst)
      rw [schur_hull D,schur_hull D]
      apply Submodule.span_mono
      rintro _ ⟨c,rfl⟩
      have hc : (f c.val.1 : ℝ) ≤ s :=
        le_of_not_gt fun h => hn ⟨_,h,c.property,fun i => (c.val.2 i).isLt.bot_lt⟩
      exact ⟨⟨c.val,hc⟩,rfl⟩
    unfold wordCost price at hh
    rw [he] at hh
    exact (lt_irrefl _ hh)
  rintro ⟨l,h₁,h₂,h₃⟩
  apply lt_of_lt_of_le _ (schur_growth D hst)
  apply Nat.lt_add_of_pos_right
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨l,Finset.mem_univ _,by rw [ite_eq_left ⟨h₁,h₂⟩]; exact Nat.mul_pos (h₃ _) (h₃ _)⟩

end CommonGeneratorThresholds
