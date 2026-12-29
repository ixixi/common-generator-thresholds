module

public import CommonGeneratorThresholds.MatrixWindow
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical
universe u

variable {L : Type} [Fintype L] {f : L → ℕ} {b : L → Bool → ℕ}
    {I : Bool → Type} [∀ i, Fintype (I i)] {n : ℕ} {K : Type*} [Field K]
    (D : SchurData I n f b) {s t : ℝ}

variable [CharZero K]

def schurCast (D : SchurData I n f b) (K : Type*) [Field K] [CharZero K]
    (i : Bool) (y : SchurLeg f b i) (x : Fin n → I i) :=
  algebraMap ℚ K (D.coord i (Pi.single x 1) y)

omit [Fintype L] in
theorem schur_project (X : (∀ i, Fin n → I i) → K) (φ : K →ₗ[ℚ] ℚ)
    (y : ∀ i, SchurLeg f b i) :
    φ (localMap X (schurCast D K) y) = schurRead D (φ ∘ X) y := by
  simp only [localMap,schurCast,schurRead,induce,map_sum,← map_prod,
    LinearEquiv.coe_coe,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  congr!

/-- Every cross-label entry vanishes over the input field itself. -/
theorem schur_off_field {X : (∀ i, Fin n → I i) → K} (hi : Invariant X)
    (x : ∀ i, SchurLeg f b i) (h : (x false).1 ≠ (x true).1) :
    localMap X (schurCast D K) x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro ψ
  rw [schur_project]
  exact schur_off D (fun σ y => congrArg ψ (hi σ y)) x h

/-- On every equal-label copy pair the same scalar appears on the
whole diagonal, even if a chosen rational projection kills it. -/
theorem schur_copy_field {X : (∀ i, Fin n → I i) → K} (hi : Invariant X)
    (c : SchurCell b) (r : Fin (f c.1)) :
    let Z := localMap X (schurCast D K)
    let g : ∀ i, Fin (f c.1) → SchurLeg f b i := fun i j => ⟨c.1,c.2 i,j⟩
    pull Z g = Z (schurPlace c (fun _ => r)) • equalityMatrix K (Fin (f c.1)) := by
  intro Z g
  let a := Z (schurPlace c (fun _ => r))
  funext j
  change Z (schurPlace c j) = a * _
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro ψ
  obtain ⟨v,hv⟩ := schur_diagonal D
    (X := ψ ∘ X) (fun σ x => congrArg ψ (hi σ x)) c
  rw [map_sub]
  have hj := hv j
  have hr := hv (fun _ => r)
  rw [← schur_project] at hj hr
  change ψ (Z (schurPlace c j)) = _ at hj
  change ψ a = _ at hr
  by_cases h : j false = j true <;> simp [h] at hj hr <;>
    simp [equalityMatrix,h,hj,hr]

/-- A nonzero scalar copy gives a full identity minor over the input field. -/
theorem schur_minor {X : (∀ i, Fin n → I i) → K} (hi : Invariant X)
    (c : SchurCell b) (r : Fin (f c.1)) (φ : K →ₗ[ℚ] ℚ)
    (hn : schurRead D (φ ∘ X) (schurPlace c (fun _ => r)) ≠ 0) :
    f c.1 ≤ rank X := by
  let Z := localMap X (schurCast D K)
  let g : ∀ i, Fin (f c.1) → SchurLeg f b i := fun i j => ⟨c.1,c.2 i,j⟩
  let a := Z (schurPlace c (fun _ => r))
  have ha : a ≠ 0 := by
    rw [← schur_project] at hn
    exact fun h => hn ((congrArg φ h).trans (map_zero φ))
  have he : pull Z g = a • equalityMatrix K (Fin (f c.1)) :=
    schur_copy_field D hi c r
  have hr := (rank_smul (pull Z g) a⁻¹).trans ((rank_pull _ _).trans (localMap_rank _ _))
  rw [he,inv_smul_smul₀ ha,(matrix_rank _).1] at hr
  have hi' : asMatrix (equalityMatrix K (Fin (f c.1))) =
      (1 : Matrix (Fin (f c.1)) (Fin (f c.1)) K) := by
    ext j k
    by_cases h : j = k <;> simp [asMatrix,equalityMatrix,both,Matrix.one_apply,h]
  rwa [hi',Matrix.rank_one,Fintype.card_fin] at hr

abbrev AllowedCell (b : L → Bool → ℕ) (f : L → ℕ) (t : ℝ) :=
  {c : SchurCell b // (f c.1 : ℝ) ≤ t}

abbrev schurSlice (D : SchurData I n f b) (t : ℝ) (c : AllowedCell b f t) :=
  schurWrite D (schurUnit ℚ f c.val)

theorem schur_expansion {X : (∀ i, Fin n → I i) → K} (hi : Invariant X)
    (hx : asymptoticRank X ≤ t) (φ : K →ₗ[ℚ] ℚ) :
    φ ∘ X ∈ Submodule.span ℚ (Set.range (schurSlice D t)) := by
  let Y := schurRead D (φ ∘ X)
  let r : ∀ c : SchurCell b, Fin (f c.1) := fun c => ⟨0,D.positive _⟩
  let a : SchurCell b → ℚ := fun c => Y (schurPlace c (fun _ => r c))
  have hi' : Invariant (φ ∘ X) := fun σ x => congrArg φ (hi σ x)
  have ht (c : SchurCell b) (hc : a c ≠ 0) : (f c.1 : ℝ) ≤ t := by
    rw [two_rank] at hx
    exact (Nat.cast_le.mpr (schur_minor D hi c (r c) φ hc)).trans hx
  have he : Y = ∑ c : SchurCell b, a c • schurUnit ℚ f c := by
    funext x
    rw [Finset.sum_apply]
    by_cases h : (x false).1 = (x true).1
    · obtain ⟨c,j,rfl⟩ := schur_place_decomp x h
      rw [Fintype.sum_eq_single c]
      · obtain ⟨v,hv⟩ := schur_diagonal D hi' c
        have ha : a c = v := (hv (fun _ => r c)).trans (ite_eq_left rfl)
        change schurRead D (φ ∘ X) (schurPlace c j) = _
        by_cases hj : j false = j true <;>
          simp [hv j,ha,schur_evaluate,equalityMatrix,hj]
      intro d hd
      simp [schur_evaluate,Ne.symm hd]
    have hoff : Y x = 0 := by
      change schurRead D (φ ∘ X) x = 0
      rw [← schur_project,schur_off_field D hi x h,map_zero]
    rw [hoff]
    exact (Finset.sum_eq_zero fun c _ => by simp [schur_different ℚ c x h]).symm
  let W := applyLinear (fun i => (D.coord i).symm.toLinearMap)
  have hw : W Y = φ ∘ X := schur_expand D.coord _
  rw [← hw,he,map_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases hc : a c = 0
  · simp [hc]
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c,ht c hc⟩,rfl⟩)

theorem schur_hull :
    hull (fullFamily.{u} I n) t = Submodule.span ℚ (Set.range (schurSlice D t)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨K,_,_,X,φ,hi,hx,rfl⟩
    exact schur_expansion D hi hx φ
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  apply rational_word_mem (schur_witness D c.val)
  rw [two_rank]
  exact (Nat.cast_le.mpr ((embedding _ (fun i => (D.coord i).symm.toLinearMap)
    (fun i => (D.coord i).symm.injective)).1.trans (schur_unit_rank ℚ f c.val)).le).trans c.property

include D in
theorem schur_price (t : ℝ) : wordCost.{u} I n t = rank (schurSum b f t) := by
  unfold wordCost price
  rw [schur_hull D,commonCost_eq_rank]
  exact slice_embedding (fun i => (D.coord i).symm.toLinearMap)
    (fun i => (D.coord i).symm.injective)
    (fun c : AllowedCell b f t => schurUnit ℚ f c.val)

end CommonGeneratorThresholds
