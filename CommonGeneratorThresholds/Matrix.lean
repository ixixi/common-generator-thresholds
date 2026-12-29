module

public import CommonGeneratorThresholds.Graphs
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Module
open scoped Classical

variable {P R : Bool → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (R i)]
  {K : Type*} [Field K] {J : Type} [Fintype J]

def both {P : Bool → Type} (x : P false) (y : P true) : ∀ i, P i
  | false => x
  | true => y

omit [∀ i, Fintype (P i)] in
theorem both_eta (p : ∀ i, P i) : both (p false) (p true) = p := by
  funext i
  cases i <;> rfl

def asMatrix (X : (∀ i, P i) → K) : Matrix (P false) (P true) K :=
  Matrix.of fun a b => X (both a b)

abbrev columns (X : (∀ i, P i) → K) :=
  Submodule.span K (Set.range (asMatrix X).col)

theorem matrix_rank (X : (∀ i, P i) → K) :
    rank X = (asMatrix X).rank ∧ asymptoticRank X = (asMatrix X).rank := by
  let W := columns X
  let B := Module.finBasis K W
  let v : P true → W := fun b => ⟨(asMatrix X).col b,Submodule.subset_span (Set.mem_range_self b)⟩
  have hr : rank X ≤ finrank K W := by
    let f : Fin (finrank K W) → ∀ i, P i → K := fun j i => match i with
      | false => (B j).val
      | true => fun b => B.repr (v b) j
    refine rank_le ⟨fun _ => 1,f,fun p => ?_⟩
    have hh := congrArg (fun a : W => a.val (p false)) (B.sum_repr (v (p true)))
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_eq_mul,v,Matrix.col_apply,asMatrix,Matrix.of_apply,both_eta] at hh
    simpa only [one_mul,Fintype.prod_bool,f,v,asMatrix] using hh.symm
  have hl : (finrank K W : ℝ) ≤ asymptoticRank X := by
    have he : W ≤ rows X false := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      cases isEmpty_or_nonempty (P false) with
      | inl h =>
        rw [show (asMatrix X).col b = 0 by funext a; exact isEmptyElim a]
        exact Submodule.zero_mem _
      | inr h =>
        refine Submodule.subset_span ⟨both (Classical.arbitrary _) b,?_⟩
        funext a
        exact congrArg X (show Function.update (both (Classical.arbitrary _) b) false a =
          both a b by funext i; cases i <;> simp [both])
    exact (Nat.cast_le.mpr (Submodule.finrank_mono he)).trans (rows_asymptotic _ _)
  rw [Matrix.rank_eq_finrank_span_cols]
  exact ⟨le_antisymm hr (Nat.cast_le (α := ℝ) |>.mp (hl.trans (asymptotic_le_rank _))),
    le_antisymm ((asymptotic_le_rank _).trans (Nat.cast_le.mpr hr)) hl⟩

theorem two_rank (X : (∀ i, P i) → K) : asymptoticRank X = rank X := by
  rw [(matrix_rank X).1,(matrix_rank X).2]

abbrev SplitLeg (P R : Bool → Type) (J : Type) (i : Bool) := P i ⊕ (R i × J)

def diagonalBlocks (A : (∀ i, P i) → K) (D : (∀ i, R i) → K) (J : Type)
    (x : ∀ i, SplitLeg P R J i) : K :=
  match x false, x true with
  | .inl a, .inl b => A (both a b)
  | .inr a, .inr b => if a.2 = b.2 then D (both a.1 b.1) else 0
  | _,_ => 0

def joinColumns (A : (∀ i, P i) → K) (D : (∀ i, R i) → K) (J : Type) :
    columns A × (J → columns D) →ₗ[K] (SplitLeg P R J false → K) where
  toFun v := Sum.elim v.1.val fun a => (v.2 a.2).val a.1
  map_add' _ _ := by funext x; cases x <;> rfl
  map_smul' _ _ := by funext x; cases x <;> rfl

omit [∀ i, Fintype (P i)] [∀ i, Fintype (R i)] [Fintype J] in
theorem join_injective (A : (∀ i, P i) → K) (D : (∀ i, R i) → K) (J : Type) :
    Function.Injective (joinColumns A D J) := by
  intro x y h
  exact Prod.ext (Subtype.ext (funext fun a => congrFun h (.inl a)))
    (funext fun j => Subtype.ext (funext fun b => congrFun h (.inr (b,j))))

omit [∀ i, Fintype (P i)] [∀ i, Fintype (R i)] in
theorem columns_blocks (A : (∀ i, P i) → K) (D : (∀ i, R i) → K) (J : Type) [Fintype J] :
    columns (diagonalBlocks A D J) = LinearMap.range (joinColumns A D J) := by
  let T := diagonalBlocks A D J
  let L : (P false → K) →ₗ[K] (SplitLeg P R J false → K) :=
    { toFun := fun v => Sum.elim v (fun _ => 0)
      map_add' := by intros; funext x; cases x <;> simp
      map_smul' := by intros; funext x; cases x <;> simp }
  let H (j : J) : (R false → K) →ₗ[K] (SplitLeg P R J false → K) :=
    { toFun := fun v => Sum.elim (fun _ => 0) (fun b => if b.2 = j then v b.1 else 0)
      map_add' := by intros; funext x; cases x <;> simp; split <;> simp
      map_smul' := by intros; funext x; cases x <;> simp }
  have hl (b : P true) : (asMatrix T).col (.inl b) = L ((asMatrix A).col b) := by
    funext x
    cases x <;> rfl
  have hh (b : R true) (j : J) : (asMatrix T).col (.inr (b,j)) = H j ((asMatrix D).col b) := by
    funext x
    cases x <;> rfl
  apply le_antisymm
  · change columns T ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    rcases b with b|⟨b,j⟩
    · refine ⟨(⟨(asMatrix A).col b,Submodule.subset_span (Set.mem_range_self b)⟩,0),?_⟩
      rw [hl]
      funext x
      cases x <;> rfl
    refine ⟨(0,Pi.single j ⟨(asMatrix D).col b,Submodule.subset_span (Set.mem_range_self b)⟩),?_⟩
    rw [hh]
    funext x
    cases x with
    | inl => rfl
    | inr a =>
      by_cases h : a.2 = j <;> simp [joinColumns,H,h,Pi.single_apply]
  have hL : columns A ≤ (columns T).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨_,hl b⟩
  have hH (j) : columns D ≤ (columns T).comap (H j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨_,hh b j⟩
  rintro _ ⟨v,rfl⟩
  have he : joinColumns A D J v = L v.1.val + ∑ j, H j (v.2 j).val := by
    funext x
    cases x <;> simp [joinColumns,L,H,Finset.sum_apply]
  rw [he]
  exact Submodule.add_mem _ (hL v.1.property)
    (Submodule.sum_mem _ (fun j _ => hH j (v.2 j).property))

theorem diagonal_rank (A : (∀ i, P i) → K) (D : (∀ i, R i) → K) (J : Type) [Fintype J] :
    rank (diagonalBlocks A D J) = rank A + Fintype.card J * rank D := by
  rw [(matrix_rank _).1, (matrix_rank A).1, (matrix_rank D).1]
  simp only [Matrix.rank_eq_finrank_span_cols]
  change finrank K (columns (diagonalBlocks A D J)) =
    finrank K (columns A) + Fintype.card J * finrank K (columns D)
  rw [columns_blocks,LinearMap.finrank_range_of_inj (join_injective _ _ _),
    finrank_prod,finrank_pi_fintype]
  simp

end CommonGeneratorThresholds
