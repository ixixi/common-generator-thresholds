module

public import CommonGeneratorThresholds.ClassicalLabels

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical

def shapeEmbedding (n : ℕ) : {x // RowShape x n} ↪ (Fin n → Fin (n+1)) where
  toFun x i := ⟨x.val i, Nat.lt_succ_of_le (shape_row_le x.property i)⟩
  inj' := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases h : i < n
    · exact congrArg Fin.val (congrFun he ⟨i,h⟩)
    rw [shape_vanish x.property (le_of_not_gt h),shape_vanish y.property (le_of_not_gt h)]

abbrev allPartitions (n : ℕ) : Fintype {x // RowShape x n} :=
  Fintype.ofInjective (shapeEmbedding n) (shapeEmbedding n).injective

theorem labels_of_partitions {F : (ℕ → ℕ) → ℕ}
    (h : ∀ (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] (n : ℕ), 0 < n →
      let _ := allPartitions n
      ∃ b : {x // RowShape x n} → Bool → ℕ, WeylData I n Subtype.val b ∧
        Nonempty (SchurData I n (F ∘ Subtype.val) b)) :
    LabelFamily F := by
  intro I hI hn n hn'
  let _ := allPartitions n
  obtain ⟨b,W,D⟩ := h I n hn'
  exact ⟨_,allPartitions n,Subtype.val,b,Subtype.val_injective,D,W⟩


variable {I : Bool → Type} [∀ i, Fintype (I i)] {n : ℕ} {F : (ℕ → ℕ) → ℕ}

def partitionDegree (n : ℕ) (x : {x // RowShape x n}) : ℕ :=
  n.factorial * rowDelta x.val n / rowFactorials x.val n

def partitionMult (I : Bool → Type) [∀ i, Fintype (I i)] (n : ℕ)
    (x : {x // RowShape x n}) (i : Bool) : ℕ :=
  let d := Fintype.card (I i)
  if x.val d = 0 then rowDelta x.val d / rowDelta 0 d else 0

theorem degree_known (H : YoungDegrees F) (n : ℕ) :
    partitionDegree n = F ∘ Subtype.val := by
  funext x
  rw [partitionDegree,← H.frobenius _ x.property (shape_vanish x.property le_rfl),
    Nat.mul_div_cancel _ (row_factorial_pos _ _)]
  rfl

theorem multiplicities_known {b : {x // RowShape x n} → Bool → ℕ}
    (W : WeylData I n Subtype.val b) : partitionMult I n = b := by
  funext x i
  unfold partitionMult
  dsimp only
  split
  · rename_i h
    rw [← W.weyl x i h,Nat.mul_div_cancel _ (zero_delta_pos _)]
  · rename_i h
    exact (Nat.eq_zero_of_not_pos (h ∘ (W.support x i).mp)).symm

end CommonGeneratorThresholds
