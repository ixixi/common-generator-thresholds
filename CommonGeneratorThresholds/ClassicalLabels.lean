module

public import CommonGeneratorThresholds.SpechtLabels

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical

/-- One system of degrees for all partitions, and compatible rational
coordinates at each size. This interface is only used to feed the two
finite-length arguments simultaneously. -/
def LabelFamily (F : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] (n : ℕ), 0 < n →
    ∃ (L : Type) (_ : Fintype L) (x : L → ℕ → ℕ) (b : L → Bool → ℕ),
      Function.Injective x ∧ Nonempty (SchurData I n (F ∘ x) b) ∧ WeylData I n x b

theorem common_degrees {F : (ℕ → ℕ) → ℕ} (H : YoungDegrees F)
    (U : LowDegrees F) (h : LabelFamily F) : MatrixSpectrumInput ∧ MatrixDimensionInput := by
  constructor
  · intro I _ _ n hn
    obtain ⟨L,d,x,b,hx,hD,hW⟩ := h I n (by omega)
    exact ⟨L,d,F ∘ x,b,hD,specht_from_degrees H U hW hx hn⟩
  intro I _ _
  refine ⟨F,H,?_⟩
  intro n hn
  obtain ⟨L,d,x,b,_,hD,hW⟩ := h I n hn
  exact ⟨L,d,x,b,hD,hW⟩

end CommonGeneratorThresholds
