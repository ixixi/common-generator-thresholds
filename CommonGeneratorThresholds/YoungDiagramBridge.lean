module

public import CommonGeneratorThresholds.MatrixBoundaryShape
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Young.OfRowLens

@[expose] public section
noncomputable section

namespace CommonGeneratorThresholds
open YoungDiagram

variable {n m : ℕ} {x y : ℕ → ℕ}

/-- Regard a partition padded with zeros as a Young diagram. -/
def RowShape.diagram (hx : RowShape x n) : YoungDiagram :=
  ofRowLensFin (fun i : Fin n => x i) (fun _ _ h => hx.decreasing h)

theorem RowShape.rowLen_diagram (hx : RowShape x n) : hx.diagram.rowLen = x := by
  funext i
  unfold diagram
  by_cases hi : i < n
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ (le_of_not_gt hi)).trans
      (shape_vanish hx (le_of_not_gt hi)).symm

theorem RowShape.colLen_diagram (hx : RowShape x n) (r : ℕ) :
    hx.diagram.colLen 0 ≤ r ↔ x r = 0 := by
  rw [← not_lt, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, hx.rowLen_diagram]
  omega

theorem RowShape.card_diagram (hx : RowShape x n) : hx.diagram.card = n := by
  rw [card_eq_sum_range_rowLen _ ((hx.colLen_diagram n).mpr (shape_vanish hx le_rfl)),
    hx.rowLen_diagram, hx.total n le_rfl]

theorem RowShape.diagram_le (hx : RowShape x n) (hy : RowShape y m) :
    hx.diagram ≤ hy.diagram ↔ x ≤ y := by
  rw [le_iff_forall_rowLen_le, hx.rowLen_diagram, hy.rowLen_diagram]
  rfl

def RowShape.partition (hx : RowShape x n) : Nat.Partition n :=
  hx.diagram.toPartition hx.card_diagram

theorem RowShape.ofPartition_partition (hx : RowShape x n) :
    ofPartition hx.partition = hx.diagram :=
  ofPartition_toPartition _

theorem rowShape_of_diagram (μ : YoungDiagram) (h : μ.card = n) : RowShape μ.rowLen n := by
  refine ⟨fun _ _ hi => μ.rowLen_anti _ _ hi, fun k hk => ?_⟩
  have hμ : μ.colLen 0 ≤ n := by
    rw [← h, colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact (card_eq_sum_range_rowLen _ (hμ.trans hk)).symm.trans h

/-- The label correspondence has neither missing shapes nor repeated partitions. -/
def rowShapeEquiv (n : ℕ) : { x // RowShape x n } ≃ Nat.Partition n where
  toFun x := x.property.partition
  invFun p := ⟨(ofPartition p).rowLen, rowShape_of_diagram _ (card_ofPartition p)⟩
  left_inv x := Subtype.ext (by
    change (ofPartition x.property.partition).rowLen = x.val
    rw [x.property.ofPartition_partition, x.property.rowLen_diagram])
  right_inv p := by
    apply (equivPartition (n := n)).symm.injective
    apply Subtype.ext
    change ofPartition (rowShape_of_diagram _ (card_ofPartition p)).partition = ofPartition p
    rw [RowShape.ofPartition_partition]
    exact rowLen_injective (RowShape.rowLen_diagram _)

end CommonGeneratorThresholds
