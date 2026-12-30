module

public import CommonGeneratorThresholds.PartitionFamily
public import CommonGeneratorThresholds.WeylOperator
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Finset TauCeti

/-- The multiplicity space has dimension `s_λ(1,…,1)`. Both sides count
semistandard tableaux with entries in the given alphabet. -/
theorem schurMultiplicity_eq_diagramSchurPoly (K : Type) [Field K] [CharZero K]
    {n : ℕ} (x : YoungLabel n) (d : ℕ) :
    (schurMultiplicity K x d : K) =
      MvPolynomial.eval (fun _ : Fin d => (1 : K)) (diagramSchurPoly d K x.property.diagram) := by
  rw [schurMultiplicity_eq_weylModule, finrank_weylModuleOfShape,
    eval_one_diagramSchurPoly_eq_card_boundedSSYT]

/-- Index the strict pairs by the larger row, in the convention of the
multiplicity product. The identity also holds for zero and one row. -/
theorem weyl_reindex {M : Type*} [CommMonoid M] (d : ℕ) (f : ℕ → ℕ → M) :
    (∏ i : Fin d, ∏ j ∈ Ioi i, f i j) =
      ∏ j ∈ range d, ∏ i ∈ range j, f i j := by
  calc
    _ = ∏ j : Fin d, ∏ i ∈ Iio j, f i j := prod_comm' (by simp)
    _ = ∏ j : Fin d, ∏ i ∈ range j.val, f i j := by
      refine prod_congr rfl fun j _ => ?_
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, prod_map]
      rfl
    _ = _ := Fin.prod_univ_eq_prod_range (fun j => ∏ i ∈ range j, f i j) d

/-- Evaluate the Weyl module of the given shape. The product is used only
when the full diagram fits, since its weight reads the first `d` rows. -/
theorem weyl_finrank_of_label {n : ℕ} (x : YoungLabel n) (d : ℕ) :
    (0 < Module.finrank ℂ (weylModuleOfShape ℂ d x.property.diagram).toSubmodule ↔
      rowCount x.val n ≤ d) ∧
    (rowCount x.val n ≤ d →
      (Module.finrank ℂ (weylModuleOfShape ℂ d x.property.diagram).toSubmodule : ℚ) =
        ∏ j ∈ range d, ∏ i ∈ range j,
          ((x.val i : ℚ) - x.val j + j - i) / ((j : ℚ) - i)) := by
  rw [rowCount_iff x.property, ← x.property.colLen_diagram]
  rcases le_or_gt (x.property.diagram.colLen 0) d with h | h
  · rw [finrank_weylModuleOfShape_eq_weylDimension ℂ d h]
    refine ⟨iff_of_true (weylDimension_pos _) h, fun _ => ?_⟩
    rw [weylDimension_eq_prod_prod_div]
    simp only [weightOfShape_apply, x.property.rowLen_diagram, Int.cast_natCast,
      ← add_sub_assoc]
    exact weyl_reindex d (fun i j => ((x.val i : ℚ) - x.val j + j - i) / ((j : ℚ) - i))
  have := BoundedSSYT.isEmpty_of_lt_colLen h
  rw [finrank_weylModuleOfShape, Nat.card_of_isEmpty]
  exact ⟨iff_of_false (lt_irrefl _) h.not_ge, fun h' => (h.not_ge h').elim⟩

/-- Transport the dimension and support to the chosen numbering of the boxes. -/
theorem weyl_character_of_finrank
    (h : ∀ {n : ℕ} (x : YoungLabel n) (d : ℕ),
      schurMultiplicity ℂ x d = Module.finrank ℂ (weylModuleOfShape ℂ d x.property.diagram).toSubmodule) :
    WeylCharacter := by
  intro _ _ x d _
  rw [h x d]
  exact weyl_finrank_of_label x d

/-- Weyl's dimension formula, with vanishing, for the operator defined
using the prescribed numbering of the boxes. -/
theorem weyl_character : WeylCharacter :=
  weyl_character_of_finrank (fun x d => schurMultiplicity_eq_weylModule ℂ x d)

/-- The multiplicity used in the partition formula, evaluated on either leg. -/
theorem partitionMult_eq_diagramSchurPoly (I : Bool → Type) [∀ i, Fintype (I i)]
    [∀ i, Nonempty (I i)] {n : ℕ} (hn : 0 < n) (x : YoungLabel n) (i : Bool) :
    (partitionMult I n x i : ℚ) =
      MvPolynomial.eval (fun _ : Fin (Fintype.card (I i)) => (1 : ℚ))
        (diagramSchurPoly (Fintype.card (I i)) ℚ x.property.diagram) := by
  rw [← schurMultiplicity_eq_diagramSchurPoly ℚ x]
  congr 1
  obtain ⟨hs, hw⟩ := weyl_rational weyl_character hn x (Fintype.card_pos (α := I i))
  unfold partitionMult
  dsimp only
  split
  · rename_i h
    rw [← hw h, Nat.mul_div_cancel _ (zero_delta_pos _)]
  · rename_i h
    exact (Nat.eq_zero_of_not_pos (mt hs.mp h)).symm

end CommonGeneratorThresholds
