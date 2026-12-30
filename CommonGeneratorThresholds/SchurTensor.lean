module

public import CommonGeneratorThresholds.SchurModels
public import CommonGeneratorThresholds.SchurSimplicity
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

open Module Equiv
open scoped Matrix Classical TensorProduct

variable {n : ℕ} {F : (ℕ → ℕ) → ℕ}

/-- The rational ideal models are irreducible. -/
theorem rationalSpecht_irreducible (μ : Nat.Partition n) :
    (rationalSpechtRep μ).IsIrreducible := by
  apply Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
  simp [rationalSpecht_hom]

/-- In the chosen rational bases the complex matrices are irreducible too. -/
theorem rationalYoungAction_irreducible (H : YoungDegrees F) (x : YoungLabel n) :
    (complexYoungRep (rationalYoungAction H n) x).IsIrreducible :=
  (rationalYoungAction_complex H n).irreducible x (H.positive x.property)

abbrev schurImage (d : ℕ) (μ : Nat.Partition n) :=
  LinearMap.range ((TauCeti.permTensorAction ℚ d n).asAlgebraHom (μ.youngSymmetrizer ℚ))

/-- Relabeling the factors takes the shape module to the range used by
the decomposition of the permutation representation. -/
theorem schurImage_finrank (x : YoungLabel n) (d : ℕ) :
    finrank ℚ (schurImage d (rowShapeEquiv n x)) =
    finrank ℚ (TauCeti.weylModuleOfShape ℚ d x.property.diagram).toSubmodule := by
  have h : YoungDiagram.ofPartition (rowShapeEquiv n x) = x.property.diagram :=
    x.property.ofPartition_partition
  rw [← h]
  exact (TauCeti.weylRepOfShapeEquivRange ℚ d n (rowShapeEquiv n x)).toLinearEquiv.finrank_eq.symm

set_option maxHeartbeats 800000 in
theorem rationalYoungAction_decomposition (H : YoungDegrees F) (n d : ℕ)
    (h : ∀ x : YoungLabel n, schurMultiplicity ℚ x d =
      finrank ℚ (TauCeti.weylModuleOfShape ℚ d x.property.diagram).toSubmodule) :
    SchurDecomposition (rationalYoungAction H n) d := by
  let T := TauCeti.permTensorAction ℚ d n
  let (μ : Nat.Partition n) : AddCommGroup (schurImage d μ) :=
    Module.addCommMonoidToAddCommGroup ℚ
  let C : ∀ x : YoungLabel n,
      Basis (Fin (schurMultiplicity ℚ x d)) ℚ (schurImage d (rowShapeEquiv n x)) :=
    fun x => finBasisOfFinrankEq ℚ _ ((schurImage_finrank x d).trans (h x).symm)
  exact schur_decomposition_of_equiv (V := RationalSpecht) (W := fun μ => ↥(schurImage d μ))
    (rowShapeEquiv n) rationalSpechtRep T (by
      intro σ v
      exact LinearMap.congr_fun (TauCeti.permTensorAction_apply ℚ d n σ) v)
    T.youngSymmetrizerEquiv (rationalSpechtBasis H) C

end CommonGeneratorThresholds
