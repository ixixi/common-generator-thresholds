module

public import CommonGeneratorThresholds.SchurBlocks
public import CommonGeneratorThresholds.YoungDegreesProof
public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

open Module Equiv
open scoped Matrix Classical TensorProduct

variable {n : ℕ} {F : (ℕ → ℕ) → ℕ}

/-- The rational Specht module in the left-ideal realization. -/
abbrev RationalSpecht (μ : Nat.Partition n) :=
  ↥(Ideal.span {μ.youngSymmetrizer ℚ} : Ideal (MonoidAlgebra ℚ (Perm (Fin n))))

abbrev rationalSpechtRep (μ : Nat.Partition n) :
    Representation ℚ (Perm (Fin n)) (RationalSpecht μ) :=
  Representation.ofModule' (k := ℚ) (G := Perm (Fin n)) (RationalSpecht μ)

theorem rationalSpecht_degree (H : YoungDegrees F) (x : YoungLabel n) :
    finrank ℚ (RationalSpecht (rowShapeEquiv n x)) = F x.val := by
  have h := Nat.Partition.finrank_span_youngSymmetrizer x.property.partition ℚ
  rw [TauCeti.finrank_spechtModule, x.property.ofPartition_partition,
    ← young_standardCount H x.property] at h
  exact h

/-- Evaluation at the Young symmetrizer identifies equivariant maps out of
the rational ideal with its multiplicity space. -/
theorem specht_hom_finrank {M : Type} [AddCommGroup M] [Module ℚ M]
    (T : Representation ℚ (Perm (Fin n)) M) (μ : Nat.Partition n) :
    finrank ℚ (Representation.IntertwiningMap (rationalSpechtRep μ) T) =
      finrank ℚ (LinearMap.range (T.asAlgebraHom (μ.youngSymmetrizer ℚ))) := by
  have hu : IsUnit (algebraMap ℚ ℚ ((n.factorial : ℚ) /
      finrank ℚ (TauCeti.spechtModule μ))) := by
    exact (isUnit_iff_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos μ).ne'))).map _
  exact (Representation.spanSingletonHomEquivRange T hu
    (μ.youngSymmetrizer_mul_self ℚ)).finrank_eq

/-- The identity accounts for a full copy of the target in its own
decomposition. Positivity of all dimensions leaves no other copies. -/
theorem rationalSpecht_hom (μ ν : Nat.Partition n) :
    finrank ℚ (Representation.IntertwiningMap (rationalSpechtRep ν)
      (rationalSpechtRep μ)) = if ν = μ then 1 else 0 := by
  let f : Nat.Partition n → ℕ := fun η => finrank ℚ (TauCeti.spechtModule η)
  let m : Nat.Partition n → ℕ := fun η =>
    finrank ℚ (Representation.IntertwiningMap (rationalSpechtRep η) (rationalSpechtRep μ))
  have he : finrank ℚ (RationalSpecht μ) = f μ := μ.finrank_span_youngSymmetrizer ℚ
  have hp : 0 < finrank ℚ (RationalSpecht μ) := by
    rw [he]
    exact TauCeti.finrank_spechtModule_pos μ
  refine simple_multiplicities f m μ TauCeti.finrank_spechtModule_pos ?_ ?_ ν
  · obtain ⟨v,hv⟩ := finrank_pos_iff_exists_ne_zero.mp hp
    change 0 < finrank ℚ (Representation.IntertwiningMap (rationalSpechtRep μ)
      (rationalSpechtRep μ))
    refine (finrank_pos_iff_exists_ne_zero (R := ℚ)
      (M := Representation.IntertwiningMap (rationalSpechtRep μ) (rationalSpechtRep μ))).mpr
      ⟨Representation.IntertwiningMap.id (rationalSpechtRep μ), fun h => hv ?_⟩
    simpa using DFunLike.congr_fun h v
  · rw [← he, (rationalSpechtRep μ).finrank_eq_sum_finrank_spechtModule_mul_finrank_range]
    exact Finset.sum_congr rfl fun η _ =>
      congrArg (fun k => f η * k) (specht_hom_finrank (rationalSpechtRep μ) η).symm

def rationalSpechtBasis (H : YoungDegrees F) (x : YoungLabel n) :
    Basis (Fin (F x.val)) ℚ (RationalSpecht (rowShapeEquiv n x)) :=
  Module.finBasisOfFinrankEq ℚ _ (rationalSpecht_degree H x)

/-- A rational model depending only on the partition. -/
def rationalYoungAction (H : YoungDegrees F) (n : ℕ) : YoungAction F n :=
  fun x => actionMatrix (rationalSpechtRep (rowShapeEquiv n x)) (rationalSpechtBasis H x)

theorem rationalYoungAction_complex (H : YoungDegrees F) (n : ℕ) :
    ComplexSchur (rationalYoungAction H n) := by
  apply complex_schur_of_rational _ (fun x => H.positive x.property)
  · intro x y hxy
    apply coordinate_disjoint (rationalSpechtRep (rowShapeEquiv n y))
      (rationalSpechtRep (rowShapeEquiv n x)) (rationalSpechtBasis H y) (rationalSpechtBasis H x)
    rw [rationalSpecht_hom, ite_eq_right ((rowShapeEquiv n).injective.ne hxy.symm)]
  intro x
  apply coordinate_scalar (rationalSpechtRep (rowShapeEquiv n x)) (rationalSpechtBasis H x)
    (H.positive x.property)
  simp [rationalSpecht_hom]

end CommonGeneratorThresholds
