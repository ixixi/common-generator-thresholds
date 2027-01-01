module

public import CommonGeneratorThresholds.RawProfiles
public import OAI.LinearAlgebra.SpectralBooks.ConcreteSpectrum

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds

open InvariantTensorRank Tensor
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical NNReal

variable {ι : Type} [Fintype ι] [Nontrivial ι] {I : ι → Type} [∀ i, Fintype (I i)]

/-- The ground field and universe of the external spectral point are fixed here. -/
abbrev SitePoint (ι : Type) [Fintype ι] [Nontrivial ι] :=
  normalizedSpectrum ((· ≤ ·) : TensorClass.{0} ι ℚ → _ → Prop)

omit [Nontrivial ι] in
/-- Local maps on rational arrays are precisely restrictions in the tensor semiring. -/
theorem site_restriction {X Y : Raw.{0} ι ℚ} :
    X.Restricts Y ↔ ∃ M : ∀ i, X.Leg i → Y.Leg i → ℚ, localMap Y.coeff M = X.coeff := by
  constructor
  · rintro ⟨M, h⟩
    exact ⟨M, (funext h).symm⟩
  rintro ⟨M, h⟩
  exact ⟨M, congrFun h.symm⟩

omit [Nontrivial ι] in
theorem site_arraySum {J : ι → Type} [∀ i, Fintype (J i)]
    (X : (∀ i, I i) → ℚ) (Y : (∀ i, J i) → ℚ) :
    arraySum X Y = sumCoeff X Y := by
  funext x
  unfold arraySum sumCoeff pushCoeff
  congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    split_ifs <;> rfl

/-- Read a point of the tensor semiring on arrays of any finite format. -/
def fromSite (f : SitePoint ι) : RawPoint ι where
  vertices := inferInstance
  eval {_} [_] X := f.val (ofRaw ⟨_, inferInstance, X⟩)
  nonneg {_} [_] X := (f.val (ofRaw ⟨_, inferInstance, X⟩)).coe_nonneg
  zero := by
    intro I hI
    rw [(ofRaw_eq_zero_iff (⟨I, hI, 0⟩ : Raw ι ℚ)).mpr rfl, f.property.1]
    rfl
  constant := by
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) f.property.2.1
  additive_nonzero := by
    intro I J _ _ X Y _ _
    rw [site_arraySum]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ))
      (f.property.2.2.1 (ofRaw ⟨I, inferInstance, X⟩) (ofRaw ⟨J, inferInstance, Y⟩))
  binary_nonzero := by
    intro I J _ _ X Y _ _
    exact congrArg (fun x : ℝ≥0 => (x : ℝ))
      (f.property.2.2.2.1 (ofRaw ⟨I, inferInstance, X⟩) (ofRaw ⟨J, inferInstance, Y⟩))
  restriction := by
    intro d I J _ _ X M
    have h : d = Classical.decEq ι := Subsingleton.elim _ _
    subst d
    exact f.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr ⟨M, fun _ => rfl⟩)

theorem fromSite_eval (f : SitePoint ι) (X : (∀ i, I i) → ℚ) :
    (fromSite f).eval X = f.val (ofRaw ⟨I, inferInstance, X⟩) := rfl

omit [Nontrivial ι] in
theorem RawPoint.site_mono (P : RawPoint ι) {X Y : Raw.{0} ι ℚ} (h : X.Restricts Y) :
    P.eval X.coeff ≤ P.eval Y.coeff := by
  obtain ⟨M, he⟩ := site_restriction.mp h
  rw [← he]
  exact P.restriction Y.coeff M

/-- A point of the array model descends to equivalence classes under mutual restriction. -/
def RawPoint.toSite (P : RawPoint ι) : SitePoint ι := by
  let g (X : Raw.{0} ι ℚ) : ℝ≥0 := ⟨P.eval X.coeff, P.nonneg _⟩
  let f : TensorClass.{0} ι ℚ → ℝ≥0 := Quotient.lift g (by
    intro X Y h
    exact le_antisymm (P.site_mono h.1) (P.site_mono h.2))
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · exact NNReal.eq (P.zero (I := fun _ => PEmpty))
  · exact NNReal.eq P.constant
  · intro x y
    refine Quotient.inductionOn₂ x y (fun X Y => NNReal.eq ?_)
    have h := P.additive X.coeff Y.coeff
    rw [site_arraySum] at h
    exact h
  · intro x y
    exact Quotient.inductionOn₂ x y (fun X Y => NNReal.eq (P.binary X.coeff Y.coeff))
  intro x y
  exact Quotient.inductionOn₂ x y (fun _ _ h => P.site_mono h)

theorem RawPoint.toSite_eval (P : RawPoint ι) (X : (∀ i, I i) → ℚ) :
    (P.toSite.val (ofRaw ⟨I, inferInstance, X⟩) : ℝ) = P.eval X := rfl

end CommonGeneratorThresholds
