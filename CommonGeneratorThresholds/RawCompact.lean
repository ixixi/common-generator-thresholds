module

public import CommonGeneratorThresholds.RawPointBridge

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped NNReal

/-- All evaluations at once, allowing a different format at each coordinate. -/
theorem raw_pointwise_compact {ι : Type} [Fintype ι] [Nontrivial ι] :
    IsCompact (Set.range fun P : RawPoint ι => fun X : Raw.{0} ι ℚ => P.eval X.coeff) := by
  let g (f : TensorClass.{0} ι ℚ → ℝ≥0) (X : Raw.{0} ι ℚ) : ℝ := f (ofRaw X)
  have hc : Continuous g := continuous_pi fun X =>
    continuous_subtype_val.comp (continuous_apply (ofRaw X))
  have he : (Set.range fun P : RawPoint ι => fun X : Raw.{0} ι ℚ => P.eval X.coeff) =
      g '' normalizedSpectrum ((· ≤ ·) : TensorClass.{0} ι ℚ → _ → Prop) := by
    ext p
    constructor
    · rintro ⟨P,rfl⟩
      exact ⟨P.toSite.val,P.toSite.property,rfl⟩
    rintro ⟨f,hf,rfl⟩
    exact ⟨fromSite ⟨f,hf⟩,rfl⟩
  rw [he]
  exact isCompact_spectrum.image hc

/-- Restrict pointwise compactness to the coordinates used by the price profiles. -/
theorem raw_compact {ι B : Type} [Fintype ι] [Nontrivial ι] [Fintype B]
    {I : ι → Type} [∀ i, Fintype (I i)] (X : B → (∀ i, I i) → ℚ) :
    IsCompact (Set.range fun P : RawPoint ι => fun b => P.eval (X b)) := by
  let g (f : Raw.{0} ι ℚ → ℝ) (b : B) := f ⟨I, inferInstance, X b⟩
  have hc : Continuous g := continuous_pi fun _ => continuous_apply _
  have h := raw_pointwise_compact.image hc
  rw [← Set.range_comp] at h
  exact h

end CommonGeneratorThresholds
