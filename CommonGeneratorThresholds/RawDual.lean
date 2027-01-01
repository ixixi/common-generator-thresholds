module

public import CommonGeneratorThresholds.RawPointBridge
public import CommonGeneratorThresholds.RawRankBridge

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.SpectralBooks SiteTensor

/-- Spectral duality for the array rank with an attained maximum, also at zero. -/
theorem raw_dual {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {I : ι → Type} [∀ i, Fintype (I i)] (X : (∀ i, I i) → ℚ) :
    IsGreatest (Set.range (fun P : RawPoint ι => P.eval X))
      (InvariantTensorRank.Tensor.asymptoticRank X) := by
  rw [← site_asymptotic_eq X]
  let T : TensorClass.{0} ι ℚ := ofRaw ⟨I,inferInstance,X⟩
  constructor
  · obtain ⟨f,hf⟩ := exists_spectral_value_eq_asymptoticRank T
    exact ⟨fromSite f, hf⟩
  rintro _ ⟨P,rfl⟩
  exact spectral_value_le_asymptoticRank P.toSite T

end CommonGeneratorThresholds
