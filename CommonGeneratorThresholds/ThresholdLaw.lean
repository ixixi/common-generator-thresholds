module

public import CommonGeneratorThresholds.ThreeResults
public import CommonGeneratorThresholds.RawSpectrum
public import CommonGeneratorThresholds.SpectralConsequences

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

/-- Thresholds at all real arguments and eventual jump counts under the
general spectral theorems, with all graph, rounding and numerical reductions. -/
theorem three_thresholds (Z : ZhouLaws) (h : ThreeMass I m p q) :
    (∀ s : ℝ, ∀ hs : 0 ≤ s,
      phiValue I s = max (envelope m ((p:ℝ)+q) ⌊s⌋₊) ((p:ℝ)+q+bestCandidate p q hs) ∧
      (∃ r : ℚ, (r:ℝ) = phiValue I s) ∧
      (IsPhiJump I s → ∃ r : ℚ, (r:ℝ) = s)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |plateauLength (phiValue I) n - (p:ℝ)*q/n| ≤ K/(n*√n)) ∧
    (∀ u v : ℝ, 0 < u → u < v → v < 1 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((11:ℝ)/10) ≤ (jumpWindow I n u v).ncard ∧
      (jumpWindow I n u v).ncard ≤ (phiJumps I n).ncard ∧
      ((phiJumps I n).ncard:ℝ) ≤ C*(n:ℝ)^((7:ℝ)/4)) ∧
    (IsSquare (p*q) → ∀ u v : ℝ, 0 < u → u < v → v < 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((7:ℝ)/6) ≤ (jumpWindow I n u v).ncard) := by
  let W := zhou_spectral Z
  exact ⟨fun _ => phase_real W h,phase_plateau W h,fun _ _ => phase_superlinear W h,
    fun hs _ _ => phase_square W h hs⟩

end CommonGeneratorThresholds
