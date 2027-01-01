module

public import CommonGeneratorThresholds.RawTagOptimize
public import CommonGeneratorThresholds.RawTagSeparation

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical

/-- The optimized bound on aligned sectors in any finite number of legs. -/
theorem tag_le {ι : Type} [Fintype ι] {s : ℕ} {I : ι → Type} [∀ k, Fintype (I k)]
    (P : RawPoint ι) {i j : ι} (hij : i ≠ j)
    (hp : 0 < P.profile {i,j}) (hs : 0 < s) (A : Fin s → (∀ k, I k) → ℚ)
    (hA : ∀ k, 0 < P.eval (A k)) :
    (∑ k, P.eval (A k) ^ (1 / P.profile {i,j})) ^ P.profile {i,j} ≤ P.eval (tag i j A) := by
  apply optimized_tag P _ hp hs A hA
  intro M J hJ
  exact tag_uniform_le P hij

end CommonGeneratorThresholds.CP
