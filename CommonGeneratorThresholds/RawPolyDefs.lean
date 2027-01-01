module

public import CommonGeneratorThresholds.RawProfiles

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- The output leg is i. Each width is the maximal degree, one less than the length. -/
def width (i : ι) (d : ι → ℕ) := ∑ k ∈ Finset.univ.erase i, d k

/-- The total degree of the inputs shared by both orientations of the pair. -/
def rest (i j : ι) (d : ι → ℕ) := ∑ k ∈ (Finset.univ.erase i).erase j, d k

/-- Multiplication of polynomials in monomial coordinates with zero padding. -/
def poly (i : ι) (d : ι → ℕ) (L : ℕ) (x : ι → Fin L) : ℚ :=
  if (∀ k, k ≠ i → (x k).val ≤ d k) ∧ (x i).val = width i (fun k => (x k).val)
  then 1 else 0

def value (P : RawPoint ι) (i : ι) (d : ι → ℕ) := P.eval (poly i d (width i d + 1))

/-- Only the legs i and j carry the sector label. -/
def tag {s : ℕ} {I : ι → Type} (i j : ι) (A : Fin s → (∀ k, I k) → ℚ)
    (x : ∀ k, Fin s × I k) : ℚ :=
  if (x i).1 = (x j).1 ∧ (∀ k, k ≠ i → k ≠ j → (x k).1.val = 0)
  then A (x i).1 (fun k => (x k).2) else 0

end CommonGeneratorThresholds.CP
