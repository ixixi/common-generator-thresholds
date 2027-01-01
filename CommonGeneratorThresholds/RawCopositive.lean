module

public import CommonGeneratorThresholds.RawTag
public import CommonGeneratorThresholds.RawPolyBlocks
public import CommonGeneratorThresholds.RawPolyCombine
public import CommonGeneratorThresholds.RawPolyGrowth
public import CommonGeneratorThresholds.RawSpectrum

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open scoped Classical
variable {ι : Type} [Fintype ι]

theorem CP.poly_rows (P : RawPoint ι) : CP.PolyRows P :=
  CP.rows_of_blocks P (fun hij hp hs A => CP.tag_le P hij hp hs A)
    (CP.determinant_le P) (CP.tripling_le P)

/-- Copositivity of the full profile matrix, including zero weights and zero prices. -/
theorem raw_copositive (P : RawPoint ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ ∑ i, ∑ j, a i * (1 - 2 * P.profile {i,j}) * a j :=
  CP.real_of_nat (fun i j => 1 - 2 * P.profile {i,j})
    (CP.natural_copositive P (CP.poly_rows P)) a ha

/-- The same inequality counting each unordered pair exactly once. -/
theorem raw_copositive_ordered [LinearOrder ι] (P : RawPoint ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    4 * (∑ i, ∑ j, if i < j then a i * a j * P.profile {i,j} else 0) ≤ (∑ i, a i)^2 := by
  have hh := ordered_price_twice P (W:=fun i j => a i * a j) (fun i j => mul_comm _ _)
  unfold orderedPrice at hh
  have h := raw_copositive P a ha
  have he (i j : ι) : a i * (1 - 2 * P.profile {i,j}) * a j =
      a i * a j - 2 * (a i * a j * P.profile {i,j}) := by ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [sq]
  linarith only [h,hh]

end CommonGeneratorThresholds
