module

public import CommonGeneratorThresholds.SchurWeylProof
public import CommonGeneratorThresholds.LowDegreesProof
public import CommonGeneratorThresholds.MatrixClassical

/-! The rational decomposition, the degree formulas, and the small degrees
are all instantiated with the standard tableau count. -/
@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Verified
open InvariantTensorRank Tensor Word Requests Filter Module
open scoped Classical
universe u

theorem dimensions : MatrixDimensionInput :=
  rational_dimensions tableau_degrees tableau_schur_weyl

theorem spectrum : MatrixSpectrumInput :=
  rational_spectrum tableau_degrees tableau_schur_weyl (low_degrees tableau_degrees)

section
variable {n h j : ℕ} {c ε : ℝ} {I : Bool → Type}
  [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

theorem partition_price (hn : 0 < n) (t : ℝ) :
    let _ := allPartitions n
    wordCost.{u} I n t = rank (schurSum (partitionMult I n) (partitionDegree n) t) ∧
    finrank ℚ (hull (fullFamily.{u} I n) t) =
      ∑ l, if (partitionDegree n l : ℝ) ≤ t then partitionMult I n l false * partitionMult I n l true else 0 := by
  exact CommonGeneratorThresholds.partition_price tableau_degrees tableau_schur_weyl (I := I) hn t

theorem rational_coefficient
    (hd : ∀ i, 1 < Fintype.card (I i)) (hj : 1 ≤ j) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(omegaQ (matrixArm I false) (boundaryIndex j c) (matrixArm I true) - ε) ≤
        (wordCost.{u} I n (c*(n:ℝ)^j) : ℝ) ∧
      (wordCost.{u} I n (c*(n:ℝ)^j) : ℝ) ≤
        (n:ℝ)^(omegaQ (matrixArm I false) (boundaryIndex j c) (matrixArm I true) + ε) := by
  exact CommonGeneratorThresholds.rational_coefficient tableau_degrees tableau_schur_weyl hd hj hc hε

variable [∀ i, DecidableEq (I i)]
theorem finite_transition (hn : 9 ≤ h+1)
    (hd : ∀ i, 1 < Fintype.card (I i))
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1) :
    (∃ B : OrderedBasis (fun i => Fin (h+1) → I i), (∀ j, rank (B j) = 1) ∧
      ∀ t : ℝ, 1 ≤ t → t < (secondDegree (h+1) : ℝ) →
        prefixCost (fullFamily.{u} I (h+1)) B t = wordCost.{u} I (h+1) t ∧
        wordCost.{u} I (h+1) t = firstFormula I (h+1) t) ∧
    (∀ s : ℝ, s < (h : ℝ) → wordCost.{u} I (h+1) s < wordCost.{u} I (h+1) h) ∧
    (∀ s : ℝ, s < (secondDegree (h+1) : ℝ) →
      wordCost.{u} I (h+1) s < wordCost.{u} I (h+1) (secondDegree (h+1))) := by
  exact CommonGeneratorThresholds.finite_transition tableau_degrees tableau_schur_weyl (low_degrees tableau_degrees) hn hd hu

theorem sharp_binary_recovery (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) = 2) :
    wordCost.{u} I (h+1) h = (h+2)^2 + multRank h h h ∧
    wordCost.{u} I (h+1) (h+1) = wordCost.{u} I (h+1) h ∧
    wordCost.{u} I (h+1) h - (h+2)^2 = multRank h h h :=
  CommonGeneratorThresholds.sharp_binary_recovery spectrum hn hd

end

section
variable {I : Bool → Type} [∀ i, Fintype (I i)]
theorem sharp_power_order [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] (hd : ∀ i, 1 < Fintype.card (I i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∃ B : OrderedBasis (fun i => Fin N → I i), (∀ j, rank (B j) = 1) ∧
        ∀ t : ℝ, 1 ≤ t → t ≤ (N : ℝ)^(2-ε) →
          t < (secondDegree N : ℝ) ∧
          prefixCost (fullFamily.{u} I N) B t = wordCost.{u} I N t ∧
          wordCost.{u} I N t = firstFormula I N t :=
  CommonGeneratorThresholds.sharp_power_order spectrum hd hε

variable {n j : ℕ} {s t c : ℝ} [∀ i, Nonempty (I i)]

/-- The two bounds and the strictness criterion use all partitions of n.
A vanishing multiplicity removes that label from the strictness test. -/
theorem partition_growth (hn : 0 < n) (hst : s ≤ t) :
    let _ := allPartitions n
    let f := partitionDegree n
    let b := partitionMult I n
    wordCost.{u} I n s + (∑ l, if s < f l ∧ f l ≤ t then b l false * b l true else 0)
      ≤ wordCost.{u} I n t ∧
    wordCost.{u} I n t ≤ wordCost.{u} I n s +
      (∑ l, if s < f l ∧ f l ≤ t then multRank (b l false) (f l) (b l true) else 0) ∧
    (wordCost.{u} I n s < wordCost.{u} I n t ↔
      ∃ l, s < f l ∧ f l ≤ t ∧ ∀ i, 0 < b l i) := by
  let _ := allPartitions n
  obtain ⟨D⟩ := rational_coordinates (I := I) tableau_degrees tableau_schur_weyl hn
  exact ⟨schur_growth D hst, schur_growth_upper D s t, schur_strict D hst⟩

theorem above_boundary (hd : ∀ i, 1 < Fintype.card (I i))
    (hj : 1 ≤ j) (hl : (1:ℝ)/j.factorial ≤ c) :
    ∀ᶠ n : ℕ in atTop, wordCost.{u} I n ((n:ℝ)^(j-1)) < wordCost.{u} I n (c*(n:ℝ)^j) :=
  CommonGeneratorThresholds.above_boundary dimensions hd hj hl

theorem below_boundary (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] (hj : 1 ≤ j) (hc : 0 < c)
    (hl : c < (1:ℝ)/j.factorial) :
    ∀ᶠ n : ℕ in atTop, hull (fullFamily.{u} I n) (c*(n:ℝ)^j) =
      hull (fullFamily.{u} I n) ((n:ℝ)^(j-1)) ∧
      wordCost.{u} I n (c*(n:ℝ)^j) = wordCost.{u} I n ((n:ℝ)^(j-1)) :=
  CommonGeneratorThresholds.below_boundary I dimensions hj hc hl

end

section
variable {n j t : ℕ} {x : ℕ → ℕ} {c : ℝ}

theorem young_factor (hx : RowShape x n) (ht : n - x 0 = t) :
    tableauDegree x * t.factorial = tableauDegree (shiftedRows x) *
      ∏ i ∈ Finset.range t, (x 0 + (i+1) - x (i+1)) :=
  CommonGeneratorThresholds.young_factor tableau_degrees hx ht

theorem young_bounds (hx : RowShape x n) (ht : n - x 0 = t) :
    tableauDegree (shiftedRows x) * (n - 2*t)^t ≤ tableauDegree x * t.factorial ∧
    tableauDegree x * t.factorial ≤ tableauDegree (shiftedRows x) * n^t :=
  CommonGeneratorThresholds.young_bounds tableau_degrees hx ht

theorem young_boundary_iff (j : ℕ) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, RowShape x n → n - x 0 = j →
      ((tableauDegree x : ℝ) ≤ c*(n:ℝ)^j ↔ (tableauDegree (shiftedRows x) : ℝ) / j.factorial ≤ c) :=
  CommonGeneratorThresholds.young_boundary_iff tableau_degrees j c

theorem young_deep_excluded (j d : ℕ) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, RowShape x n → x d = 0 → j < n - x 0 →
      c*(n:ℝ)^j < tableauDegree x :=
  CommonGeneratorThresholds.young_deep_excluded tableau_degrees j d c

theorem fixed_tail_iff (hj : 1 ≤ j) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ν, RowShape ν j →
      RowShape (addFirstRow n j ν) n ∧
      ((tableauDegree (addFirstRow n j ν) : ℝ) ≤ c*(n:ℝ)^j ↔ (tableauDegree ν : ℝ)/j.factorial ≤ c) :=
  CommonGeneratorThresholds.fixed_tail_iff tableau_degrees hj c

theorem layer_test (j d : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ y, RowShape y n → y d = 0 →
      ((tableauDegree y : ℝ) ≤ c*(n:ℝ)^j ↔ layerAdmitted tableauDegree n j c y) :=
  CommonGeneratorThresholds.layer_test tableau_degrees j d hc

end
end CommonGeneratorThresholds.Verified
