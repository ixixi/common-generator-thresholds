module

public import CommonGeneratorThresholds.PartitionFamily
public import CommonGeneratorThresholds.SchurCoordinates

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Module
open scoped Classical
universe u

variable {F : (ℕ → ℕ) → ℕ} {n h j : ℕ} {c ε : ℝ} {I : Bool → Type}
  [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

theorem rational_family (H : YoungDegrees F) (S : SchurWeyl F) : LabelFamily F := by
  apply labels_of_partitions
  intro I _ _ n hn
  let _ := allPartitions n
  obtain ⟨b,W⟩ := weyl_from_schur S I n hn
  exact ⟨b,W,schur_from_degrees H S W Subtype.val_injective hn⟩

theorem rational_dimensions (H : YoungDegrees F) (S : SchurWeyl F) : MatrixDimensionInput := by
  intro I _ _
  refine ⟨F,H,?_⟩
  intro n hn
  obtain ⟨L,d,x,b,_,hD,hW⟩ := rational_family H S I n hn
  exact ⟨L,d,x,b,hD,hW⟩

theorem rational_spectrum (H : YoungDegrees F) (S : SchurWeyl F)
    (U : LowDegrees F) : MatrixSpectrumInput :=
  (common_degrees H U (rational_family H S)).1

theorem rational_coordinates (H : YoungDegrees F) (S : SchurWeyl F) (hn : 0 < n) :
    let _ := allPartitions n
    Nonempty (SchurData I n (partitionDegree n) (partitionMult I n)) := by
  let _ := allPartitions n
  obtain ⟨b,W⟩ := weyl_from_schur S I n hn
  dsimp only
  rw [degree_known H,multiplicities_known W]
  exact schur_from_degrees H S W Subtype.val_injective hn

theorem partition_price (H : YoungDegrees F) (S : SchurWeyl F) (hn : 0 < n) (t : ℝ) :
    let _ := allPartitions n
    wordCost.{u} I n t = rank (schurSum (partitionMult I n) (partitionDegree n) t) ∧
    finrank ℚ (hull (fullFamily.{u} I n) t) =
      ∑ l, if (partitionDegree n l : ℝ) ≤ t then partitionMult I n l false * partitionMult I n l true else 0 := by
  let _ := allPartitions n
  obtain ⟨D⟩ := rational_coordinates (I := I) H S hn
  exact ⟨schur_price D t,schur_dimension D t⟩

theorem rational_coefficient (H : YoungDegrees F) (S : SchurWeyl F)
    (hd : ∀ i, 1 < Fintype.card (I i)) (hj : 1 ≤ j) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(omegaQ (matrixArm I false) (boundaryIndex j c) (matrixArm I true) - ε) ≤
        (wordCost.{u} I n (c*(n:ℝ)^j) : ℝ) ∧
      (wordCost.{u} I n (c*(n:ℝ)^j) : ℝ) ≤
        (n:ℝ)^(omegaQ (matrixArm I false) (boundaryIndex j c) (matrixArm I true) + ε) :=
  matrix_coefficient_rate (rational_dimensions H S) hd hj hc hε

variable [∀ i, DecidableEq (I i)]

theorem finite_transition (H : YoungDegrees F) (S : SchurWeyl F) (U : LowDegrees F) (hn : 9 ≤ h+1)
    (hd : ∀ i, 1 < Fintype.card (I i))
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1) :
    (∃ B : OrderedBasis (fun i => Fin (h+1) → I i), (∀ j, rank (B j) = 1) ∧
      ∀ t : ℝ, 1 ≤ t → t < (secondDegree (h+1) : ℝ) →
        prefixCost (fullFamily.{u} I (h+1)) B t = wordCost.{u} I (h+1) t ∧
        wordCost.{u} I (h+1) t = firstFormula I (h+1) t) ∧
    (∀ s : ℝ, s < (h : ℝ) → wordCost.{u} I (h+1) s < wordCost.{u} I (h+1) h) ∧
    (∀ s : ℝ, s < (secondDegree (h+1) : ℝ) →
      wordCost.{u} I (h+1) s < wordCost.{u} I (h+1) (secondDegree (h+1))) :=
  sharp_transition (rational_spectrum H S U) hn hd hu

end CommonGeneratorThresholds
