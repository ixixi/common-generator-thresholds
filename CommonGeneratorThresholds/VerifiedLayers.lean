module

public import CommonGeneratorThresholds.VerifiedMatrix

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Verified
open InvariantTensorRank Tensor Word Requests Filter Module
open scoped Classical
universe u

variable {n j : ℕ} {x : ℕ → ℕ} {c t : ℝ}

theorem degree_pair (hn : 9 ≤ n) :
    tableauDegree (rowPair n 0) = 1 ∧ tableauDegree (rowPair n 1) = n-1 ∧
    tableauDegree (rowPair n 2) = n.choose 2 - n.choose 1 :=
  CommonGeneratorThresholds.degree_pair tableau_degrees hn

theorem low_degree_endpoint (hn : 9 ≤ n) :
    tableauDegree (rowPair n 2) = secondDegree n ∧ tableauDegree (columnPair n 2) = secondDegree n :=
  CommonGeneratorThresholds.low_degree_endpoint tableau_degrees hn

theorem low_degree_labels (hn : 9 ≤ n) (hx : RowShape x n) :
    (tableauDegree x = 1 ↔ x = rowPair n 0 ∨ x = columnPair n 0) ∧
    (tableauDegree x = n - 1 ↔ x = rowPair n 1 ∨ x = columnPair n 1) :=
  CommonGeneratorThresholds.low_degree_labels tableau_degrees hn hx

theorem low_degree_cases
    (hn : 9 ≤ n) (hx : RowShape x n) :
    (tableauDegree x = 1 ∧ (x = rowPair n 0 ∨ rowCount x n = n)) ∨
    (tableauDegree x = n-1 ∧ (x = rowPair n 1 ∨ rowCount x n = n-1)) ∨ secondDegree n ≤ tableauDegree x :=
  CommonGeneratorThresholds.low_degree_cases tableau_degrees (low_degrees tableau_degrees) hn hx

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

theorem sharp_dimension (hn : 9 ≤ n)
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ n)
    (ht : 1 ≤ t) (hu' : t < (secondDegree n : ℝ)) :
    finrank ℚ (hull (fullFamily.{u} I n) t) =
      contents n (Fintype.card (I false)) * contents n (Fintype.card (I true)) +
      if ((n-1 : ℕ) : ℝ) ≤ t then
        letters n (Fintype.card (I false)) * letters n (Fintype.card (I true)) else 0 := by
  obtain ⟨L,_,f,b,⟨D⟩,⟨E⟩⟩ := spectrum I n hn
  exact CommonGeneratorThresholds.sharp_dimension D E hn hu ht hu'

def partitionEntry (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (hn : 0 < n) (e : SchurCell (partitionMult I n)) :=
  let _ := allPartitions n
  let D := Classical.choice (rational_coordinates (I := I) tableau_degrees tableau_schur_weyl hn)
  schurWrite D (schurUnit ℚ (partitionDegree n) e)

theorem layer_profile (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (j : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      hull (fullFamily.{u} I n) (c*(n:ℝ)^j) = Submodule.span ℚ
        (Set.range fun a : {a : SchurCell (partitionMult I n) //
          layerAdmitted tableauDegree n j c a.1.val} => partitionEntry I hn a.val) := by
  filter_upwards [layer_test j (Fintype.card (I false)) hc] with n ht hn
  let _ := allPartitions n
  let D := Classical.choice (rational_coordinates (I := I) tableau_degrees tableau_schur_weyl hn)
  obtain ⟨b,W⟩ := weyl_from_schur tableau_schur_weyl I n hn
  have hm (a : SchurCell (partitionMult I n)) :
      (partitionDegree n a.1 : ℝ) ≤ c*(n:ℝ)^j ↔ layerAdmitted tableauDegree n j c a.1.val := by
    have he : 0 < partitionMult I n a.1 false := (a.2 false).isLt.bot_lt
    have hb : 0 < b a.1 false := he.trans_eq (congrFun (congrFun (multiplicities_known W) a.1) false)
    rw [degree_known tableau_degrees]
    exact ht _ a.1.property ((W.support a.1 false).mp hb)
  rw [schur_hull D]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨⟨a.val,(hm _).mp a.property⟩,rfl⟩
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨a.val,(hm _).mpr a.property⟩,rfl⟩

theorem partition_hull (hn : 0 < n) (t : ℝ) :
    hull (fullFamily.{u} I n) t = Submodule.span ℚ
      (Set.range fun a : AllowedCell (partitionMult I n) (partitionDegree n) t =>
        partitionEntry I hn a.val) := by
  let _ := allPartitions n
  let D := Classical.choice (rational_coordinates (I := I) tableau_degrees tableau_schur_weyl hn)
  exact schur_hull D

theorem weyl_pieri (hn : 1 ≤ n) {l s : YoungLabel n}
    (he : l.val = rowPair n 0) (hs : s.val = rowPair n 1) (i : Bool) :
    partitionMult I n l i + partitionMult I n s i =
      (Fintype.card (I i)).multichoose 1 * (Fintype.card (I i)).multichoose (n-1) := by
  obtain ⟨b,W⟩ := weyl_from_schur tableau_schur_weyl I n hn
  rw [multiplicities_known W]
  exact CommonGeneratorThresholds.weyl_pieri W hn (l := l) (s := s) he hs i

variable {K : Type*} [Field K] [CharZero K]

def partitionCast (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (hn : 0 < n) (K : Type*) [Field K] [CharZero K] :=
  let _ := allPartitions n
  let D := Classical.choice (rational_coordinates (I := I) tableau_degrees tableau_schur_weyl hn)
  schurCast D K

theorem off_field (hn : 0 < n) {X : (∀ i, Fin n → I i) → K} (hi : Invariant X)
    (y : ∀ i, SchurLeg (partitionDegree n) (partitionMult I n) i)
    (h : (y false).1 ≠ (y true).1) :
    localMap X (partitionCast I hn K) y = 0 := by
  let _ := allPartitions n
  let D := Classical.choice (rational_coordinates (I := I) tableau_degrees tableau_schur_weyl hn)
  exact schur_off_field D hi y h

theorem copy_field (hn : 0 < n) {X : (∀ i, Fin n → I i) → K} (hi : Invariant X)
    (a : SchurCell (partitionMult I n)) (r : Fin (partitionDegree n a.1)) :
    let Y := localMap X (partitionCast I hn K)
    let g : ∀ i, Fin (partitionDegree n a.1) → SchurLeg (partitionDegree n) (partitionMult I n) i :=
      fun i j => ⟨a.1,a.2 i,j⟩
    pull Y g = Y (schurPlace a (fun _ => r)) • equalityMatrix K (Fin (partitionDegree n a.1)) := by
  let _ := allPartitions n
  let D := Classical.choice (rational_coordinates (I := I) tableau_degrees tableau_schur_weyl hn)
  exact schur_copy_field D hi a r

variable [∀ i, DecidableEq (I i)] {h : ℕ} (Z : ∀ i, Reference (I i) h)

theorem sharp_hull (hn : 9 ≤ h+1)
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1)
    (ht : 1 ≤ t) (ht' : t < (secondDegree (h+1) : ℝ)) :
    hull (fullFamily.{u} I (h+1)) t = Submodule.span ℚ (firstList ℚ Z t : Set _) :=
  CommonGeneratorThresholds.sharp_hull Z spectrum hn hu ht ht'

theorem sharp_space (hn : 9 ≤ h+1)
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1)
    (ht : 1 ≤ t) (ht' : t < (secondDegree (h+1) : ℝ))
    {X : (∀ i, Fin (h+1) → I i) → K} (hi : Invariant X) (hx : asymptoticRank X ≤ t) :
    X ∈ Submodule.span K (firstList K Z t : Set _) :=
  CommonGeneratorThresholds.sharp_space Z spectrum hn hu ht ht' hi hx

end CommonGeneratorThresholds.Verified
