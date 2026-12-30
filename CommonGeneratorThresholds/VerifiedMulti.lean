module

public import CommonGeneratorThresholds.VerifiedMatrix
public import CommonGeneratorThresholds.MultiWindowGrowth
public import CommonGeneratorThresholds.MultiWindowFirstFinal
public import CommonGeneratorThresholds.MultiWindowBlockCount
public import CommonGeneratorThresholds.MultiWindowRaw

/-! Finite windows for arbitrary numbers of alphabets. -/
@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Verified
open InvariantTensorRank Tensor Word Requests Filter Module Multi
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {t : ℝ}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem block_dimension [∀ i, Nonempty (I i)] (p : ∀ i, Sym (I i) (h+1))
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    finrank ℚ (hull (blockFamily.{u} p) t) =
      ∑ s : AllowedMarks h t ι, ∏ i, if i ∈ s.val then multiplicity (p i) else 1 :=
  Multi.block_dimension p spectrum hn hd ht hu

theorem low_block_price [∀ i, Nonempty (I i)] (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (p : ∀ i, Sym (I i) (h+1))
    (ht : 1 ≤ t) (hu : t < (h:ℝ)) : price (blockFamily.{u} p) t = 1 :=
  Multi.low_block_price spectrum hn hd p ht hu

theorem multi_plateau (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) {t : ℝ} (ht : ↑(h+1 : ℕ) ≤ t)
    (hu : t < secondDegree (h+1)) :
    hull (fullFamily.{u} I (h+1)) t = hull (fullFamily.{u} I (h+1)) (h+1 : ℕ) ∧
      wordCost.{u} I (h+1) t = wordCost.{u} I (h+1) (h+1 : ℕ) :=
  Multi.multi_plateau I spectrum hn hd ht hu

variable [∀ i, Nonempty (I i)]

theorem window_span (Z : ∀ i, Reference (I i) h) (K : Type*) [Field K] [CharZero K] (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (_ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    Submodule.span K {X : (∀ i, Fin (h+1) → I i) → K | Invariant X ∧ asymptoticRank X ≤ t} =
      window K Z t :=
  Multi.window_span Z K spectrum hn hd _ht hu

theorem window_hull (Z : ∀ i, Reference (I i) h)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (_ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    hull (fullFamily.{u} I (h+1)) t = window ℚ Z t :=
  Multi.window_hull Z spectrum hn hd _ht hu

theorem window_hull_count
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    finrank ℚ (hull (fullFamily.{u} I (h+1)) t) =
      ∑ s : AllowedMarks h t ι, ∏ i, if i ∈ s.val then letters (h+1) (Fintype.card (I i))
      else contents (h+1) (Fintype.card (I i)) :=
  Multi.window_hull_count spectrum hn hd ht hu

theorem first_word (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (ht : 1 ≤ t) :
    wordCount I (h+1) < wordCost.{u} I (h+1) t ↔ activePair I ∧ (h:ℝ) ≤ t :=
  Multi.first_word spectrum hn hd ht

theorem first_block (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (p : ∀ i, Sym (I i) (h+1))
    (ht : 1 ≤ t) : 1 < price (blockFamily.{u} p) t ↔ mixedPair p ∧ (h:ℝ) ≤ t :=
  Multi.first_block spectrum hn hd p ht

theorem low_iff_pow (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (ha : activePair I) (j : ℕ) :
    Low.{u} I (h+1) j ↔ 2^j ≤ h :=
  Multi.low_iff_pow spectrum hn hd ha j

theorem pair_cutIndex (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (ha : activePair I) :
    cutIndex.{u} I (h+1) = Nat.log 2 h :=
  Multi.pair_cutIndex spectrum hn hd ha

variable (Z : ∀ i, Reference (I i) h) (p : ∀ i, Sym (I i) (h+1))
theorem raw_hull
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : ↑(h+1 : ℕ) ≤ t) (hu : t < secondDegree (h+1)) :
    hull (fullFamily.{u} I (h+1)) t = Submodule.span ℚ (rawList ℚ Z) :=
  Multi.raw_hull Z spectrum hn hd ht hu

theorem block_window_span (K : Type*) [Field K] [CharZero K]
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (hu : t < secondDegree (h+1)) :
    Submodule.span K {X : (∀ i, Content (p i)) → K | contentInvariant p X ∧ asymptoticRank X ≤ t} =
      blockWindow K Z p t :=
  Multi.block_window_span Z p K spectrum hn hd hu

theorem block_window_hull
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    hull (blockFamily.{u} p) t = blockWindow ℚ Z p t :=
  Multi.block_window_hull Z p spectrum hn hd ht hu

variable {J : Type} [Fintype J] {E : J → Bool ↪ ι}

theorem multi_growth (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (hE : ∀ j k : J, j ≠ k → ∃ a, ∀ t, E k t ≠ E j a)
    (hl : ∀ j a, 1 < Fintype.card (I (E j a))) {s : ℝ} (hs : 1 ≤ s)
    (hu : s < secondDegree (h+1)) :
    let _ := allPartitions (h+1)
    let b := fun j => partitionMult (MatrixLeg I (E j)) (h+1)
    wordCost.{u} I (h+1) s +
      (∑ j, (∏ i : Other (E j), contents (h+1) (Fintype.card (I i))) *
        ∑ l, if partitionDegree (h+1) l = secondDegree (h+1) then b j l false * b j l true else 0)
      ≤ wordCost.{u} I (h+1) (secondDegree (h+1)) := by
  let _ := allPartitions (h+1)
  let D := fun j => Classical.choice (rational_coordinates (I := MatrixLeg I (E j))
    tableau_degrees tableau_schur_weyl (Nat.succ_pos h))
  exact Multi.multi_growth D spectrum hn hd hE hl hs hu

end CommonGeneratorThresholds.Verified
