module

public import CommonGeneratorThresholds.MultiWindowCount
public import CommonGeneratorThresholds.MultiWindowOverlap
public import CommonGeneratorThresholds.MultiWindowSpace

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  (Z : ∀ i, Reference (I i) h) {t : ℝ}

theorem raw_independent (K : Type*) [Field K] [CharZero K] (hh : 3 ≤ h) :
    LinearIndependent K (fun q : {q : Label Z // (marks q).card ≠ 1} => rawTerm K q.val) := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank]
  let n : ℝ := ↑(h+1 : ℕ)
  change _ = finrank K (Submodule.span K (rawList K Z))
  rw [← raw_list_span K Z hh (le_refl n),window_dimension K Z hh]
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl (Label Z))
  intro q
  change (marks q).card ≠ 1 ↔ Admissible n q
  have hd : degree h (marks q).card ≤ n := by
    unfold degree n
    split_ifs <;> first | exact (beta_bounds hh).2 | push_cast; linarith [Nat.cast_nonneg (α:=ℝ) h]
  exact ⟨fun hm => ⟨hm,hd⟩,fun ha => ha.1⟩

variable [∀ i, Nonempty (I i)]

theorem window_hull_count (HS : MatrixSpectrumInput)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    finrank ℚ (hull (fullFamily.{u} I (h+1)) t) =
      ∑ s : AllowedMarks h t ι, ∏ i, if i ∈ s.val then letters (h+1) (Fintype.card (I i))
      else contents (h+1) (Fintype.card (I i)) := by
  let z i := references (I i) h
  rw [window_hull z HS hn hd ht hu,window_count ℚ z (by omega)]

theorem raw_hull (HS : MatrixSpectrumInput)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : ↑(h+1 : ℕ) ≤ t) (hu : t < secondDegree (h+1)) :
    hull (fullFamily.{u} I (h+1)) t = Submodule.span ℚ (rawList ℚ Z) := by
  have ht' : (1:ℝ) ≤ ↑(h+1 : ℕ) := by exact_mod_cast Nat.succ_pos h
  rw [window_hull Z HS hn hd (ht'.trans ht) hu,raw_list_span ℚ Z (by omega) ht]

end CommonGeneratorThresholds.Multi
