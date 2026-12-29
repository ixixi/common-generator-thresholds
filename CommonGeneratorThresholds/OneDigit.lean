module

public import InvariantTensorRank.UnlabelledUpper

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {n : ℕ} (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (m : (∀ i, I i) → ℕ)
  (K : Type*) [Field K]

/-- One high digit, leaving the full width for the low digit. -/
def digitEmbedding (n : ℕ) : Fin n ↪ Unit × Fin n :=
  ⟨fun j => ((), j), fun _ _ h => congrArg Prod.snd h⟩

/-- A single local map works even with repeated requests. -/
theorem oneDigit_restriction (hg : shared z (M := Tickets m) Sigma.fst) (d : Fin n) :
    unlabelled p z K m = localMap (sharing d z K m)
      (digitMap (digitEmbedding n) p z m K default) := by
  rw [unlabelled_encode (digitEmbedding n) p z m K hg d, Fintype.sum_unique]
  rfl

theorem oneDigit_padded (hg : shared z (M := Tickets m) Sigma.fst) (d : Fin n) :
    ∃ F : ∀ i, (Fin n → I i) → (Tickets m → Fin n) → K,
      pad p (unlabelled p z K m) = localMap (sharing d z K m) F := by
  rw [oneDigit_restriction p z m K hg d, pad, localMap_comp]
  exact ⟨_, rfl⟩

/-- The comparisons have coefficient one, including after extension by zero. -/
theorem oneDigit_bounds (hg : shared z (M := Tickets m) Sigma.fst) (d : Fin n) :
    Invariant (pad p (unlabelled p z K m)) ∧
      rank (pad p (unlabelled p z K m)) ≤ rank (sharing d z K m) ∧
      asymptoticRank (pad p (unlabelled p z K m)) ≤ asymptoticRank (sharing d z K m) := by
  refine ⟨pad_invariant p (unlabelled_invariant K hg), ?_⟩
  obtain ⟨F, h⟩ := oneDigit_padded p z m K hg d
  rw [h]
  exact ⟨localMap_rank _ _, localMap_asymptotic _ _⟩

end CommonGeneratorThresholds
