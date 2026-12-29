module

public import CommonGeneratorThresholds.MultiWindowSpace

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {Z : ∀ i, Reference (I i) h} {t : ℝ} {K : Type*} [Field K]
  {p : ∀ i, Sym (I i) (h+1)} {q : Label Z}

def slotContent {A : Type} [Fintype A] [DecidableEq A] {z : Reference A h}
    (s : Slot z) : Sym A (h+1) :=
  match s with
  | .inl p => p
  | .inr e => e.1

def labelContent (q : Label Z) := fun i => slotContent (q i)

omit [DecidableEq ι] in
theorem basis_off (K : Type*) [Field K] {x : ∀ i, Fin (h+1) → I i}
    (he : labelContent q ≠ (fun i => profile (x i))) : basisTerm K q x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  refine Finset.sum_eq_zero fun t _ => Finset.prod_eq_zero (Finset.mem_univ i) ?_
  change slotContent (q i) ≠ profile (x i) at hi
  cases hh : q i <;> simp [hh,slotContent] at hi <;> simp [factor,Ne.symm hi]

theorem pad_basisTerm (hq : labelContent q = p) :
    pad p (pull (basisTerm K q) (J := fun i => Content (p i)) (fun _ x => x.val)) =
      basisTerm K q := by
  funext x
  rw [pad_apply]
  split_ifs with he
  · rfl
  exact (basis_off K (hq ▸ Ne.symm he)).symm

end CommonGeneratorThresholds.Multi
