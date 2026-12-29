module

public import CommonGeneratorThresholds.Application

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Equiv
open scoped Classical

universe u₀
variable {ι : Type} {I : ι → Type} [∀ i, Fintype (I i)] {n : ℕ} {u : ℝ}

/-- With at most one nontrivial alphabet, simultaneous permutation is
transitive on every content block. -/
theorem few_leaves_orbit (h : ∀ i j, 1 < Fintype.card (I i) → 1 < Fintype.card (I j) → i = j)
    (p : ∀ i, Sym (I i) n) (x y : ∀ i, Content (p i)) :
    ∃ σ : Perm (Fin n), (fun j => act (p j) σ (y j)) = x := by
  by_cases hactive : ∃ i, 1 < Fintype.card (I i)
  · obtain ⟨i, hi⟩ := hactive
    obtain ⟨σ, hσ⟩ := perm_of_profile ((x i).property.trans (y i).property.symm)
    refine ⟨σ, funext fun j => Subtype.ext ?_⟩
    by_cases hj : 1 < Fintype.card (I j)
    · rw [h j i hj hi]
      exact hσ
    have : Subsingleton (I j) := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hj)
    exact Subsingleton.elim _ _
  refine ⟨1, funext fun j => Subtype.ext ?_⟩
  have : Subsingleton (I j) :=
    Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp fun hj => hactive ⟨j, hj⟩)
  exact Subsingleton.elim _ _

theorem few_leaves_price [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (I i)]
    (h : ∀ i j, 1 < Fintype.card (I i) → 1 < Fintype.card (I j) → i = j)
    (n : ℕ) (hu : 1 ≤ u) :
    wordCost.{u₀} I n u = Fintype.card (∀ i, Sym (I i) n) := by
  obtain ⟨j, _, hj⟩ := exists_nat_pow_near hu (show (1:ℝ) < 2 by norm_num)
  apply word_low _ hu hj
  intro p K _ _ X hx _
  let y : ∀ i, Content (p i) := fun i => ⟨rep _, profile_rep _⟩
  refine ⟨X y, funext fun x => ?_⟩
  obtain ⟨σ, rfl⟩ := few_leaves_orbit h p x y
  exact hx σ y

end CommonGeneratorThresholds
