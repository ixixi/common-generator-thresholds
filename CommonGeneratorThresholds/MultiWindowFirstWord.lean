module

public import CommonGeneratorThresholds.MultiWindowFirstWitness

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Requests Equiv Module
open scoped Classical
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h n : ℕ} {t : ℝ}
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {Z : ∀ i, Reference (I i) h}

theorem window_price_bound (Z : ∀ i, Reference (I i) h) (hh : 3 ≤ h) (t : ℝ) :
    Fintype.card {q : Label Z // Admissible t q} ≤ wordCost.{u} I (h+1) t := by
  have hw : window ℚ Z t ≤ hull (fullFamily.{u} I (h+1)) t := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q,rfl⟩
    exact rational_word_mem (basis_invariant _ _) ((basis_rank ℚ hh q.val).le.trans q.property.2)
  obtain ⟨S,_,hs,hc⟩ := price_spec (fullFamily.{u} I (h+1)) t
  rw [← window_dimension ℚ Z hh t]
  exact (Submodule.finrank_mono (hw.trans (hull_le.mpr hs))).trans
    ((finrank_span_finset_le_card _).trans_eq hc)

theorem pair_word_bound [∀ i, Nonempty (I i)] (hh : 3 ≤ h) (ha : activePair I)
    (ht : (h : ℝ) ≤ t) : wordCount I (h+1) < wordCost.{u} I (h+1) t := by
  let Z := fun i => references (I i) h
  obtain ⟨p,hp⟩ := active_mixed (h := h) (by omega) ha
  obtain ⟨q,_,hq⟩ := pair_label Z hp
  have ht' : 1 ≤ t := le_trans (by exact_mod_cast (show 1 ≤ h by omega)) ht
  let f (r : ∀ i, Sym (I i) (h+1)) : {q : Label Z // Admissible t q} :=
    ⟨fun i => .inl (r i),by simp [Admissible,marks,degree,ht']⟩
  refine lt_of_lt_of_le (Fintype.card_lt_of_injective_not_surjective f ?_ ?_)
    (window_price_bound Z hh t)
  · intro a b he
    exact congrArg (fun r => labelContent r.val) he
  · intro hs
    obtain ⟨r,hr⟩ := hs ⟨q,by simp [Admissible,hq,degree,ht]⟩
    have he : (f r).val = q := congrArg Subtype.val hr
    rw [← he] at hq
    simp [f,marks] at hq

end CommonGeneratorThresholds.Multi
