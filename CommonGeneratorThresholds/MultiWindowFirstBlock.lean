module

public import CommonGeneratorThresholds.MultiWindowSpace

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Requests Equiv Module
open scoped Classical
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h n : ℕ} {t : ℝ}
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {Z : ∀ i, Reference (I i) h}

def mixedContent {A : Type} (p : Sym A n) := ∃ a ∈ p, ∃ b ∈ p, a ≠ b

def mixedPair (p : ∀ i, Sym (I i) n) :=
  ∃ i j, i ≠ j ∧ mixedContent (p i) ∧ mixedContent (p j)

def activePair (I : ι → Type) [∀ i, Fintype (I i)] :=
  ∃ i j, i ≠ j ∧ 1 < Fintype.card (I i) ∧ 1 < Fintype.card (I j)

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (I i)] in
theorem mixed_active {p : ∀ i, Sym (I i) n} (hp : mixedPair p) : activePair I := by
  obtain ⟨i,j,hij,⟨a,_,b,_,hab⟩,c,_,d,_,hcd⟩ := hp
  exact ⟨i,j,hij,Fintype.one_lt_card_iff.mpr ⟨a,b,hab⟩,Fintype.one_lt_card_iff.mpr ⟨c,d,hcd⟩⟩

omit [Fintype ι] [∀ i, DecidableEq (I i)] in
theorem active_mixed [∀ i, Nonempty (I i)] (hh : 1 ≤ h)
    (hp : activePair I) : ∃ p : ∀ i, Sym (I i) (h+1), mixedPair p := by
  have aux (i) (hi : 1 < Fintype.card (I i)) : ∃ p : Sym (I i) (h+1), mixedContent p := by
    obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp hi
    cases h with
    | zero => omega
    | succ k =>
      exact ⟨Sym.cons a (Sym.cons b (Sym.replicate k a)),a,by simp,b,by simp,hab⟩
  obtain ⟨i,j,hij,hi,hj⟩ := hp
  obtain ⟨p,hp⟩ := aux i hi
  obtain ⟨q,hq⟩ := aux j hj
  let r (k : ι) := Sym.replicate (h+1) (Classical.arbitrary (I k))
  exact ⟨Function.update (Function.update r i p) j q,i,j,hij,
    by simpa [Function.update_of_ne hij] using hp,by simpa using hq⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [Field K] in
theorem single_orbit {p : ∀ i, Sym (I i) n} (hp : ¬mixedPair p)
    {X : (∀ i, Content (p i)) → K} (hi : contentInvariant p X) :
    ∃ a, X = fun _ => a := by
  let y : ∀ i, Content (p i) := fun i => ⟨rep _,profile_rep _⟩
  refine ⟨X y,funext fun x => ?_⟩
  have aux (k : ι) (hk : ¬mixedContent (p k)) (a b : Content (p k)) : a = b := by
    apply Subtype.ext
    funext l
    by_contra h
    exact hk ⟨a.val l,by simpa only [a.property] using (occurs_iff (a.val l) a.val).mpr ⟨l,rfl⟩,
      b.val l,by simpa only [b.property] using (occurs_iff (b.val l) b.val).mpr ⟨l,rfl⟩,h⟩
  by_cases he : x = y
  · rw [he]
  obtain ⟨i,hne⟩ := Function.ne_iff.mp he
  have hm : mixedContent (p i) := Classical.byContradiction fun e => hne (aux i e _ _)
  obtain ⟨σ,hσ⟩ := perm_of_profile ((x i).property.trans (y i).property.symm)
  refine Eq.trans (congrArg X ?_) (hi σ y)
  funext j
  by_cases h : i = j
  · subst j
    exact Subtype.ext hσ.symm
  exact aux j (fun hj => hp ⟨i,j,h,hm,hj⟩) _ _

end CommonGeneratorThresholds.Multi
