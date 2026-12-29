module

public import CommonGeneratorThresholds.MultiWindowFirstBlock
public import CommonGeneratorThresholds.MultiWindowBlock

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Requests Equiv Module
open scoped Classical
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h n : ℕ} {t : ℝ}
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {Z : ∀ i, Reference (I i) h}

theorem pair_label (Z : ∀ i, Reference (I i) h) {p : ∀ i, Sym (I i) (h+1)}
    (hp : mixedPair p) : ∃ q : Label Z, labelContent q = p ∧ (marks q).card = 2 := by
  have aux (i) (hi : mixedContent (p i)) : ∃ s : Slot (Z i),
      slotContent s = p i ∧ s.isRight = true := by
    obtain ⟨a,ha,b,hb,hab⟩ := hi
    by_cases e : a = (Z i).base (p i)
    · exact ⟨.inr ⟨p i,b,by rw [← e]; exact hab.symm,hb⟩,rfl,rfl⟩
    exact ⟨.inr ⟨p i,a,e,ha⟩,rfl,rfl⟩
  obtain ⟨i,j,hij,hi,hj⟩ := hp
  obtain ⟨s,hs,hs'⟩ := aux i hi
  obtain ⟨v,hv,hv'⟩ := aux j hj
  let q : Label Z := Function.update (Function.update (fun k => Sum.inl (p k)) i s) j v
  refine ⟨q,?_,?_⟩
  · funext k
    by_cases hk : k = i
    · subst k; simp [labelContent,q,Function.update_of_ne hij,hs]
    by_cases hl : k = j
    · subst k; simp [labelContent,q,hv]
    simp [labelContent,q,hk,hl,slotContent]
  have he : marks q = {i,j} := by
    ext k
    by_cases hk : k = i
    · subst k; simp [marks,q,Function.update_of_ne hij,hs']
    by_cases hl : k = j
    · subst k; simp [marks,q,hv']
    simp [marks,q,hk,hl]
  rw [he,Finset.card_pair hij]

theorem pair_witness (K : Type*) [Field K] [CharZero K] [∀ i, Nonempty (I i)]
    (hh : 3 ≤ h) {p : ∀ i, Sym (I i) (h+1)} (hp : mixedPair p) :
    ∃ X : (∀ i, Content (p i)) → K, contentInvariant p X ∧
      asymptoticRank X = h ∧ ¬∃ a, X = fun _ => a := by
  obtain ⟨q,hq,hm⟩ := pair_label (fun i => references (I i) h) hp
  let X := pull (basisTerm K q) (J := fun i => Content (p i)) (fun _ x => x.val)
  have hx : asymptoticRank X = h := by
    rw [← (pad_ranks p X).2,show pad p X = basisTerm K q from pad_basisTerm hq,basis_rank K hh,hm]
    simp [degree]
  refine ⟨X,fun σ x => basis_invariant K q σ (fun i => (x i).val),hx,?_⟩
  rintro ⟨a,ha⟩
  have h1 : rank X ≤ 1 := by
    rw [ha]
    exact rank_le ⟨fun _ => a,fun _ _ _ => 1,fun _ => by simp⟩
  have h2 : (h:ℝ) ≤ 1 := hx.ge.trans ((asymptotic_le_rank X).trans (by exact_mod_cast h1))
  have h3 : h ≤ 1 := by exact_mod_cast h2
  omega

theorem pair_block_bound [∀ i, Nonempty (I i)] (hh : 3 ≤ h)
    {p : ∀ i, Sym (I i) (h+1)} (hp : mixedPair p) (ht : (h : ℝ) ≤ t) :
    h ≤ price (blockFamily.{u} p) t := by
  let K := ULift.{u} ℚ
  let _ : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
  obtain ⟨X,hi,hx,_⟩ := pair_witness K hh hp
  obtain ⟨S,hs,he,hc⟩ := price_spec (blockFamily.{u} p) t
  have hl := rank_in_span K S hs (he K X hi (hx.le.trans ht))
  have hu : (h:ℝ) ≤ ↑S.card := hx.ge.trans ((asymptotic_le_rank X).trans (Nat.cast_le.mpr hl))
  exact (Nat.cast_le.mp hu).trans_eq hc

end CommonGeneratorThresholds.Multi
