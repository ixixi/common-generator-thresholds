module

public import CommonGeneratorThresholds.MultiWindowBlockSpace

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

abbrev BlockSlot {A : Type} [Fintype A] [DecidableEq A] (z : Reference A h)
    (p : Sym A (h+1)) (b : Prop) :=
  {s : Slot z // (s.isRight = true ↔ b) ∧ slotContent s = p}

def multiplicity {A : Type} [Fintype A] [DecidableEq A] (p : Sym A (h+1)) :=
  Fintype.card {a : A // a ∈ p} - 1

theorem block_card {A : Type} [Fintype A] [DecidableEq A] (z : Reference A h)
    (p : Sym A (h+1)) (b : Prop) [Decidable b] :
    Fintype.card (BlockSlot z p b) = if b then multiplicity p else 1 := by
  split
  · rename_i hb
    let f : {a : A // a ≠ z.base p ∧ a ∈ p} → BlockSlot z p b :=
      fun a => ⟨.inr ⟨p,a⟩,by simp [hb,slotContent]⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a c he
        have hh := Sum.inr.inj (congrArg Subtype.val he)
        exact eq_of_heq (Sigma.mk.inj hh).2
      · rintro ⟨r|⟨r,a⟩,hr⟩
        · simp [hb] at hr
        have he : r = p := hr.2
        subst r
        exact ⟨a,rfl⟩
    rw [← Fintype.card_congr (Equiv.ofBijective f hf),multiplicity,
      Fintype.card_subtype,Fintype.card_subtype]
    have he : (Finset.univ.filter fun a => a ≠ z.base p ∧ a ∈ p) =
        (Finset.univ.filter fun a => a ∈ p).erase (z.base p) := by ext; simp
    rw [he,Finset.card_erase_of_mem (by simp [z.occurs])]
  · rename_i hb
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨.inl p,by simp [slotContent,hb]⟩,?_⟩
    rintro ⟨r|r,hr⟩
    · have he : r = p := hr.2
      subst r
      rfl
    simp [hb] at hr
def block_assemble (Z : ∀ i, Reference (I i) h) (p : ∀ i, Sym (I i) (h+1)) (t : ℝ)
    (x : Σ s : AllowedMarks h t ι, ∀ i, BlockSlot (Z i) (p i) (i ∈ s.val)) :
    BlockIndex Z p t :=
  ⟨fun i => (x.2 i).val,by
    have he : marks (Z := Z) (fun i => (x.2 i).val) = x.1.val := by
      ext i
      simpa [marks] using (x.2 i).property.1
    exact ⟨by rw [Admissible, he]; exact x.1.property,funext fun i => (x.2 i).property.2⟩⟩

theorem block_slot_heq {A : Type} [Fintype A] [DecidableEq A] {z : Reference A h}
    {p : Sym A (h+1)} {a b : Prop} (he : a = b)
    (x : BlockSlot z p a) (y : BlockSlot z p b) (h : x.val = y.val) : HEq x y := by
  cases he
  exact heq_of_eq (Subtype.ext h)

def block_equiv (Z : ∀ i, Reference (I i) h) (p : ∀ i, Sym (I i) (h+1)) (t : ℝ) :
    BlockIndex Z p t ≃
    Σ s : AllowedMarks h t ι, ∀ i, BlockSlot (Z i) (p i) (i ∈ s.val) where
  toFun q := ⟨⟨marks q.val,q.property.1⟩,fun i => ⟨q.val i,by simp [marks],congrFun q.property.2 i⟩⟩
  invFun := block_assemble Z p t
  left_inv q := rfl
  right_inv := by
    rintro ⟨s,v⟩
    let q : Label Z := fun i => (v i).val
    have he : marks q = s.val := by ext i; simpa [marks,q] using (v i).property.1
    apply Sigma.ext (Subtype.ext he)
    exact Function.hfunext (by rfl) (by
      intro i j hij
      cases hij
      exact block_slot_heq (congrArg (fun s : Finset ι => i ∈ s) he) _ _ rfl)

theorem block_dimension [∀ i, Nonempty (I i)] (p : ∀ i, Sym (I i) (h+1))
    (HS : MatrixSpectrumInput)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    finrank ℚ (hull (blockFamily.{u} p) t) =
      ∑ s : AllowedMarks h t ι, ∏ i, if i ∈ s.val then multiplicity (p i) else 1 := by
  let z i := references (I i) h
  rw [block_window_hull z p HS hn hd ht hu,blockWindow,
    finrank_span_eq_card (block_ind ℚ (by omega) z p t),
    Fintype.card_congr (block_equiv z p t),Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => block_card (z i) (p i) _

end CommonGeneratorThresholds.Multi
