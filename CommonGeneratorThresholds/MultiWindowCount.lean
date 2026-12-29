module

public import CommonGeneratorThresholds.MultiWindowRead

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {Z : ∀ i, Reference (I i) h} {A : Type} [Fintype A] [DecidableEq A]

abbrev MarkedSlot (z : Reference A h) (b : Prop) := {q : Slot z // q.isRight = true ↔ b}

theorem slot_card [Nonempty A] (z : Reference A h) (b : Prop) [Decidable b] :
    Fintype.card (MarkedSlot z b) = if b then letters (h+1) (Fintype.card A)
      else contents (h+1) (Fintype.card A) := by
  split
  · rename_i h1
    rw [← card_extra z]
    let f : Extra z → MarkedSlot z b := fun u => ⟨.inr u,by simp [h1]⟩
    symm
    apply Fintype.card_congr (Equiv.ofBijective f ?_)
    constructor
    · exact fun u v huv => Sum.inr.inj (congrArg Subtype.val huv)
    · rintro ⟨p|u,hp⟩
      · simp [h1] at hp
      exact ⟨u,rfl⟩
  · rename_i h1
    rw [← card_contents A]
    let f : Sym A (h+1) → MarkedSlot z b := fun p => ⟨.inl p,by simp [h1]⟩
    symm
    apply Fintype.card_congr (Equiv.ofBijective f ?_)
    constructor
    · exact fun u v huv => Sum.inl.inj (congrArg Subtype.val huv)
    · rintro ⟨p|u,hp⟩
      · exact ⟨p,rfl⟩
      simp [h1] at hp

abbrev AllowedMarks (h : ℕ) (u : ℝ) (ι : Type) := {s : Finset ι // s.card ≠ 1 ∧ degree h s.card ≤ u}

def assembleMarks (Z : ∀ i, Reference (I i) h) (u : ℝ)
    (x : Σ s : AllowedMarks h u ι, ∀ i, MarkedSlot (Z i) (i ∈ s.val)) :
    {q : Label Z // Admissible u q} :=
  ⟨fun i => (x.2 i).val,by
    have he : marks (Z := Z) (fun i => (x.2 i).val) = x.1.val := by
      ext i
      simpa [marks] using (x.2 i).property
    rw [Admissible,he]; exact x.1.property⟩

theorem slot_heq {z : Reference A h} {a b : Prop} (he : a = b)
    (x : MarkedSlot z a) (y : MarkedSlot z b) (h : x.val = y.val) : HEq x y := by
  cases he
  exact heq_of_eq (Subtype.ext h)

def marks_equiv (Z : ∀ i, Reference (I i) h) (u : ℝ) :
    {q : Label Z // Admissible u q} ≃
    Σ s : AllowedMarks h u ι, ∀ i, MarkedSlot (Z i) (i ∈ s.val) where
  toFun q := ⟨⟨marks q.val,q.property⟩,fun i => ⟨q.val i,by simp [marks]⟩⟩
  invFun := assembleMarks Z u
  left_inv q := rfl
  right_inv := by
    rintro ⟨s,v⟩
    let q : Label Z := fun i => (v i).val
    have he : marks q = s.val := by ext i; simpa [marks,q] using (v i).property
    apply Sigma.ext (Subtype.ext he)
    exact Function.hfunext (by rfl) (by
      intro i j hij
      cases hij
      exact slot_heq (congrArg (fun s : Finset ι => i ∈ s) he) _ _ rfl)

theorem window_count (K : Type*) [Field K] [CharZero K] [∀ i, Nonempty (I i)]
    (Z : ∀ i, Reference (I i) h) (hh : 3 ≤ h) (u : ℝ) :
    finrank K (window K Z u) =
      ∑ s : AllowedMarks h u ι, ∏ i, if i ∈ s.val then letters (h+1) (Fintype.card (I i))
      else contents (h+1) (Fintype.card (I i)) := by
  rw [window_dimension K Z hh, Fintype.card_congr (marks_equiv Z u), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact slot_card (Z i) _

end CommonGeneratorThresholds.Multi
