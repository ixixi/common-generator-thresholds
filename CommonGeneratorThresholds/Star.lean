module

public import CommonGeneratorThresholds.Transport

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical

variable {ι M Q : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]
  [Fintype Q] (K : Type*) [Field K] {w : M → ι → Prop} (A : ι → Type)
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (d : Q)

/-- Old edges do not touch the new vertex. Each new edge has two endpoints. -/
def starEdges (A : ι → Type) (w : M → ι → Prop) : M ⊕ Sigma A → Option ι → Prop
  | .inl _, .none => False
  | .inl j, .some i => w j i
  | .inr _, .none => True
  | .inr a, .some i => a.1 = i

omit [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem star_incident (hw : ∀ j, ∃ i, w j i) : ∀ j, ∃ i, starEdges A w j i := by
  rintro (j|j)
  · obtain ⟨i,hi⟩ := hw j
    exact ⟨some i,hi⟩
  exact ⟨none,trivial⟩

abbrev starLeg (A : ι → Type) (M Q : Type) :=
  augmented (fun i => (A i → Q) × (M → Q)) (∀ i, A i → Q)

def starRow : ∀ i, starLeg A M Q i → (M ⊕ Sigma A → Q)
  | none, p => Sum.elim (fun _ => d) (fun a => p a.1 a.2)
  | some i, x => Sum.elim x.2 (Function.extend (Sigma.mk i) x.1 (fun _ => d))

omit [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype Q]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem star_row_inj (i : Option ι) : Function.Injective (starRow (M := M) A d i) := by
  have hi (i : ι) : Function.Injective (Sigma.mk i : A i → Sigma A) := by
    intro x y h
    simpa using h
  cases i with
  | none =>
    intro x y h
    exact funext fun i => funext fun a => congrFun h (Sum.inr ⟨i,a⟩)
  | some i =>
    intro x y h
    refine Prod.ext (funext fun a => ?_) (funext fun j => congrFun h (Sum.inl j))
    simpa [starRow,(hi i).extend_apply] using congrFun h (.inr ⟨i,a⟩)

def packed (w : M → ι → Prop) (p : ∀ i, A i → Q) (y : M → Q) :
    ∀ i, starLeg A M Q i
  | none => p
  | some i => (p i,view d w i y)

omit [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype Q]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem star_row_view (w : M → ι → Prop) (y : M ⊕ Sigma A → Q) (i : Option ι) :
    starRow A d i (packed A d w (fun i a => y (.inr ⟨i,a⟩)) (fun j => y (.inl j)) i) =
    view d (starEdges A w) i y := by
  funext j
  cases i with
  | none => cases j <;> simp [starRow,packed,view,starEdges]
  | some i =>
    rcases j with j|⟨k,a⟩
    · by_cases h : w j i <;> simp [starRow,packed,view,starEdges,h]
    by_cases he : k = i
    · subst k
      have hi : Function.Injective (Sigma.mk i : A i → Sigma A) := by intros x y h; simpa using h
      simp [starRow,packed,view,starEdges,hi.extend_apply]
    have hn : ¬ ∃ b : A i, (⟨i,b⟩ : Sigma A) = ⟨k,a⟩ :=
      fun ⟨_,h⟩ => he (congrArg Sigma.fst h).symm
    simp [starRow,packed,view,starEdges,he,Function.extend_apply' _ _ _ hn]

theorem star_pull (hw : ∀ j, ∃ i, w j i) :
    sliceFamily (joint (fun i => A i → Q) (broadcast d w K)) =
      pull (broadcast d (starEdges A w) K) (starRow A d) := by
  funext x
  unfold sliceFamily joint pull
  rw [broadcast_value _ _ hw,broadcast_value _ _ (star_incident A hw)]
  have he :
      ((fun i => (x (some i)).1) = x none ∧
        ∃ y, (fun i => view d w i y) = fun i => (x (some i)).2) ↔
      ∃ y, (fun i => view d (starEdges A w) i y) = fun i => starRow A d i (x i) := by
    constructor
    · rintro ⟨hc,⟨y,hy⟩⟩
      let a : M ⊕ Sigma A → Q := Sum.elim y (fun j => x none j.1 j.2)
      refine ⟨a,funext fun i => ?_⟩
      rw [← star_row_view]
      apply congrArg (starRow A d i)
      cases i with
      | none => rfl
      | some i => exact Prod.ext (congrFun hc i).symm (congrFun hy i)
    rintro ⟨y,hy⟩
    have hh (i : Option ι) := star_row_inj (M := M) A d i
      ((star_row_view A d w y i).trans (congrFun hy i))
    have h1 : (fun i a => y (.inr ⟨i,a⟩)) = x none := hh none
    exact ⟨(funext fun i => (congrArg Prod.fst (hh (some i))).symm).trans h1,
      fun j => y (.inl j),funext fun i => congrArg Prod.snd (hh (some i))⟩
  split_ifs with h₁ h₂ h₃ h₃ h₃ <;> first | rfl | simp_all

theorem star_ranks (hw : ∀ j, ∃ i, w j i) :
    rank (sliceFamily (joint (fun i => A i → Q) (broadcast d w K))) =
      rank (broadcast d (starEdges A w) K) ∧
    asymptoticRank (sliceFamily (joint (fun i => A i → Q) (broadcast d w K))) =
      asymptoticRank (broadcast d (starEdges A w) K) := by
  rw [star_pull K A d hw]
  apply restrict_support _ _ (star_row_inj A d)
  intro x hx
  rw [broadcast_value _ _ (star_incident A hw)] at hx
  split at hx
  · rename_i he
    obtain ⟨y,rfl⟩ := he
    exact ⟨_,funext (star_row_view A d w y)⟩
  contradiction

end CommonGeneratorThresholds
