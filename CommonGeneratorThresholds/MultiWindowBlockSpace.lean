module

public import CommonGeneratorThresholds.MultiWindowBlock
public import CommonGeneratorThresholds.MultiWindowCount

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

abbrev BlockIndex (Z : ∀ i, Reference (I i) h) (p : ∀ i, Sym (I i) (h+1)) (t : ℝ) :=
  {q : Label Z // Admissible t q ∧ labelContent q = p}

def blockAtom (K : Type*) [Field K] (q : BlockIndex Z p t) :=
  pull (basisTerm K q.val) (J := fun i => Content (p i)) (fun _ x => x.val)

def blockWindow (K : Type*) [Field K] (Z : ∀ i, Reference (I i) h)
    (p : ∀ i, Sym (I i) (h+1)) (t : ℝ) :=
  Submodule.span K (Set.range (blockAtom K (Z := Z) (p := p) (t := t)))

theorem block_ind (K : Type*) [Field K] [CharZero K] (hh : 3 ≤ h)
    (Z : ∀ i, Reference (I i) h) (p : ∀ i, Sym (I i) (h+1)) (t : ℝ) :
    LinearIndependent K (blockAtom K (Z := Z) (p := p) (t := t)) := by
  let f (q : BlockIndex Z p t) : {q : Label Z // Admissible t q} := ⟨q.val,q.property.1⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun q : {q : Label Z // Admissible t q} => q.val) he)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp ((basis_independent K Z hh t).comp f hf)
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, f]
  by_cases he : (fun i => profile (x i)) = p
  · simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, blockAtom, pull] using congrFun hc
      (fun i => ⟨x i,congrFun he i⟩)
  refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_
  exact basis_off K (by rw [q.property.2]; exact Ne.symm he)

omit [DecidableEq ι] in
theorem restrict_window {X : (∀ i, Fin (h+1) → I i) → K}
    (p : ∀ i, Sym (I i) (h+1)) (hx : X ∈ window K Z t) :
    pull X (J := fun i => Content (p i)) (fun _ x => x.val) ∈ blockWindow K Z p t := by
  change X ∈ Submodule.span K _ at hx
  induction hx using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨q,rfl⟩ := hy
    by_cases he : labelContent q.val = p
    · exact Submodule.subset_span ⟨⟨q.val,q.property,he⟩,rfl⟩
    have hz : pull (basisTerm K q.val) (J := fun i => Content (p i)) (fun _ x => x.val) = 0 := by
      funext x
      exact basis_off K (x := fun i => (x i).val)
        (by simpa only [funext fun i => (x i).property] using he)
    rw [hz]
    exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx

variable [∀ i, Nonempty (I i)] (Z : ∀ i, Reference (I i) h) (p : ∀ i, Sym (I i) (h+1))

theorem block_window_span (K : Type*) [Field K] [CharZero K] (HS : MatrixSpectrumInput)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (hu : t < secondDegree (h+1)) :
    Submodule.span K {X : (∀ i, Content (p i)) → K | contentInvariant p X ∧ asymptoticRank X ≤ t} =
      blockWindow K Z p t := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro X hx
    rw [← unpad p X]
    exact restrict_window p (window_contains Z HS hn hd hu (pad_invariant p hx.1)
      ((pad_ranks p X).2.le.trans hx.2))
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  exact Submodule.subset_span ⟨fun σ x => basis_invariant K q.val σ (fun i => (x i).val),
    (asymptotic_pull _ _).trans ((basis_rank K (by omega) q.val).le.trans q.property.1.2)⟩

theorem block_window_hull (HS : MatrixSpectrumInput)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    hull (blockFamily.{u} p) t = blockWindow ℚ Z p t := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨K,_,_,X,f,hi,hx,rfl⟩
    have hm : f ∘ pad p X ∈ hull (fullFamily.{u} I (h+1)) t :=
      Submodule.subset_span ⟨K,_,_,_,f,pad_invariant p hi,(pad_ranks p X).2.le.trans hx,rfl⟩
    rw [window_hull Z HS hn hd ht hu] at hm
    have he := restrict_window p hm
    have eq : pull (f ∘ pad p X) (J := fun i => Content (p i)) (fun _ x => x.val) =
        f ∘ X := funext fun x => congrArg f (congrFun (unpad p X) x)
    rw [eq] at he
    exact he
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  exact rational_block_mem (fun σ x => basis_invariant ℚ q.val σ (fun i => (x i).val))
    ((asymptotic_pull _ _).trans ((basis_rank ℚ (by omega) q.val).le.trans q.property.1.2))

end CommonGeneratorThresholds.Multi
