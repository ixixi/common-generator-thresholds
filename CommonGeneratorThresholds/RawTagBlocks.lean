module

public import CommonGeneratorThresholds.RawPolyDefs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open InvariantTensorRank Tensor
open scoped Classical

variable {ι : Type} [Fintype ι] {I : ι → Type} [∀ k, Fintype (I k)] {M : ℕ}

/-- Disjoint blocks with one common label on all legs. -/
def allTag (B : Fin M → (∀ k, I k) → ℚ) (x : ∀ k, Fin M × I k) : ℚ :=
  ∑ h, if ∀ k, (x k).1 = h then B h (fun k => (x k).2) else 0

omit [∀ k, Fintype (I k)] in
theorem allTag_apply (i : ι) (B : Fin M → (∀ k, I k) → ℚ) (x : ∀ k, Fin M × I k) :
    allTag B x =
      if ∀ k, (x k).1 = (x i).1 then B (x i).1 (fun k => (x k).2) else 0 := by
  unfold allTag
  rw [Fintype.sum_eq_single (x i).1]
  exact fun h hh => ite_eq_right (fun e => hh (e i).symm)

private def mergeTag {α : Type} : α ⊕ (Fin M × α) → Fin (M+1) × α
  | .inl a => (0,a)
  | .inr p => (p.1.succ,p.2)

private theorem allTag_succ (B : Fin (M+1) → (∀ k, I k) → ℚ) :
    arraySum (B 0) (allTag (fun h : Fin M => B h.succ)) =
      pull (allTag B) (fun _ => mergeTag) := by
  funext x
  let a : ∀ k, I k := fun k => (mergeTag (x k)).2
  unfold arraySum pull allTag
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fintype.sum_eq_single a]
    · have he : (fun k => Sum.inl (a k)) = x ↔ ∀ k, (mergeTag (x k)).1 = 0 := by
        rw [funext_iff]
        exact forall_congr' fun k => by cases hk : x k <;> simp [a,hk,mergeTag]
      simp only [he]
      rfl
    intro b hb
    exact ite_eq_right fun he => hb (by unfold a; rw [← he]; rfl)
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_eq_single (fun k => (h,a k))]
  · simp only [ite_true, implies_true]
    refine if_congr ?_ rfl rfl
    rw [funext_iff]
    exact forall_congr' fun k => by
      cases hk : x k with
      | inl v => simp [a,hk,mergeTag,Ne.symm (Fin.succ_ne_zero h)]
      | inr p => rcases p with ⟨l,v⟩; simp [a,hk,mergeTag,eq_comm]
  intro b hb
  split_ifs with he hf
  · exfalso
    apply hb
    funext k
    exact Prod.ext (hf k) (by simp [a, ← he,mergeTag])
  all_goals rfl

theorem allTag_le (P : RawPoint ι) (B : Fin M → (∀ k, I k) → ℚ) :
    ∑ h, P.eval (B h) ≤ P.eval (allTag B) := by
  induction M with
  | zero => simpa using P.nonneg (allTag B)
  | succ M ih =>
    rw [Fin.sum_univ_succ]
    apply le_trans (add_le_add_right (ih (fun h => B h.succ)) _)
    rw [← P.additive,allTag_succ]
    exact P.pull_bound _ _

end CommonGeneratorThresholds.CP
