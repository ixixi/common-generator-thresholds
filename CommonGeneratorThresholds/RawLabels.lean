module

public import CommonGeneratorThresholds.RawLimit

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests Filter
open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J]

/-- One shared label of dimension Q j on each occurrence j. -/
def labelTensor (w : J → ι → Prop) (Q : J → ℕ)
    (x : ∀ i, ∀ j : {j // w j i}, Fin (Q j.val)) : ℚ :=
  if ∃ y : ∀ j, Fin (Q j), (fun i (j : {j // w j i}) => y j.val) = x then 1 else 0

variable [DecidableEq ι] [DecidableEq J]

theorem labelTensor_rank (w : J → ι → Prop) (m : J → ℕ) :
    rank (labelTensor w (fun j => 2^(m j))) = rank (edgeTensor (bitCopies w m)) := by
  let E (j) : Fin (2^(m j)) ≃ (Fin (m j) → Bool) :=
    Fintype.equivOfCardEq (by simp)
  let F (i) (x : ∀ j : {j // w j i}, Fin (2^(m j.val))) (u : {u // bitCopies w m u i}) :=
    E u.val.1 (x ⟨u.val.1,u.property⟩) u.val.2
  have he : labelTensor w (fun j => 2^(m j)) = pull (edgeTensor (bitCopies w m)) F := by
    funext x
    unfold labelTensor pull edgeTensor
    have hh : (∃ y : ∀ j, Fin (2^(m j)), (fun i (j : {j // w j i}) => y j.val) = x) ↔
        ∃ y : (Σ j, Fin (m j)) → Bool, (fun i (u : {u // bitCopies w m u i}) => y u.val) =
          fun i => F i (x i) := by
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨fun u => E u.1 (y u.1) u.2,rfl⟩
      rintro ⟨y,hy⟩
      refine ⟨fun j => (E j).symm (fun s => y ⟨j,s⟩),?_⟩
      funext i j
      apply (E j.val).injective
      rw [Equiv.apply_symm_apply]
      funext s
      exact congrFun (congrFun hy i) ⟨⟨j.val,s⟩,j.property⟩
    split_ifs <;> tauto
  rw [he]
  have hi (i) : Function.Injective (F i) := by
    intro x y h
    funext j
    apply (E j.val).injective
    funext s
    exact congrFun h ⟨⟨j.val,s⟩,j.property⟩
  refine (restrict_support _ _ hi ?_).1
  intro x _
  refine ⟨fun i j => (E j.val).symm (fun s => x i ⟨⟨j.val,s⟩,j.property⟩),?_⟩
  funext i u
  rcases u with ⟨⟨j,s⟩,hj⟩
  simp [F]

variable [Nontrivial ι] {w : J → ι → Prop} {a : J → ℝ}

/-- The ordinary rank limit in the label-dimension convention. -/
theorem ZhouLaws.label_limit (Z : ZhouLaws) (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (ha : ∀ j, 0 ≤ a j) :
    Tendsto (fun n : ℕ => Real.logb 2
      (rank (labelTensor w (fun j => 2^⌊(n:ℝ)*a j⌋₊))) / n)
        atTop (nhds (realPriceMax w a)) := by
  have e (n : ℕ) : rank (labelTensor w (fun j => 2^⌊(n:ℝ)*a j⌋₊)) =
      rank (edgeTensor (bitCopies w (roundedDown a n))) := labelTensor_rank w (roundedDown a n)
  simp only [e]
  exact Z.real_rank_limit hw ha

end CommonGeneratorThresholds
