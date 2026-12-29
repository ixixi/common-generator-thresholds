module

public import CommonGeneratorThresholds.ThreeLeaves

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {I : ι → Type} [∀ i, Fintype (I i)] {i j k : ι}

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem triple_counts (hB : leaves I = {i,j,k}) {w : J → ι → Prop} (hw : Allowed I w) :
    ∃ x y z f : ℕ, ∀ p : Profile ι, edgePrice p w = tripleCost p i j k x y z f := by
  suffices ∀ U : Finset J, ∃ x y z f : ℕ, ∀ p : Profile ι,
      ∑ l ∈ U, p (w l) = tripleCost p i j k x y z f from this _
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp [tripleCost,pairCost]⟩
  | @insert l U hl ih =>
    obtain ⟨x,y,z,f,h⟩ := ih
    rcases triple_cases hB hw l with h'|h'|h'|h'
    · refine ⟨x+1,y,z,f,fun p => ?_⟩
      rw [Finset.sum_insert hl,h,show p (w l) = p {i,j} from congrArg p h']
      simp only [tripleCost,pairCost,Nat.cast_add,Nat.cast_one]; ring
    · refine ⟨x,y+1,z,f,fun p => ?_⟩
      rw [Finset.sum_insert hl,h,show p (w l) = p {i,k} from congrArg p h']
      simp only [tripleCost,pairCost,Nat.cast_add,Nat.cast_one]; ring
    · refine ⟨x,y,z+1,f,fun p => ?_⟩
      rw [Finset.sum_insert hl,h,show p (w l) = p {j,k} from congrArg p h']
      simp only [tripleCost,pairCost,Nat.cast_add,Nat.cast_one]; ring
    refine ⟨x,y,z,f+1,fun p => ?_⟩
    rw [Finset.sum_insert hl,h,show p (w l) = p {i,j,k} from congrArg p h']
    simp only [tripleCost,pairCost,Nat.cast_add,Nat.cast_one]; ring

def Presentation (B : Set ι) (g : Profile ι → ℝ) (x y z f : ℕ) : Prop :=
  ∃ i j k, Triple i j k ∧ B = {i,j,k} ∧ ∀ p, g p = tripleCost p i j k x y z f

variable {B : Set ι} {g : Profile ι → ℝ} {x y z f : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem swap_first (h : Presentation B g x y z f) : Presentation B g y x z f := by
  obtain ⟨i,j,k,ht,rfl,he⟩ := h
  refine ⟨i,k,j,⟨ht.ik,ht.ij,ht.jk.symm⟩,by rw [Set.pair_comm j k],fun p => ?_⟩
  rw [he,tripleCost,tripleCost,pairCost,pairCost,Set.pair_comm j k]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem swap_last (h : Presentation B g x y z f) : Presentation B g x z y f := by
  obtain ⟨i,j,k,ht,rfl,he⟩ := h
  refine ⟨j,i,k,⟨ht.ij.symm,ht.jk,ht.ik⟩,by rw [Set.insert_comm i j],fun p => ?_⟩
  rw [he,tripleCost,tripleCost,pairCost,pairCost,Set.pair_comm i j,Set.insert_comm i j]; ring

def SortedForm (B : Set ι) (g : Profile ι → ℝ) :=
  ∃ x y z f : ℕ, z ≤ y ∧ y ≤ x ∧ Presentation B g x y z f

omit [Fintype ι] [DecidableEq ι] in
theorem sort_three (h : Presentation B g x y z f) : SortedForm B g := by
  have hl {u v : ℕ} (hu : v ≤ u) (hv : Presentation B g u v z f) : SortedForm B g := by
    rcases le_total z v with hz|hz
    · exact ⟨_,_,_,_,hz,hu,hv⟩
    rcases le_total z u with ht|ht
    · exact ⟨_,_,_,_,hz,ht,swap_last hv⟩
    exact ⟨_,_,_,_,hu,ht,swap_first (swap_last hv)⟩
  rcases le_total y x with h'|h'
  · exact hl h' h
  exact hl h' (swap_first h)

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem sorted_triple (ht : Triple i j k) (hb : leaves I = {i,j,k})
    {w : J → ι → Prop} (hw : Allowed I w) :
    SortedForm (leaves I) (fun p => edgePrice p w) := by
  obtain ⟨x,y,z,f,h⟩ := triple_counts hb hw
  exact sort_three (x := x) (y := y) (z := z) (f := f) ⟨i,j,k,ht,hb,h⟩

end CommonGeneratorThresholds
