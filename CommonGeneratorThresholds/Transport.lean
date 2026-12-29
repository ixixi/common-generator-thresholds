module

public import CommonGeneratorThresholds.Hull

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {I J P R : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (P i)] [∀ i, Fintype (R i)]
  {A B : Type} [Fintype A] [Fintype B] {K : Type*} [Field K]

theorem slice_transport (X : A → (∀ i, I i) → K) (Y : B → (∀ i, J i) → K)
    (g : B → A) (F : ∀ i, J i → I i → K)
    (h : ∀ b, Y b = localMap (X (g b)) F) :
    rank (sliceFamily Y) ≤ rank (sliceFamily X) := by
  obtain ⟨a,u,hu⟩ := rank_spec (sliceFamily X)
  let v : Fin (rank (sliceFamily X)) → ∀ i, augmented J B i → K := fun k i =>
    match i with
    | none => fun b => u k none (g b)
    | some j => fun y => ∑ x, u k (some j) x * F j y x
  refine rank_le ⟨a,v,?_⟩
  intro y
  let b := y none
  have he (x : ∀ i, I i) : X (g b) x =
      ∑ k, a k * (u k none (g b) * ∏ i, u k (some i) (x i)) := by
    let z : ∀ i, augmented I A i := fun
      | none => g b
      | some i => x i
    simpa only [sliceFamily,z,Fintype.prod_option] using hu z
  change Y b _ = _
  rw [h]
  simp only [localMap,he,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.prod_option]
  simp only [v,b]
  rw [Fintype.prod_sum, Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]
  ring

theorem slice_pull (X : A → (∀ i, I i) → K) (Y : B → (∀ i, J i) → K)
    (g : B → A) (F : ∀ i, J i → I i) (h : ∀ b, Y b = pull (X (g b)) F) :
    rank (sliceFamily Y) ≤ rank (sliceFamily X) := by
  let f : ∀ i, augmented J B i → augmented I A i
    | none => g
    | some i => F i
  have he : sliceFamily Y = pull (sliceFamily X) f := by
    funext y
    exact congrFun (h (y none)) (fun i => y (some i))
  rw [he]
  exact rank_pull _ _

/-- Erasing unused coordinates does not change either rank. -/
theorem restrict_support (X : (∀ i, I i) → K) (f : ∀ i, J i → I i)
    (hf : ∀ i, Function.Injective (f i))
    (hx : ∀ x, X x ≠ 0 → ∃ y : ∀ i, J i, (fun i => f i (y i)) = x) :
    rank (pull X f) = rank X ∧ asymptoticRank (pull X f) = asymptoticRank X := by
  let F := fun i (x : I i) (y : J i) => if f i y = x then (1:K) else 0
  have he : localMap (pull X f) F = X := by
    funext x
    simp only [localMap,F,Finset.prod_boole,Finset.mem_univ,true_implies]
    simp only [← funext_iff]
    by_cases h : ∃ y : ∀ i, J i, (fun i => f i (y i)) = x
    · obtain ⟨y,rfl⟩ := h
      rw [Fintype.sum_eq_single y]
      · simp [pull]
      intro z hz
      exact mul_eq_zero_of_right _ (ite_eq_right (fun he => hz (funext fun i => hf i (congrFun he i))))
    have hz : X x = 0 := by_contra fun hn => h (hx x hn)
    rw [hz]
    exact Finset.sum_eq_zero (fun z _ => mul_eq_zero_of_right _ (ite_eq_right (fun he => h ⟨z,he⟩)))
  exact ⟨le_antisymm (rank_pull _ _) ((congrArg rank he.symm).le.trans (localMap_rank _ _)),
    le_antisymm (asymptotic_pull _ _)
      ((congrArg asymptoticRank he.symm).le.trans (localMap_asymptotic _ _))⟩

/-- All content choices are recorded on one coefficient leg. -/
def joint (P : ι → Type) (X : (∀ i, I i) → K) (p : ∀ i, P i) (x : ∀ i, P i × I i) :=
  if (fun i => (x i).1) = p then X (fun i => (x i).2) else 0

def pairWords (P I : ι → Type) : ((∀ i, P i) × (∀ i, I i)) ≃ (∀ i, P i × I i) :=
  ⟨fun a i => (a.1 i,a.2 i),fun x => (fun i => (x i).1,fun i => (x i).2),
    fun _ => rfl,fun _ => rfl⟩

omit [∀ i, Fintype (J i)] in
theorem joint_local (X : (∀ i, I i) → K) (p : ∀ i, P i) (F : ∀ i, J i → (P i × I i) → K) :
    localMap (joint P X p) F =
      localMap X (fun i y x => F i y (p i,x)) := by
  funext y
  unfold localMap
  rw [← (pairWords P I).sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single p]
  · simp [pairWords,joint]
  intro q hq
  simp [pairWords,joint,hq]

theorem joint_mono (X : (∀ i, I i) → K) (f : ∀ i, J i → I i)
    (e : ∀ i, R i ↪ P i) :
    rank (sliceFamily (joint R (pull X f))) ≤ rank (sliceFamily (joint P X)) := by
  refine slice_pull _ _ (fun p i => e i (p i)) (fun i x => (e i x.1,f i x.2)) ?_
  intro p
  funext x
  have he : ((fun i => e i (x i).1) = fun i => e i (p i)) ↔ (fun i => (x i).1) = p :=
    ⟨fun h => funext fun i => (e i).injective (congrFun h i), fun h =>
      funext fun i => congrArg (e i) (congrFun h i)⟩
  simp only [joint,pull,he]

end CommonGeneratorThresholds
