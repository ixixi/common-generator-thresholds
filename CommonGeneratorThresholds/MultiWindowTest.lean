module

public import CommonGeneratorThresholds.MultiWindowBasis

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {I J : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

/-- Contraction with one test on each tensor factor. -/
def test (X : (∀ i, I i) → K) (f : ∀ i, I i → K) :=
  ∑ x, X x * ∏ i, f i (x i)

theorem test_congr_one (X Y : (∀ i, I i) → K) (f g : ∀ i, I i → K) (i : ι)
    (he : ∀ k, k ≠ i → f k = g k)
    (hf : ∀ x : ∀ i, I i, ∑ t, row X i x t * f i t = ∑ t, row Y i x t * g i t) :
    test X f = test Y g := by
  let e := (piSplitAt i I).symm
  rw [test,test,← Equiv.sum_comp e,← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Finset.sum_comm, Finset.sum_comm (f := fun (a : I i) b => Y (e (a,b)) * ∏ k, g k (e (a,b) k))]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases isEmpty_or_nonempty (I i) with
  | inl h => simp
  | inr h =>
    let x := e (Classical.choice h,b)
    have ht (a : I i) : e (a,b) = Function.update x i a := by
      funext j
      by_cases hj : j = i
      · subst j; simp [e,piSplitAt]
      simp [x,e,piSplitAt,hj]
    have hs (X : (∀ i, I i) → K) (u : ∀ k, I k → K) :
        ∑ a, X (e (a,b)) * ∏ k, u k (e (a,b) k) =
          (∑ a, row X i x a * u i a) * ∏ k ∈ Finset.univ.erase i, u k (x k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ht,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self,
        ← mul_assoc,row]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1])
    rw [hs,hs,hf]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => by rw [he k (Finset.mem_erase.mp hk).1])

theorem test_congr (X : (∀ i, I i) → K) (f g : ∀ i, I i → K)
    (hf : ∀ i x, ∑ t, row X i x t * f i t = ∑ t, row X i x t * g i t) :
    test X f = test X g := by
  suffices ∀ s : Finset ι, test X (fun i => if i ∈ s then f i else g i) = test X g from
    by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    refine Eq.trans (test_congr_one X X _ _ i ?_ ?_) ih
    · intro k hk; simp [hk]
    intro x; simpa [hi] using hf i x

theorem test_delta (X : (∀ i, I i) → K) (x : ∀ i, I i) :
    test X (fun i y => if y = x i then 1 else 0) = X x := by
  simp [test,Finset.prod_boole,← funext_iff]

theorem test_pure (v f : ∀ i, I i → K) :
    test (fun x => ∏ i, v i (x i)) f = ∏ i, ∑ t, v i t * f i t := by
  simp [test,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem test_perm {X : (∀ i, Fin (h+1) → I i) → K} (hi : Invariant X)
    (σ : Perm (Fin (h+1))) (f : ∀ i, (Fin (h+1) → I i) → K) :
    test X (fun i w => f i (w ∘ σ)) = test X f := by
  let e : Perm (∀ i, Fin (h+1) → I i) :=
    ⟨fun x i => x i ∘ σ,fun x i => x i ∘ σ.symm,by intro x; funext i j; simp,
      by intro x; funext i j; simp⟩
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  change X x * _ = X (fun i j => x i (σ j)) * _
  rw [hi]
  rfl

theorem test_split (X : (∀ i, I i) → K) (f g : ∀ i, I i → K) {i : ι}
    (he : ∀ k, k ≠ i → f k = g k) :
    test X f - test X g =
      test X (Function.update f i (f i - g i)) := by
  rw [test,test,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => g k (x k)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => Function.update f i (f i - g i) k (x k)) (Finset.mem_univ i),
    Function.update_self,Pi.sub_apply,sub_mul]
  congr 2
  · exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk =>
      by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1])
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk =>
    by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1,he k (Finset.mem_erase.mp hk).1])

theorem test_scale (X : (∀ i, I i) → K) (f : ∀ i, I i → K) (z : ι → K) :
    test X (fun i => z i • f i) = (∏ i, z i) * test X f := by
  simp only [test,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end CommonGeneratorThresholds.Multi
