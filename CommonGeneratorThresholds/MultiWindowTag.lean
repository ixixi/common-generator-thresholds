module

public import CommonGeneratorThresholds.MultiWindowProbe

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

universe u
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] {e : Bool ↪ ι}
def tagged (p : Outside I h e) (X : PairTensor I h e) (y : ∀ i, Fin (h+1) → I i) : ℚ :=
  if (fun i : Other e => profile (y i)) = p then X (fun b => y (e b)) else 0

omit [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] in
theorem tagged_invariant (p : Outside I h e) {X : PairTensor I h e}
    (hi : Invariant X) : Invariant (tagged p X) := by
  intro σ y
  change tagged p X (fun i => y i ∘ σ) = _
  simp only [tagged,profile_perm]
  exact if_congr Iff.rfl (hi σ (fun b => y (e b))) rfl

omit [∀ i, Nonempty (I i)] in
theorem tagged_rank (p : Outside I h e) (X : PairTensor I h e) :
    rank (tagged p X) ≤ rank X := by
  let v (i : ι) (x : Fin (h+1) → I i) : ℚ :=
    if hi : ∀ b, e b ≠ i then (if profile x = p ⟨i,hi⟩ then 1 else 0) else 1
  have hp (y : ∀ i, Fin (h+1) → I i) :
      ∏ i, v i (y i) = if (fun i : Other e => profile (y i)) = p then 1 else 0 := by
    split_ifs with he
    · exact Finset.prod_eq_one fun i _ => by
        unfold v
        split
        · rename_i hi
          exact ite_eq_left (congrFun he ⟨i,hi⟩)
        rfl
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i.val) (by simp [v,i.property,hi])
  let Y := pairLift (fun i => Fin (h+1) → I i) e X
  obtain ⟨a,u,hu⟩ := rank_spec Y
  refine le_trans (b := rank Y) (rank_le ⟨a,fun j i x => u j i x * v i x,fun y => ?_⟩)
    (pair_rank (fun i => Fin (h+1) → I i) e X)
  have he : tagged p X y = Y y * ∏ i, v i (y i) := by
    rw [hp]; simp [Y,pairLift,tagged]
  rw [he,hu,Finset.sum_mul]
  simp [Finset.prod_mul_distrib,mul_assoc]

omit [∀ i, Fintype (I i)] in
theorem pick_tag (p q : Outside I h e) {X : PairTensor I h e} (hi : Invariant X) :
    pick p (tagged q X) = if p = q then X else 0 := by
  funext x
  have he (σ : Perm (Fin (h+1))) :
      tagged q X (place p (fun b => x b ∘ σ)) = if p = q then X x else 0 := by
    simp only [tagged,place_other,profile_rep,place_pair]
    exact if_congr Iff.rfl (hi σ x) rfl
  simp only [pick,LinearMap.coe_mk,AddHom.coe_mk,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity)]
  split <;> rfl

omit [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] in
theorem tagged_ignore (p : Outside I h e) (X : PairTensor I h e)
    (y : ∀ i, Fin (h+1) → I i) (k : ι) (hk : ∀ b, e b ≠ k)
    (v w : Fin (h+1) → I k) (hv : profile v = profile w) :
    tagged p X (Function.update y k v) = tagged p X (Function.update y k w) := by
  have he (j : ι) : profile (Function.update y k v j) = profile (Function.update y k w j) := by
    by_cases hj : j = k
    · subst j; simpa
    simp [hj]
  simp only [tagged,he,Function.update_of_ne (hk _)]

omit [∀ i, Fintype (I i)] in
theorem pick_ignore {e' : Bool ↪ ι} (p : Outside I h e) (q : Outside I h e')
    (X : PairTensor I h e') (k : Bool) (hk : ∀ b, e' b ≠ e k)
    (x : ∀ b, Fin (h+1) → I (e b)) (v w : Fin (h+1) → I (e k))
    (hv : profile v = profile w) :
    pick p (tagged q X) (Function.update x k v) =
    pick p (tagged q X) (Function.update x k w) := by
  simp only [pick,LinearMap.coe_mk,AddHom.coe_mk]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  have he (u : Fin (h+1) → I (e k)) :
      (fun b => Function.update x k u b ∘ σ) =
      Function.update (fun b => x b ∘ σ) k (u ∘ σ) := by
    funext b
    by_cases hb : b = k
    · subst b; simp
    simp [hb]
  rw [he,he,place_update,place_update]
  exact tagged_ignore _ _ _ _ hk _ _ (by simp [profile_perm,hv])

end CommonGeneratorThresholds.Multi
