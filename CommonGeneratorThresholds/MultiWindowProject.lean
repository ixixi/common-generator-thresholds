module

public import CommonGeneratorThresholds.MultiWindowSpace

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {B : Type} [Fintype B] [DecidableEq B] (z : Reference B h)

theorem shift_closed (σ : Perm (Fin (h+1))) {w : (Fin (h+1) → B) → ℚ}
    (hw : w ∈ LinearMap.range (coordMap ℚ true z)) :
    wordShift B σ w ∈ LinearMap.range (coordMap ℚ true z) := by
  obtain ⟨v,rfl⟩ := hw
  have hv : v = ∑ c, v c • Pi.single c (1:ℚ) := by
    funext c
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hv,map_sum,map_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [map_smul,map_smul]
  refine Submodule.smul_mem _ _ ?_
  rcases c with p | ⟨u,j⟩
  · refine ⟨Pi.single (.inl p) 1,?_⟩
    funext x
    change _ = coordMap ℚ true z (Pi.single (.inl p) 1) (x ∘ σ)
    rw [coord_inl,coord_inl,profile_perm]
  have he : wordShift B σ (coordMap ℚ true z (Pi.single (.inr (u,j)) 1)) =
      factor ℚ (.inr u : Slot z) (σ j.castSucc) := by
    funext x
    change coordMap ℚ true z _ (x ∘ σ) = _
    rw [coord_inr]
    simp [factor,variation,profile_perm]
  rw [he]
  exact factor_coord _ _

def localProj : ((Fin (h+1) → B) → ℚ) →ₗ[ℚ] ((Fin (h+1) → B) → ℚ) :=
  (Fintype.card (Perm (Fin (h+1))) : ℚ)⁻¹ •
    ∑ σ : Perm (Fin (h+1)), (wordShift B σ.symm).comp
      ((coordMap ℚ true z).comp ((dual ℚ z).comp (wordShift B σ)))

theorem local_range (w : (Fin (h+1) → B) → ℚ) :
    localProj z w ∈ LinearMap.range (coordMap ℚ true z) := by
  rw [localProj,LinearMap.smul_apply,LinearMap.sum_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ =>
    shift_closed z _ ⟨_,rfl⟩)

theorem local_fixed {w : (Fin (h+1) → B) → ℚ}
    (hw : w ∈ LinearMap.range (coordMap ℚ true z)) : localProj z w = w := by
  have he (σ : Perm (Fin (h+1))) :
      wordShift B σ.symm (coordMap ℚ true z (dual ℚ z (wordShift B σ w))) = w := by
    obtain ⟨c,hc⟩ := shift_closed z σ hw
    rw [← hc,dual_apply,hc]
    funext x
    change w ((x ∘ σ.symm) ∘ σ) = w x
    simp [Function.comp_assoc]
  simp only [localProj,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,he,
    Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀]
  positivity

omit [Fintype B] [DecidableEq B] in
theorem shift_mul (σ τ : Perm (Fin (h+1))) (w : (Fin (h+1) → B) → ℚ) :
    wordShift B σ (wordShift B τ w) = wordShift B (σ*τ) w := rfl

theorem local_equivariant (τ : Perm (Fin (h+1))) :
    (localProj z).comp (wordShift B τ) = (wordShift B τ).comp (localProj z) := by
  apply LinearMap.ext
  intro w
  simp only [localProj,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_smul,
    map_sum,shift_mul]
  refine congrArg (_ • ·) (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_)
  simp [← Equiv.Perm.inv_def]

variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  (Z : ∀ i, Reference (I i) h)

def project : ((∀ i, Fin (h+1) → I i) → ℚ) →ₗ[ℚ] ((∀ i, Fin (h+1) → I i) → ℚ) where
  toFun X := induce X (fun i => localProj (Z i))
  map_add' X Y := by funext y; simp [induce,localMap,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by funext y; simp [induce,localMap,Finset.mul_sum,mul_assoc]

theorem project_rank (X : (∀ i, Fin (h+1) → I i) → ℚ) : rank (project Z X) ≤ rank X :=
  by
    change rank (induce X (fun i => localProj (Z i))) ≤ _
    unfold induce
    exact localMap_rank _ _

theorem project_invariant {X : (∀ i, Fin (h+1) → I i) → ℚ} (hi : Invariant X) :
    Invariant (project Z X) := by
  intro σ x
  let S := fun i => wordShift (I i) σ
  have hs (Y : (∀ i, Fin (h+1) → I i) → ℚ) :
      induce Y S = fun w => Y (fun i => w i ∘ σ) := by
    funext w
    simp [S,induce,localMap,wordShift,Pi.single_apply,Finset.prod_boole,← funext_iff,eq_comm]
  have hX : induce X S = X := (hs X).trans (funext (hi σ))
  have he : induce (project Z X) S = project Z (induce X S) := by
    change induce (induce _ _) _ = induce _ _
    simp only [induce_comp,S,local_equivariant]
  exact congrFun ((hs _).symm.trans (he.trans (congrArg (project Z) hX))) x

end CommonGeneratorThresholds.Multi
