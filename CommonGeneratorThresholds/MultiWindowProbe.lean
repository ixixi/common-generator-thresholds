module

public import CommonGeneratorThresholds.MultiWindowJump

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

universe u
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] {e : Bool ↪ ι}

abbrev MatrixLeg (I : ι → Type) (e : Bool ↪ ι) (b : Bool) := I (e b)
abbrev PairTensor (I : ι → Type) (h : ℕ) (e : Bool ↪ ι) :=
  (∀ b, Fin (h+1) → I (e b)) → ℚ
abbrev WordTensor (I : ι → Type) (h : ℕ) := (∀ i, Fin (h+1) → I i) → ℚ
abbrev Other (e : Bool ↪ ι) := {i : ι // ∀ b, e b ≠ i}
abbrev Outside (I : ι → Type) (h : ℕ) (e : Bool ↪ ι) :=
  ∀ i : Other e, Sym (I i) (h+1)

def place (p : Outside I h e) (x : ∀ b, Fin (h+1) → I (e b)) : ∀ i, Fin (h+1) → I i :=
  let z := fun i => if hi : ∀ b, e b ≠ i then rep (p ⟨i,hi⟩) else fun _ => Classical.arbitrary (I i)
  Function.update (Function.update z (e false) (x false)) (e true) (x true)

omit [Fintype ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem place_pair (p : Outside I h e) (x : ∀ b, Fin (h+1) → I (e b)) (b) :
    place p x (e b) = x b := by cases b <;> simp [place,e.injective.ne Bool.false_ne_true]

omit [Fintype ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem place_other (p : Outside I h e) (x : ∀ b, Fin (h+1) → I (e b)) (i : Other e) :
    place p x i = rep (p i) := by
  simp [place,Ne.symm (i.property true),Ne.symm (i.property false),i.property]

omit [Fintype ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem place_update (p : Outside I h e) (x : ∀ b, Fin (h+1) → I (e b)) (b)
    (v : Fin (h+1) → I (e b)) :
    place p (Function.update x b v) = Function.update (place p x) (e b) v := by
  cases b with
  | false =>
    simp only [place,Function.update_self,Function.update_of_ne (Ne.symm Bool.false_ne_true)]
    rw [Function.update_comm (e.injective.ne (Ne.symm Bool.false_ne_true)),Function.update_idem]
  | true => simp [place,Function.update_idem]

def pick (p : Outside I h e) : WordTensor I h →ₗ[ℚ] PairTensor I h e where
  toFun Y x := (Fintype.card (Perm (Fin (h+1))) : ℚ)⁻¹ *
    ∑ σ : Perm (Fin (h+1)), Y (place p (fun b => x b ∘ σ))
  map_add' _ _ := by funext x; simp [Finset.sum_add_distrib,mul_add]
  map_smul' _ _ := by funext x; simp [Finset.mul_sum,mul_left_comm]

omit [Fintype ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem pick_invariant (p : Outside I h e) (Y : WordTensor I h) :
    Invariant (pick p Y) := by
  intro σ x
  simp only [pick,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => rfl

theorem pick_model (p : Outside I h e) (Y : WordTensor I h) (Z : ∀ i, Reference (I i) h)
    (b) (x : ∀ b, Fin (h+1) → I (e b)) :
    row (pick p (project Z Y)) b x ∈ LinearMap.range (coordMap ℚ true (Z (e b))) := by
  let y (σ : Perm (Fin (h+1))) := place p (fun b => x b ∘ σ)
  have he : row (pick p (project Z Y)) b x =
      (Fintype.card (Perm (Fin (h+1))) : ℚ)⁻¹ •
      ∑ σ : Perm (Fin (h+1)), wordShift (I (e b)) σ (row (project Z Y) (e b) (y σ)) := by
    funext v
    simp only [row,pick,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
    change _ = project Z Y (Function.update (y σ) (e b) (v ∘ σ))
    rw [← place_update]
    refine congrArg (project Z Y) (congrArg (place p) ?_)
    funext k
    by_cases hk : k = b
    · subst k; simp
    simp [hk]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ =>
    shift_closed _ _ (project_rows Z Y _ _))

end CommonGeneratorThresholds.Multi
