module

public import CommonGeneratorThresholds.SchurSplit

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Module Equiv
open scoped Classical Matrix

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem schur_dot_ext {v w : A → ℚ} (h : ∀ z, z ⬝ᵥ v = z ⬝ᵥ w) : v = w := by
  funext i
  simpa using h (Pi.single i 1)

def schurTranspose (T : (A → ℚ) →ₗ[ℚ] (B → ℚ)) : (B → ℚ) →ₗ[ℚ] (A → ℚ) :=
  (LinearMap.toMatrix' T)ᵀ.mulVecLin

theorem schur_transpose_dot (T : (A → ℚ) →ₗ[ℚ] (B → ℚ)) (z : A → ℚ) (v : B → ℚ) :
    z ⬝ᵥ schurTranspose T v = T z ⬝ᵥ v := by
  rw [schurTranspose,Matrix.mulVecLin_apply,Matrix.dotProduct_transpose_mulVec,
    LinearMap.toMatrix'_mulVec,dotProduct_comm]

/-- The coordinates on the dual space use the dual bases in the same order. -/
def schurDual (C : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) : (A → ℚ) ≃ₗ[ℚ] (B → ℚ) :=
  LinearEquiv.ofLinearMap (schurTranspose C.symm.toLinearMap) (schurTranspose C.toLinearMap)
    (by
      apply LinearMap.ext
      intro v
      apply schur_dot_ext
      intro z
      rw [LinearMap.comp_apply,schur_transpose_dot,schur_transpose_dot]
      simp)
    (by
      apply LinearMap.ext
      intro v
      apply schur_dot_ext
      intro z
      rw [LinearMap.comp_apply,schur_transpose_dot,schur_transpose_dot]
      simp)

theorem schur_dual_dot (C : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) (z : B → ℚ) (v : A → ℚ) :
    z ⬝ᵥ schurDual C v = C.symm z ⬝ᵥ v :=
  schur_transpose_dot C.symm.toLinearMap z v

theorem word_shift_dot (σ : Perm (Fin n)) (u v : (Fin n → A) → ℚ) :
    u ⬝ᵥ wordShift A σ v = wordShift A σ⁻¹ u ⬝ᵥ v := by
  let e : Perm (Fin n → A) := Equiv.arrowCongr σ.symm (Equiv.refl A)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have he : (x ∘ σ) ∘ σ.symm = x := funext fun i => by simp
  change u x * v (x ∘ σ) = u ((x ∘ σ) ∘ σ.symm) * v (x ∘ σ)
  rw [he]

variable {L : Type} [Fintype L] {f : L → ℕ} {b : L → Bool → ℕ} {i : Bool}

theorem schur_copy_dot (u v : SchurLeg f b i → ℚ) :
    u ⬝ᵥ v = ∑ l, ∑ p, copyLeg f b i l p u ⬝ᵥ copyLeg f b i l p v := by
  rw [dotProduct,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- On the second leg we identify the word space with its dual by the
permutation basis. A contragredient action results on every copy. -/
theorem schur_dual_equivariant
    (C : ((Fin n → A) → ℚ) ≃ₗ[ℚ] (SchurLeg f b i → ℚ))
    (R : ∀ (_ : Perm (Fin n)) (l : L), Matrix (Fin (f l)) (Fin (f l)) ℚ)
    (h : ∀ σ v l p, copyLeg f b i l p (C (wordShift A σ v)) =
      R σ l *ᵥ copyLeg f b i l p (C v))
    (σ : Perm (Fin n)) (v : (Fin n → A) → ℚ) (l : L) (p : Fin (b l i)) :
    copyLeg f b i l p (schurDual C (wordShift A σ v)) =
      (R σ⁻¹ l)ᵀ *ᵥ copyLeg f b i l p (schurDual C v) := by
  let w : SchurLeg f b i → ℚ := fun a =>
    ((R σ⁻¹ a.1)ᵀ *ᵥ copyLeg f b i a.1 a.2.1 (schurDual C v)) a.2.2
  suffices schurDual C (wordShift A σ v) = w from congrArg (copyLeg f b i l p) this
  apply schur_dot_ext
  intro z
  rw [schur_dual_dot,word_shift_dot]
  have he : wordShift A σ⁻¹ (C.symm z) ⬝ᵥ v =
      C (wordShift A σ⁻¹ (C.symm z)) ⬝ᵥ schurDual C v := by
    rw [schur_dual_dot, C.symm_apply_apply]
  rw [he,schur_copy_dot,schur_copy_dot z]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => ?_
  rw [h,C.apply_symm_apply]
  change _ = copyLeg f b i m q z ⬝ᵥ (R σ⁻¹ m)ᵀ *ᵥ copyLeg f b i m q (schurDual C v)
  rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm]

variable {P : Bool → Type} [∀ i, Fintype (P i)]

theorem schur_induce_matrix (Y : (∀ i, P i) → ℚ)
    (A : Matrix (P false) (P false) ℚ) (B : Matrix (P true) (P true) ℚ) :
    asMatrix (induce Y (both (P:=fun i => (P i → ℚ) →ₗ[ℚ] (P i → ℚ))
      A.mulVecLin Bᵀ.mulVecLin)) = A * asMatrix Y * B := by
  let e : (P false × P true) ≃ (∀ i, P i) :=
    ⟨fun a => both a.1 a.2,fun x => (x false,x true),fun _ => rfl, both_eta⟩
  ext i j
  unfold asMatrix
  rw [Matrix.of_apply,induce,localMap,← e.sum_comp,Fintype.sum_prod_type,
    Matrix.mul_apply, Finset.sum_comm]
  have hh (u v) : e (u,v) = both u v := rfl
  simp only [Fintype.prod_bool, hh, both, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one,Matrix.col_apply,Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.of_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [∀ i, Fintype (P i)] in
theorem schur_matrix_injective :
    Function.Injective (asMatrix (K:=ℚ) (P:=P)) := by
  intro X Y h
  funext x
  simpa only [asMatrix,Matrix.of_apply,both_eta] using
    congrArg (fun M => M (x false) (x true)) h

end CommonGeneratorThresholds
