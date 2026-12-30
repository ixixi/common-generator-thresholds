module

public import CommonGeneratorThresholds.SchurSplit
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

open Module Equiv
open scoped Matrix Classical TensorProduct

variable {n : ℕ} {F : (ℕ → ℕ) → ℕ}

/-- Project a complex intertwiner entry by entry. Only the two actions need
to have rational entries. -/
theorem project_intertwiner {ρ : YoungAction F n} {x y : YoungLabel n}
    (M : Matrix (Fin (F x.val)) (Fin (F y.val)) ℂ)
    (h : ∀ σ, (ρ x σ).map (algebraMap ℚ ℂ) * M =
      M * (ρ y σ).map (algebraMap ℚ ℂ))
    (φ : Dual ℚ ℂ) (σ : Perm (Fin n)) :
    ρ x σ * M.map φ = M.map φ * ρ y σ := by
  have hleft (q : ℚ) (z : ℂ) : φ (algebraMap ℚ ℂ q * z) = q * φ z := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hright (z : ℂ) (q : ℚ) : φ (z * algebraMap ℚ ℂ q) = φ z * q := by
    rw [mul_comm, hleft, mul_comm]
  ext i j
  simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, hleft, hright] using
    congrArg (fun A => φ (A i j)) (h σ)

/-- For rational matrices the Schur identities survive complexification.
The diagonal entry used for the scalar is fixed before applying any functional. -/
theorem complex_schur_of_rational (ρ : YoungAction F n)
    (hp : ∀ x : YoungLabel n, 0 < F x.val)
    (hd : ∀ x y, x ≠ y → ∀ M : Matrix (Fin (F x.val)) (Fin (F y.val)) ℚ,
      (∀ σ, ρ x σ * M = M * ρ y σ) → M = 0)
    (hs : ∀ x, ∀ M : Matrix (Fin (F x.val)) (Fin (F x.val)) ℚ,
      (∀ σ, ρ x σ * M = M * ρ x σ) → ∃ c : ℚ, M = c • (1 : Matrix _ _ ℚ)) :
    ComplexSchur ρ := by
  constructor
  · intro x y hxy M h
    ext i j
    apply (forall_dual_apply_eq_zero_iff ℚ _).mp
    intro φ
    exact congrArg (fun A => A i j) (hd x y hxy _ (project_intertwiner M h φ))
  intro x M h
  let k : Fin (F x.val) := ⟨0, hp x⟩
  refine ⟨M k k, ?_⟩
  ext i j
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  obtain ⟨c, hc⟩ := hs x _ (project_intertwiner M h φ)
  have hk : φ (M k k) = c := by simpa using congrArg (fun A => A k k) hc
  have hij := congrArg (fun A => A i j) hc
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij ⊢
  split_ifs at hij ⊢ <;> simp [hij, hk]

section Coordinate

variable {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] {m l : ℕ}

/-- Coordinate action on the chosen basis of the rational model. -/
def actionMatrix (R : Representation ℚ G V) (B : Basis (Fin m) ℚ V) :
    G →* Matrix (Fin m) (Fin m) ℚ where
  toFun g := LinearMap.toMatrix B B (R g)
  map_one' := by rw [map_one, LinearMap.toMatrix_one]
  map_mul' g h := by rw [map_mul, LinearMap.toMatrix_mul]

theorem actionMatrix_apply (R : Representation ℚ G V) (B : Basis (Fin m) ℚ V)
    (g : G) (v : V) : actionMatrix R B g *ᵥ B.equivFun v = B.equivFun (R g v) := by
  simp only [Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr B B _ _

def intertwinerOfMatrix (R : Representation ℚ G V) (S : Representation ℚ G W)
    (B : Basis (Fin m) ℚ V) (C : Basis (Fin l) ℚ W)
    (M : Matrix (Fin l) (Fin m) ℚ)
    (h : ∀ g, actionMatrix S C g * M = M * actionMatrix R B g) :
    Representation.IntertwiningMap R S where
  toLinearMap := Matrix.toLin B C M
  isIntertwining' g := by
    apply (LinearMap.toMatrix B C).injective
    rw [LinearMap.toMatrix_comp B B C, LinearMap.toMatrix_comp B C C, LinearMap.toMatrix_toLin]
    exact (h g).symm

theorem coordinate_disjoint [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (R : Representation ℚ G V) (S : Representation ℚ G W)
    (B : Basis (Fin m) ℚ V) (C : Basis (Fin l) ℚ W)
    (hz : finrank ℚ (Representation.IntertwiningMap R S) = 0)
    (M : Matrix (Fin l) (Fin m) ℚ)
    (h : ∀ g, actionMatrix S C g * M = M * actionMatrix R B g) : M = 0 := by
  let := finrank_zero_iff.mp hz
  have he : Matrix.toLin B C M = 0 := congrArg Representation.IntertwiningMap.toLinearMap
    (Subsingleton.elim (intertwinerOfMatrix R S B C M h) 0)
  simpa using congrArg (LinearMap.toMatrix B C) he

theorem coordinate_scalar (R : Representation ℚ G V) (B : Basis (Fin m) ℚ V)
    (hp : 0 < m) (hone : finrank ℚ (Representation.IntertwiningMap R R) = 1)
    (M : Matrix (Fin m) (Fin m) ℚ)
    (h : ∀ g, actionMatrix R B g * M = M * actionMatrix R B g) :
    ∃ c : ℚ, M = c • (1 : Matrix _ _ ℚ) := by
  have hi : Representation.IntertwiningMap.id R ≠ 0 := fun e =>
    B.ne_zero ⟨0,hp⟩ (DFunLike.congr_fun e (B ⟨0,hp⟩))
  obtain ⟨c,he⟩ := (finrank_eq_one_iff_of_nonzero' _ hi).mp hone
    (intertwinerOfMatrix R R B B M h)
  have he' : c • (LinearMap.id : V →ₗ[ℚ] V) = Matrix.toLin B B M :=
    congrArg Representation.IntertwiningMap.toLinearMap he
  exact ⟨c,by simpa using congrArg (LinearMap.toMatrix B B) he'.symm⟩

/-- Use separate bases of the simple factor and multiplicity space, including
multiplicity zero. -/
def schurBlockCoordinates (B : Basis (Fin m) ℚ V) (C : Basis (Fin l) ℚ W) :
    V ⊗[ℚ] W ≃ₗ[ℚ] (Fin l → Fin m → ℚ) :=
  (TensorProduct.congr B.equivFun C.equivFun).trans
    (TensorProduct.piScalarRight ℚ ℚ _ _)

theorem schurBlockCoordinates_action (R : Representation ℚ G V)
    (B : Basis (Fin m) ℚ V) (C : Basis (Fin l) ℚ W)
    (g : G) (t : V ⊗[ℚ] W) (j : Fin l) :
    schurBlockCoordinates B C ((R.tprod (Representation.trivial ℚ G W)) g t) j =
      actionMatrix R B g *ᵥ schurBlockCoordinates B C t j := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [schurBlockCoordinates, LinearEquiv.trans_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, Representation.trivial_apply, TensorProduct.congr_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Matrix.mulVec_smul, actionMatrix_apply]
  | add t u ht hu => simp only [map_add, Pi.add_apply, Matrix.mulVec_add, ht, hu]

end Coordinate

end CommonGeneratorThresholds
