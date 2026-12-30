module

public import CommonGeneratorThresholds.SchurAction
public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.RepresentationTheory.Irreducible

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

open Module Equiv
open scoped Matrix Classical

variable {n : ℕ} {F : (ℕ → ℕ) → ℕ} {ρ : YoungAction F n}

/-- Scalar extension of the rational matrices in the fixed bases. -/
def complexYoungRep (ρ : YoungAction F n) (x : YoungLabel n) :
    Representation ℂ (Perm (Fin n)) (Fin (F x.val) → ℂ) where
  toFun σ := Matrix.toLin' ((ρ x σ).map (algebraMap ℚ ℂ))
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by rw [map_mul, Matrix.map_mul, Matrix.toLin'_mul]; rfl

/-- Schur's scalar conclusion implies simplicity here by Maschke's theorem. -/
theorem ComplexSchur.irreducible (S : ComplexSchur ρ)
    (x : YoungLabel n) (hp : 0 < F x.val) :
    (complexYoungRep ρ x).IsIrreducible := by
  let R := complexYoungRep ρ x
  apply Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
  have hi : Representation.IntertwiningMap.id R ≠ 0 := by
    intro e
    have he : (1 : Fin (F x.val) → ℂ) = 0 := DFunLike.congr_fun e 1
    exact one_ne_zero (α := ℂ) (congrFun he ⟨0,hp⟩)
  refine (finrank_eq_one_iff_of_nonzero' _ hi).mpr fun T => ?_
  have hT (σ : Perm (Fin n)) :
      (ρ x σ).map (algebraMap ℚ ℂ) * LinearMap.toMatrix' T.toLinearMap =
        LinearMap.toMatrix' T.toLinearMap * (ρ x σ).map (algebraMap ℚ ℂ) := by
    have he := congrArg LinearMap.toMatrix' (T.isIntertwining' σ).symm
    simpa only [R, complexYoungRep, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using he
  obtain ⟨c,hc⟩ := S.scalar x _ hT
  refine ⟨c, Representation.IntertwiningMap.ext ?_⟩
  change c • (LinearMap.id : (Fin (F x.val) → ℂ) →ₗ[ℂ] _) = T.toLinearMap
  apply LinearMap.toMatrix'.injective
  rw [map_smul, LinearMap.toMatrix'_id, hc]

end CommonGeneratorThresholds
