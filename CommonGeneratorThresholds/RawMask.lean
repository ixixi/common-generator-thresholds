module

public import CommonGeneratorThresholds.RawPointBridge
public import OAI.LinearAlgebra.SpectralBooks.MaskDiagonal

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

variable {ι : Type} [Fintype ι] [Nontrivial ι]

/-- A binary diagonal on a mask and the binary array with dummy slots have
the same value. This identity is on evaluations and includes the empty mask. -/
theorem RawPoint.mask_eval (P : RawPoint ι) (s : Finset ι) :
    (P.toSite.val (ofRaw (Raw.maskDiagonal ℚ s (Fin 2))) : ℝ) =
      P.eval (sharedBit (↑s : Set ι)) := by
  let e : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  let : ∀ i, Fintype (MaskLeg s (Fin 2) i) := (Raw.maskDiagonal ℚ s (Fin 2)).finiteLeg
  let a (b : Bool) (i : ι) (_ : i ∈ s) := e b
  have h : (Raw.maskDiagonal ℚ s (Fin 2)).coeff = signals (I := MaskLeg s (Fin 2)) a := by
    funext x
    unfold Raw.maskDiagonal Crossing.basisTensor signals
    dsimp only
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [a]
    split_ifs <;> first | rfl | exact False.elim (by apply ‹_ ≠ _›; exact Eq.symm ‹_ = _›)
  rw [RawPoint.toSite_eval P (Raw.maskDiagonal ℚ s (Fin 2)).coeff, h]
  apply le_antisymm
  · apply P.transfer (copyBit (↑s : Set ι)) a (fun _ b _ => e b)
    intro b i
    funext hi
    simp [copyBit, hi, a]
  apply P.transfer a (copyBit (↑s : Set ι)) (fun i x =>
    if hi : i ∈ s then e.symm (x hi) else false)
  intro b i
  by_cases hi : i ∈ s <;> simp [copyBit,hi,a]

/-- The logarithmic formula uses nonempty masks. The array profile is
defined separately at the empty set. -/
theorem RawPoint.profile_mask (P : RawPoint ι) (s : Finset ι) (hs : s.Nonempty) :
    P.profile (↑s : Set ι) = Real.logb 2 (P.toSite.val (ofRaw (Raw.maskDiagonal ℚ s (Fin 2))) : ℝ) := by
  rw [P.mask_eval, profile, ite_eq_left (show (↑s : Set ι).Nonempty from hs)]

end CommonGeneratorThresholds
