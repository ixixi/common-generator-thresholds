module

public import CommonGeneratorThresholds.RawMask
public import OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical NNReal

variable {ι : Type} [Fintype ι]

/-- Positive label dimensions are evaluated by the same profile that
evaluates the binary label. The dummy coordinate can be any fixed digit. -/
theorem RawPoint.mask_value (P : RawPoint ι) (s : Finset ι) (hs : s.Nonempty)
    (M : ℕ) (d : Fin M) :
    P.eval (signals (I := fun _ => Fin M)
      (fun t : Fin M => fun k => if k ∈ s then t else d)) = (M : ℝ) ^ P.profile ↑s := by
  let := P.vertices
  let v := (normalizedSpectrum.toRingHom P.toSite).toMonoidHom.comp (maskDiagonalHom ℚ s hs)
  have hm {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v a ≤ v b :=
    P.toSite.property.2.2.2.2 _ _ (maskDiagonalHom_mono s hs h)
  have hv := congrArg (fun t : ℝ≥0 => (t : ℝ))
    (spectral_natCast_eq_rpow (A := ℕ) v hm M (Nat.zero_le d.val |>.trans_lt d.isLt))
  change (v M : ℝ) = ((↑M : ℝ≥0) ^ Real.logb 2 (v 2) : ℝ≥0) at hv
  rw [NNReal.coe_rpow, NNReal.coe_natCast] at hv
  rw [P.profile_mask s hs]
  refine Eq.trans ?_ hv
  change _ = (P.toSite.val (ofRaw (Raw.maskDiagonal ℚ s (Fin M))) : ℝ)
  let : ∀ k, Fintype (MaskLeg s (Fin M) k) := (Raw.maskDiagonal ℚ s (Fin M)).finiteLeg
  let a (b : Fin M) (k : ι) (_ : k ∈ s) := b
  have h : (Raw.maskDiagonal ℚ s (Fin M)).coeff = signals (I := MaskLeg s (Fin M)) a := by
    funext x
    unfold Raw.maskDiagonal Crossing.basisTensor signals
    dsimp only
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [a]
    split_ifs <;> first | rfl | exact False.elim (by apply ‹_ ≠ _›; exact Eq.symm ‹_ = _›)
  rw [RawPoint.toSite_eval P (Raw.maskDiagonal ℚ s (Fin M)).coeff, h]
  let f (b : Fin M) (k : ι) := if k ∈ s then b else d
  apply le_antisymm
  · apply P.transfer a f (fun k x => if h : k ∈ s then x h else d)
    intro b k
    by_cases hk : k ∈ s <;> simp [hk,a,f]
  apply P.transfer f a (fun _ b _ => b)
  intro b k
  funext hk
  simp [f,a,hk]

/-- A label shared by two sites, with no distinctness condition. -/
theorem RawPoint.digit_eval (P : RawPoint ι) (i j : ι) (M : ℕ) (hM : 0 < M) :
    P.eval (signals (I := fun _ => Fin M)
      (fun t : Fin M => fun k => if k = i ∨ k = j then t else ⟨0, hM⟩)) =
      (M : ℝ) ^ P.profile {i,j} := by
  simpa using P.mask_value ({i,j} : Finset ι) (Finset.insert_nonempty ..) M ⟨0,hM⟩

end CommonGeneratorThresholds
