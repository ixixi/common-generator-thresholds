module

public import CommonGeneratorThresholds.RawPointBridge
public import OAI.LinearAlgebra.SpectralBooks.TrivialSlots

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

/-- Appending scalar slots and extending the inactive bits by zero give the same
evaluation. The two arrays use different formats even when the support is empty. -/
theorem RawPoint.padded_bit {S O : Type} [Fintype S] [Fintype O]
    (P : RawPoint (S ⊕ O)) (B : Set S) :
    P.eval (Raw.withTrivial O (⟨fun _ => Bool,inferInstance,sharedBit B⟩ : Raw S ℚ)).coeff =
      P.eval (sharedBit ((Sum.inl : S → S ⊕ O) '' B)) := by
  let X := Raw.withTrivial O (⟨fun _ => Bool,inferInstance,sharedBit B⟩ : Raw S ℚ)
  let L := X.Leg
  let : ∀ i, Fintype (L i) := X.finiteLeg
  let v (b : Bool) (i : S ⊕ O) : L i :=
    match i with
    | .inl s => copyBit B b s
    | .inr _ => ()
  let T := (Sum.inl : S → S ⊕ O) '' B
  let f (i : S ⊕ O) : Bool → L i :=
    match i with
    | .inl _ => id
    | .inr _ => fun _ => ()
  let g (i : S ⊕ O) : L i → Bool :=
    match i with
    | .inl _ => id
    | .inr _ => fun _ => false
  have he : (fun x : ∀ i, L i => sharedBit B (fun s => x (.inl s))) = signals v := by
    funext x
    unfold sharedBit signals
    apply Finset.sum_congr rfl
    intro b _
    have hiff : copyBit B b = (fun s => x (.inl s)) ↔ v b = x := by
      constructor
      · intro h
        funext i
        cases i with
        | inl s => exact congrFun h s
        | inr o => rfl
      intro h
      exact funext fun s => congrFun h (.inl s)
    split_ifs <;> first | rfl | tauto
  change P.eval (fun x : ∀ i, L i => sharedBit B (fun s => x (.inl s))) = _
  rw [he]
  apply le_antisymm
  · apply P.transfer (copyBit T) v f
    intro b i
    cases i with
    | inl s =>
      change copyBit T b (.inl s) = copyBit B b s
      by_cases h : s ∈ B <;> simp [T, copyBit,h]
    | inr o => rfl
  apply P.transfer v (copyBit T) g
  intro b i
  cases i with
  | inl s =>
    change copyBit B b s = copyBit T b (.inl s)
    by_cases h : s ∈ B <;> simp [T, copyBit,h]
  | inr o => simp [v, g, T, copyBit]

end CommonGeneratorThresholds
