module

public import CommonGeneratorThresholds.SchurDual

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Module Equiv
open scoped Classical Matrix

variable {F : (ℕ → ℕ) → ℕ} {n : ℕ} {ρ : YoungAction F n}
  {L : Type} [Fintype L] {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

abbrev legMultiplicity (I : Bool → Type) [∀ i, Fintype (I i)] (e : L ≃ YoungLabel n)
    (l : L) (i : Bool) := schurMultiplicity ℚ (e l) (Fintype.card (I i))

/-- Flatten the three indices, retaining labels of multiplicity zero. -/
def schurFlatten (f : L → ℕ) (b : L → Bool → ℕ) (i : Bool) :
    (∀ l, Fin (b l i) → Fin (f l) → ℚ) ≃ₗ[ℚ] (SchurLeg f b i → ℚ) where
  toFun v a := v a.1 a.2.1 a.2.2
  invFun w l p j := w ⟨l,p,j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype L] [∀ i, Nonempty (I i)] in
theorem schur_coordinate (e : L ≃ YoungLabel n) (i : Bool)
    (D : SchurDecomposition ρ (Fintype.card (I i))) :
    ∃ C : ((Fin n → I i) → ℚ) ≃ₗ[ℚ]
      (SchurLeg (fun l => F (e l).val) (legMultiplicity I e) i → ℚ),
      ∀ σ v l p, copyLeg (fun l => F (e l).val) (legMultiplicity I e) i l p
        (C (wordShift (I i) σ v)) =
        ρ (e l) σ *ᵥ copyLeg (fun l => F (e l).val) (legMultiplicity I e) i l p (C v) := by
  obtain ⟨T,hT⟩ := D
  let E := LinearEquiv.piCongrLeft ℚ (fun x : YoungLabel n =>
    Fin (schurMultiplicity ℚ x (Fintype.card (I i))) → Fin (F x.val) → ℚ) e
  refine ⟨(wordToPower (I i) n).trans (T.trans
    (E.symm.trans (schurFlatten (fun l => F (e l).val) (legMultiplicity I e) i))),?_⟩
  intro σ v l p
  simp only [LinearEquiv.trans_apply,word_to_power_shift,hT]
  rfl

def schurAction (ρ : YoungAction F n) (x : YoungLabel n) (σ : Perm (Fin n)) :
    Bool → ((Fin (F x.val) → ℚ) →ₗ[ℚ] (Fin (F x.val) → ℚ))
  | false => (ρ x σ).mulVecLin
  | true => (ρ x σ⁻¹)ᵀ.mulVecLin

theorem schur_intertwines (ρ : YoungAction F n) (x : Bool → YoungLabel n)
    (Y : (∀ i, Fin (F (x i).val)) → ℚ) :
    (∀ σ, induce Y (fun i => schurAction ρ (x i) σ i) = Y) ↔
    ∀ σ, ρ (x false) σ * asMatrix Y = asMatrix Y * ρ (x true) σ := by
  refine forall_congr' fun σ => ?_
  rw [← schur_matrix_injective.eq_iff]
  let P := fun i => Fin (F (x i).val)
  have he : (fun i => schurAction ρ (x i) σ i) =
      both (P:=fun i => (P i → ℚ) →ₗ[ℚ] (P i → ℚ))
        (ρ (x false) σ).mulVecLin (ρ (x true) σ⁻¹)ᵀ.mulVecLin :=
    (both_eta (fun i => schurAction ρ (x i) σ i)).symm
  rw [he,schur_induce_matrix]
  constructor
  · intro h
    have hh := congrArg (fun M => M * ρ (x true) σ) h
    simpa only [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one] using hh
  intro h
  rw [h, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]

omit [Fintype L] in
theorem schur_simple (H : YoungDegrees F) (S : ComplexSchur ρ)
    (e : L ≃ YoungLabel n) (l : Bool → L)
    (Y : (∀ i, Fin (F (e (l i)).val)) → ℚ) :
    (∀ σ, induce Y (fun i => schurAction ρ (e (l i)) σ i) = Y) ↔
    ∃ a : ℚ, ∀ j, Y j = if l false = l true ∧ (j false).val = (j true).val then a else 0 := by
  rw [schur_intertwines ρ (fun i => e (l i))]
  by_cases hl : l false = l true
  · obtain ⟨m,rfl⟩ : ∃ m, l = fun _ => m :=
      ⟨l true,funext fun i => by cases i; exact hl; rfl⟩
    constructor
    · intro h
      obtain ⟨a,ha⟩ := rational_scalar S (H.positive (e m).property) (asMatrix Y) h
      refine ⟨a,fun j => ?_⟩
      have hv := congrArg (fun M => M (j false) (j true)) ha
      simpa [asMatrix,both_eta,Matrix.one_apply,Fin.ext_iff] using hv
    rintro ⟨a,ha⟩ σ
    have he : asMatrix Y = a • (1 : Matrix (Fin (F (e m).val)) (Fin (F (e m).val)) ℚ) := by
      ext i j
      simp [asMatrix,ha,both,Matrix.one_apply,Fin.ext_iff]
    rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
  constructor
  · intro h
    have he := rational_disjoint S (e.injective.ne hl) (asMatrix Y) h
    refine ⟨0,fun j => ?_⟩
    simpa [asMatrix,both_eta,hl] using congrArg (fun M => M (j false) (j true)) he
  rintro ⟨a,ha⟩ σ
  have he : asMatrix Y = 0 := by ext i j; simp [asMatrix,ha,hl]
  rw [he,Matrix.zero_mul,Matrix.mul_zero]

theorem schur_labels (H : YoungDegrees F) (S : SchurWeyl F) (hn : 0 < n)
    (e : L ≃ YoungLabel n) :
    Nonempty (SchurData I n (fun l => F (e l).val) (legMultiplicity I e)) := by
  obtain ⟨R,hR,hD⟩ := S.2 n hn
  choose C hC using fun i => schur_coordinate (I:=I) e i (hD _ (Fintype.card_pos (α:=I i)))
  let f := fun l => F (e l).val
  let b := legMultiplicity I e
  let T : ∀ i, ((Fin n → I i) → ℚ) ≃ₗ[ℚ] (SchurLeg f b i → ℚ) :=
    both (C false) (schurDual (C true))
  refine ⟨fun l => H.positive (e l).property, T, fun i σ l => schurAction R (e l) σ i, ?_,
    schur_simple H hR e⟩
  intro i σ l p
  apply LinearMap.ext
  intro v
  cases i
  · exact hC false σ v l p
  exact schur_dual_equivariant (C true) (fun τ m => R (e m) τ) (hC true) σ v l p

/-- The given labels may be in any order. Their coordinates agree with the
prescribed multiplicities on both legs, including one-sided support. -/
theorem schur_from_degrees {X : L → ℕ → ℕ} {b : L → Bool → ℕ}
    (H : YoungDegrees F) (S : SchurWeyl F) (W : WeylData I n X b)
    (hi : Function.Injective X) (hn : 0 < n) :
    Nonempty (SchurData I n (F ∘ X) b) := by
  let e := weylLabels W hi
  have hb : b = legMultiplicity I e := funext fun l => funext fun i =>
    weyl_multiplicity S.1 W hn l i
  rw [hb]
  exact schur_labels H S hn e

end CommonGeneratorThresholds
