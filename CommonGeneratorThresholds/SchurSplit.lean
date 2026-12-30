module

public import CommonGeneratorThresholds.YoungOperators

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Module Equiv
open scoped Classical Matrix

variable {F : (ℕ → ℕ) → ℕ} {n d : ℕ}

abbrev YoungAction (F : (ℕ → ℕ) → ℕ) (n : ℕ) := ∀ x : YoungLabel n,
  Perm (Fin n) →* Matrix (Fin (F x.val)) (Fin (F x.val)) ℚ

/-- Schur's lemma for the pairwise inequivalent complex simple modules
obtained by extending the rational models. -/
structure ComplexSchur (ρ : YoungAction F n) : Prop where
  disjoint : ∀ x y, x ≠ y → ∀ M : Matrix (Fin (F x.val)) (Fin (F y.val)) ℂ,
    (∀ σ, (ρ x σ).map (algebraMap ℚ ℂ) * M =
      M * (ρ y σ).map (algebraMap ℚ ℂ)) → M = 0
  scalar : ∀ x, ∀ M : Matrix (Fin (F x.val)) (Fin (F x.val)) ℂ,
    (∀ σ, (ρ x σ).map (algebraMap ℚ ℂ) * M =
      M * (ρ x σ).map (algebraMap ℚ ℂ)) → ∃ c : ℂ, M = c • (1 : Matrix _ _ ℂ)

/-- Rational Schur--Weyl decomposition as a symmetric group module, using
the dimensions of the images of the Young symmetrizers as multiplicities. -/
def SchurDecomposition (ρ : YoungAction F n) (d : ℕ) : Prop :=
  ∃ D : schurPower ℚ n d ≃ₗ[ℚ]
    (∀ x : YoungLabel n, Fin (schurMultiplicity ℚ x d) → Fin (F x.val) → ℚ),
    ∀ σ : Perm (Fin n), ∀ v, D (schurPermutation ℚ d σ v) =
      fun x p => (ρ x σ) *ᵥ D v x p

/-- The classical inputs concern a single tensor power at a time. The
models of the simple modules are independent of the vector space. -/
def SchurWeyl (F : (ℕ → ℕ) → ℕ) : Prop :=
  WeylCharacter ∧ ∀ n : ℕ, 0 < n → ∃ ρ : YoungAction F n, ComplexSchur ρ ∧
    ∀ d : ℕ, 0 < d → SchurDecomposition ρ d

variable {ρ : YoungAction F n}

/-- Extend the matrix of a rational intertwiner, with both actions extended
in the same bases. -/
theorem complex_intertwiner {x y : YoungLabel n}
    (M : Matrix (Fin (F x.val)) (Fin (F y.val)) ℚ)
    (h : ∀ σ, ρ x σ * M = M * ρ y σ) (σ : Perm (Fin n)) :
    (ρ x σ).map (algebraMap ℚ ℂ) * M.map (algebraMap ℚ ℂ) =
      M.map (algebraMap ℚ ℂ) * (ρ y σ).map (algebraMap ℚ ℂ) := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]

theorem rational_disjoint (S : ComplexSchur ρ) {x y : YoungLabel n} (hne : x ≠ y)
    (M : Matrix (Fin (F x.val)) (Fin (F y.val)) ℚ)
    (h : ∀ σ, ρ x σ * M = M * ρ y σ) : M = 0 := by
  apply Matrix.map_injective (algebraMap ℚ ℂ).injective
  dsimp only
  rw [S.disjoint x y hne _ (complex_intertwiner M h)]
  simp

theorem rational_scalar (S : ComplexSchur ρ) {x : YoungLabel n} (hx : 0 < F x.val)
    (M : Matrix (Fin (F x.val)) (Fin (F x.val)) ℚ)
    (h : ∀ σ, ρ x σ * M = M * ρ x σ) : ∃ a : ℚ, M = a • (1 : Matrix _ _ ℚ) := by
  obtain ⟨c,hc⟩ := S.scalar x _ (complex_intertwiner M h)
  let k : Fin (F x.val) := ⟨0,hx⟩
  refine ⟨M k k,?_⟩
  have hk : algebraMap ℚ ℂ (M k k) = c := by
    simpa using congrArg (fun T => T k k) hc
  ext i j
  apply (algebraMap ℚ ℂ).injective
  have he := congrArg (fun T => T i j) hc
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at he ⊢
  rw [map_mul, hk, he]
  split <;> simp

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
  {L : Type} {X : L → ℕ → ℕ} {b : L → Bool → ℕ}

theorem weyl_from_schur (S : SchurWeyl F) (I : Bool → Type) [∀ i, Fintype (I i)]
    [∀ i, Nonempty (I i)] (n : ℕ) (hn : 0 < n) :
    ∃ b : YoungLabel n → Bool → ℕ, WeylData I n Subtype.val b := by
  refine ⟨fun x i => schurMultiplicity ℚ x (Fintype.card (I i)),fun x => x.property,
    fun y hy => ⟨⟨y,hy⟩, rfl⟩,?_,?_⟩
  · exact fun x i => (weyl_rational S.1 hn x (Fintype.card_pos (α:=I i))).1
  exact fun x i => (weyl_rational S.1 hn x (Fintype.card_pos (α:=I i))).2

def weylLabels (W : WeylData I n X b) (hi : Function.Injective X) : L ≃ YoungLabel n :=
  Equiv.ofBijective (fun l => ⟨X l,W.shape l⟩) (by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),fun x => ?_⟩
    obtain ⟨l,hl⟩ := W.complete x.val x.property
    exact ⟨l,Subtype.ext hl⟩)

theorem weyl_multiplicity (S : WeylCharacter) (W : WeylData I n X b) (hn : 0 < n)
    (l : L) (i : Bool) :
    b l i = schurMultiplicity ℚ (⟨X l,W.shape l⟩ : YoungLabel n) (Fintype.card (I i)) := by
  obtain ⟨h,h'⟩ := weyl_rational S hn ⟨X l,W.shape l⟩ (Fintype.card_pos (α:=I i))
  by_cases hx : X l (Fintype.card (I i)) = 0
  · exact Nat.eq_of_mul_eq_mul_right (zero_delta_pos _) ((W.weyl l i hx).trans (h' hx).symm)
  exact (Nat.eq_zero_of_not_pos (mt (W.support l i).mp hx)).trans
    (Nat.eq_zero_of_not_pos (mt h.mp hx)).symm

/-- The tensor product of the letter basis, with any fixed numbering of
the letters. -/
def wordToPower (A : Type) [Fintype A] (n : ℕ) :
    ((Fin n → A) → ℚ) ≃ₗ[ℚ] schurPower ℚ n (Fintype.card A) :=
  (Pi.basisFun ℚ (Fin n → A)).equiv (schurPowerBasis ℚ n (Fintype.card A))
    (Equiv.arrowCongr (Equiv.refl _) (Fintype.equivFin A))

theorem word_shift_basis (A : Type) [Fintype A] (σ : Perm (Fin n)) (u : Fin n → A) :
    wordShift A σ (Pi.basisFun ℚ _ u) = Pi.basisFun ℚ _ (u ∘ σ.symm) := by
  funext v
  have he : v ∘ σ = u ↔ v = u ∘ σ.symm := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (σ.symm i)
    intro h
    rw [h]
    funext i
    simp
  simp [wordShift,Pi.basisFun_apply,Pi.single_apply,he]

theorem word_to_power_shift (A : Type) [Fintype A] (σ : Perm (Fin n)) (v : (Fin n → A) → ℚ) :
    wordToPower A n (wordShift A σ v) =
      schurPermutation ℚ (Fintype.card A) σ (wordToPower A n v) := by
  suffices (wordToPower A n).toLinearMap.comp (wordShift A σ) =
      (schurPermutation ℚ (Fintype.card A) σ).toLinearMap.comp (wordToPower A n).toLinearMap from
    LinearMap.congr_fun this v
  apply (Pi.basisFun ℚ (Fin n → A)).ext
  intro u
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,word_shift_basis,wordToPower,
    Basis.equiv_apply,schur_permute_basis]
  rfl

end CommonGeneratorThresholds
