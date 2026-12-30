module

public import CommonGeneratorThresholds.SpechtLabels
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.Basic.Complex.Basic

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Module Equiv
open scoped Classical Matrix

/-- Partitions of the tensor degree, with rows numbered from zero. -/
abbrev YoungLabel (n : ℕ) := { x : ℕ → ℕ // RowShape x n }

variable {n d : ℕ} (K : Type) [Field K]

/-- Any numbering of the boxes suffices. -/
def youngNumbering (x : YoungLabel n) : Fin n ≃ Σ i : Fin n, Fin (x.val i) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_sigma]
    rw [Fin.sum_univ_eq_sum_range x.val, x.property.total n le_rfl])

def youngRows (x : YoungLabel n) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun p => ∀ i, (youngNumbering x (p i)).1 = (youngNumbering x i).1

def youngColumns (x : YoungLabel n) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun q => ∀ i, (youngNumbering x (q i)).2.val = (youngNumbering x i).2.val

abbrev schurPower (n d : ℕ) := PiTensorProduct K (fun _ : Fin n => Fin d → K)

abbrev schurPermutation (d : ℕ) (σ : Perm (Fin n)) :
    schurPower K n d ≃ₗ[K] schurPower K n d :=
  PiTensorProduct.reindex K (fun _ => Fin d → K) σ

def schurPowerBasis (n d : ℕ) : Basis (Fin n → Fin d) K (schurPower K n d) :=
  Basis.piTensorProduct (fun _ => Pi.basisFun K (Fin d))

theorem schur_permute_basis (σ : Perm (Fin n)) (u : Fin n → Fin d) :
    schurPermutation K d σ (schurPowerBasis K n d u) =
      schurPowerBasis K n d (u ∘ σ.symm) := by
  unfold schurPermutation schurPowerBasis
  rw [Basis.piTensorProduct_apply, PiTensorProduct.reindex_tprod, Basis.piTensorProduct_apply]
  rfl

/-- Row symmetrizer times column antisymmetrizer on the tensor power. -/
def youngOperator (x : YoungLabel n) (d : ℕ) : schurPower K n d →ₗ[K] schurPower K n d :=
  ∑ p ∈ youngRows x, ∑ q ∈ youngColumns x,
    ((Perm.sign q : ℤ) : K) • (schurPermutation K d (p * q)).toLinearMap

def schurMultiplicity (x : YoungLabel n) (d : ℕ) :=
  finrank K (LinearMap.range (youngOperator K x d))

theorem young_operator_entry (x : YoungLabel n) (u v : Fin n → Fin d) :
    LinearMap.toMatrix (schurPowerBasis K n d) (schurPowerBasis K n d)
      (youngOperator K x d) u v =
    ∑ p ∈ youngRows x, ∑ q ∈ youngColumns x,
      ((Perm.sign q : ℤ) : K) * (if v ∘ (p * q).symm = u then 1 else 0) := by
  simp only [youngOperator, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  simp only [smul_eq_mul, LinearMap.toMatrix_apply, LinearEquiv.coe_coe, schur_permute_basis,
    Basis.repr_self_apply]

/-- Matrix rank over a field is unchanged by scalar extension. -/
theorem schur_matrix_extension (E : Type) [Field E] [Algebra K E] {A : Type} [Fintype A]
    (M : Matrix A A K) : (M.map (algebraMap K E)).rank = M.rank := by
  let X : (Bool → A) → K := fun v => M (v false) (v true)
  have h := arbitrary_extension (I:=fun _ : Bool => A) (E:=E) X
  rw [(matrix_rank _).2,(matrix_rank _).2] at h
  exact Nat.cast_injective (R:=ℝ) h

/-- Apply the complex character formula with exactly the same tableau and
the same permutation convention as in the rational decomposition. -/
theorem schur_multiplicity_extension (x : YoungLabel n) (d : ℕ) :
    schurMultiplicity ℂ x d = schurMultiplicity ℚ x d := by
  let B := schurPowerBasis ℚ n d
  let C := schurPowerBasis ℂ n d
  have he : (LinearMap.toMatrix B B (youngOperator ℚ x d)).map (algebraMap ℚ ℂ) =
      LinearMap.toMatrix C C (youngOperator ℂ x d) := by
    ext u v
    unfold B C
    rw [Matrix.map_apply, young_operator_entry, young_operator_entry]
    simp only [map_sum, map_mul, map_intCast, apply_ite (algebraMap ℚ ℂ), map_one, map_zero]
  have h := schur_matrix_extension ℚ ℂ (LinearMap.toMatrix B B (youngOperator ℚ x d))
  rw [he, Matrix.rank_eq_finrank_range_toLin _ C C, Matrix.toLin_toMatrix,
      Matrix.rank_eq_finrank_range_toLin _ B B, Matrix.toLin_toMatrix] at h
  exact h

/-- Weyl's dimension formula for a complex Schur functor, including vanishing. -/
def WeylCharacter : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (x : YoungLabel n) (d : ℕ), 0 < d →
    (0 < schurMultiplicity ℂ x d ↔ rowCount x.val n ≤ d) ∧
    (rowCount x.val n ≤ d → (schurMultiplicity ℂ x d : ℚ) =
      ∏ j ∈ Finset.range d, ∏ i ∈ Finset.range j,
        ((x.val i : ℚ) - x.val j + j - i) / ((j : ℚ) - i))

theorem weyl_product (x : YoungLabel n) (d : ℕ) :
    (∏ j ∈ Finset.range d, ∏ i ∈ Finset.range j,
      ((x.val i : ℚ) - x.val j + j - i) / ((j : ℚ) - i)) =
    (rowDelta x.val d : ℚ) / rowDelta 0 d := by
  simp only [rowDelta, Nat.cast_prod, Finset.prod_div_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
    have hij := (Finset.mem_range.mp hi).le
    rw [Nat.cast_sub (Nat.add_le_add (x.property.decreasing hij) hij),
      Nat.cast_add, Nat.cast_add]
    ring
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
  rw [Pi.zero_apply, Pi.zero_apply, zero_add, zero_add, Nat.cast_sub (Finset.mem_range.mp hi).le]

theorem weyl_rational (H : WeylCharacter) (hn : 0 < n) (x : YoungLabel n)
    (hd : 0 < d) :
    (0 < schurMultiplicity ℚ x d ↔ x.val d = 0) ∧
    (x.val d = 0 → schurMultiplicity ℚ x d * rowDelta 0 d = rowDelta x.val d) := by
  obtain ⟨h,h'⟩ := H hn x d hd
  rw [schur_multiplicity_extension, rowCount_iff x.property] at h
  refine ⟨h,fun hx => ?_⟩
  have he := h' ((rowCount_iff x.property _).mpr hx)
  rw [schur_multiplicity_extension, weyl_product,
    eq_div_iff (by exact_mod_cast (zero_delta_pos d).ne')] at he
  exact_mod_cast he

end CommonGeneratorThresholds
