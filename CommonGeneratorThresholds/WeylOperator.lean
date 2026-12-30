module

public import CommonGeneratorThresholds.YoungOperators
public import CommonGeneratorThresholds.YoungDiagramBridge
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Equiv Finset TauCeti TauCeti.YoungTableau
open scoped Classical

variable {μ : YoungDiagram}

/-- Use exactly the box numbering chosen for the rational Young operator. -/
def youngTableauOfLabel (x : YoungLabel μ.card) (hx : μ.rowLen = x.val) : YoungTableau μ := by
  let f : Fin μ.card → ↥μ.cells := fun i =>
    ⟨((youngNumbering x i).1.val, (youngNumbering x i).2.val),
      (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
        (by rw [hx]; exact (youngNumbering x i).2.isLt))⟩
  refine (Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨i,j⟩, h⟩
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp h)
    rw [hx] at hj
    have hi : i < μ.card := by
      by_contra! he
      rw [shape_vanish x.property he] at hj
      exact Nat.not_lt_zero _ hj
    let c : Σ k : Fin μ.card, Fin (x.val k) := ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    refine ⟨(youngNumbering x).symm c, Subtype.ext ?_⟩
    exact congrArg (fun k : Σ r : Fin μ.card, Fin (x.val r) => (k.1.val, k.2.val))
      ((youngNumbering x).apply_symm_apply c)
  rw [Fintype.card_fin, Fintype.card_coe]

variable (x : YoungLabel μ.card) (hx : μ.rowLen = x.val)

theorem rowIndex_numbered (i : Fin μ.card) :
    rowIndex (youngTableauOfLabel x hx) i = (youngNumbering x i).1.val := by
  rw [rowIndex_def]
  rfl

theorem colIndex_numbered (i : Fin μ.card) :
    colIndex (youngTableauOfLabel x hx) i = (youngNumbering x i).2.val := by
  rw [colIndex_def]
  rfl

theorem mem_youngRows_iff (p : Perm (Fin μ.card)) :
    p ∈ youngRows x ↔ p ∈ rowSubgroup (youngTableauOfLabel x hx) := by
  simp only [youngRows, mem_filter, mem_univ, true_and, mem_rowSubgroup,
    rowIndex_numbered, Fin.ext_iff]

theorem mem_youngColumns_iff (p : Perm (Fin μ.card)) :
    p ∈ youngColumns x ↔ p ∈ colSubgroup (youngTableauOfLabel x hx) := by
  simp only [youngColumns, mem_filter, mem_univ, true_and, mem_colSubgroup,
    colIndex_numbered]

/-- Transporting the rational group algebra element into the given field
preserves the signed sum over the row and column permutations. -/
theorem young_symmetrizer_sum {K : Type} [Field K] [CharZero K] {A : Type} [Ring A] [Algebra K A]
    (g : MonoidAlgebra K (Perm (Fin μ.card)) →ₐ[K] A) :
    (∑ p ∈ youngRows x, ∑ q ∈ youngColumns x, ((Perm.sign q : ℤ) : K) •
        g (MonoidAlgebra.of K (Perm (Fin μ.card)) (p * q))) =
      g (youngSymmetrizerOver K (youngTableauOfLabel x hx)) := by
  rw [youngSymmetrizerOver_def, youngSymmetrizer_def, rowSymmetrizer_def,
    columnAntisymmetrizer_def, Finset.sum_mul,
    sum_subtype _ (mem_youngRows_iff x hx)]
  simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_subtype _ (mem_youngColumns_iff x hx)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_smul_comm, ← map_mul, Int.cast_smul_eq_zsmul ℚ, map_zsmul, map_zsmul,
    Int.cast_smul_eq_zsmul K, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapAlgHom_single, map_one]

/-- On the tensor power the two actions are the same endomorphism. In
particular, the column group acts first, and only its elements carry signs. -/
theorem youngOperator_eq_symmetrizer (K : Type) [Field K] [CharZero K] (d : ℕ) :
    youngOperator K x d =
      permTensorActionAlgHom K d μ.card (youngSymmetrizerOver K (youngTableauOfLabel x hx)) := by
  have h := young_symmetrizer_sum (K := K) (A := Module.End K (schurPower K μ.card d))
    x hx (permTensorActionAlgHom K d μ.card)
  simpa only [youngOperator, permTensorActionAlgHom_of, permTensorAction_apply, schurPermutation] using h

/-- Pass from the chosen numbering to the row-superstandard tableau without
changing the rank, for any characteristic-zero coefficient field. -/
theorem schurMultiplicity_eq_weylModule (K : Type) [Field K] [CharZero K] {n : ℕ}
    (x : YoungLabel n) (d : ℕ) :
    schurMultiplicity K x d = Module.finrank K (weylModuleOfShape K d x.property.diagram).toSubmodule := by
  suffices ∀ ν : YoungDiagram, ν.card = n → ν.rowLen = x.val →
      schurMultiplicity K x d = Module.finrank K (weylModuleOfShape K d ν).toSubmodule from
    this _ x.property.card_diagram x.property.rowLen_diagram
  intro ν hn he
  subst n
  rw [schurMultiplicity, youngOperator_eq_symmetrizer x he, ← weylModule_toSubmodule,
    weylModuleOfShape_def]
  exact finrank_weylModule_eq _ _

end CommonGeneratorThresholds
