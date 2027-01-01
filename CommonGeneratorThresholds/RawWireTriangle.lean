module

public import CommonGeneratorThresholds.RawGrouping
public import CommonGeneratorThresholds.RawWire
public import CommonGeneratorThresholds.ZhouLaws

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.MatrixExponent.Spectral
open scoped NNReal Classical

namespace WireBridge

/-- Match the pairs in the order 01, 02, 12. -/
def vertices : Fin 3 ≃ Option Bool where
  toFun := ![none,some false,some true]
  invFun
    | none => 0
    | some false => 1
    | some true => 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

theorem pair_pull {ι κ : Type} [Fintype ι] [Fintype κ] (P : RawPoint κ) (e : ι ≃ κ) :
    ∃ Q : RawPoint ι, ∀ i j, Q.profile {i,j} = P.profile {e i,e j} := by
  obtain ⟨Q,hQ⟩ := raw_grouping P e e.surjective
  refine ⟨Q,fun i j => ?_⟩
  simp only [RawPoint.profile,Set.insert_nonempty,ite_true,hQ,P.grouped_bit,
    Set.image_insert_eq,Set.image_singleton]

end WireBridge

open WireBridge

/-- The two descriptions give exactly the same score set. One point realizes
all three prices, even when one or more weights vanish. -/
theorem raw_wire_range (a b c : ℝ) :
    Set.range (fun P : RawPoint (Option Bool) =>
      pairCost P.profile none (some false) (some true) a b c) =
    (fun f : Tensor ℚ (Fin 3) →+* ℝ≥0 =>
      a * Tensor.dist (NNReal.toRealHom.comp f) 0 1 +
      b * Tensor.dist (NNReal.toRealHom.comp f) 0 2 +
      c * Tensor.dist (NNReal.toRealHom.comp f) 1 2) '' {f | Monotone f} := by
  ext t
  constructor
  · rintro ⟨P,rfl⟩
    obtain ⟨Q,hQ⟩ := pair_pull P vertices
    obtain ⟨f,hf,h⟩ := raw_wire_to Q
    refine ⟨f,hf,?_⟩
    simp only [h,hQ]
    rfl
  rintro ⟨f,hf,rfl⟩
  obtain ⟨P,h⟩ := raw_wire_from f hf
  obtain ⟨Q,hQ⟩ := pair_pull P vertices.symm
  refine ⟨Q,?_⟩
  simp only [pairCost,hQ,h]
  rfl

end CommonGeneratorThresholds
