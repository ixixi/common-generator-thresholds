module

public import CommonGeneratorThresholds.RawProfiles
public import OAI.LinearAlgebra.MatrixExponent.Spectral.Transport

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.MatrixExponent.Spectral
open scoped NNReal Classical

namespace WireBridge

variable {ι : Type} [Fintype ι]

/-- The direct sum on expansions is the direct sum on coefficient arrays.
The two coordinate extensions are zero off their respective blocks. -/
theorem coeff_add (A B : Raw ℚ ι) : (A + B).coeff = arraySum A.coeff B.coeff := by
  funext x
  change (∑ j : A.term ⊕ B.term, ∏ i, (A+B).factor j i (x i)) = _
  rw [Fintype.sum_sum_type, arraySum]
  congr 1
  · let v (i : ι) (y : A.leg i) : ℚ :=
      if (Sum.inl y : A.leg i ⊕ B.leg i) = x i then 1 else 0
    have h (j : A.term) (i : ι) :
        (A+B).factor (.inl j) i (x i) = ∑ y, v i y * A.factor j i y := by
      change Sum.elim (A.factor j i) (fun _ => 0) (x i) = _
      cases hx : x i <;> simp [v,hx,ite_mul]
    simp only [h,Raw.expand A v]
    simp [v,Finset.prod_boole,← funext_iff,ite_mul]
  · let v (i : ι) (y : B.leg i) : ℚ :=
      if (Sum.inr y : A.leg i ⊕ B.leg i) = x i then 1 else 0
    have h (j : B.term) (i : ι) :
        (A+B).factor (.inr j) i (x i) = ∑ y, v i y * B.factor j i y := by
      change Sum.elim (fun _ => 0) (B.factor j i) (x i) = _
      cases hx : x i <;> simp [v,hx,ite_mul]
    simp only [h,Raw.expand B v]
    simp [v,Finset.prod_boole,← funext_iff,ite_mul]

theorem coeff_mul (A B : Raw ℚ ι) : (A * B).coeff = InvariantTensorRank.Tensor.box A.coeff B.coeff :=
  funext (Raw.coeff_mul A B)

theorem eval_le (P : RawPoint ι) {A B : Raw ℚ ι} (h : A.Restricts B) :
    P.eval B.coeff ≤ P.eval A.coeff := by
  obtain ⟨M,hM⟩ := (Raw.restricts_iff A B).mp h
  have eq : B.coeff = InvariantTensorRank.Tensor.localMap A.coeff M := by
    funext x
    rw [hM]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq]
  exact P.restriction _ _

def value (P : RawPoint ι) : Tensor ℚ ι → ℝ≥0 :=
  Quotient.lift (fun A : Raw ℚ ι => (⟨P.eval A.coeff, P.nonneg _⟩ : ℝ≥0))
    (fun _ _ h => Subtype.ext (le_antisymm (eval_le P h.2) (eval_le P h.1)))

def ofPoint (P : RawPoint ι) : Tensor ℚ ι →+* ℝ≥0 where
  toFun := value P
  map_zero' := by
    apply Subtype.ext
    change P.eval (0 : Raw ℚ ι).coeff = (0:ℝ)
    have h : (0 : Raw ℚ ι).coeff = 0 := by
      funext x; change (∑ _ : Empty, _) = (0:ℚ); simp
    rw [h,P.zero]
  map_one' := by
    apply Subtype.ext
    change P.eval (1 : Raw ℚ ι).coeff = (1:ℝ)
    have h : (1 : Raw ℚ ι).coeff = fun _ : ι → Unit => (1:ℚ) := by
      funext x; change (∑ _ : Unit, ∏ _ : ι, (1:ℚ)) = 1; simp
    rw [h,P.constant]
  map_add' a b := by
    induction a using Quotient.inductionOn with | _ A =>
    induction b using Quotient.inductionOn with | _ B =>
    apply Subtype.ext
    change P.eval (A+B).coeff = P.eval A.coeff + P.eval B.coeff
    rw [coeff_add,P.additive]
  map_mul' a b := by
    induction a using Quotient.inductionOn with | _ A =>
    induction b using Quotient.inductionOn with | _ B =>
    apply Subtype.ext
    change P.eval (A*B).coeff = P.eval A.coeff * P.eval B.coeff
    rw [coeff_mul,P.binary]

theorem ofPoint_mono (P : RawPoint ι) : Monotone (ofPoint P) := by
  intro a b
  induction a using Quotient.inductionOn with | _ A =>
  induction b using Quotient.inductionOn with | _ B =>
  intro h
  exact eval_le P ((Tensor.ofRaw_le A B).mp h)

variable [Nonempty ι] {I J : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable (X : (∀ i, I i) → ℚ) (Y : (∀ i, J i) → ℚ)

/-- Choose the coordinate expansion of the array, then forget the expansion. -/
def table : Tensor ℚ ι := Tensor.ofRaw (Raw.ofTable I X)

theorem table_coeff (A : Raw ℚ ι) : table A.coeff = Tensor.ofRaw A :=
  Tensor.ofRaw_eq (Raw.equiv_coeff (fun _ => Equiv.refl _) (Raw.coeff_ofTable _ _))

theorem table_zero : table (0 : (∀ i, I i) → ℚ) = 0 :=
  (Tensor.ofRaw_eq_zero _).mpr (Raw.coeff_ofTable _ _)

theorem table_one : table (fun _ : ι → Unit => (1:ℚ)) = 1 := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) (fun x => ?_)
  refine (Raw.coeff_ofTable _ _ x).trans ?_
  change 1 = ∑ _ : Unit, ∏ _ : ι, (1:ℚ)
  simp

theorem table_add : table (arraySum X Y) = table X + table Y := by
  have ha : (Raw.ofTable I X).coeff = X := funext (Raw.coeff_ofTable I X)
  have hb : (Raw.ofTable J Y).coeff = Y := funext (Raw.coeff_ofTable J Y)
  have h := table_coeff (Raw.ofTable I X + Raw.ofTable J Y)
  rw [coeff_add,ha,hb] at h
  exact h

theorem table_mul : table (InvariantTensorRank.Tensor.box X Y) = table X * table Y := by
  have ha : (Raw.ofTable I X).coeff = X := funext (Raw.coeff_ofTable I X)
  have hb : (Raw.ofTable J Y).coeff = Y := funext (Raw.coeff_ofTable J Y)
  have h := table_coeff (Raw.ofTable I X * Raw.ofTable J Y)
  rw [coeff_mul,ha,hb] at h
  exact h

theorem table_mono [DecidableEq ι] (M : ∀ i, J i → I i → ℚ) :
    table (InvariantTensorRank.Tensor.localMap X M) ≤ table X := by
  refine (Tensor.ofRaw_le _ _).mpr ((Raw.restricts_iff _ _).mpr ⟨M,fun x => ?_⟩)
  refine (Raw.coeff_ofTable _ _ x).trans ?_
  apply Finset.sum_congr rfl
  intro y _
  exact (mul_comm _ _).trans (congrArg (_ * ·) (Raw.coeff_ofTable I X y).symm)

theorem ofPoint_table (P : RawPoint ι) : (ofPoint P (table X) : ℝ) = P.eval X :=
  congrArg (P.eval (I:=I)) (funext (Raw.coeff_ofTable I X))

/-- The format at an unused leg has the same inactive value after identifying
false with the first element of Fin 2. The endpoints may coincide. -/
theorem table_wire [DecidableEq ι] (i j : ι) :
    table (sharedBit {i,j}) = Tensor.wire ℚ i j 2 := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => finTwoEquiv.symm) ?_
  intro (x : ι → Bool)
  refine (Raw.coeff_ofTable _ _ x).trans ?_
  change signals (copyBit {i,j}) x =
    ∑ b : Fin 2, ∏ k, if finTwoEquiv.symm (x k) = Raw.port {i,j} k b then (1:ℚ) else 0
  unfold signals
  refine Fintype.sum_equiv finTwoEquiv.symm _ _ fun b => ?_
  have hp (k : ι) : Raw.port {i,j} k (finTwoEquiv.symm b) =
      finTwoEquiv.symm (copyBit {i,j} b k) := by
    by_cases h : k = i ∨ k = j
    · simp [Raw.port,copyBit,h]
    · simp only [Raw.port,Finset.mem_insert,Finset.mem_singleton,h,ite_false,
        copyBit,Set.mem_insert_iff,Set.mem_singleton_iff]
      rfl
  simp [hp,Fintype.prod_boole,← funext_iff,eq_comm]

end WireBridge

open WireBridge

variable {ι : Type} [Fintype ι] [Nontrivial ι]

/-- A monotone homomorphism evaluates arrays by way of coordinate expansion. -/
def WireBridge.toPoint (f : Tensor ℚ ι →+* ℝ≥0) (hf : Monotone f) : RawPoint ι where
  vertices := inferInstance
  eval X := f (table X)
  nonneg _ := NNReal.coe_nonneg _
  zero := by intro I _; rw [table_zero,map_zero,NNReal.coe_zero]
  constant := by rw [table_one,map_one,NNReal.coe_one]
  additive_nonzero X Y _ _ := by rw [table_add,map_add,NNReal.coe_add]
  binary_nonzero X Y _ _ := by rw [table_mul,map_mul,NNReal.coe_mul]
  restriction X M := NNReal.coe_le_coe.mpr (hf (table_mono X M))

variable [DecidableEq ι]

/-- Pointwise prices for every pair are preserved by the same homomorphism. -/
theorem raw_wire_to (P : RawPoint ι) :
    ∃ f : Tensor ℚ ι →+* ℝ≥0, Monotone f ∧
      ∀ i j, Tensor.dist (NNReal.toRealHom.comp f) i j = P.profile {i,j} := by
  refine ⟨ofPoint P,ofPoint_mono P, fun i j => ?_⟩
  rw [RawPoint.profile,ite_eq_left (Set.insert_nonempty i {j})]
  change Real.logb 2 (ofPoint P (Tensor.wire ℚ i j 2) : ℝ) = _
  rw [← table_wire,ofPoint_table]

/-- Conversely a single array functional recovers all the pairwise prices. -/
theorem raw_wire_from (f : Tensor ℚ ι →+* ℝ≥0) (hf : Monotone f) :
    ∃ P : RawPoint ι, ∀ i j, Tensor.dist (NNReal.toRealHom.comp f) i j = P.profile {i,j} := by
  refine ⟨toPoint f hf,fun i j => ?_⟩
  rw [RawPoint.profile,ite_eq_left (Set.insert_nonempty i {j})]
  change Real.logb 2 (f (Tensor.wire ℚ i j 2) : ℝ) =
    Real.logb 2 (f (table (sharedBit {i,j})) : ℝ)
  rw [table_wire]

end CommonGeneratorThresholds
