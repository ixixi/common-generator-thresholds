module

public import CommonGeneratorThresholds.Coordinates

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv
open scoped Classical

variable {P R W : Bool → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (R i)]
    [∀ i, Fintype (W i)] {J : Type} [Fintype J] {K : Type*} [Field K]

def elem (K : Type*) [Field K] (p : ∀ i, P i) (q : ∀ i, P i) : K :=
  if q = p then 1 else 0

omit [∀ i, Fintype (P i)] in
theorem bool_eq (p q : ∀ i, P i) : p = q ↔ p false = q false ∧ p true = q true :=
  ⟨fun h => ⟨congrFun h _,congrFun h _⟩,fun h => funext fun i => by
    cases i; exact h.1; exact h.2⟩

theorem rank_elem (K : Type*) [Field K] (p : ∀ i, P i) : rank (elem K p) = 1 := by
  apply le_antisymm
  · refine rank_le ⟨fun _ => 1, fun _ i x => if x = p i then 1 else 0, fun q => ?_⟩
    simp [elem,Finset.prod_boole,← funext_iff]
  refine Nat.one_le_iff_ne_zero.mpr (fun h => ?_)
  have he := congrFun ((rank_zero_iff _).mp h) p
  simp [elem] at he

omit [∀ i, Fintype (W i)] in
theorem local_elem (p : ∀ i, P i) (F : ∀ i, W i → P i → K) (x) :
    localMap (elem K p) F x = ∏ i, F i (x i) (p i) := by
  simp [localMap,elem]

def diagLinear (K : Type*) [Field K] (P R : Bool → Type) (J : Type) :
    (((∀ i, P i) → K) × ((∀ i, R i) → K)) →ₗ[K] ((∀ i, SplitLeg P R J i) → K) where
  toFun X := diagonalBlocks X.1 X.2 J
  map_add' X Y := by
    funext x
    cases h₁ : x false <;> cases h₂ : x true <;> simp [diagonalBlocks,h₁,h₂]
    split <;> simp
  map_smul' c X := by
    funext x
    cases h₁ : x false <;> cases h₂ : x true <;> simp [diagonalBlocks,h₁,h₂]

def applyLinear (L : ∀ i, (P i → K) →ₗ[K] (W i → K)) :
    ((∀ i, P i) → K) →ₗ[K] ((∀ i, W i) → K) where
  toFun X := induce X L
  map_add' X Y := by ext; simp [induce,localMap,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by ext; simp [induce,localMap,mul_assoc,Finset.mul_sum]

def assemble (L : ∀ i, (SplitLeg P R J i → K) →ₗ[K] (W i → K)) :=
  (applyLinear L).comp (diagLinear K P R J)

variable (L : ∀ i, (SplitLeg P R J i → K) →ₗ[K] (W i → K))

theorem assemble_rank (hL : ∀ i, Function.Injective (L i)) (X) :
    rank (assemble L X) = rank X.1 + Fintype.card J * rank X.2 :=
  (embedding (diagonalBlocks X.1 X.2 J) L hL).1.trans (diagonal_rank _ _ _)

omit [∀ i, Fintype (P i)] [∀ i, Fintype (R i)] in
theorem diag_left (K : Type*) [Field K] (P R : Bool → Type) (J : Type) (p : ∀ i, P i) :
    diagLinear K P R J (elem K p,0) = elem K (P := SplitLeg P R J) (fun i => .inl (p i)) := by
  funext x
  change diagonalBlocks _ _ _ _ = _
  cases h₁ : x false <;> cases h₂ : x true <;>
    simp [diagonalBlocks,elem,bool_eq,h₁,h₂,both]

omit [∀ i, Fintype (P i)] [∀ i, Fintype (R i)] in
theorem diag_right (K : Type*) [Field K] (P R : Bool → Type) (J : Type) [Fintype J]
    (r : ∀ i, R i) :
    diagLinear K P R J (0,elem K r) =
      ∑ j, elem K (P := SplitLeg P R J) (fun i => .inr (r i,j)) := by
  funext x
  change diagonalBlocks _ _ _ _ = _
  cases h₁ : x false <;> cases h₂ : x true <;>
    simp [diagonalBlocks,elem,bool_eq,h₁,h₂,both,Finset.sum_apply,Prod.ext_iff,ite_and]
  rename_i a b
  by_cases ha : a.1 = r false <;> by_cases hb : b.1 = r true <;> simp [ha,hb,eq_comm]

omit [∀ i, Fintype (W i)] in
theorem assemble_left (p : ∀ i, P i) (x : ∀ i, W i) :
    assemble L (elem K p,0) x = ∏ i, L i (Pi.single (.inl (p i)) 1) (x i) := by
  unfold assemble
  rw [LinearMap.comp_apply,diag_left]
  simp only [applyLinear,LinearMap.coe_mk,AddHom.coe_mk,induce,local_elem]
  congr!

omit [∀ i, Fintype (W i)] in
theorem assemble_right (r : ∀ i, R i) (x : ∀ i, W i) :
    assemble L (0,elem K r) x = ∑ j, ∏ i, L i (Pi.single (.inr (r i,j)) 1) (x i) := by
  unfold assemble
  rw [LinearMap.comp_apply,diag_right,map_sum,Finset.sum_apply]
  simp only [applyLinear,LinearMap.coe_mk,AddHom.coe_mk,induce,local_elem]
  congr!

theorem elem_expansion (X : (∀ i, P i) → K) : ∑ p, X p • elem K p = X := by
  funext p
  simp [Finset.sum_apply,elem]

omit [∀ i, Fintype (W i)] in
theorem assemble_le (S : Submodule K ((∀ i, W i) → K))
    (hp : ∀ p, assemble L (elem K p,0) ∈ S) (hr : ∀ r, assemble L (0,elem K r) ∈ S)
    (X) : assemble L X ∈ S := by
  have he : X = (∑ p, X.1 p • (elem K p,0)) + ∑ r, X.2 r • (0,elem K r) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,elem_expansion]
  rw [he,map_add,map_sum,map_sum]
  simp only [map_smul]
  exact S.add_mem (S.sum_mem (fun p _ => S.smul_mem _ (hp p)))
    (S.sum_mem (fun r _ => S.smul_mem _ (hr r)))

omit [∀ i, Fintype (W i)] in
theorem assemble_first_le (S : Submodule K ((∀ i, W i) → K))
    (hp : ∀ p, assemble L (elem K p,0) ∈ S) (X) : assemble L (X,0) ∈ S := by
  have he : (X,(0 : (∀ i, R i) → K)) = ∑ p, X p • (elem K p,0) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,elem_expansion]
  rw [he,map_sum]
  simp only [map_smul]
  exact S.sum_mem (fun p _ => S.smul_mem _ (hp p))

end CommonGeneratorThresholds
