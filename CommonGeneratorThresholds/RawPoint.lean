module

public import CommonGeneratorThresholds.WeightedBridge

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests
open scoped Classical

variable {ι κ Ω : Type} {I J : ι → Type}

/-- A finite sum of coordinate vectors with all coefficients one. -/
def signals [Fintype Ω] (f : Ω → ∀ i, I i) (x : ∀ i, I i) : ℚ :=
  ∑ b, if f b = x then 1 else 0

def copyBit (S : Set ι) (b : Bool) (i : ι) := if i ∈ S then b else false

def sharedBit (S : Set ι) := signals (copyBit S)

def arraySum [Fintype ι] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (X : (∀ i, I i) → ℚ) (Y : (∀ i, J i) → ℚ) (x : ∀ i, I i ⊕ J i) : ℚ :=
  (∑ a, if (fun i => Sum.inl (a i)) = x then X a else 0) +
  (∑ b, if (fun i => Sum.inr (b i)) = x then Y b else 0)

def groupedArray (g : ι → κ) (X : (∀ i, I i) → ℚ)
    (x : ∀ v, ∀ i : {i // g i = v}, I i.val) :=
  X (fun i => x (g i) ⟨i,rfl⟩)

/-- Array form of a spectral point over the rationals (Definition 2.14). -/
structure RawPoint (ι : Type) [Fintype ι] where
  vertices : Nontrivial ι
  eval {I : ι → Type} [∀ i, Fintype (I i)] (X : (∀ i, I i) → ℚ) : ℝ
  nonneg {I : ι → Type} [∀ i, Fintype (I i)] (X : (∀ i, I i) → ℚ) : 0 ≤ eval X
  zero {I : ι → Type} [∀ i, Fintype (I i)] : eval (I:=I) 0 = 0
  constant : eval (fun _ : ι → Unit => (1:ℚ)) = 1
  additive_nonzero {I J : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (X : (∀ i, I i) → ℚ) (Y : (∀ i, J i) → ℚ) :
    X ≠ 0 → Y ≠ 0 → eval (arraySum X Y) = eval X + eval Y
  binary_nonzero {I J : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (X : (∀ i, I i) → ℚ) (Y : (∀ i, J i) → ℚ) :
    X ≠ 0 → Y ≠ 0 → eval (box X Y) = eval X * eval Y
  restriction [DecidableEq ι] {I J : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (X : (∀ i, I i) → ℚ) (M : ∀ i, J i → I i → ℚ) :
    eval (localMap X M) ≤ eval X

variable [Fintype ι] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem RawPoint.pull_bound (P : RawPoint ι) (X : (∀ i, I i) → ℚ) (f : ∀ i, J i → I i) :
    P.eval (pull X f) ≤ P.eval X := by
  let M (i) (y : J i) (x : I i) : ℚ := if x=f i y then 1 else 0
  have he : localMap X M = pull X f := by
    funext y
    simp [localMap,M,Finset.prod_boole,← funext_iff,pull]
  rw [← he]; exact P.restriction _ _

/-- Enlarging a format with unused coordinates is a restriction in both directions. -/
theorem RawPoint.extension [∀ i, DecidableEq (J i)] (P : RawPoint ι) (X : (∀ i, I i) → ℚ)
    (f : ∀ i, I i → J i) (hf : ∀ i, Function.Injective (f i)) :
    P.eval (fun y : ∀ i, J i =>
      ∑ x, if (fun i => f i (x i)) = y then X x else 0) = P.eval X := by
  let M (i) (y : J i) (x : I i) : ℚ := if f i x = y then 1 else 0
  have he : (fun y : ∀ i, J i => ∑ x, if (fun i => f i (x i)) = y then X x else 0) =
      localMap X M := by
    funext y
    simp [localMap,M,Finset.prod_boole,← funext_iff,mul_ite]
  apply le_antisymm
  · rw [he]; exact P.restriction _ _
  refine le_trans (le_of_eq ?_) (P.pull_bound _ f)
  apply congrArg (P.eval (I:=I))
  funext x
  dsimp only [pull]
  rw [Fintype.sum_eq_single x]
  · simp
  intro y hy
  exact ite_eq_right (fun hh => hy (funext (fun i => hf i (congrFun hh i))))

/-- The formal zero has no fixed format. A zero block of any size leaves the
evaluation unchanged by extension, even though it changes the array's format. -/
theorem RawPoint.additive (P : RawPoint ι) (X : (∀ i, I i) → ℚ) (Y : (∀ i, J i) → ℚ) :
    P.eval (arraySum X Y) = P.eval X + P.eval Y := by
  by_cases hx : X = 0
  · subst X
    unfold arraySum
    simp only [Pi.zero_apply,ite_self,Finset.sum_const_zero,zero_add,P.zero]
    exact P.extension Y (J:=fun i => I i ⊕ J i) (fun _ => Sum.inr)
      (fun _ => Sum.inr_injective)
  by_cases hy : Y = 0
  · subst Y
    unfold arraySum
    simp only [Pi.zero_apply,ite_self,Finset.sum_const_zero,add_zero,P.zero]
    exact P.extension X (J:=fun i => I i ⊕ J i) (fun _ => Sum.inl)
      (fun _ => Sum.inl_injective)
  exact P.additive_nonzero X Y hx hy

theorem RawPoint.binary (P : RawPoint ι) (X : (∀ i, I i) → ℚ) (Y : (∀ i, J i) → ℚ) :
    P.eval (box X Y) = P.eval X * P.eval Y := by
  by_cases hx : X = 0
  · subst X
    rw [show box (0 : (∀ i, I i) → ℚ) Y = 0 by funext x; simp [box],P.zero,P.zero,zero_mul]
  by_cases hy : Y = 0
  · subst Y
    rw [show box X (0 : (∀ i, J i) → ℚ) = 0 by funext x; simp [box],P.zero,P.zero,mul_zero]
  exact P.binary_nonzero X Y hx hy

theorem RawPoint.reindex (P : RawPoint ι) (X : (∀ i, I i) → ℚ) (e : ∀ i, J i ≃ I i) :
    P.eval (pull X (fun i => e i)) = P.eval X := by
  apply le_antisymm (P.pull_bound _ _)
  have h := P.pull_bound (pull X (fun i => e i)) (fun i => (e i).symm)
  have he : pull (pull X (fun i => e i)) (fun i => (e i).symm) = X := by
    funext x
    simp [pull]
  rwa [he] at h

theorem RawPoint.empty_coordinate (P : RawPoint ι) (X : (∀ i, I i) → ℚ)
    (i : ι) [IsEmpty (I i)] : P.eval X = 0 := by
  have h : X = 0 := funext (fun x => isEmptyElim (x i))
  rw [h,P.zero]

theorem RawPoint.diagonal_reindex (P : RawPoint ι) {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) :
    P.eval (signals (fun b : B => fun _ : ι => b)) =
      P.eval (signals (fun a : A => fun _ : ι => a)) := by
  have he : signals (fun b : B => fun _ : ι => b) =
      pull (signals (fun a : A => fun _ : ι => a)) (fun _ => e.symm) := by
    funext x
    unfold signals pull
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    simp [funext_iff,Equiv.eq_symm_apply,eq_comm]
  rw [he,P.reindex _ (fun _ => e.symm)]

theorem diagonal_sum {A B : Type} [Fintype A] [Fintype B] :
    signals (fun b : A ⊕ B => fun _ : ι => b) =
      arraySum (signals (fun a : A => fun _ : ι => a)) (signals (fun b : B => fun _ => b)) := by
  funext x
  simp only [arraySum,signals,Fintype.sum_sum_type,Finset.ite_sum_zero]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_eq_single (fun _ => a)]
    · simp
    intro y hy
    simp [hy.symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_eq_single (fun _ => b)]
  · simp
  intro y hy
  simp [hy.symm]

theorem RawPoint.diagonal (P : RawPoint ι) (B : Type) [Fintype B] :
    P.eval (signals (fun b : B => fun _ : ι => b)) = Fintype.card B := by
  refine Fintype.induction_empty_option (P:=fun A =>
    P.eval (signals (fun a : A => fun _ : ι => a)) = Fintype.card A) ?_ ?_ ?_ B
  · intro A C _ e ih
    let := Fintype.ofEquiv C e.symm
    rw [P.diagonal_reindex e,ih,Fintype.card_congr e]
  · have h : signals (fun a : PEmpty => fun _ : ι => a) = 0 := by
      funext x; simp [signals]
    rw [h,P.zero]; simp
  intro A _ ih
  let e : Unit ⊕ A ≃ Option A := Fintype.equivOfCardEq (by simp [add_comm])
  rw [P.diagonal_reindex e,diagonal_sum,P.additive,ih]
  have h : signals (fun a : Unit => fun _ : ι => a) = fun _ => (1:ℚ) := by
    funext x; simp [signals,Subsingleton.elim (fun _ : ι => ()) x]
  rw [h,P.constant]
  simp [add_comm]

/-- Iterating binary multiplicativity includes the empty product and arbitrary finite
coordinate sets, which need not have the same shape for different factors. -/
theorem RawPoint.multiplicative (P : RawPoint ι) {B : Type} [Fintype B] [DecidableEq B]
    {I : B → ι → Type} [∀ b i, Fintype (I b i)] (X : ∀ b, (∀ i, I b i) → ℚ) :
    P.eval (I := fun i => ∀ b, I b i) (fun x => ∏ b, X b (fun i => x i b)) =
      ∏ b, P.eval (X b) := by
  revert X
  refine Fintype.induction_empty_option (P:=fun A => ∀ [DecidableEq A]
    {I : A → ι → Type} [∀ b i, Fintype (I b i)] (X : ∀ b, (∀ i, I b i) → ℚ),
    P.eval (I := fun i => ∀ b, I b i) (fun x => ∏ b, X b (fun i => x i b)) =
      ∏ b, P.eval (X b)) ?_ ?_ ?_ B
  · intro A C _ e ih _ I _ X
    let := Fintype.ofEquiv C e.symm
    let Y (x : ∀ i, ∀ b : A, I (e b) i) := ∏ b, X (e b) (fun i => x i b)
    let E (i) := (Equiv.piCongrLeft (fun b => I b i) e).symm
    have h : (fun x : ∀ i, ∀ b, I b i => ∏ b, X b (fun i => x i b)) =
        pull Y (fun i => E i) := by
      funext x
      rw [← e.prod_comp]
      rfl
    rw [h,P.reindex Y E,← e.prod_comp]
    exact ih (I:=fun b => I (e b)) (fun b => X (e b))
  · intro _ I _ X
    let E (i) : (∀ b : PEmpty, I b i) ≃ Unit := Equiv.ofUnique _ _
    have h : (fun x : ∀ i, ∀ b, I b i => ∏ b, X b (fun i => x i b)) =
        pull (fun _ : ι → Unit => (1:ℚ)) (fun i => E i) := by
      funext x; simp [pull]
    rw [h,P.reindex _ E,P.constant]
    simp
  intro A _ ih _ I _ X
  let Y (x : ∀ i, ∀ b : A, I (some b) i) := ∏ b, X (some b) (fun i => x i b)
  let E (i) := Equiv.piOptionEquivProd (β:=fun b => I b i)
  have h : (fun x : ∀ i, ∀ b, I b i => ∏ b, X b (fun i => x i b)) =
      pull (box (X none) Y) (fun i => E i) := by
    funext x
    rw [Fintype.prod_option]
    rfl
  rw [h,P.reindex _ E,P.binary,Fintype.prod_option]
  exact congrArg (P.eval (X none) * ·)
    (ih (I:=fun b => I (some b)) (fun b => X (some b)))

theorem RawPoint.entry (P : RawPoint ι) {X : (∀ i, I i) → ℚ}
    (x : ∀ i, I i) (hx : X x = 1) : 1 ≤ P.eval X := by
  have h := P.pull_bound X (J:=fun _ => Unit) (fun i _ => x i)
  change P.eval (fun _ : ι → Unit => X x) ≤ _ at h
  rw [hx,P.constant] at h
  exact h

theorem RawPoint.transfer (P : RawPoint ι) [Fintype Ω] (f : Ω → ∀ i, I i)
    (g : Ω → ∀ i, J i) (m : ∀ i, I i → J i) (he : ∀ b i, m i (f b i) = g b i) :
    P.eval (signals g) ≤ P.eval (signals f) := by
  let M (i) (y : J i) (x : I i) : ℚ := if m i x = y then 1 else 0
  have hv : localMap (signals f) M = signals g := by
    funext y
    simp only [localMap,signals,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fintype.sum_eq_single (f b)]
    · simp [M,Finset.prod_boole,he,← funext_iff]
    intro x hx
    simp [hx.symm]
  rw [← hv]
  exact P.restriction _ _

omit [Fintype ι] in
theorem sharedBit_entry {S : Set ι} (hS : S.Nonempty) :
    sharedBit S (fun _ => false) = 1 := by
  obtain ⟨i,hi⟩ := hS
  have hn : copyBit S true ≠ (fun _ => false) := by
    intro he; simpa [copyBit,hi] using congrFun he i
  have hf : copyBit S false = (fun _ => false) := by funext u; simp [copyBit]
  rw [sharedBit,signals,Fintype.sum_bool]
  simp [hn,hf]

theorem RawPoint.bit_mono (P : RawPoint ι) {S T : Set ι} (h : S ⊆ T) :
    P.eval (sharedBit S) ≤ P.eval (sharedBit T) := by
  apply P.transfer (copyBit T) (copyBit S) (fun i b => if i ∈ S then b else false)
  intro b i
  by_cases hi : i ∈ S
  · simp [copyBit,hi,h hi]
  simp [copyBit,hi]

theorem RawPoint.bit_full (P : RawPoint ι) : P.eval (sharedBit Set.univ) = 2 := by
  have he : copyBit (Set.univ : Set ι) = (fun b _ => b) := by funext b i; simp [copyBit]
  rw [sharedBit,he,P.diagonal]; simp

theorem RawPoint.bit_singleton (P : RawPoint ι) (i : ι) :
    P.eval (sharedBit {i}) = 1 := by
  apply le_antisymm _ (P.entry _ (sharedBit_entry (Set.singleton_nonempty i)))
  let M (j : ι) (b : Bool) (_ : Unit) : ℚ := if j = i ∨ b = false then 1 else 0
  have he : localMap (fun _ : ι → Unit => (1:ℚ)) M = sharedBit {i} := by
    funext y
    have h (b) : copyBit ({i} : Set ι) b = y ↔ y i=b ∧ ∀ j, j=i ∨ y j=false := by
      constructor
      · rintro rfl; simp [copyBit]; intro j; by_cases hj : j=i <;> simp [hj]
      rintro ⟨hi,hy⟩
      funext j; rcases hy j with rfl|h
      · simp [copyBit,hi]
      by_cases hj : j=i
      · subst j; simp [copyBit,hi]
      simp [copyBit,hj,h]
    simp only [localMap,sharedBit,signals,Fintype.sum_bool,h,M,Finset.prod_boole]
    cases y i <;> simp
  rw [← he,← P.constant]
  exact P.restriction _ _

end CommonGeneratorThresholds
