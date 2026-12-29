module

public import CommonGeneratorThresholds.Application

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι κ J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

/-- One binary slot per incident edge occurrence. -/
def edgeTensor (w : J → ι → Prop)
    (x : ∀ i, {j // w j i} → Bool) : ℚ :=
  if ∃ y : J → Bool, (fun i (j : {j // w j i}) => y j.val) = x then 1 else 0

def paddedSlot (w : J → ι → Prop) (i : ι) (x : {j // w j i} → Bool) (j : J) :=
  if hj : w j i then x ⟨j,hj⟩ else false

theorem edge_tensor_tau (w : J → ι → Prop) (hw : ∀ j, ∃ i, w j i) :
    Real.logb 2 (asymptoticRank (edgeTensor w)) = tau w := by
  have hi (i : ι) : Function.Injective (paddedSlot w i) := by
    intro a b h
    funext j
    simpa [paddedSlot,j.property] using congrFun h j.val
  have he (y : J → Bool) : (fun i => view false w i y) =
      fun i => paddedSlot w i (fun j => y j.val) := by
    funext i j
    by_cases h : w j i <;> simp [view,paddedSlot,h]
  have hp : edgeTensor w = pull (broadcast false w ℚ) (paddedSlot w) := by
    funext x
    unfold edgeTensor pull
    rw [broadcast_value _ _ hw]
    have h : (∃ y : J → Bool, (fun i (j : {j // w j i}) => y j.val) = x) ↔
        ∃ y, (fun i => view false w i y) = fun i => paddedSlot w i (x i) := by
      constructor
      · rintro ⟨y,rfl⟩; exact ⟨y,he y⟩
      rintro ⟨y,hy⟩
      exact ⟨y,funext fun i => hi i (congrFun ((he y).symm.trans hy) i)⟩
    split_ifs <;> tauto
  rw [hp]
  apply congrArg (Real.logb 2)
  apply (restrict_support _ _ hi ?_).2
  intro x hx
  rw [broadcast_value _ _ hw] at hx
  split at hx
  · rename_i h
    obtain ⟨y,rfl⟩ := h
    exact ⟨_,(he y).symm⟩
  contradiction

abbrev Profile (ι : Type) := Set ι → ℝ

def edgePrice (p : Profile ι) (w : J → ι → Prop) := ∑ j, p (w j)

def quadPrice (p : Profile ι) (a : ι → ℝ) :=
  ∑ i, ∑ j, a i * a j * p {i,j}

def pairCost (p : Profile ι) (i j k : ι) (a b c : ℝ) :=
  a * p {i,j} + b * p {i,k} + c * p {j,k}

/-- General spectral facts used as explicit external hypotheses.
The numbers on the three pairs follow the order 12, 13, 23.
Diagonal entries of the weight table in cut are ignored. -/
structure SpectralInput where
  points (ι : Type) : Set (Profile ι)
  psi : ℝ → ℝ → ℝ → ℝ
  bounds {ι : Type} [Fintype ι] {p : Profile ι} : p ∈ points ι →
    ∀ S, 0 ≤ p S ∧ p S ≤ 1
  one {ι : Type} [Fintype ι] {p : Profile ι} : p ∈ points ι → p Set.univ = 1
  singleton {ι : Type} [Fintype ι] {p : Profile ι} : p ∈ points ι → ∀ i, p {i} = 0
  dual {ι J : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype J] [DecidableEq J]
    (w : J → ι → Prop) : (∀ j i, ∃ k, w j k ∧ k ≠ i) →
    IsGreatest ((fun p => edgePrice p w) '' points ι)
      (Real.logb 2 (asymptoticRank (edgeTensor w)))
  subset {ι κ : Type} [Fintype ι] [Fintype κ] [Nontrivial ι]
    {p : Profile κ} : p ∈ points κ → ∀ e : ι ↪ κ,
    ∃ q ∈ points ι, ∀ S, p (e '' S) = p (Set.range e) * q S
  group {ι κ : Type} [Fintype ι] [Fintype κ] {q : Profile κ} :
    q ∈ points κ → ∀ f : ι → κ, Function.Surjective f → (fun S => q (f '' S)) ∈ points ι
  copositive {ι : Type} [Fintype ι] {p : Profile ι} : p ∈ points ι →
    ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → 2 * quadPrice p a ≤ (∑ i, a i)^2
  cut {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {p : Profile ι} : p ∈ points ι →
    ∀ W : ι → ι → ℝ, (∀ i j, 0 ≤ W i j) → (∀ i j, W i j = W j i) →
    ∀ t : ℝ, 0 ≤ t →
    (∀ U : Finset ι, U.Nonempty → Uᶜ.Nonempty → t ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j) →
    2*t ≤ ∑ i, ∑ j, W i j * p {i,j}
  triangle (a b c : ℝ) : 0 ≤ a → 0 ≤ b → 0 ≤ c →
    IsGreatest ((fun p => pairCost p none (some false) (some true) a b c) ''
      points (Option Bool)) (psi a b c)
  rotate (a b c : ℝ) : 0 ≤ a → 0 ≤ b → 0 ≤ c → psi a b c = psi b c a
  triangle_value (a b c : ℝ) : 0 ≤ c → c ≤ a → c ≤ b →
    psi a b c = a + b + (max ((a+b)*c-a*b) 0)^2 / (4*a*b*c)

theorem spectral_tau (Z : SpectralInput) [Nontrivial ι] {w : J → ι → Prop}
    (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) :
    IsGreatest ((fun p => edgePrice p w) '' Z.points ι) (tau w) := by
  rw [← edge_tensor_tau w (fun j => (hw j (Classical.arbitrary ι)).imp fun _ h => h.1)]
  exact Z.dual w hw

def starPrice (p : Profile (Option ι)) (a : ι → ℝ) :=
  ∑ i, a i * p {none,some i}

def onLeaves (p : Profile (Option ι)) : Profile ι := fun S => p (some '' S)


omit [DecidableEq ι] [DecidableEq J] in
theorem star_price {w : J → ι → Prop} {p : Profile (Option ι)}
    (A : ι → Type) [∀ i, Fintype (A i)] :
    edgePrice p (starEdges A w) = edgePrice (onLeaves p) w +
      starPrice p (fun i => Fintype.card (A i)) := by
  have hl (j : J) : starEdges A w (.inl j) = (some '' (w j) : Set (Option ι)) := by
    apply Set.ext; intro i
    change starEdges A w (.inl j) i ↔ ∃ k, w j k ∧ some k = i
    cases i <;> simp [starEdges]
  have hr (j : Sigma A) : starEdges A w (.inr j) = ({none,some j.1} : Set (Option ι)) := by
    apply Set.ext; intro i
    change starEdges A w (.inr j) i ↔ i = none ∨ i = some j.1
    cases i <;> simp [starEdges,eq_comm]
  simp only [edgePrice,Fintype.sum_sum_type,hl,hr,onLeaves,starPrice,Fintype.sum_sigma]
  simp

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
theorem star_shared (A : ι → Type) {w : J → ι → Prop}
    (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) [Nonempty ι] :
    ∀ j i, ∃ k, starEdges A w j k ∧ k ≠ i := by
  rintro (j|j) (_|i)
  · obtain ⟨k,hk,_⟩ := hw j (Classical.arbitrary ι)
    exact ⟨some k,hk,by simp⟩
  · obtain ⟨k,hk,hi⟩ := hw j i
    exact ⟨some k,hk,by simp [hi]⟩
  · exact ⟨some j.1,rfl,by simp⟩
  · exact ⟨none,trivial,by simp⟩

end CommonGeneratorThresholds
