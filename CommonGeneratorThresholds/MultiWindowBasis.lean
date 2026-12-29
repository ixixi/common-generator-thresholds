module

public import CommonGeneratorThresholds.MatrixWindowSharp
public import CommonGeneratorThresholds.MultiWindowRank

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Slot (z : Reference A h) := Sym A (h+1) ⊕ Extra z
abbrev Label (Z : ∀ i, Reference (I i) h) := ∀ i, Slot (Z i)

def marks {Z : ∀ i, Reference (I i) h} (q : Label Z) :=
  Finset.univ.filter fun i => (q i).isRight = true

def factor (K : Type*) [Field K] {z : Reference A h} (q : Slot z)
    (t : Fin (h+1)) (x : Fin (h+1) → A) : K :=
  match q with
  | .inl p => if profile x = p then 1 else 0
  | .inr u => if profile x = u.1 then
      testLetter K (x t) u.2.val - frequency K u.1 u.2.val / (h+1 : K) else 0

def basisTerm (K : Type*) [Field K] {Z : ∀ i, Reference (I i) h}
    (q : Label Z) (x : ∀ i, Fin (h+1) → I i) : K :=
  ∑ t, ∏ i, factor K (q i) t (x i)

def Admissible {Z : ∀ i, Reference (I i) h} (u : ℝ) (q : Label Z) : Prop :=
  (marks q).card ≠ 1 ∧ degree h (marks q).card ≤ u

def window (K : Type*) [Field K] (Z : ∀ i, Reference (I i) h) (u : ℝ) :=
  Submodule.span K (Set.range fun q : {q : Label Z // Admissible u q} => basisTerm K q.val)

end CommonGeneratorThresholds.Multi
