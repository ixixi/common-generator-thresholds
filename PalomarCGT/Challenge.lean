module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Algebra.Rat

/-! # Common generators for permutation-invariant tensors

Each axis indexes words over one alphabet. A single set of rational pure tensors
must span all low-rank invariant inputs after extension to each field of
characteristic zero. We compare the finite price for binary matrices with
the growth exponents for two, three and more active alphabets.
-/

@[expose] public section
noncomputable section
namespace PalomarCGT
open Filter Real
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] {J : ι → Type} {K : Type*} [Field K]

/-- Least number of pure summands over the ground field, allowing scalar coefficients. -/
def tensorRank (X : (∀ i, J i) → K) : ℕ :=
  sInf {r : ℕ | ∃ (a : Fin r → K) (v : Fin r → ∀ i, J i → K),
    ∀ x, X x = ∑ j, a j * ∏ i, v j i (x i)}

/-- Infimum of the positive root ranks of powers, grouping copies of each leg together. -/
def asymRank (X : (∀ i, J i) → K) : ℝ :=
  ⨅ k : ℕ, (tensorRank (fun x : ∀ i, Fin (k+1) → J i =>
    ∏ j, X fun i => x i j) : ℝ) ^ ((↑(k+1 : ℕ) : ℝ)⁻¹)

/-- Definition 1.1. Choose the same rational generators before the field and input.
The field ranges over an arbitrary fixed universe. -/
def cost (I : ι → Type) (N : ℕ) (t : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ S : Finset ((∀ i, Fin N → I i) → ℚ),
    (∀ y ∈ S, tensorRank y = 1) ∧
    (∀ (L : Type u) [Field L] [CharZero L] (X : (∀ i, Fin N → I i) → L),
      (∀ (σ : Equiv.Perm (Fin N)) (x : ∀ i, Fin N → I i), X (fun i j => x i (σ j)) = X x) →
      asymRank X ≤ t → X ∈ Submodule.span L ((fun y => algebraMap ℚ L ∘ y) '' (S : Set _))) ∧
    S.card = r}

/-- Row and column label types for a product with a rows and b columns. -/
def outer (a b : ℕ) (i : Bool) := if i then Fin b else Fin a

/-- Add the coefficient leg at none, retaining the input legs at some i. -/
abbrev slots (U : ι → Type) (A : Type) : Option ι → Type
  | none => A
  | some i => U i

/-- The coefficient leg carries a pair of outer indices.
Each input leg carries its own outer index and a contraction index. -/
abbrev mmIndex (h : ℕ) := slots (fun i => outer h h i × Fin h) (∀ i, outer h h i)

/-- Rational rank of the square multiplication tensor.
The three pairs of indices are (a,b), (a,j), (b,j). -/
def squareRank (h : ℕ) : ℕ :=
  tensorRank (fun x : ∀ i, mmIndex h i =>
    if (fun i => (x (some i)).1) = x none then
      if (x (some false)).2 = (x (some true)).2 then (1 : ℚ) else 0
    else 0)

/-- F gives the cost exponent at each fixed nonnegative threshold exponent.
The cutoff in N may depend on s and the error. -/
def Growth (I : ι → Type) (F : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (N:ℝ)^(F s - ε) ≤ (cost.{u} I N ((N:ℝ)^s) : ℝ) ∧
    (cost.{u} I N ((N:ℝ)^s) : ℝ) ≤ (N:ℝ)^(F s + ε)

/-- A jump leaves a strictly positive gap above all earlier nonnegative arguments. -/
def Jump (F : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∃ c : ℝ, c < F s ∧ ∀ t : ℝ, 0 ≤ t → t < s → F t ≤ c

/-- Jump locations strictly between n and n+1. -/
def jumps (F : ℝ → ℝ) (n : ℕ) := {s : ℝ | (n:ℝ) < s ∧ s < (n:ℝ)+1 ∧ Jump F s}

/-- Jump locations in the open subinterval with offsets a and b. -/
def window (F : ℝ → ℝ) (n : ℕ) (a b : ℝ) :=
  {s : ℝ | (n:ℝ)+a < s ∧ s < (n:ℝ)+b ∧ Jump F s}

/-- Length of the initial plateau at n, defined by closed intervals. -/
def plateau (F : ℝ → ℝ) (n : ℕ) :=
  sSup {t : ℝ | 0 ≤ t ∧ ∀ v : ℝ, 0 ≤ v → v ≤ t → F (n+v) = F n}

/-- The envelope in Theorem 1.3, with smallest positive weight m and remaining sum R. -/
def envelope (m R t : ℝ) :=
  if (m + R) * t ≤ m * R then m + R
  else if m * R ≤ (R - m) * t then R + t
  else (m * R + (m + R) * t)^2 / (4 * m * R * t)

/-- Excess for three edge weights. Division by zero gives zero. -/
def gain (x y z : ℝ) := (max ((x + y) * z - x * y) 0)^2 / (4 * x * y * z)

/-- Candidate values for the inner maximum in Theorem 11.1.
The budget bounds all three natural numbers by the floor of s. -/
def scores (p q : ℕ) (s : ℝ) : Set ℝ :=
  {r | ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ (x:ℝ)+y+gain x y z ≤ s ∧
    r = (⌊s-gain x y z⌋₊:ℝ) + gain ((x:ℝ)+p) ((y:ℝ)+q) z}

/-- Active axes have at least two letters. Extra singleton alphabets are allowed. -/
def active (I : ι → Type) [∀ i, Fintype (I i)] := {i | 1 < Fintype.card (I i)}

/-- Equation (2). For N = h+1 ≥ 9 both thresholds recover square multiplication. -/
theorem binary_matrices {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] {h : ℕ} (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) = 2) :
    cost.{u} I (h+1) h = (h+2)^2 + squareRank h ∧
    cost.{u} I (h+1) (h+1) = cost.{u} I (h+1) h ∧
    cost.{u} I (h+1) h - (h+2)^2 = squareRank h := by
  sorry

variable [DecidableEq ι] [Nonempty ι] {I : ι → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

/-- Theorem 1.3 for two active axes. Rounding down preserves the exponent. -/
theorem two_active (hb : (active I).ncard = 2) :
    ∃ F : ℝ → ℝ, Growth.{u} I F ∧
      ∀ s : ℝ, 0 ≤ s → F s = F ⌊s⌋₊ ∧ (Jump F s → s = (⌊s⌋₊:ℝ)) := by
  sorry

/-- Theorem 1.4 and Proposition 10.1. The first fractional jump and the first six plateaux. -/
theorem three_binary (hb : (active I).ncard = 3)
    (hd : ∀ i ∈ active I, Fintype.card (I i) = 2) :
    ∃ F : ℝ → ℝ, Growth.{u} I F ∧
    IsLeast {s : ℝ | Jump F s ∧ s ≠ (⌊s⌋₊:ℝ)} (9/2) ∧
    (∀ n : ℕ, 4 ≤ n → ∃ r : ℝ, (n:ℝ) < r ∧ r ≤ n + 1/2 ∧ Jump F r) ∧
    (∀ s : ℝ, 0 ≤ s → s < 1 → F s = 3) ∧
    (∀ s : ℝ, 1 ≤ s → s < 2 → F s = 25/8) ∧
    (∀ s : ℝ, 2 ≤ s → s < 3 → F s = 4) ∧
    (∀ s : ℝ, 3 ≤ s → s < 4 → F s = 5) ∧
    (∀ s : ℝ, 4 ≤ s → s < 9/2 → F s = 6) ∧
    (∀ s : ℝ, 9/2 ≤ s → s < 5 → F s = 49/8) := by
  sorry

/-- Theorem 1.4. With at least three active axes the number of jumps in
every sufficiently late open unit interval grows at least as fast as √n. -/
theorem many_jumps (hb : 3 ≤ (active I).ncard) :
    ∃ F : ℝ → ℝ, Growth.{u} I F ∧ (∀ n, (jumps F n).Finite) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * √n ≤ ((jumps F n).ncard:ℝ) := by
  sorry

/-- Theorems 11.1–11.3. Sort the active alphabet sizes minus one as m ≤ q ≤ p.
The same function satisfies the maximum formula, rationality and all jump estimates. -/
theorem three_active (hb : (active I).ncard = 3) :
    ∃ (F : ℝ → ℝ) (m q p : ℕ), Growth.{u} I F ∧ m ≤ q ∧ q ≤ p ∧
    (∃ i j k, active I = {i,j,k} ∧ Fintype.card (I i) - 1 = m ∧
      Fintype.card (I j) - 1 = p ∧ Fintype.card (I k) - 1 = q) ∧
    (∀ s : ℝ, 0 ≤ s →
      (∃ r, IsGreatest (scores p q s) r ∧
        F s = max (envelope m ((p:ℝ)+q) ⌊s⌋₊) ((p:ℝ)+q+r)) ∧
      (∃ r : ℚ, (r:ℝ) = F s) ∧ (Jump F s → ∃ r : ℚ, (r:ℝ) = s)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, |plateau F n - (p:ℝ)*q/n| ≤ K/(n*√n)) ∧
    (∀ n, (jumps F n).Finite) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ((jumps F n).ncard:ℝ) ≤ C * (n:ℝ)^((7:ℝ)/4)) ∧
    (∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((11:ℝ)/10) ≤ (window F n a b).ncard) ∧
    (IsSquare (p*q) → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^((7:ℝ)/6) ≤ (window F n a b).ncard) := by
  sorry

end PalomarCGT
