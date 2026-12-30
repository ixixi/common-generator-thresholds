module

public import CommonGeneratorThresholds.JumpArithmetic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter MeasureTheory

def splitRatio (p q : ℝ) := √p / (√p + √q)

def rootBoundary (S t : ℝ) := (√(1+t^2/S)+t/√S)^2

def shortLimit (a S w t : ℝ) :=
  (a*(1-a)*S + (1-2*a)*w - w^2/S) * rootBoundary S t

def NearCandidate (a ε C : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  ∃ S x z : ℤ,
    0 ≤ (n:ℝ)-S ∧ (n:ℝ)-S ≤ C*n^((1:ℝ)/2-ε) ∧
    |(x:ℝ)-a*S| ≤ C*√n ∧
    0 ≤ shortLimit a S (x-a*S) t - z ∧
    shortLimit a S (x-a*S) t - z ≤ C*n^(-(1:ℝ)/2-ε)

def FrequentCandidates (a ε : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → v < 1 →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ E : Set ℝ, E ⊆ Set.Icc u v ∧ c ≤ volume.real E ∧
      ∀ t ∈ E, NearCandidate a ε C n t

def rootModel (p q : ℝ) (n : ℕ) (t : ℝ) :=
  t - √(p*q)/√n + (p+q)*t/(2*n)

def LocalCandidate (a C : ℝ) (n x y z : ℕ) : Prop :=
  (n:ℝ) - (x+y : ℝ) ≤ C*√n ∧
  |(x:ℝ)-a*(x+y:ℝ)| ≤ C*n^((3:ℝ)/4) ∧
  0 < (z:ℝ)-x*y/(x+y:ℝ) ∧ (z:ℝ)-x*y/(x+y:ℝ) ≤ C*√n

end CommonGeneratorThresholds
