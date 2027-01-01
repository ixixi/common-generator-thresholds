module

public import CommonGeneratorThresholds.RawPolyBound
public import OAI.LinearAlgebra.MatrixExponent.Rectangle.Rows

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical
open OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {ι : Type} [Fintype ι]

/-- One orientation of a pair, with i the output, and j the variable input. -/
def oriented (P : RawPoint ι) (i j : ι) (d : ι → ℕ) (n : ℕ) : ℝ :=
  value P i (Function.update d j n) ^ (1 / P.profile {i,j})

def PolyRows (P : RawPoint ι) : Prop :=
  ∀ i j : ι, i ≠ j → 0 < P.profile {i,j} → ∀ d : ι → ℕ,
    Row (oriented P i j d) (oriented P j i d) (rest i j d)

private theorem log_mono (P : RawPoint ι) (i j : ι) (d : ι → ℕ) (n b : ℕ) :
    Real.log (value P i (Function.update d j n)) ≤
      Real.log (value P i (Function.update d j (n + b))) := by
  apply Real.log_le_log (value_pos _ _ _)
  apply value_mono
  intro k _
  by_cases h : k = j <;> simp [h]

theorem log_pair (P : RawPoint ι) (h : PolyRows P) {i j : ι} (hij : i ≠ j)
    (d : ι → ℕ) (u v b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    4 * P.profile {i,j} * b * c / (rest i j d + (u + b) + (v + c) + 2 : ℕ) ≤
      (Real.log (value P i (Function.update d j (u + b))) -
        Real.log (value P i (Function.update d j u))) * c +
      (Real.log (value P j (Function.update d i (v + c))) -
        Real.log (value P j (Function.update d i v))) * b := by
  rcases (P.profile_nonneg {i,j}).eq_or_lt with hp | hp
  · rw [← hp]
    simp only [mul_zero,zero_mul,zero_div]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (log_mono P i j d u b)) (Nat.cast_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (log_mono P j i d v c)) (Nat.cast_nonneg _))
  have hs := h j i hij.symm (by rwa [Set.pair_comm]) d
  rw [rest_comm] at hs
  have hh := paired_secants (h i j hij hp d) hs u v b c hb hc
  simp only [oriented, Real.log_rpow (value_pos _ _ _),Set.pair_comm j i] at hh
  field_simp at hh ⊢
  linarith only [hh]

end CommonGeneratorThresholds.CP
