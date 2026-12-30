module

public import CommonGeneratorThresholds.IrrationalEvents
public import CommonGeneratorThresholds.SquareFrequency

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

theorem phase_square (Z : SpectralInput) (h : ThreeMass I m p q) (hs : IsSquare (p*q))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((7:ℝ)/6) ≤ (jumpWindow I n u v).ncard := by
  rw [show (7:ℝ)/6=1+1/6 by norm_num]
  exact (three_law Z h).window_lower h.nearGain h.tangent h.winner (by norm_num)
    (by norm_num) (square_frequency h.positive.2.2.1 h.order hs) hu huv hv


theorem phase_superlinear (Z : SpectralInput) (h : ThreeMass I m p q)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((11:ℝ)/10) ≤ (jumpWindow I n u v).ncard ∧
      (jumpWindow I n u v).ncard ≤ (phiJumps I n).ncard ∧
      ((phiJumps I n).ncard:ℝ) ≤ C*(n:ℝ)^((7:ℝ)/4) := by
  obtain ⟨C,hC,hh⟩ := phase_count_upper Z h
  by_cases hs : IsSquare (p*q)
  · obtain ⟨c,hc,hl⟩ := phase_square Z h hs hu huv hv
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [hh,hl,eventually_ge_atTop 1] with n hh hl hn
    have hd := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (by norm_num : (11:ℝ)/10 ≤ 7/6)
    exact ⟨(mul_le_mul_of_nonneg_left hd hc.le).trans hl,window_subset I n hu.le hv.le,hh⟩
  obtain ⟨c,hc,hl⟩ := phase_nonsquare Z h hs hu huv hv
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hh,hl] with n hh hl
  exact ⟨hl,window_subset I n hu.le hv.le,hh⟩

end CommonGeneratorThresholds
