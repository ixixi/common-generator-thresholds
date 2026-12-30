module

public import CommonGeneratorThresholds.EventTime
public import CommonGeneratorThresholds.PlaneRound
public import CommonGeneratorThresholds.ThreeBoxRounding
public import CommonGeneratorThresholds.ThreeExceptional

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

theorem irrational_frequency (hq : 0 < q) (hp : q ≤ p) (h : ¬IsSquare (p*q)) :
    FrequentCandidates (splitRatio p q) (1/10) := by
  obtain ⟨ha,ha',_⟩ := tangent_ratio (Nat.cast_pos (α:=ℝ) |>.mpr (hq.trans_le hp))
    (Nat.cast_pos.mpr hq)
  have hb : BoxProperty := fun hu hv he => box_rounding hu hv he
  exact round_frequency hb ha.le ha'.le fun u v hu huv hv =>
    exceptional_frequency hq hp h rfl rfl rfl u v hu huv hv 109

theorem phase_nonsquare (Z : SpectralInput) (h : ThreeMass I m p q) (hs : ¬IsSquare (p*q))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((11:ℝ)/10) ≤ (jumpWindow I n u v).ncard := by
  rw [show (11:ℝ)/10=1+1/10 by norm_num]
  exact (three_law Z h).window_lower h.nearGain h.tangent h.winner (by norm_num)
    (by norm_num) (irrational_frequency h.positive.2.2.1 h.order hs) hu huv hv


theorem phase_model (Z : SpectralInput) (h : ThreeMass I m p q) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      max (rootModel p q n t) 0 - C/n ≤ rootHeight I p q n t ∧
      rootHeight I p q n t ≤ max (rootModel p q n t) 0 + K/(n*√n) := by
  have hl := three_law Z h
  obtain ⟨C,hC,hc⟩ := hl.lower_model h.nearGain h.tangent
  obtain ⟨K,hK,hk⟩ := hl.upper_model h.nearGain h.tangent h.winner
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [hc,hk] with n hc hk t ht ht'
  have hh : 0 ≤ rootHeight I p q n t := Real.sqrt_nonneg _
  constructor
  · exact sub_le_iff_le_add.mpr (max_le (sub_le_iff_le_add.mp (hc t ht ht')) (by positivity))
  rcases hh.eq_or_lt with he|he
  · rw [←he]
    positivity
  exact (hk t ht ht' he).trans (add_le_add_left (le_max_left _ _) _)

end CommonGeneratorThresholds
