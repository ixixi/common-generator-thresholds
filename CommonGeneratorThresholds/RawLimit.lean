module

public import CommonGeneratorThresholds.RawPowers

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests Filter
open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J]

variable [DecidableEq ι] [DecidableEq J] [Nontrivial ι]
  {w : J → ι → Prop} {a : J → ℝ}

/-- Ordinary tensor rank with a dyadic alphabet of size 2 ^ floor (n * a j)
on occurrence j, written as a string of independent binary slots. -/
def dyadicLogRank (w : J → ι → Prop) (a : J → ℝ) (n : ℕ) :=
  Real.logb 2 (rank (edgeTensor (bitCopies w (roundedDown a n))))

theorem ZhouLaws.lower_log (Z : ZhouLaws) (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (a : J → ℝ) (n : ℕ) :
    n * realPriceMax w a - Fintype.card J ≤ dyadicLogRank w a n := by
  refine le_trans (Z.floor_lower hw a n) ?_
  rw [← edge_tensor_tau (bitCopies w (roundedDown a n)) (fun v => (hw v.1 (Classical.arbitrary ι)).imp fun _ h => h.1)]
  exact Real.logb_le_logb_of_le (by norm_num) (bitCopies_pos _ _) (asymptotic_le_rank _)

theorem ZhouLaws.upper_log (Z : ZhouLaws) (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (ha : ∀ j, 0 ≤ a j) {K : ℕ} (hK : 0 < K) :
    ∃ C : ℝ, ∀ n : ℕ, K * dyadicLogRank w a n ≤
      C + n * (K * realPriceMax w a + Fintype.card J + 1) := by
  let T := K * realPriceMax w a + Fintype.card J + 1
  have ht : 0 ≤ T := by
    have h := Z.real_nonneg w ha
    unfold T
    positivity
  let X := edgeTensor (bitCopies w (roundedUp a K))
  have hz : asymptoticRank X < (2:ℝ)^T := by
    have h := Z.ceil_upper hw ha K
    rw [← edge_tensor_tau (bitCopies w (roundedUp a K)) (fun v => (hw v.1 (Classical.arbitrary ι)).imp fun _ h => h.1)] at h
    have hh : Real.logb 2 (asymptoticRank X) < T := h.trans_lt (lt_add_one _)
    exact (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num)
      (bitCopies_pos _ _)).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hh)
  obtain ⟨C,hC,hb⟩ := geometric X (Real.one_le_rpow (by norm_num) ht) hz
  refine ⟨K * (Real.logb 2 C + T),fun n => ?_⟩
  let b := n / K + 1
  have h := (Nat.cast_le (α:=ℝ) |>.mpr (bitCopies_power w _ _ b (bitCopies_blocks ha n hK))).trans
    (hb b)
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd : dyadicLogRank w a n ≤ Real.logb 2 (C * ((2:ℝ)^T)^b) :=
    Real.logb_le_logb_of_le (by norm_num) ((bitCopies_pos _ _).trans_le (asymptotic_le_rank _)) h
  rw [Real.logb_mul hc.ne' (by positivity),Real.logb_pow,Real.logb_rpow (by norm_num)
    (by norm_num)] at hd
  have he : (K:ℝ) * b ≤ n + (K:ℝ) := by
    have he' : K*b ≤ n + K := by
      rw [show b = n/K+1 by rfl,mul_add,mul_one,mul_comm]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    exact_mod_cast he'
  change _ ≤ _ + n * T
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg K),mul_le_mul_of_nonneg_right he ht]

/-- The error per block is independent of the block size. -/
theorem block_squeeze {f : ℕ → ℝ} {g D : ℝ}
    (hl : ∀ n : ℕ, n*g - D ≤ f n)
    (hu : ∀ K : ℕ, 0 < K → ∃ C : ℝ, ∀ n : ℕ, K*f n ≤ C+n*(K*g+D+1)) :
    Tendsto (fun n => f n / n) atTop (nhds g) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨N,hN⟩ := exists_nat_gt (D/(g-d))
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
    have he := (div_lt_iff₀ (sub_pos.mpr hd)).mp (hN.trans_le (Nat.cast_le.mpr hn))
    apply (lt_div_iff₀ (Nat.cast_pos.mpr hn')).mpr
    linarith only [he,hl n]
  intro d hd
  obtain ⟨K,h⟩ := exists_nat_gt (max 0 ((D+1)/(d-g)))
  have hK : 0 < (K:ℝ) := (max_lt_iff.mp h).1
  have he := (div_lt_iff₀ (sub_pos.mpr hd)).mp (max_lt_iff.mp h).2
  have ht : 0 < K*d-(K*g+D+1) := by linarith only [he]
  obtain ⟨C,hC⟩ := hu K (Nat.cast_pos.mp hK)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(K*d-(K*g+D+1)))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  have hu' := (div_lt_iff₀ ht).mp (hN.trans_le (Nat.cast_le.mpr hn))
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hn')).mpr
  apply lt_of_mul_lt_mul_left _ hK.le
  linarith only [hu',hC n]

theorem ZhouLaws.real_rank_limit (Z : ZhouLaws) (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (ha : ∀ j, 0 ≤ a j) :
    Tendsto (fun n : ℕ => dyadicLogRank w a n / n) atTop (nhds (realPriceMax w a)) :=
  block_squeeze (Z.lower_log hw a) fun _ hK => Z.upper_log hw ha hK

end CommonGeneratorThresholds
