module

public import CommonGeneratorThresholds.RawPolyDefs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical Topology
open Filter

variable {ι : Type}

/-- Sum paired increments by deleting the last coordinate from a subset.
The contribution in the row corresponding to the deleted coordinate is unchanged. -/
theorem paired_total (f : ι → Finset ι → ℝ) (hz : ∀ i, f i ∅ = 0)
    (hs : ∀ i s, f i (s.erase i) = f i s)
    (hp : ∀ s : Finset ι, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      f i (s.erase j) + f j (s.erase i) ≤ f i s + f j s)
    (s : Finset ι) : 0 ≤ ∑ i ∈ s, f i s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases lt_trichotomy s.card 1 with h|h|h
    · have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [he]
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      simpa [hz] using (hs i {i}).le
    have ha : (∑ j ∈ s, ∑ i ∈ s, f i (s.erase j)) ≤
        ∑ j ∈ s, ∑ i ∈ s, f i s := by
      have hb := Finset.sum_le_sum (s:=s) fun j hj =>
        Finset.sum_le_sum (s:=s) fun i hi =>
          show f i (s.erase j) + f j (s.erase i) ≤ f i s + f j s from by
            by_cases hij : i = j
            · simp [hij, hs]
            exact hp s i hi j hj hij
      simp only [Finset.sum_add_distrib] at hb
      rw [Finset.sum_comm (f:=fun j i => f j (s.erase i)),
        Finset.sum_comm (f:=fun j _ => f j s)] at hb
      linarith
    have hc : ∑ j ∈ s, f j s ≤ ∑ j ∈ s, ∑ i ∈ s, f i (s.erase j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Finset.sum_erase_add _ _ hj, hs]
      exact le_add_of_nonneg_left (ih (s.erase j) (Finset.erase_ssubset hj))
    rw [Finset.sum_const, nsmul_eq_mul] at ha
    have hpos : (1 : ℝ) < s.card := by exact_mod_cast h
    have hmul : 0 ≤ ((s.card : ℝ)-1) * ∑ i ∈ s, f i s := by linarith [hc.trans ha]
    exact nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hpos)
/-- Remove the harmonic lower growth from the logarithmic potential. -/
theorem log_growth {f : ℕ → ℝ} {v w C : ℝ} (hv : 0 ≤ v)
    (hl : ∀ n : ℕ, v / ((n : ℝ) + 3) ≤ f (n + 1) - f n)
    (hu : ∀ n, f n ≤ w * Real.log ((n : ℝ) + 3) + C) : v ≤ w := by
  let x (n : ℕ) : ℝ := n + 3
  have hx (n : ℕ) : 0 < x n := by unfold x; positivity
  have hm : Monotone (fun n => f n - v * Real.log (x n)) := by
    apply monotone_nat_of_le_succ
    intro n
    have h : Real.log (x (n+1)) - Real.log (x n) ≤ 1 / x n := by
      rw [← Real.log_div (hx _).ne' (hx _).ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (hx _) (hx _))).trans_eq ?_
      rw [show x (n+1) = 1 + x n by unfold x; push_cast; ring,add_div,
        div_self (hx n).ne',add_sub_cancel_right]
    have hb := mul_le_mul_of_nonneg_left h hv
    rw [mul_one_div] at hb
    have hh : v / x n ≤ f (n+1) - f n := hl n
    linarith only [hb,hh]
  by_contra! hn
  have hlim : Tendsto (fun n => (v-w) * Real.log (x n)) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hn) (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨n,h⟩ := (hlim.eventually_gt_atTop (C - (f 0 - v * Real.log (x 0)))).exists
  have hb : f n ≤ w * Real.log (x n) + C := hu n
  have he := hm (Nat.zero_le n)
  dsimp only at he h
  linarith only [hb,he,h]

variable [Fintype ι]

/-- Strictly positive integral weights suffice, even when some real weights vanish. -/
theorem real_of_nat (M : ι → ι → ℝ)
    (h : ∀ a : ι → ℕ, (∀ i, 0 < a i) → 0 ≤ ∑ i, ∑ j, (a i : ℝ) * M i j * a j)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) : 0 ≤ ∑ i, ∑ j, a i * M i j * a j := by
  let b (x : ℝ) (i : ι) := ⌊a i * x⌋₊ + 1
  have ht (i : ι) : Tendsto (fun x : ℝ => (b x i : ℝ) / x) atTop (𝓝 (a i)) := by
    simpa [b,add_div,one_div] using
      (tendsto_nat_floor_mul_div_atTop (ha i)).add (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have hl : Tendsto (fun x : ℝ => ∑ i, ∑ j, ((b x i : ℝ) / x) * M i j * ((b x j : ℝ) / x))
      atTop (𝓝 (∑ i, ∑ j, a i * M i j * a j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((ht i).mul_const _).mul (ht j)
  apply ge_of_tendsto hl
  exact Eventually.of_forall fun x => by
    have he := div_nonneg (h (b x) (fun _ => Nat.succ_pos _)) (sq_nonneg x)
    simp only [Finset.sum_div] at he
    refine he.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring

end CommonGeneratorThresholds.CP
