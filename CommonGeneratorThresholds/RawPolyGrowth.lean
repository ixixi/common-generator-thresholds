module

public import CommonGeneratorThresholds.RawPolyRow
public import CommonGeneratorThresholds.RawCopositiveSum

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical

variable {ι : Type} [Fintype ι]

private def dims (a : ι → ℕ) (n : ℕ) (s : Finset ι) (k : ι) :=
  n * a k + if k ∈ s then a k else 0

private def cost (P : RawPoint ι) (a : ι → ℕ) (i j : ι) : ℝ :=
  2 * P.profile {i,j} * (a i : ℝ) * a j

private def gain (P : RawPoint ι) (a : ι → ℕ) (i : ι) (n : ℕ) (s : Finset ι) : ℝ :=
  (a i : ℝ) * Real.log (value P i (dims a n s))

private theorem dims_le (a : ι → ℕ) (n : ℕ) (s : Finset ι) :
    ∑ k, dims a n s k ≤ (n + 1) * ∑ k, a k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [dims, Nat.succ_mul]
  split <;> omega

private theorem dims_bound {i j : ι} (hij : i ≠ j) (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (n : ℕ) (s : Finset ι) (hi : i ∈ s) (hj : j ∈ s) :
    ((rest i j (dims a n s) + (n * a j + a j) + (n * a i + a i) + 2 : ℕ) : ℝ)
      ≤ ((n : ℝ) + 3) * ∑ k, (a k : ℝ) := by
  have hw := width_add i (dims a n s)
  have hw' : width i (dims a n s) = rest i j (dims a n s) + dims a n s j := by
    simpa using width_update hij (dims a n s) (dims a n s j)
  have he := dims_le a n s
  rw [← hw,hw',show dims a n s i = n*a i + a i by simp [dims,hi],
    show dims a n s j = n*a j + a j by simp [dims,hj]] at he
  have hp := (ha i).trans_le (Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))
  have hb : rest i j (dims a n s) + (n * a j + a j) + (n * a i + a i) + 2 ≤
      (n + 3) * ∑ k, a k := by
    rw [Nat.add_mul] at he ⊢
    omega
  exact_mod_cast hb

omit [Fintype ι] in
private theorem update_dims (a : ι → ℕ) (n : ℕ) (s : Finset ι) (j : ι) :
    Function.update (dims a n s) j (n * a j) = dims a n (s.erase j) := by
  ext k
  by_cases h : k = j <;> simp [dims, h]

private theorem gain_change (P : RawPoint ι) (a : ι → ℕ) (i j : ι) (n : ℕ)
    (s : Finset ι) (hj : j ∈ s) :
    (Real.log (value P i (Function.update (dims a n s) j (n * a j + a j))) -
     Real.log (value P i (Function.update (dims a n s) j (n * a j)))) * a i =
    gain P a i n s - gain P a i n (s.erase j) := by
  rw [update_dims, ← show dims a n s j = n*a j + a j by simp [dims,hj],
    Function.update_eq_self, gain, gain]
  ring

private theorem pair_change (P : RawPoint ι) (h : PolyRows P) {i j : ι} (hij : i ≠ j)
    (a : ι → ℕ) (ha : ∀ i, 0 < a i) (n : ℕ) (s : Finset ι) (hi : i ∈ s) (hj : j ∈ s) :
    cost P a i j + cost P a j i ≤ ((n : ℝ) + 3) * (∑ k, (a k : ℝ)) *
      ((gain P a i n s - gain P a i n (s.erase j)) +
       (gain P a j n s - gain P a j n (s.erase i))) := by
  have hd := dims_bound hij a ha n s hi hj
  have hp : 0 < (∑ k, (a k : ℝ)) := by
    exact (Nat.cast_pos.mpr (ha i)).trans_le (Finset.single_le_sum (f:=fun k => (a k : ℝ))
      (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ i))
  have hl := log_pair P h hij (dims a n s) (n*a j) (n*a i) (a j) (a i) (ha j) (ha i)
  rw [gain_change P a i j n s hj, gain_change P a j i n s hi] at hl
  rw [mul_comm (((n : ℝ) + 3) * _), ← div_le_iff₀ (by positivity)]
  have he : cost P a i j + cost P a j i = 4 * P.profile {i,j} * a j * a i := by
    unfold cost
    rw [Set.pair_comm j i]
    ring
  rw [he]
  have hq := P.profile_nonneg {i,j}
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans hl

private def potential (P : RawPoint ι) (a : ι → ℕ) (n : ℕ) : ℝ :=
  ∑ i, gain P a i n ∅

private theorem gain_self (P : RawPoint ι) (a : ι → ℕ) (n : ℕ) (s : Finset ι) (i : ι) :
    gain P a i n (s.erase i) = gain P a i n s := by
  have he (k) (h : k ≠ i) : dims a n (s.erase i) k = dims a n s k := by simp [dims,h]
  have hv : value P i (dims a n (s.erase i)) = value P i (dims a n s) :=
    le_antisymm (value_mono P i (fun k hk => (he k hk).le))
      (value_mono P i (fun k hk => (he k hk).ge))
  rw [gain, gain, hv]

private theorem potential_step (P : RawPoint ι) (h : PolyRows P)
    (a : ι → ℕ) (ha : ∀ i, 0 < a i) (n : ℕ) :
    (∑ i, ∑ j, cost P a i j) ≤ ((n : ℝ) + 3) * (∑ k, (a k : ℝ)) *
      (potential P a (n+1) - potential P a n) := by
  let D := ((n : ℝ) + 3) * (∑ k, (a k : ℝ))
  let f (i : ι) (s : Finset ι) :=
    D * (gain P a i n s - gain P a i n ∅) - ∑ j ∈ s, cost P a i j
  have hz (i : ι) : f i ∅ = 0 := by simp [f]
  have hs (i : ι) (s : Finset ι) : f i (s.erase i) = f i s := by
    unfold f
    rw [gain_self]
    by_cases hi : i ∈ s
    · have hh := Finset.sum_erase_add _ (cost P a i) hi
      have hc : cost P a i i = 0 := by simp [cost, P.profile_singleton]
      rw [hc,add_zero] at hh
      rw [hh]
    rw [Finset.erase_eq_of_notMem hi]
  have hp (s : Finset ι) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
      f i (s.erase j) + f j (s.erase i) ≤ f i s + f j s := by
    have hc := pair_change P h hij a ha n s hi hj
    have hc₁ := Finset.sum_erase_add _ (cost P a i) hj
    have hc₂ := Finset.sum_erase_add _ (cost P a j) hi
    unfold f D
    linarith only [hc,hc₁,hc₂]
  have ht := paired_total f hz hs hp Finset.univ
  have hd : dims a n Finset.univ = dims a (n+1) ∅ := by
    ext k
    simp [dims,Nat.succ_mul]
  have hg (i : ι) : gain P a i n Finset.univ = gain P a i (n+1) ∅ := by rw [gain,gain,hd]
  simp only [f, hg, Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  exact sub_nonneg.mp ht

private theorem potential_bound (P : RawPoint ι) (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (n : ℕ) : potential P a n ≤ (∑ k, (a k : ℝ)) * Real.log ((n : ℝ) + 3) +
      (∑ k, (a k : ℝ)) * Real.log (∑ k, (a k : ℝ)) := by
  rw [← mul_add,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h₁ : 1 ≤ ∑ k, a k :=
    (ha i).trans_le (Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have h₂ : (1 : ℝ) ≤ ∑ k, (a k : ℝ) := by exact_mod_cast h₁
  rw [← Real.log_mul (by positivity) (by linarith)]
  apply Real.log_le_log (value_pos _ _ _)
  refine (value_le P i _).trans ?_
  have hd := dims_le a n ∅
  rw [← width_add i] at hd
  have he : width i (dims a n ∅) + 1 ≤ (n+3) * ∑ k, a k := by
    rw [Nat.add_mul] at hd ⊢
    omega
  exact_mod_cast he

theorem natural_copositive (P : RawPoint ι) (h : PolyRows P)
    (a : ι → ℕ) (ha : ∀ i, 0 < a i) :
    0 ≤ ∑ i, ∑ j, (a i : ℝ) * (1 - 2 * P.profile {i,j}) * a j := by
  let S := ∑ k, (a k : ℝ)
  let Q := ∑ i, ∑ j, cost P a i j
  have hS : 0 < S := by
    obtain ⟨i,_,_⟩ := P.vertices.exists_pair_ne
    exact (Nat.cast_pos.mpr (ha i)).trans_le (Finset.single_le_sum (f:=fun k => (a k : ℝ))
      (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ i))
  have hQ : 0 ≤ Q := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have := P.profile_nonneg {i,j}
    unfold cost
    positivity
  have hstep (n : ℕ) : Q / S / ((n : ℝ) + 3) ≤ potential P a (n+1) - potential P a n := by
    rw [div_div,div_le_iff₀ (by positivity),mul_comm S,mul_comm]
    exact potential_step P h a ha n
  have htotal : Q ≤ S * S :=
    (div_le_iff₀ hS).mp (log_growth (div_nonneg hQ hS.le) hstep (potential_bound P a ha))
  have he (i j : ι) : (a i : ℝ) * (1 - 2 * P.profile {i,j}) * a j =
      (a i : ℝ) * a j - cost P a i j := by unfold cost; ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
  exact sub_nonneg.mpr htotal

end CommonGeneratorThresholds.CP
