module

public import InvariantTensorRank.FiniteRates

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests
open scoped Classical

variable {ι M Q R : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]
  [Fintype Q] [Fintype R] (K : Type*) [Field K] {w : M → ι → Prop}

omit [DecidableEq ι] [DecidableEq M] in
/-- Comparison of widths for any two pointed finite digit sets. -/
theorem width_pull (hw : ∀ j, ∃ i, w j i) (d : Q) (r : R)
    (hc : Fintype.card Q ≤ Fintype.card R) :
    ∃ F : ι → (M → Q) → (M → R), broadcast d w K = pull (broadcast r w K) F := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let e := f.trans (Equiv.swap (f d) r).toEmbedding
  have hd : e d = r := Equiv.swap_apply_left _ _
  have he : broadcast d w K = pull (broadcast r w K)
      (J := fun _ => M → Q) (fun _ x => e ∘ x) := by
    funext x
    unfold pull
    rw [broadcast_value _ _ hw, broadcast_value _ _ hw]
    have heq : (∃ y, (fun i => view d w i y) = x) ↔
        (∃ y, (fun i => view r w i y) = fun i => e ∘ x i) := by
      constructor
      · rintro ⟨y,rfl⟩
        refine ⟨e ∘ y,?_⟩
        funext i j
        by_cases h : w j i <;> simp [view,h,hd]
      · rintro ⟨y,hy⟩
        choose a ha using hw
        refine ⟨fun j => x (a j) j,?_⟩
        funext i j
        apply e.injective
        have hj : y j = e (x (a j) j) := by
          simpa [view,ha] using congrFun (congrFun hy (a j)) j
        by_cases h : w j i <;> simpa [view,h,hd,hj] using congrFun (congrFun hy i) j
    split_ifs with h h' h' <;> first | rfl | exact (h' (heq.mp h)).elim | exact (h (heq.mpr h')).elim
  exact ⟨fun _ x => e ∘ x,he⟩

theorem width_mono (hw : ∀ j, ∃ i, w j i) (d : Q) (r : R)
    (hc : Fintype.card Q ≤ Fintype.card R) :
    rank (broadcast d w K) ≤ rank (broadcast r w K) ∧
    asymptoticRank (broadcast d w K) ≤ asymptoticRank (broadcast r w K) := by
  obtain ⟨_,he⟩ := width_pull K hw d r hc
  rw [he]
  exact ⟨rank_pull _ _,asymptotic_pull _ _⟩

omit [DecidableEq ι] [DecidableEq M] in
theorem width_product (hw : ∀ j, ∃ i, w j i) (d : Q) (r : R) :
    broadcast (d,r) w K = pull (box (broadcast d w K) (broadcast r w K))
      (J := fun _ => M → Q × R) (fun _ x => (Prod.fst ∘ x,Prod.snd ∘ x)) := by
  funext x
  simp only [pull,box,broadcast_value _ _ hw]
  have h : (∃ y, (fun i => view (d,r) w i y) = x) ↔
      (∃ y, (fun i => view d w i y) = fun i => Prod.fst ∘ x i) ∧
      (∃ y, (fun i => view r w i y) = fun i => Prod.snd ∘ x i) := by
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨⟨Prod.fst ∘ y, by funext i j; by_cases h : w j i <;> simp [view,h]⟩,
        ⟨Prod.snd ∘ y, by funext i j; by_cases h : w j i <;> simp [view,h]⟩⟩
    rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    refine ⟨fun j => (y j,z j),?_⟩
    funext i j
    exact Prod.ext (by simpa [view,apply_ite] using congrFun (congrFun hy i) j)
      (by simpa [view,apply_ite] using congrFun (congrFun hz i) j)
  simp only [h,ite_and]
  split_ifs <;> simp

theorem width_mul {S : Type} [Fintype S] (hw : ∀ j, ∃ i, w j i)
    (s : S) (d : Q) (r : R) (hc : Fintype.card S ≤ Fintype.card Q * Fintype.card R) :
    rank (broadcast s w K) ≤ rank (broadcast d w K) * rank (broadcast r w K) := by
  refine (width_mono K hw s (d,r) (by rwa [Fintype.card_prod])).1.trans ?_
  rw [width_product K hw]
  exact (rank_pull _ _).trans (rank_box _ _)

omit [DecidableEq ι] [DecidableEq M] in
theorem width_tensor_power (hw : ∀ j, ∃ i, w j i) (d : Q) (t : ℕ) :
    broadcast (fun _ : Fin t => d) w K = pull (power (broadcast d w K) t)
      (J := fun _ => M → Fin t → Q) (fun _ x b j => x j b) := by
  funext x
  simp only [pull,power,broadcast_value _ _ hw]
  split_ifs with hx
  · obtain ⟨y,rfl⟩ := hx
    symm
    refine Finset.prod_eq_one (fun b _ => ite_eq_left ⟨fun j => y j b,?_⟩)
    funext i j
    simp only [view,ite_apply]
  · symm
    by_contra hn
    have a (b : Fin t) : ∃ y, (fun i => view d w i y) = fun i j => x i j b := by
      by_contra h
      exact hn (Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right h))
    choose y hy using a
    refine hx ⟨fun j b => y b j,?_⟩
    funext i j b
    simpa only [view,ite_apply] using congrFun (congrFun (hy b) i) j

theorem width_power (hw : ∀ j, ∃ i, w j i) (d : Q) (t : ℕ) :
    asymptoticRank (broadcast (fun _ : Fin t => d) w K) =
      asymptoticRank (broadcast d w K) ^ t := by
  rw [← asymptotic_power]
  apply le_antisymm
  · rw [width_tensor_power K hw]
    exact asymptotic_pull _ _
  have h : power (broadcast d w K) t = pull (broadcast (fun _ : Fin t => d) w K)
      (J := fun _ => Fin t → M → Q) (fun _ x j b => x b j) := by
    rw [width_tensor_power K hw]
    rfl
  rw [h]
  exact asymptotic_pull _ _

theorem width_power_le (hw : ∀ j, ∃ i, w j i) (d : Q) (r : R) (t b : ℕ)
    (h : Fintype.card Q ^ t ≤ Fintype.card R ^ b) :
    asymptoticRank (broadcast d w K) ^ t ≤ asymptoticRank (broadcast r w K) ^ b := by
  rw [← width_power K hw, ← width_power K hw]
  exact (width_mono K hw _ _ (by simpa only [Fintype.card_fun,Fintype.card_fin] using h)).2

theorem width_pos (hw : ∀ j, ∃ i, w j i) (d : Q) :
    1 ≤ asymptoticRank (broadcast d w K) := by
  refine one_le_asymptotic fun h => ?_
  have h' := congrFun h (fun i => view d w i (fun _ => d))
  rw [broadcast_value _ _ hw,ite_eq_left ⟨_,rfl⟩] at h'
  exact one_ne_zero h'

theorem le_of_power_comparison {a b C : ℝ} (hb : 0 < b)
    (h : ∀ n : ℕ, a ^ n ≤ b ^ n * C) : a ≤ b := by
  by_contra! hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hb).mpr hn)
  rw [div_pow,lt_div_iff₀ (by positivity),mul_comm] at hn
  exact hn.not_ge (h n)

/-- The rate is measured over the rationals. -/
def tau (w : M → ι → Prop) := Real.logb 2 (asymptoticRank (broadcast false w ℚ))

theorem tau_nonneg (hw : ∀ j, ∃ i, w j i) : 0 ≤ tau w :=
  Real.logb_nonneg (by norm_num) (width_pos ℚ hw false)

theorem dyadic_squeeze (hw : ∀ j, ∃ i, w j i) (d : Q) (t : ℕ) :
    ∃ b : ℕ, 2^b ≤ Fintype.card Q ^ t ∧ Fintype.card Q ^ t < 2^(b+1) ∧
      asymptoticRank (broadcast false w ℚ) ^ b ≤ asymptoticRank (broadcast d w ℚ) ^ t ∧
      asymptoticRank (broadcast d w ℚ) ^ t ≤ asymptoticRank (broadcast false w ℚ) ^ (b+1) := by
  have : Nonempty Q := ⟨d⟩
  obtain ⟨b,hb,hb'⟩ := exists_nat_pow_near
    (one_le_pow₀ (show 1 ≤ Fintype.card Q from Fintype.card_pos) (n := t)) (by decide : 1 < (2:ℕ))
  exact ⟨b,hb,hb',width_power_le ℚ hw false d _ _ (by simpa using hb),
    width_power_le ℚ hw d false _ _ (by simpa using hb'.le)⟩

theorem width_rational (hw : ∀ j, ∃ i, w j i) (d : Q) :
    asymptoticRank (broadcast d w ℚ) = (Fintype.card Q : ℝ) ^ tau w := by
  have : Nonempty Q := ⟨d⟩
  have h2 : (2:ℝ)^tau w = asymptoticRank (broadcast false w ℚ) :=
    Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (width_pos ℚ hw _))
  have hq : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have he (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (x ^ n) ^ tau w = (x ^ tau w) ^ n := by
    rw [← Real.rpow_natCast_mul hx,mul_comm,Real.rpow_mul_natCast hx]
  apply le_antisymm
  · apply le_of_power_comparison (C := (2:ℝ)^tau w) (by positivity)
    intro t
    obtain ⟨b,hb,_,_,ht⟩ := dyadic_squeeze hw d t
    have h : (2:ℝ)^b ≤ (Fintype.card Q : ℝ)^t := by exact_mod_cast hb
    have hh := Real.rpow_le_rpow (by positivity) h (tau_nonneg hw)
    rw [he _ (by positivity),he _ (by positivity),h2] at hh
    rw [h2]
    exact ht.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hh (asymptotic_nonneg _))
  · apply le_of_power_comparison (C := (2:ℝ)^tau w) (zero_lt_one.trans_le (width_pos ℚ hw d))
    intro t
    obtain ⟨b,_,hb,ht,_⟩ := dyadic_squeeze hw d t
    have h : (Fintype.card Q : ℝ)^t ≤ (2:ℝ)^(b+1) := by exact_mod_cast hb.le
    have hh := Real.rpow_le_rpow (by positivity) h (tau_nonneg hw)
    rw [he _ (by positivity),he _ (by positivity),h2,pow_succ] at hh
    rw [h2]
    exact hh.trans (mul_le_mul_of_nonneg_right ht (asymptotic_nonneg _))

omit [DecidableEq ι] [DecidableEq M] in
theorem broadcast_cast [CharZero K] (d : Q) (w : M → ι → Prop) :
    broadcast d w K = algebraMap ℚ K ∘ broadcast d w ℚ := by
  funext x
  simp only [broadcast,Function.comp_apply,map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp

theorem width_rate [CharZero K] (hw : ∀ j, ∃ i, w j i) (d : Q) :
    asymptoticRank (broadcast d w K) = (Fintype.card Q : ℝ) ^ tau w := by
  rw [broadcast_cast K,arbitrary_extension,width_rational hw]

/-- Any power with positive exponent eventually dominates a fixed constant. -/
theorem eventual_power (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C < (n:ℝ)^ε := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt C (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hε)
  refine ⟨2^b,fun n hn => hb.trans_le ?_⟩
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hε.le

/-- One geometric bound controls all finite pointed digit sets. -/
theorem width_rank_bound (hw : ∀ j, ∃ i, w j i) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : Type) [Fintype Q] (d : Q),
      (rank (broadcast d w ℚ) : ℝ) ≤ C * (Fintype.card Q : ℝ) ^ (tau w + ε) := by
  have ht : 0 ≤ tau w + ε := add_nonneg (tau_nonneg hw) hε.le
  have h2 : (2:ℝ)^tau w = asymptoticRank (broadcast false w ℚ) :=
    Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (width_pos ℚ hw _))
  have hh : asymptoticRank (broadcast false w ℚ) < (2:ℝ)^(tau w + ε) := by
    rw [← h2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h1 : 1 ≤ (2:ℝ) ^ (tau w + ε) := Real.one_le_rpow (by norm_num) ht
  obtain ⟨C,hC,h⟩ := geometric _ h1 hh
  refine ⟨C * (2:ℝ) ^ (tau w + ε),one_le_mul_of_one_le_of_one_le hC h1,
    fun Q _ d => ?_⟩
  obtain ⟨b,hb,hb',_,_⟩ := dyadic_squeeze hw d 1
  rw [pow_one] at hb hb'
  have hc : Fintype.card Q ≤ Fintype.card (Fin (b+1) → Bool) := by
    simpa using hb'.le
  have hm := (width_mono ℚ hw d (fun _ : Fin (b+1) => false) hc).1
  rw [width_tensor_power ℚ hw] at hm
  refine (Nat.cast_le.mpr (hm.trans (rank_pull _ _))).trans ((h (b+1)).trans ?_)
  rw [pow_succ',← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb) ht

theorem width_rank_rate (hw : ∀ j, ∃ i, w j i) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] (d : Q), N ≤ Fintype.card Q →
      (Fintype.card Q : ℝ) ^ tau w ≤ rank (broadcast d w ℚ) ∧
      (rank (broadcast d w ℚ) : ℝ) ≤ (Fintype.card Q : ℝ) ^ (tau w + ε) := by
  obtain ⟨C,_,h⟩ := width_rank_bound hw (half_pos hε)
  obtain ⟨N,hN⟩ := eventual_power C (half_pos hε)
  refine ⟨N,fun Q _ d hn => ⟨(width_rational hw d).symm.le.trans (asymptotic_le_rank _),
    (h _ d).trans ?_⟩⟩
  have : Nonempty Q := ⟨d⟩
  have hq : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  refine (mul_le_mul_of_nonneg_right (hN _ hn).le (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hq]
  ring_nf

end CommonGeneratorThresholds
