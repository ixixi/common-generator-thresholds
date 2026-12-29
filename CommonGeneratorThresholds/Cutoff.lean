module

public import CommonGeneratorThresholds.Width
public import CommonGeneratorThresholds.OneDigit
public import InvariantTensorRank.Interleave
public import InvariantTensorRank.Exponent

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical

universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {n : ℕ} {p : ∀ i, Sym (I i) n} {z : ∀ i, I i} {m : (∀ i, I i) → ℕ}
  {s : ℝ} {K : Type*} [Field K]

abbrev incidenceGraph (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) :=
  active z (M := Tickets m) Sigma.fst

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem incident (hg : shared z (M := Tickets m) Sigma.fst) :
    ∀ j, ∃ i, incidenceGraph z m j i := by
  intro j
  obtain ⟨i,hi,_⟩ := hg j (Classical.arbitrary ι)
  exact ⟨i,hi⟩

theorem incidence_tau_bounds (hg : shared z (M := Tickets m) Sigma.fst) :
    (2:ℝ) * (∑ j, m j : ℕ) ≤ tau (incidenceGraph z m) * Fintype.card ι ∧
    tau (incidenceGraph z m) ≤ (∑ j, m j : ℕ) := by
  obtain ⟨ha,hb,hc⟩ := rate_bounds ℚ hg
  have hp : 0 < rate z ℚ m := zero_lt_one.trans_le ha
  have hu := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp hb
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hc
  simp only [Real.logb_pow,Nat.cast_mul,Nat.cast_ofNat] at hl hu
  change _ ≤ Real.logb 2 (rate z ℚ m) * Fintype.card ι ∧ Real.logb 2 (rate z ℚ m) ≤ _
  constructor
  · rw [mul_comm,mul_comm (Real.logb _ _)]
    simpa using hl
  simpa using hu

theorem short_of_tau (hg : shared z (M := Tickets m) Sigma.fst)
    (ht : tau (incidenceGraph z m) ≤ s) : ∑ j, m j ≤ ⌈s⌉₊ * Fintype.card ι := by
  have h := (incidence_tau_bounds hg).1.trans
    (mul_le_mul_of_nonneg_right (ht.trans (Nat.le_ceil _)) (Nat.cast_nonneg _))
  have hh : ((∑ j, m j : ℕ) : ℝ) ≤ (⌈s⌉₊:ℝ) * Fintype.card ι :=
    le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)) h
  exact_mod_cast hh

def groups (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (s : ℝ) :
    Set ((∀ i, I i) × ((∀ i, I i) → ℕ)) :=
  {a | shared a.1 (M := Tickets a.2) Sigma.fst ∧ tau (incidenceGraph a.1 a.2) ≤ s}

theorem groups_finite (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (s : ℝ) :
    (groups I s).Finite := by
  let u := ⌈s⌉₊ * Fintype.card ι
  let f := fun a : (∀ i, I i) × ((∀ i, I i) → Fin (u+1)) => (a.1,fun v => (a.2 v).val)
  refine (Set.finite_range f).subset ?_
  rintro ⟨z,m⟩ hm
  have h : ∑ j, m j ≤ u := short_of_tau hm.1 hm.2
  have hj (j) : m j ≤ u := (Finset.single_le_sum (f := m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h
  exact ⟨(z,fun j => ⟨_,Nat.lt_succ_of_le (hj j)⟩),rfl⟩

/-- A fixed loss in width cannot conceal a strictly larger exponent. -/
theorem separate_rate (C : ℕ) (s t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 ≤ t → n ≤ C*q → (q:ℝ)^t ≤ (n:ℝ)^s → t ≤ s := by
  by_cases h : t ≤ s
  · exact Eventually.of_forall (fun _ _ _ _ _ => h)
  obtain ⟨N,hN⟩ := eventual_power ((C:ℝ)^t) (sub_pos.mpr (not_le.mp h))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  intro q ht hq he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  have hq' : (n:ℝ) ≤ C * (q:ℝ) := by exact_mod_cast hq
  have hu := Real.rpow_le_rpow hn'.le hq' ht
  rw [Real.mul_rpow (by positivity) (by positivity)] at hu
  have hl := hN n hn
  rw [Real.rpow_sub hn',lt_div_iff₀ (by positivity)] at hl
  exact (hl.not_ge (hu.trans (mul_le_mul_of_nonneg_left he (by positivity)))).elim

theorem width_floor {B n : ℕ} (hB : 0 < B) (hn : B ≤ n) :
    1 ≤ n/B ∧ n ≤ (2*B)*(n/B) := by
  have hb : 1 ≤ n/B := (Nat.le_div_iff_mul_le hB).mpr (by simpa)
  have hh := Nat.mul_le_mul_left B hb
  have hr := Nat.mod_lt n hB
  have he := Nat.div_add_mod n B
  rw [mul_one] at hh
  refine ⟨hb,?_⟩
  rw [mul_assoc]
  omega

variable [∀ i, Nonempty (I i)]

def widthFactor (I : ι → Type) [∀ i, Fintype (I i)] (s : ℝ) :=
  max 1 (⌈s⌉₊ * Fintype.card ι) * 2^Fintype.card ι * ∑ i, Fintype.card (I i)

omit [DecidableEq ι] [∀ i, DecidableEq (I i)] in
theorem widthFactor_pos (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] (s : ℝ) :
    0 < widthFactor I s := by
  have hd : 0 < ∑ i, Fintype.card (I i) :=
    Finset.sum_pos (fun _ _ => Fintype.card_pos) Finset.univ_nonempty
  unfold widthFactor
  positivity

omit [DecidableEq ι] [Nonempty ι] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (I i)] in
theorem extraction_size {q : ℕ} (hq : q * widthFactor I s ≤ n) (i : ι) :
    ⌈s⌉₊ * Fintype.card ι * (q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n := by
  have hi : Fintype.card (I i) ≤ ∑ j, Fintype.card (I j) :=
    Finset.single_le_sum (f := fun j => Fintype.card (I j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_right 1 _)) hi).trans ?_
  exact le_trans (le_of_eq (by unfold widthFactor; ring)) hq

/-- The large-length hypotheses are consequences of one uniform cutoff. -/
def Ready (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (s : ℝ) (n : ℕ) : Prop :=
  widthFactor I s ≤ n ∧
  (∀ (z : ∀ i, I i) (m : (∀ i, I i) → ℕ), shared z (M := Tickets m) Sigma.fst →
    (∑ j, m j) ≤ ⌈s⌉₊ * Fintype.card ι →
    (((n / widthFactor I s : ℕ) : ℝ) ^ tau (incidenceGraph z m)) ≤ (n:ℝ)^s →
    tau (incidenceGraph z m) ≤ s) ∧
  ∀ (K : Type u) [Field K] [CharZero K]
    (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (X : (∀ i, Content (p i)) → K),
    regular p z → contentInvariant p X → asymptoticRank X ≤ (n:ℝ)^⌈s⌉₊ →
    ∃ (S : Finset ((∀ i, I i) → ℕ)) (c : ((∀ i, I i) → ℕ) → K),
      supportBound p z S c (⌈s⌉₊ * Fintype.card ι) ∧ X = ∑ m ∈ S, c m • unlabelled p z K m

theorem eventually_ready (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (s : ℝ) :
    ∀ᶠ n in atTop, Ready.{u} I s n := by
  let B := widthFactor I s
  let U := ⌈s⌉₊ * Fintype.card ι
  have hf := groups_finite I (U:ℝ)
  have hall := (hf.eventually_all (l := atTop) (p := fun a n =>
    ∀ q : ℕ, 0 ≤ tau (incidenceGraph a.1 a.2) → n ≤ 2*B*q →
      (q:ℝ)^tau (incidenceGraph a.1 a.2) ≤ (n:ℝ)^s →
      tau (incidenceGraph a.1 a.2) ≤ s)).mpr (fun a _ => separate_rate (2*B) s _)
  obtain ⟨N,hN⟩ := polynomial_expansion.{u} I ⌈s⌉₊
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop B,hall] with n hn hb hr
  refine ⟨hb,fun z m hg hm he => ?_,hN n hn⟩
  have ha : (z,m) ∈ groups I (U:ℝ) :=
    ⟨hg,(incidence_tau_bounds hg).2.trans (Nat.cast_le.mpr hm)⟩
  exact hr (z,m) ha _ (tau_nonneg (incident hg)) (width_floor (widthFactor_pos I s) hb).2 he

end CommonGeneratorThresholds
