module

public import CommonGeneratorThresholds.MultiWindowFirstWord
public import CommonGeneratorThresholds.MultiWindowFirstLow
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Requests Equiv Module
open scoped Classical
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h n : ℕ} {t : ℝ}
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {Z : ∀ i, Reference (I i) h}

theorem word_price_of_blocks (ht : 1 ≤ t)
    (hb : ∀ p : ∀ i, Sym (I i) n, price (blockFamily.{u} p) t = 1) :
    wordCost.{u} I n t = wordCount I n := by
  refine le_antisymm ((word_block_bound I n t).trans ?_) (word_price_lower _ _ ht)
  simp only [hb,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,wordCount,le_refl]

theorem single_word_price (ha : ¬activePair I) (ht : 1 ≤ t) :
    wordCost.{u} I n t = wordCount I n :=
  word_price_of_blocks ht (fun _ => single_block_price (fun hp => ha (mixed_active hp)) ht)

theorem single_low (ha : ¬activePair I) (n j : ℕ) : Low.{u} I n j :=
  fun _ _ _ _ _ hi _ => single_orbit (fun hp => ha (mixed_active hp)) hi

theorem single_cutIndex (ha : ¬activePair I) (n : ℕ) : cutIndex.{u} I n = n := by
  exact le_antisymm (Nat.findGreatest_le _) (Nat.le_findGreatest le_rfl (single_low ha n n))

variable [∀ i, Nonempty (I i)]

theorem low_word_price (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (ht : 1 ≤ t) (hu : t < (h:ℝ)) : wordCost.{u} I (h+1) t = wordCount I (h+1) :=
  word_price_of_blocks ht (fun p => low_block_price HS hn hd p ht hu)

theorem first_block (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (p : ∀ i, Sym (I i) (h+1))
    (ht : 1 ≤ t) : 1 < price (blockFamily.{u} p) t ↔ mixedPair p ∧ (h:ℝ) ≤ t := by
  constructor
  · intro hp
    constructor
    · by_contra he
      exact hp.ne (single_block_price he ht).symm
    by_contra! he
    exact hp.ne (low_block_price HS hn hd p ht he).symm
  rintro ⟨hm,hu⟩
  exact lt_of_lt_of_le (by omega : 1 < h) (pair_block_bound (by omega) hm hu)

theorem first_word (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (ht : 1 ≤ t) :
    wordCount I (h+1) < wordCost.{u} I (h+1) t ↔ activePair I ∧ (h:ℝ) ≤ t := by
  constructor
  · intro hp
    constructor
    · by_contra he
      exact hp.ne (single_word_price he ht).symm
    by_contra! he
    exact hp.ne (low_word_price HS hn hd ht he).symm
  rintro ⟨hm,hu⟩
  exact pair_word_bound (by omega) hm hu

theorem low_iff_pow (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (ha : activePair I) (j : ℕ) :
    Low.{u} I (h+1) j ↔ 2^j ≤ h := by
  constructor
  · intro hl
    by_contra! he
    let K := ULift.{u} ℚ
    let _ : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
    obtain ⟨p,hp⟩ := active_mixed (h := h) (by omega) ha
    obtain ⟨X,hi,hx,hc⟩ := pair_witness K (by omega) hp
    exact hc (hl p K X hi (by rw [hx]; exact_mod_cast he))
  intro he p K _ _ X hi hx
  exact invariant_low HS hn hd hi (hx.trans_le (by exact_mod_cast he))

theorem pair_cutIndex (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (ha : activePair I) :
    cutIndex.{u} I (h+1) = Nat.log 2 h := by
  have hh : h ≠ 0 := by omega
  have hl : Nat.log 2 h ≤ h+1 := (Nat.log_le_self 2 h).trans (Nat.le_succ h)
  have he := (low_iff_pow.{u} HS hn hd ha _).mpr (Nat.pow_log_le_self 2 hh)
  exact le_antisymm ((Nat.le_log_iff_pow_le Nat.one_lt_two hh).mpr
    ((low_iff_pow HS hn hd ha _).mp (Nat.findGreatest_spec hl he))) (Nat.le_findGreatest hl he)

end CommonGeneratorThresholds.Multi
