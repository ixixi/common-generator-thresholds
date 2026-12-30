module

public import CommonGeneratorThresholds.RawSpectrum

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests Filter
open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J]

def supportPrice (w : J → ι → Prop) (a : J → ℝ) (p : Profile ι) :=
  ∑ j, a j * p (w j)

def realPriceMax (w : J → ι → Prop) (a : J → ℝ) :=
  sSup (supportPrice w a '' rawProfiles ι)

def bitCopies (w : J → ι → Prop) (m : J → ℕ) (u : Σ j, Fin (m j)) := w u.1

omit [Fintype ι] in
theorem copies_price (w : J → ι → Prop) (m : J → ℕ) (p : Profile ι) :
    edgePrice p (bitCopies w m) = ∑ j, (m j : ℝ) * p (w j) := by
  simp [edgePrice,bitCopies,Fintype.sum_sigma]

/-- The sum of the weights on each support is the corresponding hypergraph weight. -/
def supportTotal (w : J → ι → Prop) (a : J → ℝ) (S : Set ι) :=
  ∑ j, if w j = S then a j else 0

omit [Fintype ι] in
theorem total_nonneg (w : J → ι → Prop) {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) (S : Set ι) :
    0 ≤ supportTotal w a S := by
  apply Finset.sum_nonneg
  intro j _
  split <;> [exact ha j; exact le_rfl]

theorem price_by_support (w : J → ι → Prop) (a : J → ℝ) (p : Profile ι) :
    supportPrice w a p = ∑ S : Set ι, supportTotal w a S * p S := by
  simp only [supportTotal,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_eq_single (show Set ι from w j)]
  · simp
  intro S h
  exact ite_eq_right (Ne.symm h)

variable [Nontrivial ι]

theorem ZhouLaws.real_max (Z : ZhouLaws) (w : J → ι → Prop) (a : J → ℝ) :
    IsGreatest (supportPrice w a '' rawProfiles ι) (realPriceMax w a) :=
  Z.profile_max _ (by unfold supportPrice; fun_prop)

theorem ZhouLaws.real_nonneg (Z : ZhouLaws) (w : J → ι → Prop) {a : J → ℝ}
    (ha : ∀ j, 0 ≤ a j) : 0 ≤ realPriceMax w a := by
  obtain ⟨p,hp,e⟩ := (Z.real_max w a).1
  rw [← e]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j) ((zhou_spectral Z).bounds hp _).1

variable [DecidableEq ι] [DecidableEq J] {w : J → ι → Prop} {a : J → ℝ}

def roundedDown (a : J → ℝ) (n : ℕ) (j : J) := ⌊(n:ℝ)*a j⌋₊
def roundedUp (a : J → ℝ) (n : ℕ) (j : J) := ⌈(n:ℝ)*a j⌉₊

theorem ZhouLaws.floor_lower (Z : ZhouLaws) (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (a : J → ℝ) (n : ℕ) :
    n * realPriceMax w a - Fintype.card J ≤ tau (bitCopies w (roundedDown a n)) := by
  obtain ⟨p,hp,e⟩ := (Z.real_max w a).1
  refine le_trans ?_ ((spectral_tau (zhou_spectral Z) (w:=bitCopies w (roundedDown a n))
    (fun v i => hw v.1 i)).2 ⟨p,hp,rfl⟩)
  rw [← e]
  dsimp only
  rw [copies_price,supportPrice,Finset.mul_sum,
    show (Fintype.card J:ℝ) = ∑ _ : J, (1:ℝ) by simp,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨h₁,h₂⟩ := (zhou_spectral Z).bounds hp (w j)
  unfold roundedDown
  nlinarith only [h₂,mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((n:ℝ)*a j)).le h₁]

theorem ZhouLaws.ceil_upper (Z : ZhouLaws) (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    tau (bitCopies w (roundedUp a n)) ≤ n * realPriceMax w a + Fintype.card J := by
  obtain ⟨p,hp,e⟩ := (spectral_tau (zhou_spectral Z) (w:=bitCopies w (roundedUp a n))
    (fun v i => hw v.1 i)).1
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
    ((Z.real_max w a).2 ⟨p,hp,rfl⟩) (Nat.cast_nonneg n)) (Fintype.card J : ℝ))
  rw [← e]
  dsimp only
  rw [copies_price,supportPrice,Finset.mul_sum,
    show (Fintype.card J:ℝ) = ∑ _ : J, (1:ℝ) by simp,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨h₁,h₂⟩ := (zhou_spectral Z).bounds hp (w j)
  unfold roundedUp
  nlinarith only [h₂,mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (ha j))).le h₁]

end CommonGeneratorThresholds
