module

public import CommonGeneratorThresholds.MatrixBoundaryWidth

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {L : Type} [Fintype L] {b : L → Bool → ℕ} {x : L → ℕ → ℕ} {F : (ℕ → ℕ) → ℕ}
    {n q j : ℕ} {c : ℝ}

/-- The cutoff on a common label, expressed in terms of its tail. -/
def layerAdmitted (F : (ℕ → ℕ) → ℕ) (n j : ℕ) (c : ℝ) (y : ℕ → ℕ) :=
  n - y 0 < j ∨ (n - y 0 = j ∧ (F (shiftedRows y) : ℝ) / j.factorial ≤ c)

theorem layer_test (H : YoungDegrees F) (j d : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ y, RowShape y n → y d = 0 →
      ((F y : ℝ) ≤ c*(n:ℝ)^j ↔ layerAdmitted F n j c y) := by
  filter_upwards [young_boundary_iff H j c,young_low_admitted H j hc,
    young_deep_excluded H j d c] with n hb hl he
  intro y hy hd
  unfold layerAdmitted
  rcases lt_trichotomy (n - y 0) j with h|h|h
  · exact iff_of_true (hl y hy h) (Or.inl h)
  · simpa [h] using hb y hy h
  exact iff_of_false (he y hy hd h).not_ge (by omega)

def addFirstRow (n j : ℕ) (ν : ℕ → ℕ) : ℕ → ℕ
  | 0 => n-j
  | i+1 => ν i

theorem add_first_shape {ν : ℕ → ℕ} (hν : RowShape ν j) (hj : 1 ≤ j)
    (hn : 2*j ≤ n) : RowShape (addFirstRow n j ν) n := by
  constructor
  · rintro (_|a) (_|b) h
    · exact le_rfl
    · exact (shape_row_le hν b).trans (by change j ≤ n-j; omega)
    · omega
    exact hν.decreasing (Nat.le_of_succ_le_succ h)
  rintro (_|k) hk
  · omega
  rw [Finset.sum_range_succ']
  simp only [addFirstRow,hν.total k (by omega)]
  omega

theorem fixed_tail_iff (H : YoungDegrees F) (hj : 1 ≤ j) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ν, RowShape ν j →
      RowShape (addFirstRow n j ν) n ∧
      ((F (addFirstRow n j ν) : ℝ) ≤ c*(n:ℝ)^j ↔ (F ν : ℝ)/j.factorial ≤ c) := by
  filter_upwards [young_boundary_iff H j c,eventually_ge_atTop (2*j)] with n h hn
  intro ν hν
  have he := add_first_shape hν hj hn
  exact ⟨he,h _ he (by simp [addFirstRow]; omega)⟩

/-- Which integral degree controls the cost exponent. -/
def boundaryIndex (j : ℕ) (c : ℝ) :=
  if c < (1:ℝ) / j.factorial then j-1 else j

theorem admitted_index {y : ℕ → ℕ} (H : YoungDegrees F) (hy : RowShape y n)
    (h : layerAdmitted F n j c y) : n - y 0 ≤ boundaryIndex j c := by
  unfold boundaryIndex
  rcases h with h|⟨ht,hc⟩
  · split <;> omega
  have h1 : (1:ℝ) ≤ F (shiftedRows y) := by
    exact_mod_cast (show 1 ≤ F (shiftedRows y) from H.positive (shape_tail hy))
  have he := (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg j.factorial)).trans hc
  rw [ite_eq_right he.not_gt]
  exact ht.le

theorem young_hull_upper (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (H : MatrixDimensionInput) (j : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, hull (fullFamily.{u} I n) (c*(n:ℝ)^j) ≤
      hull (fullFamily.{u} I n) ((n:ℝ)^(boundaryIndex j c)) := by
  obtain ⟨F,hF,hS⟩ := H I
  filter_upwards [layer_test hF j (Fintype.card (I false)) hc,
    eventually_ge_atTop 1] with n ht hn
  obtain ⟨L,_,x,b,⟨D⟩,W⟩ := hS n hn
  rw [schur_hull D,schur_hull D]
  apply Submodule.span_mono
  rintro _ ⟨a,rfl⟩
  let l := a.val.1
  have hh := (W.support l false).mp (a.val.2 false).isLt.bot_lt
  have ha := (ht _ (W.shape l) hh).mp a.property
  have he := (young_degree_ceiling hF (W.shape l)).trans
    (Nat.pow_le_pow_right hn (admitted_index hF (W.shape l) ha))
  have he' : ((F ∘ x) l : ℝ) ≤ (n:ℝ)^(boundaryIndex j c) := by
    rw [Function.comp_apply]
    exact_mod_cast he
  exact ⟨⟨a.val,he'⟩,rfl⟩

theorem young_cost_upper (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (H : MatrixDimensionInput) (j : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, wordCost.{u} I n (c*(n:ℝ)^j) ≤
      wordCost.{u} I n ((n:ℝ)^(boundaryIndex j c)) := by
  filter_upwards [young_hull_upper.{u} I H j hc] with n hn
  obtain ⟨S,hp,hs,he⟩ := price_spec (fullFamily.{u} I n) ((n:ℝ)^(boundaryIndex j c))
  exact (commonCost_le ⟨hp,hn.trans (hull_le.mpr hs)⟩).trans_eq he

theorem below_boundary (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (H : MatrixDimensionInput) (hj : 1 ≤ j) (hc : 0 < c)
    (hl : c < (1:ℝ)/j.factorial) :
    ∀ᶠ n : ℕ in atTop, hull (fullFamily.{u} I n) (c*(n:ℝ)^j) =
      hull (fullFamily.{u} I n) ((n:ℝ)^(j-1)) ∧
      wordCost.{u} I n (c*(n:ℝ)^j) = wordCost.{u} I n ((n:ℝ)^(j-1)) := by
  filter_upwards [young_hull_upper.{u} I H j hc,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/c))]
    with n hn h
  rw [boundaryIndex,ite_eq_left hl] at hn
  have ht : (n:ℝ)^(j-1) ≤ c*(n:ℝ)^j := by
    have hb : 1 ≤ c * (n:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hc).mp h
    apply (le_mul_of_one_le_left (by positivity : 0 ≤ (n:ℝ)^(j-1)) hb).trans_eq
    rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hj]
  have he := le_antisymm hn (hull_mono _ ht)
  exact ⟨he,congrArg commonCost he⟩

theorem above_boundary (H : MatrixDimensionInput) (hd : ∀ i, 1 < Fintype.card (I i))
    (hj : 1 ≤ j) (hl : (1:ℝ)/j.factorial ≤ c) :
    ∀ᶠ n : ℕ in atTop, wordCost.{u} I n ((n:ℝ)^(j-1)) < wordCost.{u} I n (c*(n:ℝ)^j) := by
  obtain ⟨F,hF,hS⟩ := H I
  filter_upwards [young_deep_excluded hF (j-1) 2 1,eventually_ge_atTop (2*j)] with n hh hn
  obtain ⟨L,_,x,b,⟨D⟩,W⟩ := hS n (by omega)
  have hp := shape_pair hj hn
  have ht : (n:ℝ)^(j-1) < F (rowPair n j) := by
    simpa only [one_mul] using hh _ hp (by simp [rowPair]) (by simp [rowPair]; omega)
  have hu := pair_admitted hF hj hn hl
  obtain ⟨l,he⟩ := W.complete _ hp
  apply (schur_strict D (ht.le.trans hu)).mpr
  refine ⟨l,by rw [Function.comp_apply,he]; exact ht,by rw [Function.comp_apply,he]; exact hu,?_⟩
  intro i
  rw [W.support,he]
  have := hd i
  simp [rowPair,show Fintype.card (I i) ≠ 0 by omega,show Fintype.card (I i) ≠ 1 by omega]

end CommonGeneratorThresholds
