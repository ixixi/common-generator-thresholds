module

public import CommonGeneratorThresholds.MatrixBoundaryThreshold

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u


theorem multRank_pad {a b c A B C : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    multRank a b c ≤ multRank A B C := by
  have he (i) : Fintype.card (dimensions a c i) ≤ Fintype.card (dimensions A C i) := by
    rw [dimensions_card,dimensions_card]
    cases i
    · exact ha
    exact hc
  let e (i) := Classical.choice (Function.Embedding.nonempty_of_card_le (he i))
  let r := Fin.castLE hb
  have hr : equalityMatrix ℚ (Fin b) = pull (equalityMatrix ℚ (Fin B)) (fun _ => r) := by
    funext x
    simp [equalityMatrix,pull,r]
  unfold multRank multiplication
  rw [hr]
  exact joint_mono _ _ e

theorem multRank_scale (a b c : ℕ) {n q C : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hC : 0 < C) (he : n ≤ C*q) :
    multRank (n^a) (n^b) (n^c) ≤ multRank (C^a) (C^b) (C^c) *
      multRank (q^a) (q^b) (q^c) := by
  have h := width_mul ℚ (w := rectangular a b c)
    (star_incident _ (fun _ => ⟨false,trivial⟩)) (⟨0,hn⟩ : Fin n)
    (⟨0,hC⟩ : Fin C) (⟨0,hq⟩ : Fin q) (by simpa using he)
  simpa only [rectangular_rank,Fintype.card_fin] using h

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {L : Type} [Fintype L] {b : L → Bool → ℕ} {x : L → ℕ → ℕ} {F : (ℕ → ℕ) → ℕ}
    {n q j : ℕ} {c : ℝ}

theorem pair_admitted (H : YoungDegrees F) (hj : 1 ≤ j) (hn : 2*j ≤ n)
    (hc : (1:ℝ) / j.factorial ≤ c) : (F (rowPair n j) : ℝ) ≤ c*(n:ℝ)^j := by
  have hp : (0:ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : (F (rowPair n j) : ℝ) * j.factorial ≤ (n:ℝ)^j := by
    exact_mod_cast (young_pair_bounds H hj hn).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n:ℝ)^j))
  rw [one_div,inv_mul_eq_div]
  exact (le_div_iff₀ hp).mpr he

theorem pair_middle (H : YoungDegrees F) (hj : 1 ≤ j) (hn : 2*j ≤ n)
    (hq : q*j.factorial ≤ n-2*j) : q^j ≤ F (rowPair n j) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos j)
  have hf : j.factorial ≤ j.factorial^j := Nat.le_self_pow (by omega) _
  apply (Nat.mul_le_mul_left _ hf).trans
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left hq j).trans (young_pair_bounds H hj hn).1

omit [Fintype L] [∀ i, Nonempty (I i)] in
theorem pair_outer (W : WeylData I n x b)
    (hd : ∀ i, 1 < Fintype.card (I i))
    (hq : ∀ i, q*Fintype.card (I i) ≤ n-2*j) {l : L} (hl : x l = rowPair n j) (i : Bool) :
    q^(Fintype.card (I i)-1) ≤ b l i := by
  have hx : x l (Fintype.card (I i)) = 0 := by
    rw [hl]
    simp [rowPair,show Fintype.card (I i) ≠ 0 by have := hd i; omega,
      show Fintype.card (I i) ≠ 1 by have := hd i; omega]
  apply weyl_outer (W.shape l) (hd i).le _ (W.weyl l i hx)
  rw [hl]
  simpa [rowPair,Nat.sub_sub,two_mul] using hq i

def pairScale (I : Bool → Type) [∀ i, Fintype (I i)] (j : ℕ) :=
  2 * (j.factorial + Fintype.card (I false) + Fintype.card (I true))

omit [∀ i, Nonempty (I i)] in
theorem pair_scale_bounds (I : Bool → Type) [∀ i, Fintype (I i)] (h : 4*j ≤ n) :
    n / pairScale I j * j.factorial ≤ n-2*j ∧
    ∀ i, n / pairScale I j * Fintype.card (I i) ≤ n-2*j := by
  have he (d : ℕ) (hd : 2*d ≤ pairScale I j) :
      n / pairScale I j * d ≤ n-2*j := by
    have hh := (Nat.mul_le_mul_left (n / pairScale I j) hd).trans
      (Nat.div_mul_le_self n (pairScale I j))
    rw [mul_left_comm] at hh
    omega
  constructor
  · apply he
    unfold pairScale
    omega
  intro i
  apply he
  unfold pairScale
  cases i <;> omega

omit [∀ i, Nonempty (I i)] in
theorem young_lower_block (H : YoungDegrees F) (D : SchurData I n (F ∘ x) b)
    (W : WeylData I n x b) (hd : ∀ i, 1 < Fintype.card (I i)) (hj : 1 ≤ j)
    (hn : 4*j ≤ n) (hc : (1:ℝ) / j.factorial ≤ c) :
    multRank ((n / pairScale I j)^(Fintype.card (I false)-1)) ((n / pairScale I j)^j)
      ((n / pairScale I j)^(Fintype.card (I true)-1)) ≤ wordCost.{u} I n (c*(n:ℝ)^j) := by
  obtain ⟨l,hl⟩ := W.complete _ (shape_pair hj (by omega : 2*j ≤ n))
  obtain ⟨hm,ho⟩ := pair_scale_bounds I hn
  have hf : ((F ∘ x) l : ℝ) ≤ c*(n:ℝ)^j := by
    rw [Function.comp_apply,hl]
    exact pair_admitted H hj (by omega) hc
  apply le_trans _ (schur_block_lower D l hf)
  apply multRank_pad (pair_outer W hd ho hl false) _
    (pair_outer W hd ho hl true)
  rw [Function.comp_apply,hl]
  exact pair_middle H hj (by omega) hm

end CommonGeneratorThresholds
