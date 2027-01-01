module

public import CommonGeneratorThresholds.RawTagWords

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical
open OAI.LinearAlgebra.TensorSpectrum TagWords

variable {ι : Type} [Fintype ι]

/-- The finite separation estimate with a constant independent of block sizes. -/
def UniformTag (P : RawPoint ι) (i j : ι) : Prop :=
  ∀ {M : ℕ} {I : ι → Type} [∀ k, Fintype (I k)], 0 < M →
    ∀ (A : Fin M → (∀ k, I k) → ℚ) (c : ℝ), (∀ t, P.eval (A t) = c) →
    (M : ℝ) ^ P.profile {i,j} * c ≤ ((Fintype.card ι : ℝ) + 1) * P.eval (tag i j A)

variable {s : ℕ} {I : ι → Type} [∀ k, Fintype (I k)] {i j : ι}

/-- Apply the finite bound to all words to remove its dimension-dependent factor. -/
theorem uniform_exact (P : RawPoint ι) (h : UniformTag P i j)
    (hs : 0 < s) (A : Fin s → (∀ k, I k) → ℚ)
    (c : ℝ) (hc : ∀ t, P.eval (A t) = c) :
    (s : ℝ) ^ P.profile {i,j} * c ≤ P.eval (tag i j A) := by
  have h0 := (P.nonneg _).trans_eq (hc ⟨0, hs⟩)
  refine le_of_pow_le_polynomial_mul_pow _ _ ((Fintype.card ι : ℝ)+1) 0 (P.nonneg _)
    (by positivity) (by positivity) le_rfl ?_
  intro N _
  let e : Fin (s ^ N) ≃ Word s N := Fintype.equivOfCardEq (by simp [Word])
  have hw (t : Fin (s ^ N)) : P.eval (word A (e t)) = c ^ N := by
    rw [word_eval]
    simp [wordWeight, hc]
  have hh := h (pow_pos hs N) (fun t => word A (e t)) (c ^ N) hw
  have ht := hh.trans (mul_le_mul_of_nonneg_left
    (tag_words_le P i j hs (pow_pos hs N) A e.toEmbedding) (by positivity))
  rw [Real.rpow_zero, mul_one, mul_pow, Real.rpow_pow_comm (Nat.cast_nonneg _)]
  simpa only [Nat.cast_pow] using ht

theorem optimized_tag (P : RawPoint ι) (h : UniformTag P i j)
    (hp : 0 < P.profile {i,j}) (hs : 0 < s)
    (A : Fin s → (∀ k, I k) → ℚ) (hA : ∀ k, 0 < P.eval (A k)) :
    (∑ k, P.eval (A k) ^ (1 / P.profile {i,j})) ^ P.profile {i,j} ≤ P.eval (tag i j A) := by
  refine tag_optimized_of_fiber_bounds hs _ hp (fun t => P.eval (A t)) hA _ (P.nonneg _) ?_
  intro N _ c hc
  let e : Fin (fiber c).card ≃ ↥(fiber c) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let u : Fin (fiber c).card ↪ Word s N := e.toEmbedding.trans (Function.Embedding.subtype _)
  have he (t) : P.eval (word A (u t)) = countWeight (fun k => P.eval (A k)) c := by
    rw [word_eval]
    exact wordWeight_eq_of_mem_fiber _ (e t).property
  have hh := (uniform_exact P h hc (fun t => word A (u t)) _ he).trans (tag_words_le P i j hs hc A u)
  exact hh.trans (le_mul_of_one_le_left (pow_nonneg (P.nonneg _) _) (by norm_num))

end CommonGeneratorThresholds.CP
