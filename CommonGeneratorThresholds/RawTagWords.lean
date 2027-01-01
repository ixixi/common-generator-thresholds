module

public import CommonGeneratorThresholds.RawPolyDefs
public import OAI.LinearAlgebra.TensorSpectrum.TagOptimized

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical
open OAI.LinearAlgebra.TensorSpectrum
open TagWords

variable {ι : Type} [Fintype ι] {i j : ι} {s N M : ℕ}
  {I : ι → Type} [∀ k, Fintype (I k)]

/-- Block for one word. The letters remain in their original order. -/
def word (A : Fin s → (∀ k, I k) → ℚ) (u : Word s N) (x : ∀ k, Fin N → I k) : ℚ :=
  ∏ n, A (u n) (fun k => x k n)

theorem word_eval (P : RawPoint ι) (A : Fin s → (∀ k, I k) → ℚ) (u : Word s N) :
    P.eval (word A u) = wordWeight (fun h => P.eval (A h)) u :=
  P.multiplicative (I:=fun _ : Fin N => I) (fun n => A (u n))

/-- Select any injective list of sector words on both marked legs. On every
other leg use a recoding sending the dummy label to the constant zero word. -/
theorem tag_words_le (P : RawPoint ι) (i j : ι) (hs : 0 < s) (hM : 0 < M)
    (A : Fin s → (∀ k, I k) → ℚ) (e : Fin M ↪ Word s N) :
    P.eval (tag i j (fun t => word A (e t))) ≤ P.eval (tag i j A) ^ N := by
  let z : Fin M := ⟨0,hM⟩
  let y : Word s N := fun _ => ⟨0,hs⟩
  let r := Equiv.swap (e z) y
  let g (k : ι) (t : Fin M) : Word s N := if k = i ∨ k = j then e t else r (e t)
  let f (k : ι) (x : Fin M × (Fin N → I k)) (n : Fin N) := (g k x.1 n, x.2 n)
  let T (x : ∀ k, Fin N → Fin s × I k) := ∏ n, tag i j A (fun k => x k n)
  have he : tag i j (fun t => word A (e t)) = InvariantTensorRank.Tensor.pull T f := by
    funext x
    have h₁ (t : Fin M) : g i t = e t := by simp [g]
    have h₂ (t : Fin M) : g j t = e t := by simp [g]
    have h₃ {k : ι} (hi : k ≠ i) (hj : k ≠ j) (t : Fin M) :
        (∀ n, (g k t n).val = 0) ↔ t.val = 0 := by
      have hr : r (e z) = y := Equiv.swap_apply_left _ _
      have hg : g k t = r (e t) := by simp [g,hi,hj]
      rw [hg]
      constructor
      · intro h
        have hu : r (e t) = y := funext fun n => Fin.ext (h n)
        have ht : t = z := e.injective (r.injective (hu.trans hr.symm))
        rw [ht]
      · intro h
        rw [show t = z from Fin.ext h,hr]
        exact fun _ => rfl
    let ok (n : Fin N) := e (x i).1 n = e (x j).1 n ∧
      ∀ k, k ≠ i → k ≠ j → (g k (x k).1 n).val = 0
    have iff_ok : (∀ n, ok n) ↔ (x i).1 = (x j).1 ∧
        (∀ k, k ≠ i → k ≠ j → (x k).1.val = 0) := by
      constructor
      · exact fun h => ⟨e.injective (funext fun n => (h n).1),
          fun k hi hj => (h₃ hi hj _).mp (fun n => (h n).2 k hi hj)⟩
      · exact fun h n => ⟨congrFun (congrArg e h.1) n,
          fun k hi hj => (h₃ hi hj _).mpr (h.2 k hi hj) n⟩
    rw [tag]
    by_cases h : ∀ n, ok n
    · rw [ite_eq_left (iff_ok.mp h)]
      unfold word InvariantTensorRank.Tensor.pull T
      refine Finset.prod_congr rfl fun n _ => ?_
      simp only [tag,f,h₁,h₂]
      exact (ite_eq_left (h n)).symm
    rw [ite_eq_right (mt iff_ok.mpr h)]
    push Not at h
    obtain ⟨n,hn⟩ := h
    unfold InvariantTensorRank.Tensor.pull T
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
    simp only [tag,f,h₁,h₂]
    exact ite_eq_right hn
  rw [he]
  refine (P.pull_bound T f).trans_eq ?_
  simpa using P.multiplicative (I:=fun _ : Fin N => fun k => Fin s × I k)
    (fun _ => tag i j A)

end CommonGeneratorThresholds.CP
