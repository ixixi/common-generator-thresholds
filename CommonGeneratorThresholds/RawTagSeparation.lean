module

public import CommonGeneratorThresholds.RawTagBlocks
public import CommonGeneratorThresholds.RawTagCoordinates
public import CommonGeneratorThresholds.RawDigit
public import CommonGeneratorThresholds.RawGrade

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open InvariantTensorRank Tensor
open scoped Classical

variable {ι : Type} [Fintype ι] {i j : ι} {M : ℕ} {I : ι → Type}

namespace Separation

def digit (i j : ι) (hM : 0 < M) :=
  signals (I := fun _ => Fin M) (fun t : Fin M => fun k =>
    if k = i ∨ k = j then t else ⟨0,hM⟩)

omit [Fintype ι] in
theorem digit_apply (i j : ι) (hM : 0 < M) (u : ι → Fin M) :
    digit i j hM u = if u i = u j ∧ padded i j u then 1 else 0 := by
  unfold digit signals
  rw [Fintype.sum_eq_single (u i)]
  · have eq : (fun k => if k = i ∨ k = j then u i else (⟨0,hM⟩ : Fin M)) = u ↔
        u i = u j ∧ padded i j u := by
      constructor
      · intro h
        refine ⟨by simpa using congrFun h j, ?_⟩
        intro k hki hkj
        have e : u k = ⟨0,hM⟩ := by simpa [hki,hkj] using (congrFun h k).symm
        exact congrArg Fin.val e
      rintro ⟨he,hz⟩
      funext k
      by_cases hki : k = i
      · simp [hki]
      by_cases hkj : k = j
      · simp [hkj,he]
      simp only [ite_eq_right (not_or.mpr ⟨hki,hkj⟩)]
      exact Fin.ext (hz k hki hkj).symm
    simp only [eq]
  intro t ht
  exact ite_eq_right fun h => ht (by simpa using congrFun h i)

theorem select (hij : i ≠ j) (hM : 0 < M) (g u : ι → Fin M) (a : ℚ) :
    (if (∑ k, charge i j k (g k) (u k)) = 0 then
      if g i = g j ∧ padded i j u ∧ balanced i j g u then a else 0
    else 0) = (if ∀ k, g k = g i then a * digit i j hM u else 0) := by
  rw [digit_apply]
  by_cases hall : ∀ k, g k = g i
  · have he := (hall j).symm
    by_cases hb : balanced i j g u
    · have hu := (balanced_iff (j:=j) g u hall).mp hb
      have hz := (charge_zero_iff hij g u he hb).mpr hall
      rw [ite_eq_left hz,ite_eq_left hall]
      simp [he,hu,hb,mul_ite]
    have hu := mt (balanced_iff (j:=j) g u hall).mpr hb
    simp [hall,hb,hu]
  rw [ite_eq_right hall]
  split_ifs with hz hs
  · exact (hall ((charge_zero_iff hij g u hs.1 hs.2.2).mp hz)).elim
  all_goals rfl

def weight (i j k : ι) (x : Fin M × I k × Fin M) : ℤ := charge i j k x.1 x.2.2

/-- Taking the zero-weight component imposes global agreement on the block
label while leaving an independent pair of equal digits on the chosen sites. -/
theorem separated (hij : i ≠ j) (hM : 0 < M) (A : Fin M → (∀ k, I k) → ℚ) :
    (fun x : ∀ k, Fin M × I k × Fin M =>
      if (∑ k, weight (I:=I) i j k (x k)) = 0 then source i j A x else 0) =
      allTag (fun h => box (A h) (digit i j hM)) := by
  funext x
  rw [allTag_apply i]
  exact select hij hM (fun k => (x k).1) (fun k => (x k).2.2)
    (A (x i).1 (fun k => (x k).2.1))

theorem separate_le [∀ k, Fintype (I k)] (P : RawPoint ι)
    (hij : i ≠ j) (hM : 0 < M) (A : Fin M → (∀ k, I k) → ℚ) :
    ∑ h, P.eval (box (A h) (digit i j hM)) ≤
      P.eval (tag i j A) * value P i (fun _ => M - 1) := by
  apply (allTag_le P (fun h => box (A h) (digit i j hM))).trans
  rw [← separated hij hM A]
  refine le_trans (P.grade_le _ _ ?_) (source_le P hij A)
  intro x hx
  unfold source at hx
  split at hx
  · rename_i h
    unfold weight
    rw [charge_sum hij (fun k => (x k).1) (fun k => (x k).2.2) h.1 h.2.2]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (hx rfl).elim

theorem cost_le (P : RawPoint ι) (i : ι) (hM : 0 < M) :
    value P i (fun _ => M - 1) ≤ ((Fintype.card ι : ℝ) + 1) * M := by
  apply (value_le _ _ _).trans
  have hw : width i (fun _ => M - 1) ≤ Fintype.card ι * M := by
    unfold width
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul (Finset.card_le_univ _) (Nat.sub_le _ _)
  have h : width i (fun _ => M - 1) + 1 ≤ (Fintype.card ι + 1) * M := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add hw hM
  exact_mod_cast h

end Separation

open Separation

/-- Equal-valued sectors with a common tag on any two distinct legs.
The factor depends only on the number of legs. -/
theorem tag_uniform_le [∀ k, Fintype (I k)] (P : RawPoint ι)
    (hij : i ≠ j) (hM : 0 < M) (A : Fin M → (∀ k, I k) → ℚ)
    (c : ℝ) (hc : ∀ h, P.eval (A h) = c) :
    (M : ℝ) ^ P.profile {i,j} * c ≤ ((Fintype.card ι : ℝ) + 1) * P.eval (tag i j A) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hM : (0:ℝ) < M)
  calc
    _ = ∑ h, P.eval (box (A h) (digit i j hM)) := by
      simp only [P.binary, hc, digit, P.digit_eval, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := separate_le P hij hM A
    _ ≤ P.eval (tag i j A) * (((Fintype.card ι : ℝ) + 1) * M) :=
      mul_le_mul_of_nonneg_left (cost_le P i hM) (P.nonneg _)
    _ = _ := by ring

end CommonGeneratorThresholds.CP
