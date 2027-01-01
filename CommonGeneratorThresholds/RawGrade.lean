module

public import CommonGeneratorThresholds.RawPointBridge
public import OAI.LinearAlgebra.SpectralBooks.SpectralSublevels

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical NNReal

variable {ι : Type} [Fintype ι] {I : ι → Type} [∀ i, Fintype (I i)]

/-- Each occupied entry has nonnegative total weight. Its specialization at
zero therefore makes sense even when some individual weights are negative. -/
theorem grade_closure (X : (∀ i, I i) → ℚ) (w : ∀ i, I i → ℤ)
    (hw : ∀ x, X x ≠ 0 → 0 ≤ ∑ i, w i (x i)) :
    (fun x => if (∑ i, w i (x i)) = 0 then X x else 0) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y X} := by
  let e (x : ∀ i, I i) := ∑ i, w i (x i)
  let c (x : ∀ i, I i) : Polynomial ℚ := Polynomial.C (X x) * Polynomial.X ^ (e x).toNat
  have he (x) : (c x).eval 0 = if (∑ i, w i (x i)) = 0 then X x else 0 := by
    by_cases hx : X x = 0
    · simp [c,hx]
    have h := hw x hx
    change 0 ≤ e x at h
    change _ = if e x = 0 then X x else 0
    by_cases hz : e x = 0
    · simp [c,hz]
    have hn : (e x).toNat ≠ 0 := by omega
    simp [c,hz,zero_pow hn]
  rw [← funext he]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro t ht
  refine ⟨fun i y x => if x = y then t ^ (w i x) else 0,fun x => ?_⟩
  rw [Fintype.sum_eq_single x]
  · simp only [c,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X_pow,ite_true]
    by_cases hx : X x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (show 0 ≤ e x from hw x hx)]
    congr 1
    exact Finset.induction_on (motive := fun s => t ^ (∑ i ∈ s, w i (x i)) =
      ∏ i ∈ s, t ^ w i (x i)) Finset.univ (by simp) (fun i s hi ih => by
        simp [hi,zpow_add₀ ht,ih])
  intro y hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi))

/-- Spectral monotonicity for an arbitrary integer grading of a rational array,
including the cases of zero and empty support. -/
theorem RawPoint.grade_le (P : RawPoint ι) (X : (∀ i, I i) → ℚ) (w : ∀ i, I i → ℤ)
    (hw : ∀ x, X x ≠ 0 → 0 ≤ ∑ i, w i (x i)) :
    P.eval (fun x => if (∑ i, w i (x i)) = 0 then X x else 0) ≤ P.eval X := by
  let := P.vertices
  exact coeffValue_le_of_mem_closure P.toSite (grade_closure X w hw)
    (b := coeffValue P.toSite X) (fun Y hY => P.toSite.property.2.2.2.2 _ _ hY)

end CommonGeneratorThresholds
