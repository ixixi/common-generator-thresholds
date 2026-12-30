module

public import CommonGeneratorThresholds.SquareIntegers

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

variable {N S t l h V M δ K B C a η : ℝ} {n : ℕ} {P A H D x₀ : ℤ}

theorem square_precision {Y Z : ℝ} (hn : 0 ≤ Y) (hJ : (1:ℝ) ≤ squareSteps n)
    (hY : √(n:ℝ)*Y*squareSteps n ≤ Z) (hZ : 2*Z ≤ C) (hN : 1 ≤ √(n:ℝ)) :
    Y ≤ C*(n:ℝ)^(-(1:ℝ)/2-1/6) := by
  have hn' : (0:ℝ) < n := Real.sqrt_pos.mp (zero_lt_one.trans_le hN)
  have he := (square_scales hJ).2.2
  rw [show -(1:ℝ)/2-1/6 = -(1/2+1/6) by ring,Real.rpow_neg hn'.le,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hn,hY,hZ]

/-- The two integer shifts give all three integral coordinates of a near candidate. -/
theorem square_to_candidate (hN : N = √n) (hn : 1 ≤ N) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : h = a*(1-a)) (hl : l = 1-2*a) (hl' : |l| ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (hη : η = x₀-a*N^2) (hV : V = h*N^2+l*η)
    (hP : 1 ≤ (P:ℝ)) (hA : a*P=A) (hH : h*P=H) (hD : l*P=D)
    (hlarge : 2*(P:ℝ) ≤ N)
    (hM : M = 2*P+33) (hK : K = squareError P M) (hδ : 0 < δ)
    (hB : B = K + 2*(1+1/δ)) (hJ : (1:ℝ) ≤ squareSteps n) (hB' : B ≤ squareSteps n)
    (hC : (P:ℝ) ≤ C) (hC' : M+3 ≤ C) (hC'' : 2*(4*P*B+K) ≤ C)
    (hr : GoodRotation δ (squareSteps n) (squareSlope V h l N t)) :
    NearCandidate a (1/6) C n t := by
  have hP₀ : 0 < (P:ℝ) := by linarith
  have hN₀ : 0 < N := by linarith
  have hs : N^2=n := hN ▸ Real.sq_sqrt (Nat.cast_nonneg _)
  have hJ₁ : (squareSteps n:ℝ)^3 ≤ N := hN ▸ (square_scales hJ).1
  have hJ₂ : (squareSteps n:ℝ) ≤ N :=
    (show (squareSteps n:ℝ) ≤ (squareSteps n:ℝ)^3 by
      simpa using pow_le_pow_right₀ hJ (show 1 ≤ 3 by decide)).trans hJ₁
  have hband : CrossingBand N (N^2) t := ⟨hn,by nlinarith,le_rfl,ht.1,ht.2⟩
  obtain ⟨j,k,hj,hj',hw,h₁,h₂⟩ := square_round hband hl' hh hh' hP hlarge hM hK
    hδ hB hJ hJ₁ hB' hr η
  let S : ℤ := (n:ℤ)-P*j
  let x : ℤ := x₀-A*j+P*k
  let z : ℤ := squareBranch V h N t-H*j+D*k
  have hS : (S:ℝ) = N^2-P*j := by unfold S; push_cast; rw [hs]
  have hx : (x:ℝ)-a*S = η+P*k := by
    rw [hS,hη]; unfold x; push_cast
    linarith only [congrArg (fun t : ℝ => t*j) hA]
  have hS₀ : 0 < N^2-P*j := by
    linarith only [mul_le_mul_of_nonneg_left (hj'.trans hJ₂) hP₀.le,
      mul_le_mul_of_nonneg_right hlarge hN₀.le,sq_pos_of_pos hN₀]
  have hz : shortLimit a S (x-a*S) t-z = squareValue V h l N (N^2-P*j) (η+P*k) t := by
    rw [hx,hS]
    exact square_integer_identity ha hl hV hH hD hS₀
  refine ⟨S,x,z,?_,?_,?_,by rwa [hz],?_⟩
  · rw [hS,hs,sub_sub_cancel]
    exact mul_nonneg hP₀.le hj
  · rw [hS,hs,sub_sub_cancel]
    exact mul_le_mul hC (hj'.trans (square_scales hJ).2.1) hj (hP₀.le.trans hC)
  · rw [hx,← hN]
    exact hw.trans (mul_le_mul_of_nonneg_right hC' hN₀.le)
  rw [hz]
  exact square_precision h₁ hJ (by rw [← hN]; exact h₂) hC'' (by rwa [← hN])

end CommonGeneratorThresholds
