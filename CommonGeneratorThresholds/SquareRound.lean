module

public import CommonGeneratorThresholds.SquareResidual

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

variable {N S t l h V M P δ K B : ℝ} {J : ℕ}

theorem one_sided_rotation {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (hJ : 0 < J) (hgood : GoodRotation δ J s) (X K : ℝ) :
    ∃ j k : ℤ, 0 ≤ (j:ℝ) ∧ (j:ℝ) ≤ J ∧ K ≤ (X-j*s-k)*J ∧
      (X-j*s-k)*J ≤ K+2*(1+1/δ) := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  obtain ⟨j,k,h₀,h₁,h₂⟩ := rotation_round hs hδ hJ hgood (X-(K+(1+1/δ))/J)
  rw [← abs_of_pos hj,← abs_mul,abs_of_pos hj,abs_le,sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hj.ne'] at h₂
  exact ⟨j,k,h₀,h₁,by linarith only [h₂.1],by linarith only [h₂.2]⟩

theorem square_round_width {r j s e H : ℝ} (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hJ : (1:ℝ) ≤ J) (hj : 0 ≤ j) (hj' : j ≤ J) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : |e| ≤ 66) (hH : 0 ≤ H) (hH' : H ≤ 1) :
    |e/(2*r)-P*(j*s+H)| ≤ (2*P+33)*J := by
  have hr' : 0 < r := by linarith
  have hp : 0 < P := by linarith
  have h₁ : |e/(2*r)| ≤ 33 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*r),div_le_iff₀ (by positivity)]
    linarith
  have h₂ : j*s+H ≤ 2*J := by linarith [mul_le_of_le_one_right hj hs.2]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hp.le (add_nonneg (mul_nonneg hj hs.1) hH))]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp.le,hJ]

theorem square_round_price {r X Y : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hP : 1 ≤ P) (hJ : (0:ℝ) < J)
    (hK : 0 ≤ K) (hx : K ≤ X*J) (hx' : X*J ≤ B)
    (he : |Y - 2*r*P*X| * J ≤ K) :
    0 ≤ Y ∧ Y*J ≤ 4*P*B + K := by
  have hp : 0 < P := by linarith
  have hx₀ := hK.trans hx
  have hrp : 1 ≤ 2*r*P := by nlinarith
  rw [← abs_of_pos hJ,← abs_mul,abs_le] at he
  refine ⟨(mul_nonneg_iff_of_pos_right hJ).mp ?_,?_⟩
  · linarith only [he.1,hx,mul_le_mul_of_nonneg_right hrp hx₀]
  linarith only [he.2,mul_le_mul_of_nonneg_left hx' hp.le,
    mul_le_mul_of_nonneg_right hr' (mul_nonneg hp.le hx₀)]

/-- Round the affine approximation with a fixed one-sided buffer for the error.
The intercept includes the exact residual at the comparison center. -/
theorem square_round (H : CrossingBand N (N^2) t)
    (hl : |l| ≤ 1) (hh : 0 < h) (hh' : h ≤ 1) (hP : 1 ≤ P) (hn : 2*P ≤ N)
    (hM : M = 2*P+33) (hK : K = squareError P M) (hδ : 0 < δ)
    (hB : B = K + 2*(1+1/δ)) (hJ : (1:ℝ) ≤ J) (hJ' : (J:ℝ)^3 ≤ N)
    (hB' : B ≤ J) (hr : GoodRotation δ J (squareSlope V h l N t)) (η : ℝ) :
    ∃ j k : ℤ, 0 ≤ (j:ℝ) ∧ (j:ℝ) ≤ J ∧ |η+P*k| ≤ (M+3)*N ∧
      0 ≤ squareValue V h l N (N^2-P*j) (η+P*k) t ∧
      N*squareValue V h l N (N^2-P*j) (η+P*k) t*J ≤ 4*P*B + K := by
  have hP₀ : 0 < P := by linarith
  have hN : 0 < N := by linarith
  have hM₀ : 0 ≤ M := by linarith
  have hK₀ : 0 ≤ K := by rw [hK,squareError]; positivity
  have hJ₀ : (0:ℝ) < J := by linarith
  have hJN : (J:ℝ) ≤ N := (show (J:ℝ) ≤ (J:ℝ)^3 by
    simpa using pow_le_pow_right₀ hJ (show 1 ≤ 3 by decide)).trans hJ'
  let r := squareFactor V h l N t
  let s := squareSlope V h l N t
  let R := squareCenter V h l N t
  let E := N*squareValue V h l N (N^2) R t
  let X := (R-η+E/(2*r))/P
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨H.start,H.stop⟩
  have hs : s ∈ Set.Icc (0:ℝ) 1 := square_slope_bounds V N hh hh' hl ht
  have hr₁ : 1 ≤ r := (square_factor_bounds V h N hl ht).1
  have hr₂ : r ≤ 2 := (square_factor_bounds V h N hl ht).2.1
  have hr₀ : 0 < r := by linarith
  obtain ⟨j,k,hj,hj',hx,hx'⟩ := one_sided_rotation hs hδ (Nat.cast_pos.mp hJ₀) hr X K
  rw [← hB] at hx'
  let W := η+P*k
  let U := X-j*s-k
  let S := N^2-P*j
  have hU : 0 ≤ U := nonneg_of_mul_nonneg_left (hK₀.trans hx) hJ₀
  have hU' : U ≤ 1 := (mul_le_mul_iff_left₀ hJ₀).mp (by rw [one_mul]; exact hx'.trans hB')
  have he : W-R = E/(2*r)-P*(j*s+U) := by
    unfold W U X
    field_simp
    ring
  have hw : |W-R| ≤ M*J := by
    rw [he,hM]
    exact square_round_width hr₁ hP hJ hj hj' hs (square_center_error H hl V h) hU hU'
  have hw' : |W| ≤ (M+3)*N := by
    have hR : |R| ≤ 3*N := square_center_bound H hl V h
    linarith only [hR,abs_sub_abs_le_abs_sub W R,hw,mul_le_mul_of_nonneg_left hJN hM₀]
  have hS : CrossingBand N S t := by
    refine ⟨H.large,?_,?_,H.start,H.stop⟩ <;> unfold S
    · linarith only [mul_le_mul_of_nonneg_left (hj'.trans hJN) hP₀.le,
        mul_le_mul_of_nonneg_right hn hN.le]
    exact sub_le_self _ (mul_nonneg hP₀.le hj)
  have hD : N^2-S ≤ P*J := by
    unfold S; rw [sub_sub_cancel]; exact mul_le_mul_of_nonneg_left hj' hP₀.le
  have h₁ : |N*squareValue V h l N S W t-E+h*t*(N^2-S)+2*r*(W-R)| * J ≤ K := by
    rw [hK]
    exact square_affine_error hS hl hh hh' hJ hJ' hP₀.le hM₀ hD hw
  have h₂ : N*squareValue V h l N S W t-E+h*t*(N^2-S)+2*r*(W-R) =
      N*squareValue V h l N S W t-2*r*P*U := by
    rw [he,show s=h*t/(2*r) from rfl,show N^2-S=P*j by unfold S; ring]
    field_simp
    ring
  rw [h₂] at h₁
  have h₃ := square_round_price hr₁ hr₂ hP hJ₀ hK₀ hx hx' h₁
  exact ⟨j,k,hj,hj',hw',nonneg_of_mul_nonneg_right h₃.1 hN,h₃.2⟩

end CommonGeneratorThresholds
