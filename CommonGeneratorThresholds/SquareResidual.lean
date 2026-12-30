module

public import CommonGeneratorThresholds.SquareExpansion

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

variable {N S t l h V A w R r M J P : ℝ}

theorem square_vertical_error (H : CrossingBand N S t) (hl : |l| ≤ 1)
    (hw : |w| ≤ A*N) :
    |N^2*(squareRemainder l S w t-squareRemainder l (N^2) w t)| ≤
      (24*A+100*A^2)*(N^2-S) := by
  have H₀ : CrossingBand N (N^2) t := ⟨H.large,by nlinarith,le_rfl,H.start,H.stop⟩
  have hn : 0 < N := by linarith [H.large]
  have hA := nonneg_of_mul_nonneg_left ((abs_nonneg w).trans hw) hn
  have hr := boundary_factor_step H H₀ H.upper
  have hq := band_quotient_step H H₀ H.upper
  rw [squareRemainder,squareRemainder]
  rw [show N^2*(l*w*(rootBoundary S t-1)-w^2*(rootBoundary S t/S)-
       (l*w*(rootBoundary (N^2) t-1)-w^2*(rootBoundary (N^2) t/N^2))) =
      N^2*l*w*(rootBoundary S t-rootBoundary (N^2) t) -
      N^2*w^2*(rootBoundary S t/S-rootBoundary (N^2) t/N^2) by ring]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos hn]
  refine le_trans (b:=N^2*1*(A*N)*|rootBoundary S t-rootBoundary (N^2) t| +
      N^2*(A*N)^2*|rootBoundary S t/S-rootBoundary (N^2) t/N^2|) (by gcongr) ?_
  linarith only [mul_le_mul_of_nonneg_left hr hA,mul_le_mul_of_nonneg_left hq (sq_nonneg A)]

theorem square_horizontal_error (H : CrossingBand N (N^2) t) (hl : |l| ≤ 1) (V h w : ℝ) :
    let R := squareCenter V h l N t
    |N^2*(squareRemainder l (N^2) w t-squareRemainder l (N^2) R t) +
        2*N*squareFactor V h l N t*(w-R)| ≤
      40*|w-R|+13*|w-R|^2 := by
  intro R
  let d := l*t+squareFactor V h l N t
  have hn : 0 < N := by linarith [H.large]
  have hd : |d| ≤ 3 := by
    have hc := square_center_bound H hl V h
    rw [squareCenter,abs_mul,abs_of_pos hn,mul_comm (3:ℝ)] at hc
    exact (mul_le_mul_iff_right₀ hn).mp hc
  have hR : R = N*d := rfl
  have he : N^2*(squareRemainder l (N^2) w t-squareRemainder l (N^2) R t) +
        2*N*squareFactor V h l N t*(w-R) =
      l*(boundaryTail (N^2) t-2*N*t)*(w-R) -
        2*d*(N*(rootBoundary (N^2) t-1))*(w-R) -
        rootBoundary (N^2) t*(w-R)^2 := by
    rw [squareRemainder,squareRemainder,← (square_base_factor H).1,hR]
    unfold d
    field_simp
    ring
  have ht := square_base_tail H
  obtain ⟨_,h₀,h₁⟩ := square_base_factor H
  obtain ⟨h₂,h₃⟩ := H.factor
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  simp only [abs_mul,abs_pow,abs_of_nonneg h₀,abs_of_nonneg (zero_le_one.trans h₂),
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [show (40:ℝ)=1*4+2*3*6 by norm_num,add_mul (1*4)]
  gcongr

/-- A uniform bound for the error in the affine approximation. -/
def squareError (P M : ℝ) :=
  P*(P+2)+(24*(M+3)+100*(M+3)^2)*P+40*M+13*M^2

theorem square_error_scale (hJ : 1 ≤ J) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hD : 0 ≤ R) (hD' : R ≤ P*J) (hw : |w| ≤ M*J) :
    R*(R+2)+(24*(M+3)+100*(M+3)^2)*R+(40*|w|+13*|w|^2) ≤
      squareError P M * J^2 := by
  have hj : 0 ≤ J := by linarith
  have hj' : J ≤ J^2 := by nlinarith
  have h₁ : R+2 ≤ (P+2)*J := by linarith
  have h₂ : R ≤ P*J^2 := hD'.trans (by gcongr)
  have h₃ : |w| ≤ M*J^2 := hw.trans (by gcongr)
  unfold squareError
  refine le_trans (b:=P*J*((P+2)*J)+(24*(M+3)+100*(M+3)^2)*(P*J^2)+
    (40*(M*J^2)+13*(M*J)^2)) (by gcongr) (le_of_eq (by ring))

theorem square_affine_error (H : CrossingBand N S t) (hl : |l| ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1) (hJ : 1 ≤ J) (hJ' : J^3 ≤ N)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hS : N^2-S ≤ P*J)
    (hw : |w-squareCenter V h l N t| ≤ M*J) :
    let R := squareCenter V h l N t
    let E := squareValue V h l N (N^2) R t
    |N*squareValue V h l N S w t - N*E + h*t*(N^2-S) +
      2*squareFactor V h l N t*(w-R)| * J ≤ squareError P M := by
  intro R E
  have H₀ : CrossingBand N (N^2) t := ⟨H.large,by nlinarith,le_rfl,H.start,H.stop⟩
  have hn : 0 < N := by linarith [H.large]
  have hj : 0 ≤ J := by linarith
  have hj' : J ≤ N := (show J ≤ J^3 from by
    simpa using pow_le_pow_right₀ hJ (show 1 ≤ 3 by decide)).trans hJ'
  have h₀ : |w| ≤ (M+3)*N := by
    have hr : |R| ≤ 3*N := square_center_bound H₀ hl V h
    have hw' : |w-R| ≤ M*N := hw.trans (mul_le_mul_of_nonneg_left hj' hM)
    linarith only [hr,hw',abs_sub_abs_le_abs_sub w R]
  have h₁ := square_vertical_error H hl h₀
  have h₂ := square_horizontal_error H₀ hl V h w
  have h₃ : |h*((N*(boundaryTail S t-boundaryTail (N^2) t)+t*(N^2-S))*N)| ≤
      (N^2-S)*(N^2-S+2) := by
    rw [abs_mul,abs_of_pos hh,abs_mul,abs_of_pos hn]
    exact (mul_le_of_le_one_left (by positivity) hh').trans (square_tail_error H)
  let Y := N*squareValue V h l N S w t-N*E+h*t*(N^2-S)+2*squareFactor V h l N t*(w-R)
  have hy : |Y| * N ≤ squareError P M * J^2 := by
    have he : Y*N = h*((N*(boundaryTail S t-boundaryTail (N^2) t)+t*(N^2-S))*N) +
        N^2*(squareRemainder l S w t-squareRemainder l (N^2) w t) +
        (N^2*(squareRemainder l (N^2) w t-squareRemainder l (N^2) R t)+
          2*N*squareFactor V h l N t*(w-R)) := by
      unfold Y E squareValue
      ring
    rw [← abs_of_pos hn,← abs_mul,he]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₃ h₁))
      h₂).trans (square_error_scale hJ hP hM (sub_nonneg.mpr H.upper) hS hw))
  have hj₀ : 0 < J := by linarith
  apply (mul_le_mul_iff_left₀ (show 0 < J^2 by positivity)).mp
  change |Y| * J * J^2 ≤ _
  linarith only [hy,mul_le_mul_of_nonneg_left hJ' (abs_nonneg Y)]

end CommonGeneratorThresholds
