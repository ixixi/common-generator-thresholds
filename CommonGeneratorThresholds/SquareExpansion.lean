module

public import CommonGeneratorThresholds.SquareSlope

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

def squareRemainder (l S w t : ℝ) :=
  l*w*(rootBoundary S t-1) - w^2*(rootBoundary S t/S)

def squareValue (V h l N S w t : ℝ) :=
  squareOffset V h N t + h*(boundaryTail S t-boundaryTail (N^2) t) +
    squareRemainder l S w t

def squareCenter (V h l N t : ℝ) := N * (l*t + squareFactor V h l N t)

variable {N S t l h V A w R r : ℝ}

theorem square_band_root (H : CrossingBand N S t) :
    |√(S+t^2)-N| * N ≤ N^2-S+1 := by
  have hn : 0 < N := by linarith [H.large]
  have hs := H.pos
  have he := Real.sq_sqrt (by positivity : 0 ≤ S+t^2)
  rcases le_total N (√(S+t^2)) with h₁|h₁
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    nlinarith only [he,H.upper,pow_le_pow_left₀ H.start H.stop 2,
      mul_nonneg (sub_nonneg.mpr h₁) (Real.sqrt_nonneg (S+t^2))]
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  nlinarith only [he,sq_nonneg t,mul_nonneg (sub_nonneg.mpr h₁) (Real.sqrt_nonneg (S+t^2))]

theorem square_tail_error (H : CrossingBand N S t) :
    |N*(boundaryTail S t-boundaryTail (N^2) t)+t*(N^2-S)| * N ≤
      (N^2-S)*(N^2-S+2) := by
  have H₀ : CrossingBand N (N^2) t := ⟨H.large,by nlinarith,le_rfl,H.start,H.stop⟩
  have hn : 0 < N := by linarith [H.large]
  have hs := H.pos
  let X := √(N^2+t^2)
  let Y := √(S+t^2)
  have hX : N ≤ X := by unfold X; rw [le_sqrt hn.le (by positivity)]; nlinarith
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hd : 0 ≤ X-Y := sub_nonneg.mpr (sqrt_le_sqrt (by linarith [H.upper]))
  have h₁ : (X-Y)*N ≤ N^2-S := (boundary_root_step H H₀ H.upper).2
  have h₂ : |X+Y-2*N| * N ≤ N^2-S+2 := by
    rw [show X+Y-2*N = (X-N)+(Y-N) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hn.le).trans ?_
    unfold X Y
    linarith only [square_band_root H₀,square_band_root H]
  have h₃ : X^2-Y^2=N^2-S := by
    unfold X Y
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  have h₄ : N*(boundaryTail S t-boundaryTail (N^2) t)+t*(N^2-S) =
      t*(X-Y)*(X+Y-2*N) := by
    rw [← h₃]; unfold boundaryTail X Y; ring
  rw [h₄,abs_mul,abs_of_nonneg (mul_nonneg H.start hd)]
  have h₅ : X-Y ≤ N^2-S := by
    linarith only [h₁,le_mul_of_one_le_right hd H.large]
  rw [mul_assoc (t*(X-Y))]
  exact mul_le_mul ((mul_le_of_le_one_left hd H.stop).trans h₅) h₂
    (by positivity) (sub_nonneg.mpr H.upper)

theorem square_base_tail (H : CrossingBand N (N^2) t) :
    |boundaryTail (N^2) t - 2*N*t| ≤ 4 := by
  have hn : 0 < N := by linarith [H.large]
  let X := √(N^2+t^2)
  have hX : N ≤ X := by unfold X; rw [le_sqrt hn.le (by positivity)]; nlinarith
  have hY : X-N ≤ 1 := by
    have h := le_mul_of_one_le_right (abs_nonneg (X-N)) H.large
    have h' : |X-N| * N ≤ 1 := by simpa only [sub_self,zero_add] using square_band_root H
    exact (le_abs_self _).trans (h.trans h')
  rw [boundaryTail,abs_le]
  change -4 ≤ 2*t*(X+t)-2*N*t ∧ 2*t*(X+t)-2*N*t ≤ 4
  constructor
  · linarith only [mul_nonneg H.start (sub_nonneg.mpr hX),sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left hY H.start,H.stop,pow_le_pow_left₀ H.start H.stop 2]

theorem square_base_factor (H : CrossingBand N (N^2) t) :
    N^2*(rootBoundary (N^2) t-1) = boundaryTail (N^2) t ∧
    0 ≤ N*(rootBoundary (N^2) t-1) ∧ N*(rootBoundary (N^2) t-1) ≤ 6 := by
  have hn : 0 < N := by linarith [H.large]
  have he : N^2*(rootBoundary (N^2) t-1) = boundaryTail (N^2) t := by
    rw [boundary_expand H.pos]; field_simp; ring
  refine ⟨he,mul_nonneg hn.le (sub_nonneg.mpr H.factor.1),?_⟩
  apply (mul_le_mul_iff_left₀ hn).mp
  linarith only [he,H.tail.2]

theorem square_center_bound (H : CrossingBand N (N^2) t) (hl : |l| ≤ 1)
    (V h : ℝ) : |squareCenter V h l N t| ≤ 3*N := by
  have hn : 0 < N := by linarith [H.large]
  obtain ⟨hr,hr',_⟩ := square_factor_bounds V h N hl ⟨H.start,H.stop⟩
  have hw : |l*t| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg H.start]
    exact (mul_le_of_le_one_left H.start hl).trans H.stop
  rw [squareCenter,abs_mul,abs_of_pos hn,mul_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hn.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (zero_le_one.trans hr)]
  linarith

theorem square_center_error (H : CrossingBand N (N^2) t) (hl : |l| ≤ 1)
    (V h : ℝ) :
    |N * squareValue V h l N (N^2) (squareCenter V h l N t) t| ≤ 66 := by
  have hn : 0 < N := by linarith [H.large]
  obtain ⟨hρ,hρ₀,hρ₁⟩ := square_base_factor H
  obtain ⟨hr,hr',hr₂⟩ := square_factor_bounds V h N hl ⟨H.start,H.stop⟩
  let d := l*t+squareFactor V h l N t
  have hd : |d| ≤ 3 := by
    have hc := square_center_bound H hl V h
    rw [squareCenter,abs_mul,abs_of_pos hn,mul_comm (3:ℝ)] at hc
    exact (mul_le_mul_iff_right₀ hn).mp hc
  have he : squareOffset V h N t + 2*l*t*d - d^2 = 0 := by
    unfold d
    linarith only [hr₂]
  have hv : N*squareValue V h l N (N^2) (squareCenter V h l N t) t =
      l*d*(boundaryTail (N^2) t-2*N*t)-d^2*(N*(rootBoundary (N^2) t-1)) := by
    change N*squareValue V h l N (N^2) (N*d) t = _
    rw [squareValue,squareRemainder,show (N*d)^2*(rootBoundary (N^2) t/N^2) =
      d^2*rootBoundary (N^2) t by field_simp]
    linarith only [congrArg (fun x => l*d*x) hρ,congrArg (fun x => N*x) he]
  rw [hv]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg hρ₀]
  have ht := square_base_tail H
  rw [show (66:ℝ)=1*3*4+3^2*6 by norm_num]
  gcongr

end CommonGeneratorThresholds
