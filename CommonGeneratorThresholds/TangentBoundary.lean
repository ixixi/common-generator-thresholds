module

public import CommonGeneratorThresholds.ThreeTarget

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

/-- All denominators in the construction lie in the upper half of the budget. -/
structure CrossingBand (N S t : ℝ) : Prop where
  large : 1 ≤ N
  lower : N^2 ≤ 2*S
  upper : S ≤ N^2
  start : 0 ≤ t
  stop : t ≤ 1

def boundaryTail (S t : ℝ) := 2*t*(√(S+t^2)+t)

variable {N S T t : ℝ}

theorem CrossingBand.pos (h : CrossingBand N S t) : 0 < S := by
  nlinarith [h.large,h.lower]

theorem CrossingBand.root (h : CrossingBand N S t) :
    N/2 ≤ √(S+t^2) ∧ √(S+t^2) ≤ 2*N := by
  have hn := h.large
  have hs := h.pos
  constructor
  · rw [le_sqrt (by linarith) (by positivity)]
    nlinarith [h.lower,sq_nonneg t]
  rw [sqrt_le_iff]
  exact ⟨by linarith,by nlinarith [h.start,h.stop,h.upper]⟩

theorem CrossingBand.tail (h : CrossingBand N S t) :
    0 ≤ boundaryTail S t ∧ boundaryTail S t ≤ 6*N := by
  have ht := h.start
  rw [boundaryTail]
  refine ⟨by positivity,?_⟩
  linarith only [h.large,h.stop,h.root.2,
    mul_le_mul_of_nonneg_right h.stop (by positivity : 0 ≤ √(S+t^2)+t)]

theorem boundary_expand (hS : 0 < S) (t : ℝ) :
    rootBoundary S t = 1 + boundaryTail S t / S := by
  have hx : 1+t^2/S=(S+t^2)/S := by field_simp
  rw [rootBoundary,hx,Real.sqrt_div (by positivity),← add_div,div_pow,
    Real.sq_sqrt hS.le,boundaryTail]
  field_simp
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ S+t^2)]

theorem CrossingBand.factor (h : CrossingBand N S t) :
    1 ≤ rootBoundary S t ∧ rootBoundary S t ≤ 13 := by
  rw [boundary_expand h.pos]
  have hn := h.large
  have hs := h.pos
  refine ⟨le_add_of_nonneg_right (div_nonneg h.tail.1 hs.le),?_⟩
  have hu : boundaryTail S t / S ≤ 12 := by
    rw [div_le_iff₀ hs]
    nlinarith [h.lower,h.tail.2]
  linarith

theorem boundary_root_step (h : CrossingBand N S t) (k : CrossingBand N T t)
    (hST : S ≤ T) : 0 ≤ √(T+t^2) - √(S+t^2) ∧
      (√(T+t^2) - √(S+t^2))*N ≤ T-S := by
  have hs := h.pos
  have ht := k.pos
  have hd := sub_nonneg.mpr (sqrt_le_sqrt (add_le_add_left hST (t^2)))
  refine ⟨hd,?_⟩
  have he := mul_le_mul_of_nonneg_left (show N ≤ √(S+t^2)+√(T+t^2) by
    linarith [h.root.1,k.root.1]) hd
  linarith only [he,Real.sq_sqrt (by positivity : 0 ≤ S+t^2),
    Real.sq_sqrt (by positivity : 0 ≤ T+t^2)]

theorem boundary_tail_step (h : CrossingBand N S t) (k : CrossingBand N T t)
    (hST : S ≤ T) : 0 ≤ boundaryTail T t - boundaryTail S t ∧
      (boundaryTail T t - boundaryTail S t)*N ≤ 2*(T-S) := by
  obtain ⟨hd,he⟩ := boundary_root_step h k hST
  rw [boundaryTail,boundaryTail]
  exact ⟨by linarith only [mul_nonneg h.start hd],
    by linarith only [he,mul_le_mul_of_nonneg_right h.stop
        (mul_nonneg hd (show 0 ≤ N by linarith [h.large]))]⟩

theorem boundary_factor_step (h : CrossingBand N S t) (k : CrossingBand N T t)
    (hST : S ≤ T) :
    |rootBoundary S t - rootBoundary T t| * N^3 ≤ 24*(T-S) := by
  obtain ⟨hd,he⟩ := boundary_tail_step h k hST
  have hn : 0 < N := by linarith [h.large]
  have hs := h.pos
  have ht := k.pos
  rw [boundary_expand hs,boundary_expand ht,add_sub_add_left_eq_sub,
    ← abs_of_nonneg (show 0 ≤ N^3 by positivity),← abs_mul,abs_le]
  have hl : (boundaryTail T t - boundaryTail S t)*N^3 ≤ 4*(T-S)*T := by
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg N),
      mul_le_mul_of_nonneg_left k.lower (sub_nonneg.mpr hST)]
  have hu : boundaryTail S t * N^3 ≤ 24*S*T := by
    have hst := mul_le_mul h.lower k.lower (sq_nonneg N) (by positivity)
    linarith only [hst,mul_le_mul_of_nonneg_right h.tail.2 (by positivity : 0 ≤ N^3)]
  constructor
  · have hf := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h.tail.1 hs hST)
      (by positivity : 0 ≤ N^3)
    have hg : (boundaryTail T t - boundaryTail S t)/T*N^3 ≤ 4*(T-S) := by
      rw [div_mul_eq_mul_div,div_le_iff₀ ht]; exact hl
    rw [sub_div] at hg
    linarith only [hf,hg,hST]
  have hf := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_nonneg.mp hd) ht.le) (by positivity : 0 ≤ N^3)
  have hg : (boundaryTail S t/S - boundaryTail S t/T)*N^3 ≤ 24*(T-S) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hST)]
  linarith only [hf,hg]

end CommonGeneratorThresholds
