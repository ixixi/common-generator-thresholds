module

public import CommonGeneratorThresholds.SquareExclusions

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter MeasureTheory

def squareBranch (V h N t : ℝ) := ⌊V + h*boundaryTail (N^2) t⌋ - 1

def squareOffset (V h N t : ℝ) :=
  V + h*boundaryTail (N^2) t - squareBranch V h N t

def squareFactor (V h l N t : ℝ) :=
  √((l*t)^2+squareOffset V h N t)

def squareSlope (V h l N t : ℝ) :=
  h*t / (2*squareFactor V h l N t)

variable {V h l N t s u v : ℝ}

theorem square_offset_bounds (V h N t : ℝ) :
    1 ≤ squareOffset V h N t ∧ squareOffset V h N t ≤ 2 := by
  unfold squareOffset squareBranch
  push_cast
  constructor <;> linarith [Int.floor_le (V+h*boundaryTail (N^2) t),
    Int.lt_floor_add_one (V+h*boundaryTail (N^2) t)]

theorem square_factor_bounds (V h N : ℝ) (hl : |l| ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ squareFactor V h l N t ∧ squareFactor V h l N t ≤ 2 ∧
    (squareFactor V h l N t)^2=(l*t)^2+squareOffset V h N t := by
  obtain ⟨hv,hv'⟩ := square_offset_bounds V h N t
  have ha : |l*t| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ht.1 hl).trans ht.2
  have hb : 0 ≤ (l*t)^2+squareOffset V h N t := by linarith [sq_nonneg (l*t)]
  unfold squareFactor
  refine ⟨?_,?_,Real.sq_sqrt hb⟩
  · rw [le_sqrt zero_le_one hb]; linarith [sq_nonneg (l*t)]
  rw [sqrt_le_iff]
  exact ⟨by norm_num,by nlinarith [sq_abs (l*t),abs_nonneg (l*t)]⟩

theorem square_slope_bounds (V N : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (hl : |l| ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    squareSlope V h l N t ∈ Set.Icc (0:ℝ) 1 := by
  have hr := (square_factor_bounds V h N hl ht).1
  have ht₀ := ht.1
  rw [squareSlope]
  refine ⟨by positivity,(div_le_one (by linarith)).mpr ?_⟩
  linarith [mul_le_of_le_one_right hh.le ht.2]

theorem square_tail_growth (hN : 0 < N) (ht : 0 ≤ t) (hs : t ≤ s) :
    2*N*(s-t) ≤ boundaryTail (N^2) s - boundaryTail (N^2) t := by
  have h₁ : N ≤ √(N^2+t^2) := by
    rw [le_sqrt hN.le (by positivity)]
    linarith [sq_nonneg t]
  have h₂ : √(N^2+t^2) ≤ √(N^2+s^2) := sqrt_le_sqrt (by nlinarith)
  unfold boundaryTail
  linarith only [mul_le_mul_of_nonneg_left h₂ (ht.trans hs),
    mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hs),pow_le_pow_left₀ ht hs 2]

theorem square_separation (hN : 0 < N) (hh : 0 < h) (hl : |l| ≤ 1)
    (hu : 0 < u) (hv : v ≤ 1) (hn : 8 ≤ u*h*N) (V : ℝ) :
    BranchSeparation (squareSlope V h l N) (squareBranch V h N) u v N (u*h^2/32) := by
  intro t ht s hs he hts
  have ht₀ := hu.le.trans ht.1
  have hs₀ := hu.le.trans hs.1
  obtain ⟨ha,ha',ha₂⟩ := square_factor_bounds V h N hl
    (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht₀,ht.2.trans hv⟩)
  obtain ⟨hb,hb',hb₂⟩ := square_factor_bounds V h N hl
    (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs₀,hs.2.trans hv⟩)
  let A := squareFactor V h l N t
  let B := squareFactor V h l N s
  have hd := sub_nonneg.mpr hts
  have hf : 2*h*N*(s-t) ≤ B^2-A^2 := by
    unfold A B
    rw [ha₂,hb₂,squareOffset,squareOffset,he]
    linarith only [mul_le_mul_of_nonneg_left (square_tail_growth hN ht₀ hts) hh.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ hts 2) (sq_nonneg l)]
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hB : 0 < B := zero_lt_one.trans_le hb
  have hAB : A ≤ B := by
    rw [← sq_le_sq₀ hA.le hB.le]
    linarith only [hf,mul_nonneg (by positivity : 0 ≤ 2*h*N) hd]
  have hAB' : h*N*(s-t) ≤ 2*(B-A) := by
    linarith only [hf,mul_le_mul_of_nonneg_right
      (show A+B ≤ 4 by unfold A B; linarith) (sub_nonneg.mpr hAB)]
  have hm : u*h*N*(s-t) ≤ 4*(t*B-s*A) := by
    linarith only [mul_le_mul_of_nonneg_left hAB' hu.le,
      mul_le_mul_of_nonneg_right ht.1 (sub_nonneg.mpr hAB),
      mul_le_mul_of_nonneg_right (show A ≤ 2 from ha') hd,mul_le_mul_of_nonneg_right hn hd]
  change _ ≤ h*t/(2*A)-h*s/(2*B)
  have hprod : A*B ≤ 4 := by
    linarith only [mul_le_mul (show A ≤ 2 from ha') (show B ≤ 2 from hb') hB.le (by norm_num)]
  field_simp
  linarith only [hm,mul_le_mul_of_nonneg_right hprod
    (mul_nonneg (by positivity : 0 ≤ u*h*N) hd)]

theorem square_branches (V : ℝ) (hN : 1 ≤ N) (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ F : Finset ℤ, (F.card:ℝ) ≤ 8*N ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, squareBranch V h N t ∈ F := by
  let F := Finset.Icc (⌊V⌋-1) (⌊V+6*N⌋-1)
  refine ⟨F,?_,?_⟩
  · have he : (F.card:ℤ) = (⌊V+6*N⌋-1)+1-(⌊V⌋-1) :=
      Int.card_Icc_of_le _ _ (by
        have h : ⌊V⌋ ≤ ⌊V+6*N⌋ := Int.floor_mono (by linarith)
        omega)
    have he' := congrArg (fun z : ℤ => (z:ℝ)) he
    push_cast at he'
    linarith [Int.lt_floor_add_one V,Int.floor_le (V+6*N)]
  intro t ht
  have H : CrossingBand N (N^2) t := ⟨hN,by nlinarith,le_rfl,ht.1,ht.2⟩
  have hu := mul_le_of_le_one_left H.tail.1 hh'
  rw [squareBranch,Finset.mem_Icc]
  exact ⟨sub_le_sub_right (Int.floor_mono (by linarith [mul_nonneg hh.le H.tail.1])) _,
    sub_le_sub_right (Int.floor_mono (by linarith [H.tail.2])) _⟩

end CommonGeneratorThresholds
