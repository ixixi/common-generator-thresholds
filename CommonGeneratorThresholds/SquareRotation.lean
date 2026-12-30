module

public import CommonGeneratorThresholds.TangentCrossing
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

/-- Exclude the short returns of a rotation. Slopes are taken in [0,1]. -/
def GoodRotation (δ : ℝ) (J : ℕ) (s : ℝ) : Prop :=
  ∀ d ∈ Finset.Icc 1 ⌊δ*(J:ℝ)⌋₊, ∀ m ∈ Finset.range (d+1),
    1/((J:ℝ)+1) < |(d:ℝ)*s-m|

variable {s δ : ℝ} {J : ℕ}

theorem rotation_denominator (hs : s ∈ Set.Icc (0:ℝ) 1) (hJ : 0 < J)
    (hgood : GoodRotation δ J s) :
    ∃ q : ℚ, δ*(J:ℝ) < q.den ∧ q.den ≤ J ∧
      |s-q| ≤ 1 / (((J:ℝ)+1)*q.den) := by
  obtain ⟨q,hq,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le s hJ
  refine ⟨q,?_,hd,hq⟩
  have hd' : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have hn : (0:ℝ) < J := by exact_mod_cast hJ
  have h₁ : |(q.den:ℝ)*s-q.num| ≤ 1/((J:ℝ)+1) := by
    rw [← div_div,le_div_iff₀ hd',← abs_of_pos hd',← abs_mul,Rat.cast_def,
      sub_mul,div_mul_cancel₀ _ hd'.ne',mul_comm s] at hq
    exact hq
  have h₂ : |(q.den:ℝ)*s-q.num| < 1 :=
    h₁.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  rw [abs_lt] at h₂
  have h₃ : (-1:ℝ) < q.num := by linarith [mul_nonneg hd'.le hs.1]
  have h₄ : (q.num:ℝ) < q.den+1 := by linarith [mul_le_of_le_one_right hd'.le hs.2]
  have h₅ : (-1:ℤ) < q.num := by exact_mod_cast h₃
  have h₆ : q.num < (q.den:ℤ)+1 := by exact_mod_cast h₄
  by_contra! hh
  have hv := hgood q.den (Finset.mem_Icc.mpr ⟨q.pos,Nat.le_floor hh⟩)
    q.num.toNat (Finset.mem_range.mpr (by omega))
  rw [show (q.num.toNat:ℝ) = q.num by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ q.num)] at hv
  exact h₁.not_gt hv

/-- Multiplication by the reduced numerator covers the grid modulo its denominator. -/
theorem rotation_grid (q : ℚ) (a : ℤ) :
    ∃ j k : ℤ, 0 ≤ j ∧ j < q.den ∧ j*q.num + k*q.den = a := by
  obtain ⟨u,v,he⟩ := q.isCoprime_num_den
  have hd : (0:ℤ) < q.den := by exact_mod_cast q.pos
  refine ⟨(a*u)%q.den,a*v+(a*u)/q.den*q.num,Int.emod_nonneg _ hd.ne',
    Int.emod_lt_of_pos _ hd,?_⟩
  linarith only [congrArg (fun x : ℤ => x*q.num) (Int.emod_add_mul_ediv (a*u) q.den),
    congrArg (fun x : ℤ => a*x) he]

theorem rotation_round (hs : s ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (hJ : 0 < J)
    (hgood : GoodRotation δ J s) (X : ℝ) :
    ∃ j k : ℤ, 0 ≤ (j:ℝ) ∧ (j:ℝ) ≤ J ∧ |X-j*s-k| * J ≤ 1+1/δ := by
  obtain ⟨q,hd,hd',hq⟩ := rotation_denominator hs hJ hgood
  have hn : (0:ℝ) < J := by exact_mod_cast hJ
  have hd₀ : (0:ℝ) < q.den := by exact_mod_cast q.pos
  let a := ⌊X*q.den⌋
  obtain ⟨j,k,hj,hj',he⟩ := rotation_grid q a
  have hj₀ : 0 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₁ : (j:ℝ) < q.den := by exact_mod_cast hj'
  refine ⟨j,k,hj₀,hj₁.le.trans (by exact_mod_cast hd'),?_⟩
  have h₁ : (j:ℝ)*q.num + k*q.den = a := by exact_mod_cast he
  have h₂ : |X-j*(q:ℝ)-k| * q.den ≤ 1 := by
    rw [← abs_of_pos hd₀,← abs_mul,Rat.cast_def,sub_mul,sub_mul,mul_assoc,
      div_mul_cancel₀ _ hd₀.ne',abs_le]
    constructor <;> linarith only [h₁,show (a:ℝ) ≤ X*q.den from Int.floor_le _,
      show X*q.den < a+1 from Int.lt_floor_add_one _]
  have h₃ : |X-j*(q:ℝ)-k| * J ≤ 1/δ := by
    rw [le_div_iff₀ hδ]
    linarith only [h₂,mul_le_mul_of_nonneg_left hd.le (abs_nonneg (X-j*(q:ℝ)-k))]
  have h₄ : |(j:ℝ)*(s-q)| * J ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hj₀]
    rw [le_div_iff₀ (by positivity : 0 < ((J:ℝ)+1)*q.den)] at hq
    linarith only [hq,mul_le_mul_of_nonneg_right hj₁.le (mul_nonneg (abs_nonneg (s-q)) hn.le),
      mul_nonneg hd₀.le (abs_nonneg (s-q))]
  rw [show X-j*s-k = (X-j*(q:ℝ)-k)-j*(s-q) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hn.le).trans ?_
  linarith only [h₃,h₄]

end CommonGeneratorThresholds
