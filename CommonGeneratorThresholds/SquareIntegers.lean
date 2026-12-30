module

public import CommonGeneratorThresholds.SquareRound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

/-- A common denominator when pq is a square. -/
theorem square_period {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) (h : IsSquare (p*q)) :
    let a := splitRatio p q
    ∃ P A B D : ℤ, 1 ≤ (P:ℝ) ∧ a*P=A ∧ a*(1-a)*P=B ∧ (1-2*a)*P=D := by
  intro a
  obtain ⟨c,hc⟩ := h
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hq.trans_le hp
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq
  have hc' : √(p:ℝ)*√q=c := by
    rw [← sqrt_mul hp₀.le,← Nat.cast_mul,hc,Nat.cast_mul,sqrt_mul_self (by positivity)]
  let d := (p:ℤ)+c
  have hd : (d:ℝ) = p+(c:ℝ) := by unfold d; push_cast; rfl
  have hd' : 1 ≤ (d:ℝ) := by
    rw [hd]
    linarith [Nat.cast_nonneg (α:=ℝ) c,show (1:ℝ) ≤ p by exact_mod_cast hq.trans_le hp]
  have he : a*(d:ℝ) = p := by
    rw [hd]
    unfold a splitRatio
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith only [congrArg (fun x => √(p:ℝ)*x) hc',
      congrArg (fun x => √(q:ℝ)*x) (sq_sqrt hp₀.le)]
  refine ⟨d^2,(p:ℤ)*d,(p:ℤ)*c,d^2-2*p*d,?_⟩
  push_cast
  refine ⟨by nlinarith,?_,?_,?_⟩
  · linarith only [congrArg (fun x => x*(d:ℝ)) he]
  · rw [show a*(1-a)*(d:ℝ)^2 = a*d*((d:ℝ)-a*d) by ring,he,hd]
    ring
  linarith only [congrArg (fun x => x*(d:ℝ)) he]

def squareSteps (n : ℕ) := ⌊(n:ℝ)^((1:ℝ)/6)⌋₊

theorem square_scales {n : ℕ} (hJ : (1:ℝ) ≤ squareSteps n) :
    (squareSteps n:ℝ)^3 ≤ √n ∧
    (squareSteps n:ℝ) ≤ (n:ℝ)^((1:ℝ)/2-1/6) ∧
    (n:ℝ)^((1:ℝ)/2+1/6) ≤ 2*√n*squareSteps n := by
  let X := (n:ℝ)^((1:ℝ)/6)
  have h₁ : (squareSteps n:ℝ) ≤ X := Nat.floor_le (by positivity)
  have h₂ : X ≤ 2*squareSteps n := by
    have h : X < (squareSteps n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h₃ : X^3=√n := by
    unfold X
    rw [← Real.rpow_mul_natCast (by positivity),sqrt_eq_rpow]
    norm_num
  have h₄ : X^2=(n:ℝ)^((1:ℝ)/2-1/6) := by
    unfold X
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨(pow_le_pow_left₀ (by positivity) h₁ 3).trans_eq h₃,?_,?_⟩
  · rw [← h₄]
    exact h₁.trans (by nlinarith [hJ.trans h₁])
  have hn : (0:ℝ) < n := by
    by_contra! h
    have hn₀ : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    subst n
    norm_num [squareSteps,Real.zero_rpow] at hJ
  rw [Real.rpow_add hn,← sqrt_eq_rpow]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (n:ℝ))]

theorem square_steps_large : Tendsto (fun n : ℕ => (squareSteps n:ℝ)) atTop atTop := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/6)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/6)).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro b
  filter_upwards [hh.eventually (eventually_ge_atTop (b+1))] with n hn
  have h : (n:ℝ)^((1:ℝ)/6) < (squareSteps n:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

/-- Recover the exact offset after integer shifts of the three coordinates. -/
theorem square_integer_identity {a h l N V η t : ℝ} {P B D j k : ℤ}
    (hh : h = a*(1-a)) (hl : l = 1-2*a) (hV : V = h*N^2+l*η)
    (hB : h*P=B) (hD : l*P=D) (hS : 0 < N^2-P*j) :
    shortLimit a (N^2-P*j) (η+P*k) t -
      ((squareBranch V h N t-B*j+D*k:ℤ):ℝ) =
      squareValue V h l N (N^2-P*j) (η+P*k) t := by
  push_cast
  rw [shortLimit,← hh,← hl,squareValue,squareOffset,squareRemainder,← hB,← hD]
  have hv : V + h*boundaryTail (N^2) t - squareBranch V h N t =
      h*N^2+l*η+h*boundaryTail (N^2) t - squareBranch V h N t := by rw [hV]
  rw [hv,boundary_expand hS]
  field_simp
  ring

end CommonGeneratorThresholds
