module

public import CommonGeneratorThresholds.Jump

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter
open scoped Classical

universe u
variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] {s : ℝ}

/-- The positive-arm, dyadic-format part of the external rank formula.
This is an explicit premise of the numerical application only. -/
def RectangularInput : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    a*b < (a+b)*c → b*c < (b+c)*a → a*c < (a+c)*b →
    Real.logb 2 (asymptoticRank
      (multiplication ℚ (fun i => dimensions a c i → Bool) (Fin b → Bool))) =
      ((a:ℝ)*b+a*c+b*c)^2 / (4*a*b*c)

theorem binary_zero (hd : ∀ i, Fintype.card (I i) = 2) (hs : 0 ≤ s) (hr : ⌊s⌋₊ = 0) :
    Phi I hs = 2 := by
  have hd' (i) : 1 < Fintype.card (I i) := by rw [hd]; decide
  have he : Phi I hs = Phi I (s := 0) le_rfl := by
    rw [phi_two _ _ hd',phi_two _ _ hd',hr,Nat.floor_zero]
  rw [he,phi_zero]
  norm_num [hd,Fintype.sum_bool]

theorem rectangular_substitution (ext : RectangularInput) (r : ℕ) (hr : 1 ≤ r) :
    omegaQ 1 r 1 = 1 + (r:ℝ) + 1 / (4*r) := by
  rw [omega_fixed,ext 1 r 1 (by decide) hr (by decide) (by omega) (by omega) (by omega)]
  have hr' : (r:ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem binary_curve (ext : RectangularInput)
    (hd : ∀ i, Fintype.card (I i) = 2) (hs : 0 ≤ s) (hr : 1 ≤ ⌊s⌋₊) :
    Phi I hs = 1 + (⌊s⌋₊ : ℝ) + 1 / (4 * ⌊s⌋₊) := by
  rw [phi_two _ _ (fun i => by rw [hd]; decide),hd,hd]
  exact rectangular_substitution ext _ hr

theorem binary_values (ext : RectangularInput) (hd : ∀ i, Fintype.card (I i) = 2) :
    Phi I (s := 1) (by norm_num) = 9/4 ∧ Phi I (s := 2) (by norm_num) = 25/8 := by
  constructor <;> rw [binary_curve ext hd _ (by norm_num)] <;> norm_num

theorem binary_saving (ext : RectangularInput) (hd : ∀ i, Fintype.card (I i) = 2) :
    ∀ᶠ n : ℕ in atTop, (wordCost.{u} I n n : ℝ) ≤ (n:ℝ)^((5:ℝ)/2) ∧
      (n:ℝ)^((5:ℝ)/2) < (n:ℝ)^3 := by
  have h := polynomial_cost_rate.{u} I (show (0:ℝ) ≤ 1 by norm_num)
    (by norm_num : (0:ℝ) < 1/4)
  rw [(binary_values ext hd).1,show (9:ℝ)/4 + 1/4 = 5/2 by norm_num] at h
  filter_upwards [h,eventually_gt_atTop 1] with n hn hn'
  refine ⟨by simpa using hn.2,?_⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn') (by norm_num)

end CommonGeneratorThresholds
