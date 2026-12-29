module

public import CommonGeneratorThresholds.MatrixBoundaryCost

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {j : ℕ} {c ε : ℝ}

abbrev matrixArm (I : Bool → Type) [∀ i, Fintype (I i)] (i : Bool) :=
  Fintype.card (I i) - 1

theorem boundary_block_comparison (H : MatrixDimensionInput)
    (hd : ∀ i, 1 < Fintype.card (I i)) (hj : 1 ≤ j)
    (hc : (1:ℝ)/j.factorial ≤ c) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      multRank (n^(matrixArm I false)) (n^j) (n^(matrixArm I true)) ≤
        C * wordCost.{u} I n (c*(n:ℝ)^j) := by
  obtain ⟨F,hF,hS⟩ := H I
  let B := pairScale I j
  have hB : 0 < B := by
    unfold B pairScale
    have := Nat.factorial_pos j
    omega
  refine ⟨multRank ((2*B)^(matrixArm I false)) ((2*B)^j) ((2*B)^(matrixArm I true)),?_⟩
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (4*j)] with n hn hn'
  obtain ⟨L,_,x,b,⟨D⟩,W⟩ := hS n (hB.trans_le hn)
  obtain ⟨hq,hq'⟩ := width_floor hB hn
  apply (multRank_scale _ _ _ (hB.trans_le hn) hq (by positivity) hq').trans
  exact Nat.mul_le_mul_left _ (young_lower_block hF D W hd hj hn' hc)

theorem boundary_rate_lower (H : MatrixDimensionInput) (hd : ∀ i, 1 < Fintype.card (I i))
    (hj : 1 ≤ j) (hc : (1:ℝ)/j.factorial ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(omegaQ (matrixArm I false) j (matrixArm I true) - ε) ≤
        (wordCost.{u} I n (c*(n:ℝ)^j) : ℝ) := by
  obtain ⟨C,hC⟩ := boundary_block_comparison.{u} H hd hj hc
  obtain ⟨N,hN⟩ := eventual_power C hε
  filter_upwards [hC,rectangular_rate (matrixArm I false) j (matrixArm I true) hε,
    eventually_ge_atTop N,eventually_ge_atTop 1] with n h hc' hn h1
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr h1
  rw [Real.rpow_sub hp,div_le_iff₀ (by positivity),mul_comm]
  apply hc'.1.trans
  have he : (multRank (n^(matrixArm I false)) (n^j) (n^(matrixArm I true)) : ℝ) ≤
      (C:ℝ) * wordCost.{u} I n (c*(n:ℝ)^j) := by exact_mod_cast h
  exact he.trans (mul_le_mul_of_nonneg_right (hN n hn).le (by positivity))

variable [∀ i, DecidableEq (I i)]

theorem integer_matrix_rate (hd : ∀ i, 1 < Fintype.card (I i)) (j : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(omegaQ (matrixArm I false) j (matrixArm I true) - ε) ≤
        (wordCost.{u} I n ((n:ℝ)^j) : ℝ) ∧
      (wordCost.{u} I n ((n:ℝ)^j) : ℝ) ≤
        (n:ℝ)^(omegaQ (matrixArm I false) j (matrixArm I true) + ε) := by
  have hr := polynomial_cost_rate.{u} I (Nat.cast_nonneg (α := ℝ) j) hε
  rw [phi_two I _ hd,Nat.floor_natCast] at hr
  simpa only [Real.rpow_natCast] using hr

/-- The first coefficient of degree j is included. The two candidate
exponents need not be different. -/
theorem matrix_coefficient_rate (H : MatrixDimensionInput)
    (hd : ∀ i, 1 < Fintype.card (I i)) (hj : 1 ≤ j) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(omegaQ (matrixArm I false) (boundaryIndex j c) (matrixArm I true) - ε) ≤
        (wordCost.{u} I n (c*(n:ℝ)^j) : ℝ) ∧
      (wordCost.{u} I n (c*(n:ℝ)^j) : ℝ) ≤
        (n:ℝ)^(omegaQ (matrixArm I false) (boundaryIndex j c) (matrixArm I true) + ε) := by
  by_cases hl : c < (1:ℝ)/j.factorial
  · filter_upwards [below_boundary.{u} I H hj hc hl,integer_matrix_rate.{u} hd (j-1) hε]
      with n he hr
    rw [boundaryIndex,ite_eq_left hl,he.2]
    exact hr
  filter_upwards [young_cost_upper.{u} I H j hc,integer_matrix_rate.{u} hd j hε,
    boundary_rate_lower.{u} H hd hj (le_of_not_gt hl) hε] with n hu hr h
  rw [boundaryIndex,ite_eq_right hl] at hu ⊢
  exact ⟨h,(Nat.cast_le.mpr hu).trans hr.2⟩

omit [∀ i, DecidableEq (I i)] in
/-- Exact eventual membership for every common summand, before passing
to the exponent. The degree function is the same at all sizes. -/
theorem matrix_layer_profile (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (H : MatrixDimensionInput) (j : ℕ) (hc : 0 < c) :
    ∃ F, YoungDegrees F ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (L : Type) (_ : Fintype L) (x : L → ℕ → ℕ) (b : L → Bool → ℕ)
        (D : SchurData I n (F ∘ x) b), WeylData I n x b ∧
        hull (fullFamily.{u} I n) (c*(n:ℝ)^j) = Submodule.span ℚ
          (Set.range (fun a : {a : SchurCell b // layerAdmitted F n j c (x a.1)} =>
            schurWrite D (schurUnit ℚ (F ∘ x) a.val))) := by
  obtain ⟨F,hF,hS⟩ := H I
  refine ⟨F,hF,?_⟩
  filter_upwards [layer_test hF j (Fintype.card (I false)) hc,
    eventually_ge_atTop 1] with n ht hn
  obtain ⟨L,_,x,b,⟨D⟩,W⟩ := hS n hn
  refine ⟨L,inferInstance,x,b,D,W,?_⟩
  have hm (a : SchurCell b) := ht _ (W.shape a.1) ((W.support a.1 false).mp
    (a.2 false).isLt.bot_lt)
  rw [schur_hull D]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨⟨a.val,(hm _).mp a.property⟩,rfl⟩
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨a.val,(hm _).mpr a.property⟩,rfl⟩

end CommonGeneratorThresholds
