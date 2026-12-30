module

public import CommonGeneratorThresholds.TangentStep

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

theorem crossing_predecessor {f : ℕ → ℝ} {z : ℝ} (h₀ : z ≤ f 0) {J : ℕ}
    (hJ : f J < z) : ∃ j : ℕ, j+1 ≤ J ∧ z ≤ f j ∧ f (j+1) < z := by
  induction J with
  | zero => exact (hJ.not_ge h₀).elim
  | succ J ih =>
    rcases le_or_gt z (f J) with h|h
    · exact ⟨J,le_rfl,h,hJ⟩
    obtain ⟨j,hl,hu,hv⟩ := ih h
    exact ⟨j,Nat.le_succ_of_le hl,hu,hv⟩

/-- A discrete crossing, stated in the real scale N equal to the square root of
the budget. Neither positivity nor monotonicity of the objective is assumed. -/
theorem tangent_path {N t V η D b K M : ℝ}
    (hn : 1 ≤ N) (ht : 0 ≤ t) (ht' : t ≤ 1) (hV : |V| ≤ 2*N^2)
    (hη : η ∈ Set.Icc (-1:ℝ) 0) (hD : 0 ≤ D) (hb : 1 ≤ b)
    (hK : 0 ≤ K) (hK' : 48*(D*(K+1))+27 ≤ K^2)
    (hM : M = 1+b*(K+1)) (hl : 2*(D*(K+1)) ≤ N) :
    ∃ (j : ℕ) (z : ℤ), (j:ℝ) ≤ (K+1)*N ∧
      |η-b*j| ≤ M*N ∧
      0 ≤ boundaryCurve V (N^2-D*j) (η-b*j) t - z ∧
      (boundaryCurve V (N^2-D*j) (η-b*j) t - z)*N ≤
        48*D + 100*D*M^2 + 52*M*b := by
  let J := ⌈K*N⌉₊
  have hn' : 0 < N := by linarith
  have hb' : 0 < b := by linarith
  have hJ : K*N ≤ J := Nat.le_ceil _
  have hJ' : (J:ℝ) ≤ (K+1)*N := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ K*N)
    change (⌈K*N⌉₊:ℝ) ≤ _
    linarith
  let S (j : ℕ) := N^2-D*j
  let w (j : ℕ) := η-b*j
  let F (j : ℕ) := boundaryCurve V (S j) (w j) t
  have hk (j : ℕ) (hj : j ≤ J) : (j:ℝ) ≤ (K+1)*N := (Nat.cast_le.mpr hj).trans hJ'
  have hS (j : ℕ) (hj : j ≤ J) : CrossingBand N (S j) t := by
    refine ⟨hn,?_,?_,ht,ht'⟩ <;> unfold S
    · linarith only [mul_le_mul_of_nonneg_left (hk j hj) hD,mul_le_mul_of_nonneg_right hl hn'.le]
    exact sub_le_self _ (by positivity)
  have hw (j : ℕ) (hj : j ≤ J) : |w j| ≤ M*N := by
    unfold w
    rw [hM,abs_of_nonpos (sub_nonpos.mpr (hη.2.trans (by positivity)))]
    linarith only [hη.1,hn,mul_le_mul_of_nonneg_left (hk j hj) hb'.le]
  have hend : F J ≤ F 0 - 1 := by
    have h₀ : S 0 = N^2 := by simp [S]
    have h₁ : w 0 = η := by simp [w]
    have h₂ : K*N ≤ |w J| := by
      apply le_trans _ (neg_le_abs (w J))
      unfold w
      linarith only [hJ,hη.2,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) J)]
    have h₃ : S 0-S J ≤ D*(K+1)*N := by
      rw [h₀]; unfold S
      linarith only [mul_le_mul_of_nonneg_left hJ' hD]
    exact tangent_endpoint (hS J le_rfl) (hS 0 (Nat.zero_le _))
      (by rw [h₀]; exact (hS J le_rfl).upper) hV
      (by rw [h₁,abs_le]; exact ⟨hη.1,hη.2.trans zero_le_one⟩) h₂ hK h₃ hK'
  let z := ⌊F 0⌋
  have hcross : F J < z := by
    have h : F 0 < z+1 := Int.lt_floor_add_one _
    linarith only [hend,h]
  obtain ⟨j,hj,h₀,h₁⟩ := crossing_predecessor (f:=F) (Int.floor_le _) hcross
  have hj' : j ≤ J := Nat.le_of_succ_le hj
  refine ⟨j,z,hk j hj',hw j hj',sub_nonneg.mpr h₀,?_⟩
  have he : S j-S (j+1) = D := by simp [S]; ring
  have hstep : |w j-w (j+1)| ≤ b := by
    rw [show w j-w (j+1) = b by simp [w]; ring,abs_of_pos hb']
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h₁.le (F j)) hn'.le).trans
    (tangent_step (hS _ hj) (hS _ hj') (by linarith only [he,hD]) he hV
      (hw _ hj') (hw _ hj) hstep)

end CommonGeneratorThresholds
