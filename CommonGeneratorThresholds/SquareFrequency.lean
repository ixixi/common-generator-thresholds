module

public import CommonGeneratorThresholds.SquareCandidate

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter MeasureTheory

/-- A common period for the three coefficients suffices. For every sufficiently
large budget the good set has at least half the length of the prescribed interval. -/
theorem periodic_frequency {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {P A H D : ℤ} (hP : 1 ≤ (P:ℝ)) (hA : a*P=A) (hH : a*(1-a)*P=H)
    (hD : (1-2*a)*P=D) (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ E : Set ℝ, E ⊆ Set.Icc u v ∧ (v-u)/2 ≤ volume.real E ∧
        ∀ t ∈ E, NearCandidate a (1/6) C n t := by
  let h := a*(1-a)
  let l := 1-2*a
  have hh : 0 < h := mul_pos ha (sub_pos.mpr ha')
  have hh' : h ≤ 1 := by unfold h; nlinarith
  have hl : |l| ≤ 1 := by unfold l; rw [abs_le]; constructor <;> linarith
  let L := u*h^2/32
  let δ := (v-u)*L/128
  have hL : 0 < L := by unfold L; positivity
  have hδ : 0 < δ := by unfold δ; have := sub_pos.mpr huv; positivity
  let M := 2*(P:ℝ)+33
  let K := squareError P M
  let B := K + 2*(1+1/δ)
  let C := max (P:ℝ) (max (M+3) (2*(4*P*B+K)))
  have hC : (P:ℝ) ≤ C := le_max_left _ _
  have hC' : M+3 ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC'' : 2*(4*P*B+K) ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C,by linarith,?_⟩
  have hN : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop (2*(P:ℝ))),
    hN.eventually (eventually_ge_atTop (8/(u*h))),
    square_steps_large.eventually (eventually_ge_atTop 1),
    square_steps_large.eventually (eventually_ge_atTop B)] with n hn hn' hn'' hJ hB
  let N := √(n:ℝ)
  let x₀ := ⌊a*N^2⌋
  let η := (x₀:ℝ)-a*N^2
  let V := h*N^2+l*η
  have hN₀ : 0 < N := zero_lt_one.trans_le hn
  have hsep := square_separation hN₀ hh hl hu hv.le
    (by rw [mul_comm (u*h)]; exact (div_le_iff₀ (by positivity : 0 < u*h)).mp hn'') V
  obtain ⟨F,hF,hb⟩ := square_branches V hn hh hh'
  obtain ⟨E,hE,hm,hg⟩ := frequent_rotation hN₀ hL hδ (by unfold δ; linarith) huv hsep hF
    (fun t ht => hb t ⟨hu.le.trans ht.1,ht.2.trans hv.le⟩) (squareSteps n)
  refine ⟨E,hE,hm,?_⟩
  intro t ht
  have ht' := hE ht
  exact square_to_candidate (x₀:=x₀) (η:=η) (M:=M) (K:=K) (B:=B) (N:=N) rfl hn
    ⟨hu.le.trans ht'.1,ht'.2.trans hv.le⟩ rfl rfl hl hh hh' rfl rfl hP hA hH hD hn'
    rfl rfl hδ rfl hJ hB hC hC' hC'' (hg t ht)

/-- Square products give exponent one sixth in the approximation problem. -/
theorem square_frequency {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) (h : IsSquare (p*q)) :
    FrequentCandidates (splitRatio p q) (1/6) := by
  obtain ⟨ha,ha',_⟩ := tangent_ratio (Nat.cast_pos (α:=ℝ) |>.mpr (hq.trans_le hp))
    (Nat.cast_pos.mpr hq)
  obtain ⟨P,A,H,D,hP,hA,hH,hD⟩ := square_period hq hp h
  intro u v hu huv hv
  obtain ⟨C,hC,he⟩ := periodic_frequency ha ha' hP hA hH hD u v hu huv hv
  exact ⟨C,(v-u)/2,hC,by linarith,he⟩

end CommonGeneratorThresholds
