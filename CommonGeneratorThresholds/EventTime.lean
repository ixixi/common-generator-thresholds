module

public import CommonGeneratorThresholds.RootScale

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

variable {θ : ℝ}

/-- One threshold per triple in an open unit interval. -/
theorem event_open (x y z n : ℕ) (hS : x+y+⌊gain x y z⌋₊ ≤ n)
    (ht : θ < 1) (p q : ℕ) (h : gain x y z-⌊gain x y z⌋₊ ≤ θ) :
    (x:ℝ)+y+gain x y z ≤ n+θ ∧
      candidateValue p q (n+θ) (x,y,z)-n = shifted p q x y z-⌊gain x y z⌋₊ := by
  let a := ⌊gain x y z⌋₊
  have hle : a ≤ n := by unfold a; omega
  have hle' : (x:ℝ)+y+a ≤ n := by exact_mod_cast hS
  have he : ((n-a:ℕ):ℝ) = n-(a:ℝ) := Nat.cast_sub hle
  have ha : (a:ℝ) ≤ gain x y z := Nat.floor_le (gain_nonneg (by positivity) (by positivity) (by positivity))
  change gain x y z-(a:ℝ) ≤ θ at h
  have hf : ⌊(n:ℝ)+θ-gain x y z⌋₊ = n-a :=
    (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) (n-a)])).mpr ⟨by linarith,by linarith⟩
  refine ⟨by linarith,?_⟩
  change (⌊(n:ℝ)+θ-gain x y z⌋₊:ℝ)+shifted p q x y z-n = shifted p q x y z - (a:ℝ)
  rw [hf,he]
  ring


theorem event_before (x y z n p q : ℕ) (hθ : 0 ≤ θ)
    (he : (x,y,z) ∈ candidates (n+θ)) (h : θ < gain x y z-⌊gain x y z⌋₊) :
    candidateValue p q (n+θ) (x,y,z)-n = shifted p q x y z-⌊gain x y z⌋₊-1 ∧
      shifted p q x y z-⌊gain x y z⌋₊-1 < 0 := by
  obtain ⟨hy,hx,hS⟩ := mem_candidates.mp he
  have hb := gain_shift_mono (z:=(z:ℝ)) (by positivity)
    (Nat.cast_le.mpr (hy.trans hx)) (Nat.cast_le.mpr hy) (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  let a := ⌊gain x y z⌋₊
  have h0 : 0 ≤ (n:ℝ)+θ-gain x y z := by linarith [Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) y]
  have ha : gain x y z < (a:ℝ)+1 := Nat.lt_floor_add_one _
  change θ < gain x y z-(a:ℝ) at h
  have hl : a+1 ≤ n := Nat.succ_le_of_lt (Nat.cast_lt (α:=ℝ) |>.mp (by linarith))
  have hc : ((n-(a+1):ℕ):ℝ) = n-((a:ℝ)+1) := by rw [Nat.cast_sub hl,Nat.cast_add_one]
  have hf : ⌊(n:ℝ)+θ-gain x y z⌋₊ = n-(a+1) :=
    (Nat.floor_eq_iff h0).mpr ⟨by linarith,by linarith⟩
  constructor
  · unfold candidateValue
    dsimp only
    rw [hf,hc]
    unfold a
    ring
  · unfold shifted
    unfold a at ha
    linarith only [hb,ha]


theorem event_budget (ht : θ < 1) (he : (x,y,z) ∈ candidates (n+θ)) :
    x+y+⌊gain x y z⌋₊ ≤ n := by
  have ha := Nat.floor_le (gain_nonneg (Nat.cast_nonneg (α:=ℝ) x)
    (Nat.cast_nonneg y) (Nat.cast_nonneg z))
  apply Nat.le_of_lt_succ
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  linarith only [ha,ht,(mem_candidates.mp he).2.2]

theorem phase_real (Z : SpectralInput) (h : ThreeMass I m p q) (hs : 0 ≤ s) :
    phiValue I s = max (envelope m ((p:ℝ)+q) ⌊s⌋₊) ((p:ℝ)+q+bestCandidate p q hs) ∧
      (∃ r : ℚ, (r:ℝ) = phiValue I s) ∧
      (IsPhiJump I s → ∃ r : ℚ, (r:ℝ) = s) :=
  ⟨(three_law Z h).exact_value hs,(three_law Z h).rational hs,(three_law Z h).rational_jump⟩

end CommonGeneratorThresholds
