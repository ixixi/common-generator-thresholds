module

public import CommonGeneratorThresholds.ThreeExact

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter 
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

theorem ThreeLaw.jump_entry (h : ThreeLaw I m p q) (hs : IsPhiJump I s)
    (hn : (⌊s⌋₊:ℝ) < s) :
    ∃ x y z f : ℕ, z ≤ y ∧ y ≤ x ∧ (x:ℝ)+y+f+gain x y z = s ∧
      phiValue I s = (x:ℝ)+y+f+((p:ℝ)+q)+shifted p q x y z := by
  obtain ⟨hs,c,hc,hu⟩ := hs
  rcases h.alternative hs.le with he|⟨x,y,z,f,hy,hx,ht,hv⟩
  · exact False.elim ((hu _ (Nat.cast_nonneg _) hn).not_gt (he ▸ hc))
  refine ⟨x,y,z,f,hy,hx,ht.antisymm ?_,hv⟩
  by_contra! hlt
  have hg := gain_nonneg (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg y) (Nat.cast_nonneg z)
  have he := hu _ (by positivity) hlt
  have hl := (max_le_iff.mp (h.lower (show 0 ≤ (x:ℝ)+y+f+gain x y z by positivity)
    (hy.trans hx) hy le_rfl)).2
  exact hc.not_ge (hv.le.trans (hl.trans he))

theorem ThreeLaw.rational_jump (h : ThreeLaw I m p q) (hs : IsPhiJump I s) :
    ∃ r : ℚ, (r:ℝ) = s := by
  rcases (Nat.floor_le hs.1.le).eq_or_lt with he|he
  · exact ⟨(⌊s⌋₊:ℚ),by simpa using he⟩
  obtain ⟨x,y,z,f,_,_,ht,_⟩ := h.jump_entry hs he
  obtain ⟨r,hr⟩ := rational_gain x y z
  exact ⟨(x:ℚ)+y+f+r,by simpa [hr] using ht⟩

theorem ThreeLaw.large_exact (h : ThreeLaw I m p q) (hs : 0 ≤ s)
    (hn : 2*m ≤ ⌊s⌋₊) :
    phiValue I s = (p:ℝ)+q+bestCandidate p q hs := by
  rw [h.exact_value hs,← h.integers,h.large hn]
  have hl : candidateValue p q s (0,0,0) ≤ bestCandidate p q hs :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (show (0,0,0) ∈ candidates s from
      mem_candidates.mpr ⟨le_rfl,le_rfl,by simpa [gain]⟩))
  have hb : (⌊s⌋₊:ℝ) ≤ bestCandidate p q hs := by
    simpa [candidateValue,shifted,gain] using hl
  exact max_eq_right (by linarith)

theorem ThreeLaw.independent {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {J : κ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (J i)]
    {r : ℕ} (h : ThreeLaw I m p q) (h' : ThreeLaw J r p q)
    (hs : 0 ≤ s) (hn : 2*m ≤ ⌊s⌋₊) (hn' : 2*r ≤ ⌊s⌋₊) :
    phiValue I s = phiValue J s :=
  (h.large_exact hs hn).trans (h'.large_exact hs hn').symm

theorem three_floor {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) (n : ℕ) :
    ⌊(n:ℝ)+θ⌋₊ = n :=
  (Nat.floor_eq_iff (by positivity : 0 ≤ (n:ℝ)+θ)).mpr ⟨by linarith,by linarith⟩

theorem ThreeLaw.normalized_mono (h : ThreeLaw I m p q) {θ : ℝ}
    (hθ : 0 ≤ θ) (ht : θ < 1) {r : ℕ} (hn : 2*m ≤ n) (hr : n ≤ r) :
    phiValue I (n+θ)-n-((p:ℝ)+q) ≤ phiValue I (r+θ)-r-((p:ℝ)+q) := by
  have h0 := add_nonneg (Nat.cast_nonneg (α:=ℝ) n) hθ
  have h1 := add_nonneg (Nat.cast_nonneg (α:=ℝ) r) hθ
  rcases h.alternative h0 with he|⟨x,y,z,f,hy,hx,hb,hv⟩
  · rw [three_floor hθ ht,h.large hn] at he
    linarith only [he,h.base r,phiValue_mono I (show (r:ℝ) ≤ r+θ by linarith)]
  have hc : ((f+(r-n):ℕ):ℝ) = f+((r:ℝ)-n) := by rw [Nat.cast_add,Nat.cast_sub hr]
  have hl := (max_le_iff.mp (h.lower (f:=f+(r-n)) h1 (hy.trans hx) hy
    (by linarith only [hb,hc]))).2
  linarith only [hl,hv,hc]

end CommonGeneratorThresholds
