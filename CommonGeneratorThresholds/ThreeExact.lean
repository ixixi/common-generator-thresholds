module

public import CommonGeneratorThresholds.ThreeLaw

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter 
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

/-- Enumerate a finite box before testing the actual input threshold. -/
def candidates (s : ℝ) :=
  let B := Finset.range (⌊s⌋₊+1)
  (B ×ˢ B ×ˢ B).filter (fun w => w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1 ∧
    (w.1:ℝ)+w.2.1+gain w.1 w.2.1 w.2.2 ≤ s)

theorem candidates_card (s : ℝ) : (candidates s).card ≤ (⌊s⌋₊+1)^3 := by
  unfold candidates
  apply (Finset.card_filter_le ..).trans
  simp only [Finset.card_product, Finset.card_range]
  exact le_of_eq (by ring)

theorem mem_candidates :
    (x,y,z) ∈ candidates s ↔ z ≤ y ∧ y ≤ x ∧ (x:ℝ)+y+gain x y z ≤ s := by
  simp only [candidates,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hl : x+y ≤ ⌊s⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    exact le_trans (le_add_of_nonneg_right
      (gain_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z))) h.2.2
  omega

theorem candidates_nonempty (hs : 0 ≤ s) : (candidates s).Nonempty :=
  ⟨(0,0,0),mem_candidates.mpr ⟨le_rfl,le_rfl,by simpa [gain]⟩⟩

def candidateValue (p q : ℕ) (s : ℝ) (w : ℕ × ℕ × ℕ) :=
  (⌊s-gain w.1 w.2.1 w.2.2⌋₊:ℝ) + shifted p q w.1 w.2.1 w.2.2

def bestCandidate (p q : ℕ) {s : ℝ} (hs : 0 ≤ s) :=
  ((candidates s).image (candidateValue p q s)).max' ((candidates_nonempty hs).image _)

theorem ThreeLaw.single (h : ThreeLaw I m p q) (hs : 0 ≤ s) (hw : (x,y,z) ∈ candidates s) :
    (p:ℝ)+q+candidateValue p q s (x,y,z) ≤ phiValue I s := by
  obtain ⟨hy,hx,ht⟩ := mem_candidates.mp hw
  let b := ⌊s-gain x y z⌋₊
  have hb : x+y ≤ b := Nat.le_floor (by rw [Nat.cast_add]; linarith)
  have hc : (b:ℝ) ≤ s-gain x y z := Nat.floor_le (by linarith [Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) y])
  have hd : (x:ℝ)+y+↑(b-(x+y))=b := by exact_mod_cast Nat.add_sub_of_le hb
  have hv := (max_le_iff.mp
    (h.lower (f:=b-(x+y)) hs (hy.trans hx) hy (by linarith only [hd,hc]))).2
  change (p:ℝ)+q+((b:ℝ)+shifted p q x y z) ≤ _
  linarith only [hd,hv]

theorem ThreeLaw.exact_value (h : ThreeLaw I m p q) (hs : 0 ≤ s) :
    phiValue I s = max (envelope m ((p:ℝ)+q) ⌊s⌋₊) ((p:ℝ)+q+bestCandidate p q hs) := by
  rw [← h.integers]
  apply le_antisymm
  · rcases h.alternative hs with h'|⟨x,y,z,f,hy,hx,ht,hv⟩
    · exact h'.le.trans (le_max_left _ _)
    have hn := Nat.cast_nonneg (α:=ℝ) f
    have hw : (x,y,z) ∈ candidates s := mem_candidates.mpr ⟨hy,hx,by linarith only [hn,ht]⟩
    have hf : x+y+f ≤ ⌊s-gain x y z⌋₊ := Nat.le_floor (by push_cast; linarith only [ht])
    have hf' := Nat.cast_le (α:=ℝ) |>.mpr hf
    push_cast at hf'
    have hg : candidateValue p q s (x,y,z) ≤ bestCandidate p q hs :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)
    unfold candidateValue at hg
    dsimp only at hg
    apply le_max_of_le_right
    linarith only [hf',hv,hg]
  apply max_le (phiValue_mono I (Nat.floor_le hs))
  have hw : bestCandidate p q hs ∈ (candidates s).image (candidateValue p q s) :=
    Finset.max'_mem _ _
  obtain ⟨⟨x,y,z⟩,hl,he⟩ := Finset.mem_image.mp hw
  rw [← he]
  exact h.single hs hl

theorem rational_gain (x y z : ℕ) : ∃ r : ℚ, (r:ℝ) = gain x y z := by
  refine ⟨(max (((x:ℚ)+y)*z-x*y) 0)^2 / (4*x*y*z),?_⟩
  simp [gain]

theorem rational_envelope (m R n : ℕ) : ∃ r : ℚ, (r:ℝ) = envelope m R n := by
  unfold envelope
  split
  · exact ⟨(m:ℚ)+R,by simp⟩
  split
  · exact ⟨(R:ℚ)+n,by simp⟩
  exact ⟨((m:ℚ)*R+(m+R:ℚ)*n)^2/(4*m*R*n),by simp⟩

theorem ThreeLaw.rational (h : ThreeLaw I m p q) (hs : 0 ≤ s) :
    ∃ r : ℚ, (r:ℝ) = phiValue I s := by
  rcases h.alternative hs with h'|⟨x,y,z,f,_,_,_,hv⟩
  · rw [h',h.integers,← Nat.cast_add]
    exact rational_envelope _ _ _
  obtain ⟨r,hr⟩ := rational_gain (x+p) (y+q) z
  push_cast at hr
  rw [hv,shifted,← hr]
  exact ⟨(x:ℚ)+y+f+((p:ℚ)+q)+r,by simp⟩

end CommonGeneratorThresholds
