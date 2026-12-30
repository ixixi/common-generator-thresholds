module

public import CommonGeneratorThresholds.SquareRotation
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter MeasureTheory
open scoped Classical

variable {N L u v δ : ℝ} {J d : ℕ} {g : ℝ → ℝ} {b : ℝ → ℤ} {F : Finset ℤ}

/-- A lower bound for the decrease on each branch. No regularity of the
partition is required. -/
def BranchSeparation (g : ℝ → ℝ) (b : ℝ → ℤ) (u v N L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc u v, ∀ s ∈ Set.Icc u v, b t = b s → t ≤ s →
    L*N*(s-t) ≤ g t-g s

def rotationCell (g : ℝ → ℝ) (b : ℝ → ℤ) (u v : ℝ) (J d m : ℕ) (i : ℤ) : Set ℝ :=
  {t | t ∈ Set.Icc u v ∧ b t=i ∧ |(d:ℝ)*g t-m| ≤ 1/((J:ℝ)+1)}

theorem rotation_cell_size (hN : 0 < N) (hL : 0 < L) (hd : 0 < d)
    (hg : BranchSeparation g b u v N L) (J m : ℕ) (i : ℤ) :
    volume.real (rotationCell g b u v J d m i) ≤ 4/(((J:ℝ)+1)*d*L*N) := by
  let E := rotationCell g b u v J d m i
  let R := 2/(((J:ℝ)+1)*d*L*N)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr : 0 ≤ R := by unfold R; positivity
  have hstep (t s) (ht : t ∈ E) (hs : s ∈ E) (hle : t ≤ s) : s-t ≤ R := by
    have h := hg t ht.1 s hs.1 (ht.2.1.trans hs.2.1.symm) hle
    have h₁ := (abs_le.mp ht.2.2).2
    have h₂ := (abs_le.mp hs.2.2).1
    have hu : (d:ℝ)*(L*N*(s-t)) ≤ 2/((J:ℝ)+1) := by
      rw [show 2/((J:ℝ)+1)=1/((J:ℝ)+1)+1/((J:ℝ)+1) by ring]
      linarith only [mul_le_mul_of_nonneg_left h hd'.le,h₁,h₂]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < J+1)] at hu
    unfold R; rw [le_div_iff₀ (by positivity)]
    linarith only [hu]
  rcases E.eq_empty_or_nonempty with h|⟨x,hx⟩
  · change volume.real E ≤ _
    rw [h,measureReal_empty]; positivity
  have he : E ⊆ Set.Icc (x-R) (x+R) := by
    intro y hy
    rcases le_total x y with h|h
    · exact ⟨by linarith,by linarith [hstep x y hx hy h]⟩
    exact ⟨by linarith [hstep y x hy hx h],by linarith⟩
  refine (measureReal_mono he isCompact_Icc.measure_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  unfold R; exact le_of_eq (by ring)

theorem rotation_exclusion_size (hN : 0 < N) (hL : 0 < L) (hd : 0 < d)
    (hg : BranchSeparation g b u v N L) (hF : (F.card:ℝ) ≤ 8*N) (J : ℕ) :
    volume.real (⋃ m ∈ Finset.range (d+1), ⋃ i ∈ F, rotationCell g b u v J d m i)
      ≤ 64/(((J:ℝ)+1)*L) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun m _ =>
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun i _ =>
      rotation_cell_size hN hL hd hg J m i)))).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (2*(d:ℝ)) * (8*N * (4/(((J:ℝ)+1)*d*L*N))) := by gcongr; linarith
    _ = _ := by field_simp; ring

/-- On a fixed positive fraction of the interval, all short returns are absent. -/
theorem frequent_rotation (hN : 0 < N) (hL : 0 < L)
    (hδ : 0 < δ) (hδ' : 128*δ ≤ (v-u)*L) (huv : u < v)
    (hg : BranchSeparation g b u v N L) (hF : (F.card:ℝ) ≤ 8*N)
    (hb : ∀ t ∈ Set.Icc u v, b t ∈ F) (J : ℕ) :
    ∃ E : Set ℝ, E ⊆ Set.Icc u v ∧ (v-u)/2 ≤ volume.real E ∧
      ∀ t ∈ E, GoodRotation δ J (g t) := by
  let D := Finset.Icc 1 ⌊δ*(J:ℝ)⌋₊
  let B := ⋃ d ∈ D, ⋃ m ∈ Finset.range (d+1), ⋃ i ∈ F, rotationCell g b u v J d m i
  have hB : B ⊆ Set.Icc u v := by
    intro t ht
    obtain ⟨d,_,ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨m,_,ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨i,_,ht⟩ := Set.mem_iUnion₂.mp ht
    exact ht.1
  have hsmall : volume.real B ≤ (v-u)/2 := by
    unfold B
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun d hd => rotation_exclusion_size hN hL (Finset.mem_Icc.mp hd).1 hg hF J)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have hD : (D.card:ℝ) ≤ δ*((J:ℝ)+1) := by
      simp [D,Nat.card_Icc]
      linarith [Nat.floor_le (show 0 ≤ δ*(J:ℝ) by positivity)]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hD,mul_le_mul_of_nonneg_right hδ' (by positivity : (0:ℝ) ≤ J+1)]
  refine ⟨Set.Icc u v \ B,Set.sdiff_subset,?_,?_⟩
  · have hu := measureReal_union_le (μ:=volume) (Set.Icc u v \ B) B
    rw [Set.sdiff_union_of_subset hB,Real.volume_real_Icc_of_le huv.le] at hu
    linarith
  intro t ht d hd m hm
  exact lt_of_not_ge fun h => ht.2 (Set.mem_iUnion₂.mpr ⟨d,hd,
    Set.mem_iUnion₂.mpr ⟨m,hm,Set.mem_iUnion₂.mpr ⟨b t,hb t ht.1,ht.1,rfl,h⟩⟩⟩)

end CommonGeneratorThresholds
