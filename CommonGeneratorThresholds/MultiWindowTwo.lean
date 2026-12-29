module

public import CommonGeneratorThresholds.MultiWindowKernel

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

/-- With only two positions on the leg side, no estimate on the tensor
rank is needed for the two-coordinate implication. -/
theorem disjoint_two {Y : (ι → Fin (h+1)) → K} (hi : symmetricPosition Y)
    (hn : Fintype.card ι ≤ 2) : disjointRule Y := by
  intro i j hij a b c d hac had hbc hbd y
  have hcase (k : ι) : k = i ∨ k = j := by
    by_contra! hk
    have ht := Finset.card_le_univ ({i,j,k} : Finset ι)
    simp [hij,Ne.symm hk.1,Ne.symm hk.2] at ht
    omega
  have he (w : Fin (h+1)) (ha : a ≠ w) (hb : b ≠ w) :
      Y (Function.update (Function.update y j w) i a) =
      Y (Function.update (Function.update y j w) i b) := by
    rw [← hi (swap a b) (Function.update (Function.update y j w) i a)]
    apply congrArg Y
    funext k
    rcases hcase k with rfl|rfl
    · simp
    simp [hij.symm,swap_apply_of_ne_of_ne ha.symm hb.symm]
  rw [he c hac hbc,he d had hbd,sub_self,sub_self]

variable {P : Bool → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)] {Z : ∀ i, Reference (P i) h}

omit [∀ i, Nonempty (P i)] in
theorem two_model_shape (hh : 3 ≤ h) {X : (∀ i, Fin (h+1) → P i) → ℚ}
    (hi : Invariant X) (hx : X ∈ model ℚ Z) (q : Label Z) :
    ∃ c : ℚ, readout ℚ q X = c • simplex ℚ h ↥(marks q) := by
  cases isEmpty_or_nonempty ↥(marks q) with
  | inr hq =>
    have hs := locate_symmetric q hi hx
    have hc : Fintype.card ↥(marks q) ≤ 2 := by
      rw [Fintype.card_coe]
      exact (Finset.card_le_univ _).trans_eq Fintype.card_bool
    exact simplex_normal hh (pair_rule (disjoint_two hs hc)) (flip_rule hs)
  | inl hq =>
    let x : marks q → Fin h := fun i => isEmptyElim i
    refine ⟨readout ℚ q X x / (h+1 : ℚ),?_⟩
    funext y
    have he : y = x := funext fun i => isEmptyElim i
    have hne : (h+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
    simp [he,simplex,div_mul_cancel₀ _ hne]

theorem two_model_morph (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (P i) + 2 ≤ h+1) (hl : ∀ i, 1 < Fintype.card (P i))
    {X : (∀ i, Fin (h+1) → P i) → ℚ} (hi : Invariant X)
    (hx : ∀ i x, row X i x ∈ LinearMap.range (coordMap ℚ true (Z i))) :
    X ∈ LinearMap.range (morph ℚ Z) := by
  have hm : X ∈ model ℚ Z := by
    let C := induce X (fun i => dual ℚ (Z i))
    have he : X = ∑ p, C p • (fun x => ∏ i, coordMap ℚ true (Z i) (Pi.single (p i) 1) (x i)) := by
      refine (dual_restore Z hx).symm.trans ?_
      funext x
      simp only [induce,localMap,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,C]
      congr!
    rw [he]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (coordinate_point (by omega) _)
  rw [restore hm]
  apply Submodule.sum_mem
  intro q _
  obtain ⟨c,hc⟩ := two_model_shape (by omega) hi hm q
  have hq : asymptoticRank (basisTerm ℚ q) < secondDegree (h+1) := by
    rw [basis_rank _ (by omega)]
    have h2 : (marks q).card ≤ 2 := (Finset.card_le_univ _).trans_eq Fintype.card_bool
    have h3 := second_degree_gt hn
    interval_cases (marks q).card <;> norm_num [degree] <;> omega
  have hu : min (Fintype.card (P false)) (Fintype.card (P true)) + 2 ≤ h+1 :=
    (Nat.add_le_add_right (min_le_left _ _) _).trans (hd false)
  have hb : basisTerm ℚ q ∈ LinearMap.range (morph ℚ Z) :=
    sharp_normal Z HS hn hl hu (basis_invariant _ _) hq
  have hs := Submodule.smul_mem (LinearMap.range (morph ℚ Z)) c hb
  rw [basis_restore HS hn hd q,Finset.smul_sum] at hs
  simpa only [hc,Pi.smul_apply,smul_eq_mul,smul_smul] using hs

end CommonGeneratorThresholds.Multi
