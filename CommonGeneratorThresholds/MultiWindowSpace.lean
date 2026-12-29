module

public import CommonGeneratorThresholds.MultiWindowRead

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

universe u
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [CharZero K] {Z : ∀ i, Reference (I i) h}

variable [∀ i, Nonempty (I i)] {t : ℝ}

theorem readout_shape (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    {X : (∀ i, Fin (h+1) → I i) → K} (hi : Invariant X)
    (hx : asymptoticRank X < secondDegree (h+1)) (q : Label Z) :
    ∃ c : K, readout K q X = c • simplex K h ↥(marks q) := by
  cases isEmpty_or_nonempty ↥(marks q) with
  | inr hq =>
    exact contrast_shape HS hn (locate_symmetric q hi (model_mem HS hn hd Z hi hx))
      ((locate_bound q X).trans_lt hx)
  | inl hq =>
    let x : marks q → Fin h := fun i => isEmptyElim i
    refine ⟨readout K q X x / (h+1 : K),?_⟩
    funext y
    have he : y = x := funext fun i => isEmptyElim i
    have hne : (h+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
    simp [he,simplex,div_mul_cancel₀ _ hne]

omit [∀ i, Nonempty (I i)] in
theorem readout_nonzero (hh : 3 ≤ h) {X : (∀ i, Fin (h+1) → I i) → K}
    (hx : asymptoticRank X ≤ t) {q : Label Z} {c : K}
    (hc : readout K q X = c • simplex K h ↥(marks q))
    (hne : readout K q X ≠ 0) : Admissible t q := by
  have hc' : c ≠ 0 := by rintro rfl; simp [hc] at hne
  have hr : simplex K h ↥(marks q) = c⁻¹ • readout K q X := by
    rw [hc,inv_smul_smul₀ hc']
  have hm : (marks q).card ≠ 1 := by
    intro h1
    have he : Fintype.card ↥(marks q) = 1 := by rw [Fintype.card_coe,h1]
    have hs : Subsingleton ↥(marks q) := Fintype.card_le_one_iff_subsingleton.mp he.le
    have hi : Nonempty ↥(marks q) := Fintype.card_pos_iff.mp (by omega)
    have hz : simplex K h ↥(marks q) = 0 := by
      funext x
      rw [simplex_value,ite_eq_left (fun i j => congrArg x (Subsingleton.elim _ _)),he]
      simp
    exact hne (by rw [hc,hz,smul_zero])
  refine ⟨hm,?_⟩
  have ha := (asymptotic_smul (readout K q X) c⁻¹).trans ((readout_bound _ _).trans hx)
  rwa [← hr,simplex_all _ hh,Fintype.card_coe] at ha

theorem basis_restore (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (q : Label Z) :
    basisTerm K q = ∑ y : marks q → Fin h, simplex K h ↥(marks q) y • point K q y := by
  have hx : asymptoticRank (basisTerm K q) < secondDegree (h+1) :=
    ((basis_bound (by omega) _).trans (simplex_bound _ _ _)).trans_lt (Nat.cast_lt.mpr (second_degree_gt hn))
  refine (restore (model_mem HS hn hd Z (basis_invariant _ _) hx)).trans ?_
  rw [Finset.sum_eq_single q]
  · simp [readout_basis]
  · intro r _ hr; simp [readout_basis,Ne.symm hr]
  simp

theorem window_contains (Z : ∀ i, Reference (I i) h) (HS : MatrixSpectrumInput)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (hu : t < secondDegree (h+1)) {X : (∀ i, Fin (h+1) → I i) → K}
    (hi : Invariant X) (hx : asymptoticRank X ≤ t) :
    X ∈ window K Z t := by
  have hm := model_mem HS hn hd Z hi (hx.trans_lt hu)
  rw [restore hm]
  apply Submodule.sum_mem
  intro q _
  by_cases he : readout K q X = 0
  · simp [he]
  obtain ⟨c,hc⟩ := readout_shape HS hn hd hi (hx.trans_lt hu) q
  have hq := readout_nonzero (by omega) hx hc he
  have hb : basisTerm K q ∈ window K Z t := Submodule.subset_span ⟨⟨q,hq⟩,rfl⟩
  have hs := Submodule.smul_mem (window K Z t) c hb
  rw [basis_restore HS hn hd q,Finset.smul_sum] at hs
  simpa only [hc,Pi.smul_apply,smul_eq_mul,smul_smul] using hs


theorem window_span (Z : ∀ i, Reference (I i) h) (K : Type*) [Field K] [CharZero K]
    (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (_ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    Submodule.span K {X : (∀ i, Fin (h+1) → I i) → K | Invariant X ∧ asymptoticRank X ≤ t} =
      window K Z t := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx =>
    window_contains Z HS hn hd hu hx.1 hx.2) (Submodule.span_le.mpr ?_)
  rintro _ ⟨q,rfl⟩
  exact Submodule.subset_span ⟨basis_invariant _ _,(basis_rank K (by omega) q.val).le.trans q.property.2⟩

theorem window_hull (Z : ∀ i, Reference (I i) h) (HS : MatrixSpectrumInput)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (_ht : 1 ≤ t) (hu : t < secondDegree (h+1)) :
    hull (fullFamily.{u} I (h+1)) t = window ℚ Z t := by
  refine le_antisymm ((least_hull _ _ _).mp ?_) (Submodule.span_le.mpr ?_)
  · intro K _ _ X hi hx
    have he := window_contains Z HS hn hd hu hi hx
    refine (Submodule.span_le.mpr ?_ : window K Z t ≤ _) he
    rintro _ ⟨q,rfl⟩
    exact Submodule.subset_span ⟨basisTerm ℚ q.val,Submodule.subset_span ⟨q,rfl⟩,cast_basis K q.val⟩
  rintro _ ⟨q,rfl⟩
  exact rational_word_mem (basis_invariant _ _) ((basis_rank ℚ (by omega) q.val).le.trans q.property.2)

end CommonGeneratorThresholds.Multi
