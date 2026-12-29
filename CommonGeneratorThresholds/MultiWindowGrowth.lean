module

public import CommonGeneratorThresholds.MultiWindowExtract

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

universe u
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] {e : Bool ↪ ι}

variable {J : Type} [Fintype J] {E : J → Bool ↪ ι}
  {L : J → Type} [∀ j, Fintype (L j)] {f : ∀ j, L j → ℕ} {b : ∀ j, L j → Bool → ℕ}

abbrev Added (I : ι → Type) (h : ℕ) (E : J → Bool ↪ ι)
    (b : ∀ j, L j → Bool → ℕ) (f : ∀ j, L j → ℕ) :=
  Σ j, Outside I h (E j) × NewCell (b j) (f j) h

variable (D : ∀ j, SchurData (MatrixLeg I (E j)) (h+1) (f j) (b j))

def addedWitness (r : Added I h E b f) : WordTensor I h :=
  tagged r.2.1 (fresh (D r.1) r.2.2)

def addedRead (r : Added I h E b f) : WordTensor I h →ₗ[ℚ] ℚ :=
  (observe (D r.1) r.2.2).comp (pick r.2.1)

omit [Fintype J] in
theorem added_read (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (hE : ∀ j k : J, j ≠ k → ∃ a, ∀ t, E k t ≠ E j a)
    (r s : Added I h E b f) : addedRead D r (addedWitness D s) = if r = s then 1 else 0 := by
  rcases r with ⟨j,p,c⟩
  rcases s with ⟨k,q,d⟩
  by_cases hj : j = k
  · subst k
    change observe (D j) c (pick p (tagged q (fresh (D j) d))) = _
    rw [pick_tag p q (X := fresh (D j) d) (schur_witness (D j) d.val)]
    by_cases hp : p = q
    · subst q; simp [observe_fresh]
    simp [hp]
  have hne : (⟨j,p,c⟩ : Added I h E b f) ≠ ⟨k,q,d⟩ := fun e => hj (congrArg Sigma.fst e)
  rw [ite_eq_right hne]
  obtain ⟨a,ha⟩ := hE j k hj
  let Z := fun t => references (I (E j t)) h
  exact observe_zero (D j) HS hn (fun t => hd (E j t)) Z
    (ignore_morph Z (pick_invariant p (tagged q (fresh (D k) d))) a
      (pick_ignore p q (fresh (D k) d) a ha)) c

omit [Fintype J] in
theorem added_old (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (hl : ∀ j a, 1 < Fintype.card (I (E j a)))
    (Z : ∀ i, Reference (I i) h) (r : Added I h E b f) (X : WordTensor I h) :
    addedRead D r (project Z X) = 0 := by
  rcases r with ⟨j,p,c⟩
  exact observe_zero (D j) HS hn (fun t => hd (E j t)) (fun t => Z (E j t))
    (two_model_morph HS hn (fun t => hd (E j t)) (hl j) (pick_invariant p (project Z X))
      (pick_model p X Z)) c

theorem added_independent (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (hE : ∀ j k : J, j ≠ k → ∃ a, ∀ t, E k t ≠ E j a)
    (hl : ∀ j a, 1 < Fintype.card (I (E j a))) (Z : ∀ i, Reference (I i) h) :
    LinearIndependent ℚ (fun r => addedWitness D r - project Z (addedWitness D r)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have he := congrArg (addedRead D r) hc
  simpa [map_sum,added_read D HS hn hd hE,added_old D HS hn hd hl] using he


theorem added_count (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (h : ℕ) (E : J → Bool ↪ ι)
    (b : ∀ j, L j → Bool → ℕ) (f : ∀ j, L j → ℕ) :
    Fintype.card (Added I h E b f) =
      ∑ j, (∏ i : Other (E j), contents (h+1) (Fintype.card (I i))) *
        ∑ l, if f j l = secondDegree (h+1) then b j l false * b j l true else 0 := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.card_prod,Fintype.card_pi]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => card_contents _ _)
    (schur_count _ (fun l => f j l = secondDegree (h+1)))

include D in
theorem multi_growth (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (hE : ∀ j k : J, j ≠ k → ∃ a, ∀ t, E k t ≠ E j a)
    (hl : ∀ j a, 1 < Fintype.card (I (E j a))) {s : ℝ} (hs : 1 ≤ s)
    (hu : s < secondDegree (h+1)) :
    wordCost.{u} I (h+1) s +
      (∑ j, (∏ i : Other (E j), contents (h+1) (Fintype.card (I i))) *
        ∑ l, if f j l = secondDegree (h+1) then b j l false * b j l true else 0)
      ≤ wordCost.{u} I (h+1) (secondDegree (h+1)) := by
  let Z := fun i => references (I i) h
  rw [← added_count I h E b f]
  refine kernel_bound _ _ (hull_mono _ hu.le) (project Z) (project_rank Z)
    (project_hull Z HS hn hd hs hu) _ ?_ ?_ (added_independent D HS hn hd hE hl Z)
  · intro r
    have hi : Invariant (addedWitness D r) := tagged_invariant _ (schur_witness (D r.1) r.2.2.val)
    have hr : rank (addedWitness D r) ≤ secondDegree (h+1) :=
      (tagged_rank _ _).trans_eq (fresh_rank (D r.1) r.2.2)
    exact Submodule.sub_mem _
      (rational_word_mem hi ((asymptotic_le_rank _).trans (Nat.cast_le.mpr hr)))
      (rational_word_mem (project_invariant Z hi)
        ((asymptotic_le_rank _).trans (Nat.cast_le.mpr ((project_rank Z _).trans hr))))
  intro r
  rw [map_sub]
  have hπ (i : ι) : (localProj (Z i)).comp (localProj (Z i)) = localProj (Z i) :=
    LinearMap.ext fun v => local_fixed _ (local_range _ _)
  change induce _ _ - induce (induce _ _) _ = _
  simp only [induce_comp,hπ,sub_self]

end CommonGeneratorThresholds.Multi
