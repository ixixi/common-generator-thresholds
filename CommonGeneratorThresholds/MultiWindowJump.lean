module

public import CommonGeneratorThresholds.MultiWindowTwo

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

universe u
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] (e : Bool ↪ ι)

def pairLift (I : ι → Type) (e : Bool ↪ ι)
    (X : (∀ b, I (e b)) → K) (y : ∀ i, I i) := X (fun b => y (e b))

omit [∀ i, Nonempty (I i)] [∀ i, DecidableEq (I i)] in
theorem pair_rank (I : ι → Type) [∀ i, Fintype (I i)] (e : Bool ↪ ι)
    (X : (∀ b, I (e b)) → K) : rank (pairLift I e X) ≤ rank X := by
  obtain ⟨a,u,hu⟩ := rank_spec X
  let v := fun j i (y : I i) => ∏ b, if he : e b = i then u j b (cast (congrArg I he.symm) y) else 1
  refine rank_le ⟨a,v,fun y => ?_⟩
  rw [pairLift,hu]
  refine Finset.sum_congr rfl fun j _ => congrArg (a j * ·) ?_
  unfold v
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.prod_eq_single (e b)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  simp

theorem pair_outside (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (hl : ∀ b, 1 < Fintype.card (I (e b)))
    (Z : ∀ i, Reference (I i) h) :
    ∃ Y : (∀ i, Fin (h+1) → I i) → ℚ, Invariant Y ∧ rank Y ≤ secondDegree (h+1) ∧
      project Z Y ≠ Y := by
  let R := fun b => Z (e b)
  have hu : min (Fintype.card (I (e false))) (Fintype.card (I (e true))) + 2 ≤ h+1 :=
    (Nat.add_le_add_right (min_le_left _ _) _).trans (hd _)
  obtain ⟨X,hi,hx,hout⟩ := sharp_witness (I := fun b => I (e b)) R HS hn hl hu
  let Y := pairLift (fun i => Fin (h+1) → I i) e X
  refine ⟨Y,fun σ y => hi σ (fun b => y (e b)),(pair_rank _ _ _).trans_eq hx,?_⟩
  intro hf
  apply hout
  apply two_model_morph HS hn (fun b => hd (e b)) hl hi
  intro b x
  let z : ∀ i, Fin (h+1) → I i := fun _ _ => Classical.arbitrary _
  let y := Function.update (Function.update z (e false) (x false)) (e true) (x true)
  have hy (j) : y (e j) = x j := by
    cases j <;> simp [y,e.injective.ne Bool.false_ne_true]
  have hr : row X b x = row Y (e b) y := by
    funext t
    apply congrArg X
    funext j
    by_cases hj : j = b
    · subst j; simp
    simp [hj,e.injective.ne hj,hy]
  rw [hr,← hf]
  exact project_rows Z _ _ _

theorem multi_jump (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (hl : ∀ b, 1 < Fintype.card (I (e b)))
    {s : ℝ} (hs : 1 ≤ s) (hu : s < secondDegree (h+1)) :
    wordCost.{u} I (h+1) s < wordCost.{u} I (h+1) (secondDegree (h+1)) := by
  let Z := fun i => references (I i) h
  obtain ⟨Y,hi,hr,ho⟩ := pair_outside e HS hn hd hl Z
  have hy : Y ∈ hull (fullFamily.{u} I (h+1)) (secondDegree (h+1)) :=
    rational_word_mem hi ((asymptotic_le_rank _).trans (Nat.cast_le.mpr hr))
  have hv : project Z Y ∈ hull (fullFamily.{u} I (h+1)) (secondDegree (h+1)) :=
    rational_word_mem (project_invariant Z hi)
      ((asymptotic_le_rank _).trans (Nat.cast_le.mpr ((project_rank Z _).trans hr)))
  have he : project Z (project Z Y) = project Z Y := by
    have hπ (i : ι) : (localProj (Z i)).comp (localProj (Z i)) = localProj (Z i) :=
      LinearMap.ext fun v => local_fixed _ (local_range _ _)
    change induce (induce _ _) _ = induce _ _
    simp only [induce_comp,hπ]
  refine kernel_jump _ _ (hull_mono _ hu.le) (project Z) (project_rank Z)
    (project_hull Z HS hn hd hs hu) (Submodule.sub_mem _ hv hy) ?_ (sub_ne_zero.mpr ho)
  rw [map_sub,he,sub_self]

theorem degree_le (hh : 3 ≤ h) (l : ℕ) : degree h l ≤ ↑(h+1 : ℕ) := by
  have hb := (beta_bounds hh).2
  unfold degree
  split_ifs <;> first | exact hb | exact le_rfl | exact_mod_cast (by omega)

omit [DecidableEq ι] [∀ i, Nonempty (I i)] in
theorem same_window (K : Type*) [Field K] (Z : ∀ i, Reference (I i) h)
    (hh : 3 ≤ h) {s t : ℝ} (hs : ↑(h+1 : ℕ) ≤ s) (ht : ↑(h+1 : ℕ) ≤ t) :
    window K Z s = window K Z t := by
  have he : Admissible (Z := Z) s = Admissible (Z := Z) t := by
    funext q
    simp only [Admissible, (degree_le hh _).trans hs,(degree_le hh _).trans ht]
  unfold window
  rw [he]

theorem multi_plateau (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) {t : ℝ} (ht : ↑(h+1 : ℕ) ≤ t)
    (hu : t < secondDegree (h+1)) :
    hull (fullFamily.{u} I (h+1)) t = hull (fullFamily.{u} I (h+1)) (h+1 : ℕ) ∧
      wordCost.{u} I (h+1) t = wordCost.{u} I (h+1) (h+1 : ℕ) := by
  let Z := fun i => references (I i) h
  have h1 : (1 : ℝ) ≤ ↑(h+1 : ℕ) := by exact_mod_cast (show 1 ≤ h+1 by omega)
  have he : hull (fullFamily.{u} I (h+1)) t = hull (fullFamily.{u} I (h+1)) (h+1 : ℕ) := by
    rw [window_hull Z HS hn hd (h1.trans ht) hu,
      window_hull Z HS hn hd h1 (ht.trans_lt hu)]
    exact same_window _ _ (by omega) ht le_rfl
  exact ⟨he,congrArg commonCost he⟩

end CommonGeneratorThresholds.Multi
