module

public import CommonGeneratorThresholds.MultiWindowTag

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

universe u
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] {e : Bool ↪ ι}
variable {P : Bool → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  {L : Type} [Fintype L] {f : L → ℕ} {b : L → Bool → ℕ}

theorem ignore_morph (Z : ∀ i, Reference (P i) h) {X : (∀ i, Fin (h+1) → P i) → ℚ}
    (hi : Invariant X) (k : Bool)
    (hk : ∀ x v w, profile v = profile w →
      X (Function.update x k v) = X (Function.update x k w)) :
    X ∈ LinearMap.range (morph ℚ Z) := by
  have he (x y : ∀ i, Fin (h+1) → P i) (hp : ∀ i, profile (x i) = profile (y i)) :
      X x = X y := by
    obtain ⟨σ,hσ⟩ := perm_of_profile (hp (!k))
    let u := fun i => y i ∘ σ
    have h : Function.update u k (x k) = x := by
      funext i
      by_cases h : i = k
      · subst i; rw [Function.update_self]
      have hh : i = !k := by cases k <;> cases i <;> simp_all
      rw [Function.update_of_ne h,hh]
      exact hσ
    have hh := hk u (x k) (u k) (by simp [u,profile_perm,hp])
    rw [h,Function.update_eq_self] at hh
    exact hh.trans (hi σ y)
  have hx : X = ∑ p : ∀ i, Blocks P h i,
      X (fun i => rep (p i)) • constantUnit ℚ p := by
    funext x
    simp [Finset.sum_apply,constantUnit]
    exact he _ _ (by simp [profile_rep])
  rw [hx]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ⟨_,morph_left Z ℚ p⟩

abbrev NewCell (b : L → Bool → ℕ) (f : L → ℕ) (h : ℕ) :=
  {c : SchurCell b // f c.1 = secondDegree (h+1)}

variable (D : SchurData P (h+1) f b)

def observe (c : NewCell b f h) : ((∀ i, Fin (h+1) → P i) → ℚ) →ₗ[ℚ] ℚ :=
  (LinearMap.proj (schurPlace (f := f) c.val (fun _ => ⟨0,D.positive _⟩))).comp
    (applyLinear (fun i => (D.coord i).toLinearMap))

def fresh (c : NewCell b f h) := schurWrite D (schurUnit ℚ f c.val)

omit [∀ i, DecidableEq (P i)] in
theorem observe_fresh (c r : NewCell b f h) :
    observe D c (fresh D r) = if c = r then 1 else 0 := by
  change schurRead D (schurWrite D (schurUnit ℚ f r.val)) _ = _
  have he : schurRead D (schurWrite D (schurUnit ℚ f r.val)) = schurUnit ℚ f r.val :=
    schur_expand (fun i => (D.coord i).symm) _
  rw [he,schur_evaluate]
  simp [equalityMatrix,Subtype.val_inj]

omit [∀ i, DecidableEq (P i)] in
theorem fresh_rank (c : NewCell b f h) :
    rank (fresh D c) = secondDegree (h+1) := by
  exact ((embedding _ (fun i => (D.coord i).symm.toLinearMap)
    (fun i => (D.coord i).symm.injective)).1.trans (schur_unit_rank ℚ f c.val)).trans c.property

theorem observe_zero [∀ i, Nonempty (P i)] (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (P i) + 2 ≤ h+1) (Z : ∀ i, Reference (P i) h)
    {X : (∀ i, Fin (h+1) → P i) → ℚ} (hx : X ∈ LinearMap.range (morph ℚ Z))
    (c : NewCell b f h) : observe D c X = 0 := by
  have hu : min (Fintype.card (P false)) (Fintype.card (P true)) + 2 ≤ h+1 :=
    (Nat.add_le_add_right (min_le_left _ _) _).trans (hd false)
  have hh : (h : ℝ) < secondDegree (h+1) :=
    Nat.cast_lt.mpr (lt_trans (Nat.lt_succ_self _) (second_degree_gt hn))
  have he : hull (fullFamily.{0} P (h+1)) h = LinearMap.range (morph ℚ Z) :=
    (sharp_hull Z HS hn hu (by exact_mod_cast (show 1 ≤ h by omega)) hh).trans (morph_span Z le_rfl)
  rw [← he,schur_hull D] at hx
  induction hx using Submodule.span_induction with
  | mem X h =>
    obtain ⟨r,rfl⟩ := h
    have hz : c.val ≠ r.val := by
      intro e
      have hp := r.property
      rw [← e,c.property] at hp
      exact hh.not_ge hp
    change schurRead D (schurWrite D (schurUnit ℚ f r.val)) _ = _
    have he : schurRead D (schurWrite D (schurUnit ℚ f r.val)) = schurUnit ℚ f r.val :=
      schur_expand (fun i => (D.coord i).symm) _
    rw [he,schur_evaluate,ite_eq_right hz]
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add,h1,h2,add_zero]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]

end CommonGeneratorThresholds.Multi
