module

public import CommonGeneratorThresholds.Application

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical
universe u

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {K : Type*} [Field K]
    {I R : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (R i)]

theorem slice_embedding (L : ∀ i, (I i → K) →ₗ[K] (R i → K))
    (hi : ∀ i, Function.Injective (L i)) (X : J → (∀ i, I i) → K) :
    rank (sliceFamily (fun j => induce (X j) L)) = rank (sliceFamily X) := by
  choose M hM using fun i => (L i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hi i))
  apply le_antisymm
  · exact slice_transport _ _ id (fun i y x => L i (Pi.single x 1) y) (fun _ => rfl)
  refine slice_transport _ _ id (fun i y x => M i (Pi.single x 1) y) (fun j => ?_)
  change X j = induce (induce (X j) L) M
  simp only [induce_comp,hM,induce_id]

theorem cost_embedding (L : ∀ i, (I i → K) →ₗ[K] (R i → K))
    (hi : ∀ i, Function.Injective (L i)) (X : J → (∀ i, I i) → K) :
    commonCost (Submodule.span K (Set.range (fun j => induce (X j) L))) =
      commonCost (Submodule.span K (Set.range X)) := by
  rw [commonCost_eq_rank,commonCost_eq_rank,slice_embedding L hi]

def coversBy (S : Submodule ℚ ((∀ i, I i) → ℚ)) (A : Family.{u} I) (t : ℝ) :=
  ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, I i) → K), X ∈ A K →
    asymptoticRank X ≤ t → X ∈ Submodule.span K ((fun y => algebraMap ℚ K ∘ y) '' (S : Set _))

theorem least_hull (A : Family.{u} I) (t : ℝ) (S : Submodule ℚ ((∀ i, I i) → ℚ)) :
    coversBy S A t ↔ hull A t ≤ S := by
  let B := Module.finBasis ℚ S
  let f := fun j => (B j).val
  let T := Finset.univ.image f
  have ht : Submodule.span ℚ (T : Set _) = S := by
    have he : (T : Set _) = S.subtype '' Set.range B := by
      rw [← Set.range_comp]
      simp [T,f,Function.comp_def]
    rw [he,← Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]
  rw [← ht, hull_le]
  constructor
  · intro hc K _ _ X hX hx
    have hh := hc K X hX hx
    refine (Submodule.span_le.mpr ?_ : Submodule.span K _ ≤ rationalSpan K T) hh
    rintro _ ⟨y,hy,rfl⟩
    exact rational_extend K hy
  intro hc K _ _ X hX hx
  refine Submodule.span_mono ?_ (hc K X hX hx)
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,Submodule.subset_span hy,rfl⟩

theorem hull_intersection (A : Family.{u} I) (t : ℝ) :
    hull A t = sInf {S | coversBy S A t} := by
  exact le_antisymm (le_sInf fun S hs => (least_hull A t S).mp hs)
    (sInf_le ((least_hull A t _).mpr le_rfl))

/-- The rational inclusion in the word model, for every threshold. -/
theorem rational_word_mem {n : ℕ} {t : ℝ} {X : (∀ i, Fin n → I i) → ℚ}
    (hi : Invariant X) (ht : asymptoticRank X ≤ t) :
    X ∈ hull (fullFamily.{u} I n) t :=
  of_lift ht (fun K _ _ σ y => congrArg (algebraMap ℚ K) (hi σ y))

/-- The same inclusion within a single content block. -/
theorem rational_block_mem [∀ i, DecidableEq (I i)] {n : ℕ} {t : ℝ}
    {p : ∀ i, Sym (I i) n} {X : (∀ i, Content (p i)) → ℚ}
    (hi : contentInvariant p X) (ht : asymptoticRank X ≤ t) :
    X ∈ hull (blockFamily.{u} p) t :=
  of_lift ht (fun K _ _ σ y => congrArg (algebraMap ℚ K) (hi σ y))

theorem half_budget (t A n : ℕ) :
    (t+A) * (n / (2*(t+A+1))) ≤ n/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have he := Nat.div_mul_le_self n (2*(t+A+1))
  rw [show ∀ q : ℕ, (t+A)*q*2 = q*(2*(t+A)) by intro; ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans he

variable [Nonempty ι] [DecidableEq J] {w : J → ι → Prop}

theorem graph_bounds (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) :
    (2:ℝ) * Fintype.card J / Fintype.card ι ≤ tau w ∧ tau w ≤ Fintype.card J := by
  let I : ι → Type := fun _ => Bool
  have ha : Allowed I w := ⟨hw,fun _ _ _ => by simp [I]⟩
  obtain ⟨m,e,hg,he⟩ := graph_presentation (fun _ => false) ha
  have hr := incidence_tau_bounds hg
  rw [← ticket_count, Fintype.card_congr e,(edge_reindex (allowed_incident ha) e he).1] at hr
  exact ⟨(div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := ι))).mpr hr.1,hr.2⟩

end CommonGeneratorThresholds
