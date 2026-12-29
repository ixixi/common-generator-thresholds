module

public import CommonGeneratorThresholds.Slices
public import CommonGeneratorThresholds.Span

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)]
  {K : Type*} [Field K] [CharZero K] {S : Finset ((∀ i, I i) → ℚ)}
  {X : (∀ i, I i) → K}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem rational_extend {Y : (∀ i, I i) → ℚ} (K : Type*) [Field K] [CharZero K]
    (hy : Y ∈ Submodule.span ℚ (S : Set _)) :
    algebraMap ℚ K ∘ Y ∈ rationalSpan K S := by
  apply span_extend {Y} S K id
  · intro y hy'
    rw [Set.image_id]
    simpa only [id,show y = Y from Finset.mem_singleton.mp hy'] using hy
  exact Submodule.subset_span ⟨Y,Finset.mem_singleton_self _,rfl⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem rational_project (hx : X ∈ rationalSpan K S) (f : K →ₗ[ℚ] ℚ) :
    f ∘ X ∈ Submodule.span ℚ (S : Set _) := by
  unfold rationalSpan at hx
  induction hx using Submodule.span_induction generalizing f with
  | mem y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    have he : f ∘ (algebraMap ℚ K ∘ v) = f 1 • v := by
      funext i
      simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul]
      rw [mul_comm,← smul_eq_mul,← map_smul,Algebra.smul_def,mul_one]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
  | zero =>
    rw [show f ∘ (0 : (∀ i, I i) → K) = 0 by ext; simp]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [show f ∘ (a+b) = f ∘ a + f ∘ b by ext; simp]
    exact Submodule.add_mem _ (ha f) (hb f)
  | smul c a _ ha =>
    exact ha (f.comp (c • LinearMap.id))

theorem rational_iff :
    X ∈ rationalSpan K S ↔ ∀ f : K →ₗ[ℚ] ℚ, f ∘ X ∈ Submodule.span ℚ (S : Set _) := by
  refine ⟨rational_project,fun h => ?_⟩
  let B := Module.Free.chooseBasis ℚ K
  let T := Finset.univ.biUnion fun i => (B.repr (X i)).support
  have he : X = ∑ j ∈ T, B j • (algebraMap ℚ K ∘ (B.coord j ∘ X)) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Module.Basis.coord_apply]
    have hh : ∑ j ∈ (B.repr (X i)).support, (B.repr (X i)) j • B j = X i :=
      B.linearCombination_repr _
    simp only [Algebra.smul_def,mul_comm (algebraMap ℚ K _)] at hh
    refine hh.symm.trans (Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun i => (B.repr (X i)).support) (Finset.mem_univ i)) ?_)
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (rational_extend K (h _))

/-- A choice of admissible tensors over every field in the fixed universe. -/
abbrev Family (I : ι → Type) :=
  ∀ (K : Type u) [Field K] [CharZero K], Set ((∀ i, I i) → K)

def fullFamily (I : ι → Type) (n : ℕ) : Family.{u} (fun i => Fin n → I i) :=
  fun _ _ _ => {X | Invariant X}

def blockFamily {n : ℕ} (p : ∀ i, Sym (I i) n) : Family.{u} (fun i => Content (p i)) :=
  fun _ _ _ => {X | contentInvariant p X}

def universalSpan (A : Family.{u} I) (t : ℝ) (S : Finset ((∀ i, I i) → ℚ)) : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, I i) → K), X ∈ A K →
    asymptoticRank X ≤ t → X ∈ rationalSpan K S

/-- Span of *all* rational projections of all sublevel inputs, before choosing
a field or a covering set. -/
def hull (A : Family.{u} I) (t : ℝ) : Submodule ℚ ((∀ i, I i) → ℚ) :=
  Submodule.span ℚ {y | ∃ (K : Type u) (_ : Field K) (_ : CharZero K)
      (X : (∀ i, I i) → K) (f : K →ₗ[ℚ] ℚ), X ∈ A K ∧ asymptoticRank X ≤ t ∧ f ∘ X = y}

def price (A : Family.{u} I) (t : ℝ) := commonCost (hull A t)

abbrev wordCost (I : ι → Type) [∀ i, Fintype (I i)] (n : ℕ) (t : ℝ) :=
  price (fullFamily.{u} I n) t

variable {A : Family.{u} I} {t : ℝ}

theorem hull_le : hull A t ≤ Submodule.span ℚ (S : Set _) ↔ universalSpan A t S := by
  constructor
  · intro h K _ _ X hX hx
    exact rational_iff.mpr fun f => h (Submodule.subset_span ⟨K,_,_,X,f,hX,hx,rfl⟩)
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨K,_,_,X,f,hX,hx,rfl⟩
  exact rational_project (h K X hX hx) f

theorem hull_mono (A : Family.{u} I) : Monotone (hull A) := by
  intro a b hab
  apply Submodule.span_mono
  rintro _ ⟨K,_,_,X,f,hX,hx,rfl⟩
  exact ⟨K,_,_,X,f,hX,hx.trans hab,rfl⟩

theorem price_spec (A : Family.{u} I) (t : ℝ) :
    ∃ S : Finset ((∀ i, I i) → ℚ),
      (∀ y ∈ S, rank y = 1) ∧ universalSpan A t S ∧ S.card = price A t := by
  obtain ⟨S,⟨hp,hs⟩,hc⟩ := commonCost_spec (hull A t)
  exact ⟨S,hp,hull_le.mp hs,hc⟩

theorem price_le (hp : ∀ y ∈ S, rank y = 1) (hs : universalSpan A t S) :
    price A t ≤ S.card := commonCost_le ⟨hp,hull_le.mpr hs⟩

theorem price_mono (A : Family.{u} I) : Monotone (price A) := by
  intro a b hab
  obtain ⟨S,hp,hs,hc⟩ := price_spec A b
  exact (price_le hp (A := A) (t := a) (fun K _ _ X hX hx => hs K X hX (hx.trans hab))).trans_eq hc

/-- A rational witness can be tested in any fixed universe. -/
theorem of_lift {X : (∀ i, I i) → ℚ} (hx : asymptoticRank X ≤ t)
    (ha : ∀ (K : Type u) [Field K] [CharZero K], algebraMap ℚ K ∘ X ∈ A K) :
    X ∈ hull A t := by
  let F := ULift.{u} ℚ
  let _ : CharZero F := ⟨fun a b h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
  let f : F →ₗ[ℚ] ℚ :=
    { toFun := ULift.down, map_add' := by intros; rfl,
      map_smul' := by intros; rfl }
  exact Submodule.subset_span ⟨F,_,_,algebraMap ℚ F ∘ X,f,ha F,
    (arbitrary_extension X).le.trans hx,rfl⟩

variable [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] {n : ℕ}
  {Z : (∀ i, Sym (I i) n) → ∀ i, I i} {s : ℝ}

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem cast_incidence (K : Type*) [Field K] [CharZero K] (p : ∀ i, Sym (I i) n)
    (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) :
    algebraMap ℚ K ∘ pad p (unlabelled p z ℚ m) = pad p (unlabelled p z K m) := by
  funext x
  simp only [Function.comp_apply,pad_apply,unlabelled]
  split <;> simp

omit [∀ i, Nonempty (I i)] in
theorem incidence_mem_hull {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
    {m : (∀ i, I i) → ℕ} (hn : 1 ≤ n) (hg : (z,m) ∈ groups I s) :
    pad p (unlabelled p z ℚ m) ∈ hull (fullFamily.{u} I n) ((n:ℝ)^s) := by
  refine of_lift (incidence_bound ℚ hn hg).2.2 ?_
  intro K _ _
  rw [cast_incidence]
  exact (incidence_bound K hn hg).2.1

theorem polynomial_hull (hn : Ready.{u} I s n) (hz : ∀ p, regular p (Z p)) :
    hull (fullFamily.{u} I n) ((n:ℝ)^s) =
      Submodule.span ℚ (Set.range (entry ℚ (Z := Z) (s := s))) := by
  apply le_antisymm
  · let T := Finset.univ.image (entry ℚ (Z := Z) (s := s))
    have he : (T : Set _) = Set.range (entry ℚ (Z := Z) (s := s)) := by simp [T]
    rw [← he,hull_le]
    intro K _ _ X hX hx
    have hh : X ∈ Submodule.span K (fullSet K I n s) := Submodule.subset_span ⟨hX,hx⟩
    rw [(span_at_length K hn hz).2.2] at hh
    refine Submodule.span_le.mpr ?_ hh
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨entry ℚ a,Finset.mem_image_of_mem _ (Finset.mem_univ a),
      cast_incidence _ _ _ _⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact incidence_mem_hull ((widthFactor_pos I s).trans_le hn.1) a.2.property.1

theorem polynomial_cost (hn : Ready.{u} I s n) (hz : ∀ p, regular p (Z p)) :
    wordCost.{u} I n ((n:ℝ)^s) = rank (sliceFamily (entry ℚ (Z := Z) (s := s))) := by
  unfold wordCost price
  rw [polynomial_hull hn hz,commonCost_eq_rank]

end CommonGeneratorThresholds
