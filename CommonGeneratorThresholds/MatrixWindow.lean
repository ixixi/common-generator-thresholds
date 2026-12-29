module

public import CommonGeneratorThresholds.Consequences

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical
universe u

variable {L : Type} [Fintype L] {f : L → ℕ} {b : L → Bool → ℕ}
    {I : Bool → Type} [∀ i, Fintype (I i)] {n : ℕ} {K : Type*} [Field K]

/-- Coordinates of the word modules in a split decomposition. -/
abbrev SchurLeg (f : L → ℕ) (b : L → Bool → ℕ) (i : Bool) :=
  Σ l, Fin (b l i) × Fin (f l)

/-- Matrix units of the multiplicity spaces. -/
abbrev SchurCell (b : L → Bool → ℕ) := Σ l, ∀ i, Fin (b l i)

def schurPlace (c : SchurCell b) (j : Bool → Fin (f c.1)) :
    ∀ i, SchurLeg f b i := fun i => ⟨c.1,c.2 i,j i⟩

def schurUnit (K : Type*) [Field K] (f : L → ℕ) (c : SchurCell b)
    (x : ∀ i, SchurLeg f b i) : K :=
  if ∃ j, x = schurPlace c (fun _ => j) then 1 else 0

omit [Fintype L] in
theorem schur_place_eq (c d : SchurCell b) (x : Bool → Fin (f c.1)) :
    (∃ j, schurPlace c x = schurPlace d (fun _ => j)) ↔ c = d ∧ x false = x true := by
  refine ⟨?_,fun ⟨h,hx⟩ => by
    subst d
    exact ⟨x true,funext fun i => by cases i <;> simp [schurPlace,hx]⟩⟩
  rintro ⟨j,hj⟩
  rcases c with ⟨l,p⟩
  rcases d with ⟨m,q⟩
  have h : l = m := congrArg Sigma.fst (congrFun hj false)
  subst m
  have he (i : Bool) : (p i,x i) = (q i,j) := by
    simpa [schurPlace] using congrFun hj i
  exact ⟨congrArg (Sigma.mk l) (funext fun i => congrArg Prod.fst (he i)),
    (congrArg Prod.snd (he false)).trans (congrArg Prod.snd (he true)).symm⟩

omit [Fintype L] in
theorem schur_evaluate (K : Type*) [Field K] (c d : SchurCell b)
    (x : Bool → Fin (f c.1)) :
    schurUnit K f d (schurPlace c x) =
      if c = d then equalityMatrix K (Fin (f c.1)) x else 0 := by
  simp [schurUnit,schur_place_eq,equalityMatrix,ite_and]; split_ifs <;> rfl

theorem schur_unit_rank (K : Type*) [Field K] (f : L → ℕ) (c : SchurCell b) :
    rank (schurUnit K f c) = f c.1 := by
  let g : ∀ i, Fin (f c.1) → SchurLeg f b i := fun i j => ⟨c.1,c.2 i,j⟩
  have he := (restrict_support (schurUnit K f c) g
    (by intro i j k hjk; simpa [g] using hjk)
    (by
      intro x hx
      unfold schurUnit at hx
      split at hx
      · obtain ⟨j,rfl⟩ := ‹∃ _, _›
        exact ⟨fun _ => j,rfl⟩
      exact (hx rfl).elim)).1
  rw [← he, (matrix_rank _).1]
  have hi : asMatrix (pull (schurUnit K f c) g) = (1 : Matrix (Fin (f c.1)) (Fin (f c.1)) K) := by
    ext j k
    change schurUnit K f c (schurPlace c (both (P := fun _ => Fin (f c.1)) j k)) = _
    by_cases h : j = k <;> simp [schur_evaluate,equalityMatrix,both,Matrix.one_apply,h]
  rw [hi,Matrix.rank_one,Fintype.card_fin]

/-- The three legs of this tensor use the same summand labels. The two
matrix legs retain unused zero coordinates. -/
def schurSum (b : L → Bool → ℕ) (f : L → ℕ) (t : ℝ) :=
  sliceFamily (fun c : {c : SchurCell b // (f c.1 : ℝ) ≤ t} => schurUnit ℚ f c.val)

def wordShift {n : ℕ} (A : Type) (σ : Perm (Fin n)) : ((Fin n → A) → ℚ) →ₗ[ℚ] ((Fin n → A) → ℚ) where
  toFun v x := v (x ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def copyLeg (f : L → ℕ) (b : L → Bool → ℕ) (i : Bool) (l : L) (p : Fin (b l i)) :
    (SchurLeg f b i → ℚ) →ₗ[ℚ] (Fin (f l) → ℚ) where
  toFun v j := v ⟨l,p,j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rational split representation input. The second factor uses dual bases.
The final field is Schur's lemma for the simple factors, with no word,
rank, threshold or cost in its statement. -/
structure SchurData (I : Bool → Type) (n : ℕ) (f : L → ℕ) (b : L → Bool → ℕ) where
  positive : ∀ l, 0 < f l
  coord : ∀ i, ((Fin n → I i) → ℚ) ≃ₗ[ℚ] (SchurLeg f b i → ℚ)
  act : ∀ (_i : Bool) (_σ : Perm (Fin n)) (l : L),
    (Fin (f l) → ℚ) →ₗ[ℚ] (Fin (f l) → ℚ)
  equivariant : ∀ i σ l p,
    (copyLeg f b i l p).comp ((coord i).toLinearMap.comp (wordShift (I i) σ)) =
      (act i σ l).comp ((copyLeg f b i l p).comp (coord i).toLinearMap)
  simple : ∀ (l : Bool → L) (Y : (∀ i, Fin (f (l i))) → ℚ),
    (∀ σ, induce Y (fun i => act i σ (l i)) = Y) ↔
    ∃ a : ℚ, ∀ j, Y j = if l false = l true ∧ (j false).val = (j true).val then a else 0

theorem induce_pull_map {P R : Bool → Type} [∀ i, Fintype (P i)]
    (X : (∀ i, P i) → K) (g : ∀ i, R i → P i)
    (G : ∀ i, (P i → K) →ₗ[K] (R i → K)) (hG : ∀ i v j, G i v j = v (g i j)) :
    induce X G = pull X g := by
  funext x
  simp [induce,localMap,hG,Pi.single_apply,Finset.prod_boole,← funext_iff,pull,eq_comm]

theorem schur_expand {P : Bool → Type} [∀ i, Fintype (P i)]
    {R : Bool → Type} [∀ i, Fintype (R i)]
    (C : ∀ i, (P i → ℚ) ≃ₗ[ℚ] (R i → ℚ)) (X : (∀ i, P i) → ℚ) :
    induce (induce X (fun i => (C i).toLinearMap)) (fun i => (C i).symm.toLinearMap) = X := by
  rw [induce_comp]
  convert induce_id X using 2
  funext i
  exact LinearMap.ext fun _ => (C i).symm_apply_apply _

variable (D : SchurData I n f b)

abbrev schurRead (D : SchurData I n f b) (X : (∀ i, Fin n → I i) → ℚ) :=
  induce X (fun i => (D.coord i).toLinearMap)

abbrev schurWrite (D : SchurData I n f b) (X : (∀ i, SchurLeg f b i) → ℚ) :=
  induce X (fun i => (D.coord i).symm.toLinearMap)

theorem schur_read_injective : Function.Injective (schurRead D) := by
  intro X Y h
  exact (schur_expand D.coord X).symm.trans
    ((congrArg (schurWrite D) h).trans (schur_expand D.coord Y))

theorem schur_invariant (X : (∀ i, Fin n → I i) → ℚ) :
    Invariant X ↔ ∀ (l : Bool → L) (p : ∀ i, Fin (b (l i) i)),
      ∃ a : ℚ, ∀ j : ∀ i, Fin (f (l i)),
      schurRead D X (fun i => ⟨l i,p i,j i⟩) =
        if l false = l true ∧ (j false).val = (j true).val then a else 0 := by
  let T := fun (σ : Perm (Fin n)) => pull X (J := fun i => Fin n → I i) (fun _ x => x ∘ σ)
  have he (σ) (l : Bool → L) (p : ∀ i, Fin (b (l i) i)) :
      (@pull ℚ Bool (SchurLeg f b) (fun i => Fin (f (l i))) (schurRead D (T σ))
        (fun i j => ⟨l i,p i,j⟩)) =
      induce (pull (schurRead D X) (J := fun i => Fin (f (l i))) (fun i j => ⟨l i,p i,j⟩))
        (fun i => D.act i σ (l i)) := by
    have hP (Z : (∀ i, SchurLeg f b i) → ℚ) := induce_pull_map Z
      (R := fun i => Fin (f (l i))) (fun i j => ⟨l i,p i,j⟩)
      (fun i => copyLeg f b i (l i) (p i)) (by intros; rfl)
    have hT : induce X (fun i => wordShift (I i) σ) = T σ :=
      induce_pull_map _ _ _ (by intros; rfl)
    rw [← hP,← hP,← hT]
    unfold schurRead
    rw [induce_comp,induce_comp,induce_comp,induce_comp]
    exact congrArg (induce X) (funext fun i => D.equivariant i σ (l i) (p i))
  constructor
  · intro hx l p
    apply (D.simple l (pull (schurRead D X) (J := fun i => Fin (f (l i)))
      (fun i j => ⟨l i,p i,j⟩))).mp
    intro σ
    rw [← he σ l p,show T σ = X from funext (hx σ)]
  intro hx σ
  suffices T σ = X from congrFun this
  apply schur_read_injective D
  funext x
  let l := fun i => (x i).1
  let p := fun i => (x i).2.1
  let j := fun i => (x i).2.2
  have h := (D.simple l (pull (schurRead D X) (J := fun i => Fin (f (l i)))
      (fun i j => ⟨l i,p i,j⟩))).mpr (hx l p) σ
  exact congrFun ((he σ l p).trans h) j

omit [Fintype L] in
theorem schur_place_decomp (x : ∀ i, SchurLeg f b i) (h : (x false).1 = (x true).1) :
    ∃ (c : SchurCell b) (j : Bool → Fin (f c.1)), x = schurPlace c j := by
  rw [← both_eta x]
  generalize x false = a, x true = d at *
  rcases a with ⟨l,u,s⟩
  rcases d with ⟨m,v,r⟩
  change l = m at h
  subst m
  exact ⟨⟨l,both (P := fun i => Fin (b l i)) u v⟩,
    both (P := fun _ => Fin (f l)) s r,funext fun i => by cases i <;> rfl⟩

omit [Fintype L] in
theorem schur_different (K : Type*) [Field K] (c : SchurCell b) (x : ∀ i, SchurLeg f b i)
    (h : (x false).1 ≠ (x true).1) : schurUnit K f c x = 0 := by
  unfold schurUnit
  apply ite_eq_right
  rintro ⟨j,rfl⟩
  exact h rfl

theorem schur_witness (c : SchurCell b) :
    Invariant (schurWrite D (schurUnit ℚ f c)) := by
  rw [schur_invariant D]
  have he : schurRead D (schurWrite D (schurUnit ℚ f c)) = schurUnit ℚ f c :=
    schur_expand (fun i => (D.coord i).symm) _
  rw [he]
  intro l p
  by_cases hl : l false = l true
  · have hl' : l = fun _ => l true := funext fun i => by cases i; exact hl; rfl
    obtain ⟨m,rfl⟩ : ∃ m, l = fun _ => m := ⟨_,hl'⟩
    let d : SchurCell b := ⟨m,p⟩
    refine ⟨if d = c then 1 else 0,fun j => ?_⟩
    change schurUnit ℚ f c (schurPlace d j) = _
    rw [schur_evaluate]
    by_cases h : d = c <;> by_cases h' : j false = j true <;>
      simp [equalityMatrix,h,h',← Fin.ext_iff]
  exact ⟨0,fun _ => by rw [schur_different ℚ c _ hl]; simp⟩

theorem schur_diagonal {X : (∀ i, Fin n → I i) → ℚ} (hX : Invariant X) (c : SchurCell b) :
    ∃ a : ℚ, ∀ j : Bool → Fin (f c.1),
      schurRead D X (schurPlace c j) = if j false = j true then a else 0 := by
  obtain ⟨a,ha⟩ := (schur_invariant D X).mp hX (fun _ => c.1) c.2
  refine ⟨a,fun j => ?_⟩
  by_cases h : j false = j true <;> simpa [schurPlace,← Fin.ext_iff,h] using! ha j

theorem schur_off {X : (∀ i, Fin n → I i) → ℚ} (hX : Invariant X)
    (x : ∀ i, SchurLeg f b i) (h : (x false).1 ≠ (x true).1) :
    schurRead D X x = 0 := by
  obtain ⟨a,ha⟩ := (schur_invariant D X).mp hX (fun i => (x i).1) (fun i => (x i).2.1)
  exact (ha (fun i => (x i).2.2)).trans (ite_eq_right (fun hh => h hh.1))

end CommonGeneratorThresholds
