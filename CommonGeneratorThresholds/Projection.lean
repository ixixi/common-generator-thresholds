module

public import CommonGeneratorThresholds.Transition

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

variable {P R W : Bool → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (R i)]
  [∀ i, Fintype (W i)] {K : Type*} [Field K] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]

theorem separated_cover (U : A → (∀ i, W i) → K) (V : B → (∀ i, W i) → K)
    (π : ((∀ i, W i) → K) →ₗ[K] ((∀ i, R i) → K))
    (hi : LinearIndependent K U) (hz : ∀ a, π (U a) = 0)
    (hr : ∀ X, rank (π X) ≤ rank X) (S : Finset ((∀ i, W i) → K))
    (hp : ∀ y ∈ S, rank y = 1) (hu : ∀ a, U a ∈ Submodule.span K (S : Set _))
    (hv : ∀ b, V b ∈ Submodule.span K (S : Set _)) :
    Fintype.card A + rank (sliceFamily (fun b => π (V b))) ≤ S.card := by
  let T := Submodule.span K (S : Set ((∀ i, W i) → K))
  let F := π.domRestrict T
  let G : A → LinearMap.ker F := fun a => ⟨⟨U a,hu a⟩,hz a⟩
  have hg : LinearIndependent K G :=
    LinearIndependent.of_comp (T.subtype.comp (LinearMap.ker F).subtype) hi
  have hl := hg.fintype_card_le_finrank
  have he : LinearMap.range F = Submodule.span K (π '' (S : Set _)) := by
    rw [show F = π.domRestrict T by rfl,LinearMap.range_domRestrict]
    exact Submodule.map_span _ _
  obtain ⟨s,hs,hc,hspan,hi'⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (π '' (S : Set _))
  have hr' : rank (sliceFamily (fun b => π (V b))) ≤ finrank K (LinearMap.range F) := by
    rw [he,← hc]
    apply rank_of_slices_le _ s
    constructor
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := hs hy
      refine le_antisymm ((hr x).trans_eq (hp x hx)) (Nat.one_le_iff_ne_zero.mpr ?_)
      exact fun hh => hi'.ne_zero hy ((rank_zero_iff _).mp hh)
    rw [hspan,← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact ⟨⟨V b,hv b⟩,rfl⟩
  rw [add_comm]
  exact (Nat.add_le_add hr' hl).trans
    (F.finrank_range_add_finrank_ker.le.trans (finrank_span_finset_le_card _))

omit [∀ i, Fintype (P i)] [∀ i, Fintype (R i)] [Fintype J] in
theorem read_second (P R : Bool → Type) (J : Type) (K : Type*) [Field K]
    (r : ∀ i, R i) :
    pull (diagLinear K P R J (0,elem K r)) (J := fun i => R i × J) (fun _ => Sum.inr) =
      joint R (equalityMatrix K J) r := by
  funext x
  change diagonalBlocks (P := P) 0 (elem K r) J (fun i => .inr (x i)) = _
  simp [diagonalBlocks,joint,elem,equalityMatrix,bool_eq,both]
  split_ifs <;> rfl

variable (L : ∀ i, (SplitLeg P R J i → K) →ₗ[K] (W i → K))

theorem undo_first (hL : ∀ i, Function.Injective (L i)) :
    ∃ π : ((∀ i, W i) → K) →ₗ[K] ((∀ i, R i × J) → K),
      (∀ p, π (assemble L (elem K p,0)) = 0) ∧
      (∀ r, π (assemble L (0,elem K r)) = joint R (equalityMatrix K J) r) ∧
      ∀ X, rank (π X) ≤ rank X := by
  choose M hM using fun i => (L i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hL i))
  let π : ((∀ i, W i) → K) →ₗ[K] ((∀ i, R i × J) → K) :=
    { toFun := fun X => pull (applyLinear M X) (fun _ => Sum.inr)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have he (Y) : π (assemble L Y) = pull (diagLinear K P R J Y) (fun _ => Sum.inr) := by
    change pull (induce (induce _ L) M) _ = _
    simp only [induce_comp,hM,induce_id]
  refine ⟨π,fun p => ?_,fun r => (he _).trans (read_second _ _ _ _ _),fun X =>
    (rank_pull (applyLinear M X) _).trans (localMap_rank X (fun i y x => M i (Pi.single x 1) y))⟩
  rw [he,diag_left]
  funext x
  simp [pull,elem,bool_eq]

theorem assemble_upper :
    rank (sliceFamily (fun r => assemble L (0,elem K r))) ≤ rank (multiplication K R J) := by
  refine slice_transport _ _ id (fun i x v => L i (Pi.single (.inr v) 1) x) ?_
  intro r
  rw [joint_local]
  have he : equalityMatrix K J = ∑ j : J, elem K (P := fun _ => J) (fun _ => j) := by
    funext x
    simp [equalityMatrix,elem,bool_eq,Finset.sum_apply,ite_and,eq_comm]
  funext x
  rw [assemble_right,he]
  let f : ∀ i, W i → J → K := fun i y j => L i (Pi.single (.inr (r i,j)) 1) y
  have hs : localMap (∑ j : J, elem K (P := fun _ => J) (fun _ => j)) f x =
      ∑ j : J, localMap (elem K (P := fun _ => J) (fun _ => j)) f x := by
    simp only [localMap,Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  refine Eq.trans ?_ hs.symm
  simp only [local_elem,f]

end CommonGeneratorThresholds
