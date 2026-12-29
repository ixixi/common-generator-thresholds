module

public import InvariantTensorRank.Generators

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type}
  [∀ i, Fintype (I i)] {J : Type} [Fintype J] {K : Type*} [Field K]

/-- The single coefficient leg is indexed by the entire slice index, even when
that index is itself a product. -/
abbrev augmented (I : ι → Type) (J : Type) : Option ι → Type
  | none => J
  | some i => I i

instance augmentedFintype (I : ι → Type) [∀ i, Fintype (I i)] (J : Type) [Fintype J] :
    ∀ i, Fintype (augmented I J i)
  | none => inferInstanceAs (Fintype J)
  | some i => inferInstanceAs (Fintype (I i))

def sliceFamily (X : J → (∀ i, I i) → K) (x : ∀ i, augmented I J i) : K :=
  X (x none) (fun i => x (some i))

def Covers (W : Submodule K ((∀ i, I i) → K)) (S : Finset ((∀ i, I i) → K)) : Prop :=
  (∀ y ∈ S, rank y = 1) ∧ W ≤ Submodule.span K (S : Set _)

theorem cover_of_slices (X : J → (∀ i, I i) → K) :
    ∃ S, Covers (Submodule.span K (Set.range X)) S ∧ S.card ≤ rank (sliceFamily X) := by
  obtain ⟨a, u, h⟩ := rank_spec (sliceFamily X)
  let T := fun j (x : ∀ i, I i) => ∏ i, u j (some i) (x i)
  let S := (Finset.univ.image T).filter (· ≠ 0)
  refine ⟨S, ⟨?_, Submodule.span_le.mpr ?_⟩, (Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans (by simp))⟩
  · intro y hy
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp hn))
    exact rank_le ⟨fun _ => 1, fun _ i => u j (some i), fun x => by simp [T]⟩
  rintro _ ⟨b, rfl⟩
  have he : X b = ∑ j, (a j * u j none b) • T j := by
    funext x
    let y : ∀ i, augmented I J i := fun
      | none => b
      | some i => x i
    simpa only [sliceFamily, Fintype.prod_option, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, T, y, mul_assoc] using h y
  rw [he]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hz : T j = 0
  · rw [hz]
    exact Submodule.zero_mem _
  exact Submodule.subset_span (show T j ∈ S from
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem T (Finset.mem_univ j), hz⟩)

theorem rank_of_slices_le (X : J → (∀ i, I i) → K) (S : Finset ((∀ i, I i) → K))
    (hs : Covers (Submodule.span K (Set.range X)) S) :
    rank (sliceFamily X) ≤ S.card := by
  have hx (b : J) : ∃ c : ((∀ i, I i) → K) → K, ∑ y ∈ S, c y • y = X b := by
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp
      (hs.2 (Submodule.subset_span (Set.mem_range_self (f := X) b)))
    exact ⟨c, hc⟩
  choose c hc using hx
  have hp (y : S) : ∃ (a : K) (v : ∀ i, I i → K), ∀ x, y.val x = a * ∏ i, v i (x i) := by
    have hd := rank_spec y.val
    rw [hs.1 y.val y.property] at hd
    obtain ⟨a, u, h⟩ := hd
    exact ⟨a 0, u 0, fun x => by simpa using h x⟩
  choose a v hv using hp
  let f : S → ∀ i, augmented I J i → K := fun y i => match i with
    | none => fun b => c b y.val
    | some j => v y j
  rw [← Fintype.card_coe S]
  refine rank_le (of_family _ a f fun x => ?_)
  have h := congrFun (hc (x none)) (fun i => x (some i))
  rw [← Finset.sum_coe_sort] at h
  refine h.symm.trans ?_
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [Pi.smul_apply, smul_eq_mul, hv y, Fintype.prod_option]
  exact mul_left_comm _ _ _

theorem exists_cover (W : Submodule K ((∀ i, I i) → K)) : ∃ S, Covers W S := by
  let B := Module.finBasis K ((∀ i, I i) → K)
  obtain ⟨S, ⟨hp, hs⟩, _⟩ := cover_of_slices B
  rw [B.span_eq] at hs
  exact ⟨S, hp, le_top.trans hs⟩

/-- The minimum counts distinct nonzero pure tensors. -/
def commonCost (W : Submodule K ((∀ i, I i) → K)) : ℕ :=
  Nat.find (show ∃ r, ∃ S, Covers W S ∧ S.card = r from
    (exists_cover W).elim fun S hS => ⟨_, S, hS, rfl⟩)

theorem commonCost_spec (W : Submodule K ((∀ i, I i) → K)) :
    ∃ S, Covers W S ∧ S.card = commonCost W := by
  unfold commonCost
  exact Nat.find_spec (show ∃ r, ∃ S, Covers W S ∧ S.card = r from
    (exists_cover W).elim fun S hS => ⟨_, S, hS, rfl⟩)

theorem commonCost_le {W : Submodule K ((∀ i, I i) → K)} {S} (h : Covers W S) :
    commonCost W ≤ S.card := by
  unfold commonCost
  exact Nat.find_min' _ ⟨S, h, rfl⟩

theorem commonCost_eq_rank (X : J → (∀ i, I i) → K) :
    commonCost (Submodule.span K (Set.range X)) = rank (sliceFamily X) := by
  obtain ⟨S, hs, hc⟩ := cover_of_slices X
  obtain ⟨T, ht, he⟩ := commonCost_spec (Submodule.span K (Set.range X))
  exact le_antisymm ((commonCost_le hs).trans hc) ((rank_of_slices_le X T ht).trans_eq he)

end CommonGeneratorThresholds
