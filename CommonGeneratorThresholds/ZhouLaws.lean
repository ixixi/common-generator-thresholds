module

public import CommonGeneratorThresholds.RawProfiles

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests
open scoped Classical

def rawTriangle (a b c : ℝ) := sSup (Set.range (fun P : RawPoint (Option Bool) =>
  pairCost P.profile none (some false) (some true) a b c))

def orderedPrice {ι : Type} [Fintype ι] [LinearOrder ι] (W : ι → ι → ℝ) (p : Profile ι) :=
  ∑ i, ∑ j, if i < j then W i j * p {i,j} else 0

/-- General external results over Q, in the order of Zhou, arXiv:2611.38525v3.
The fields use ordinary spectral functionals before passing to profiles. -/
structure ZhouLaws : Prop where
  /-- Compactness in the topology of pointwise convergence, after Definition 2.14. -/
  compact {ι B : Type} [Fintype ι] [Nontrivial ι] [Fintype B]
    {I : ι → Type} [∀ i, Fintype (I i)] (X : B → (∀ i, I i) → ℚ) :
    IsCompact (Set.range fun P : RawPoint ι => fun b => P.eval (X b))
  /-- The rank part of Theorem 2.15. -/
  dual {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {I : ι → Type} [∀ i, Fintype (I i)] (X : (∀ i, I i) → ℚ) :
    IsGreatest (Set.range (fun P : RawPoint ι => P.eval X)) (asymptoticRank X)
  /-- The positive-scale set-weight statement of Lemma 2.32. -/
  normalize {ι : Type} [Fintype ι] (P : RawPoint ι)
    (S : Set ι) [Fintype S] [Nontrivial S] : 0 < P.profile S →
      ∃ Q : RawPoint S, ∀ B : Set S, P.profile (Subtype.val '' B) = P.profile S * Q.profile B
  /-- Proposition 2.33(2), subrank budgets on the full vertex set, ordinary graphs only. -/
  graph {ι : Type} [Fintype ι] [LinearOrder ι] [Nontrivial ι]
    (W : ι → ι → ℝ) : (∀ i j, 0 ≤ W i j) → (∀ i j, W i j = W j i) → (∀ i, W i i = 0) →
    ∀ t : ℝ, 0 ≤ t →
    ((∀ U : Finset ι, U.Nonempty → Uᶜ.Nonempty → t ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j) ↔
      ∃ d, IsLeast (Set.range (fun P : RawPoint ι => orderedPrice W P.profile)) d ∧ t ≤ d)
  /-- Lemma 3.2 on the full principal submatrix. -/
  copositive {ι : Type} [Fintype ι] (P : RawPoint ι) (a : ι → ℝ) : (∀ i, 0 ≤ a i) →
    0 ≤ ∑ i, ∑ j, a i * (1 - 2 * P.profile {i,j}) * a j
  /-- Spectrality of composition with leg grouping, proof of Lemma 3.5. -/
  grouping {ι κ : Type} [Fintype ι] [Fintype κ] (P : RawPoint κ)
    (g : ι → κ) : Function.Surjective g → ∃ Q : RawPoint ι,
      ∀ {I : ι → Type} [∀ i, Fintype (I i)] (X : (∀ i, I i) → ℚ),
        Q.eval X = P.eval (groupedArray g X)
  /-- Definition 4.16 and Lemma 4.17, equation (23) for ordered weights. -/
  ordered {a b c : ℝ} : 0 ≤ c → c ≤ b → b ≤ a →
    rawTriangle a b c = if c = 0 then a+b else
      a+b+(max ((a+b)*c-a*b) 0)^2/(4*a*b*c)

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem ZhouLaws.point_exists (Z : ZhouLaws) (ι : Type) [Fintype ι] [Nontrivial ι] :
    Nonempty (RawPoint ι) := by
  obtain ⟨P,_⟩ := (Z.dual (fun _ : ι → Unit => (1:ℚ))).1
  exact ⟨P⟩

theorem ZhouLaws.group_profile (Z : ZhouLaws) (P : RawPoint κ)
    (g : ι → κ) (hg : Function.Surjective g) :
    ∃ Q : RawPoint ι, ∀ S, Q.profile S = P.profile (g '' S) := by
  obtain ⟨Q,hQ⟩ := Z.grouping P g hg
  refine ⟨Q,fun S => ?_⟩
  simp only [RawPoint.profile,Set.image_nonempty,hQ,P.grouped_bit]

theorem ZhouLaws.subset_profile (Z : ZhouLaws) [Nontrivial ι] (P : RawPoint κ)
    (e : ι ↪ κ) :
    ∃ Q : RawPoint ι, ∀ S, P.profile (e '' S) = P.profile (Set.range e) * Q.profile S := by
  rcases (P.profile_nonneg (Set.range e)).eq_or_lt with h|h
  · obtain ⟨Q⟩ := Z.point_exists ι
    refine ⟨Q,fun S => ?_⟩
    rw [← h,zero_mul]
    exact le_antisymm ((P.profile_mono (Set.image_subset_range e S)).trans_eq h.symm)
      (P.profile_nonneg _)
  let g := Set.rangeFactorization e
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  have hi : Function.Injective g := fun _ _ h => e.injective (congrArg Subtype.val h)
  have : Nontrivial (Set.range e) := hi.nontrivial
  obtain ⟨R,hR⟩ := Z.normalize P (Set.range e) h
  obtain ⟨Q,hQ⟩ := Z.group_profile R g hg
  refine ⟨Q,fun S => ?_⟩
  have hh := hR (g '' S)
  rw [Set.image_image] at hh
  rw [hQ]
  exact hh

theorem ZhouLaws.dual_bits (Z : ZhouLaws) [DecidableEq ι] [Nontrivial ι] [DecidableEq J]
    {w : J → ι → Prop} (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) :
    IsGreatest ((fun p => edgePrice p w) '' rawProfiles ι)
      (Real.logb 2 (asymptoticRank (edgeTensor w))) := by
  have hv (j) : ∃ i, w j i := (hw j (Classical.arbitrary ι)).imp fun _ h => h.1
  rw [edge_tensor_tau _ hv,raw_profiles_eq,tau]
  have h := Z.dual (broadcast false w ℚ)
  obtain ⟨P,hp⟩ := h.1
  constructor
  · exact ⟨P.profile,⟨P,rfl⟩,(P.broadcast_price hv).symm.trans (congrArg (Real.logb 2) hp)⟩
  rintro _ ⟨_,⟨Q,rfl⟩,rfl⟩
  dsimp only
  rw [← Q.broadcast_price hv]
  have he : 0 < Q.eval (broadcast false w ℚ) := by
    rw [broadcast_bits,Q.multiplicative (I:=fun _ : J => fun _ => Bool)
      (fun j => sharedBit (w j))]
    exact Finset.prod_pos fun j _ => Q.bit_pos (S:=w j) (hv j)
  exact Real.logb_le_logb_of_le (by norm_num) he (h.2 ⟨Q,rfl⟩)

end CommonGeneratorThresholds
