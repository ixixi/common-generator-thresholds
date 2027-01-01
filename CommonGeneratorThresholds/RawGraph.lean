module

public import CommonGeneratorThresholds.GraphInduction
public import CommonGeneratorThresholds.GraphRealize
public import CommonGeneratorThresholds.RawMarginal

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open Finset GraphSplit

/-- The price of every nonnegative real graph at a raw point is bounded
below by any common lower bound on its proper cuts. -/
theorem raw_graph_lower {ι : Type} [Fintype ι] [LinearOrder ι]
    (W : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (t : ℝ) (hc : ∀ U : Finset ι, U.Nonempty → Uᶜ.Nonempty → t ≤ cap W U)
    (P : RawPoint ι) : t ≤ orderedPrice W P.profile := by
  have hR : Regular univ W := ⟨hn,hs,by simp⟩
  have hF : Feasible univ t W := by
    intro U hU
    obtain ⟨i,_,hi⟩ := not_subset.mp hU.2.2
    exact hc _ hU.1 ⟨i,mem_compl.mpr hi⟩
  have h := marginal_cut P (raw_marginal P) t univ W hR hF
  rw [coe_univ,P.profile_full,mul_one,cost,← ordered_price_twice P hs] at h
  linarith

/-- The minimum cut is attained by a bipartition profile, including in
the presence of zero edges and disconnected components. -/
theorem raw_graph {ι : Type} [Fintype ι] [LinearOrder ι] [Nontrivial ι]
    (W : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (_hd : ∀ i, W i i = 0) (t : ℝ) (_ht : 0 ≤ t) :
    ((∀ U : Finset ι, U.Nonempty → Uᶜ.Nonempty → t ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j) ↔
      ∃ d, IsLeast (Set.range (fun P : RawPoint ι => orderedPrice W P.profile)) d ∧ t ≤ d) := by
  classical
  constructor
  · intro h
    let T := univ.filter fun U : Finset ι => U.Nonempty ∧ Uᶜ.Nonempty
    have hT : T.Nonempty := by
      obtain ⟨i,j,hij⟩ := exists_pair_ne ι
      exact ⟨{i},mem_filter.mpr ⟨mem_univ _,singleton_nonempty _,j,by simp [hij.symm]⟩⟩
    obtain ⟨U,hU,hmin⟩ := exists_min_image T (cap W) hT
    obtain ⟨hu,hv⟩ := (mem_filter.mp hU).2
    refine ⟨cap W U,⟨cap_mem hs U hu hv,?_⟩,by rw [cap_eq]; exact h U hu hv⟩
    rintro _ ⟨P,rfl⟩
    exact raw_graph_lower W hn hs _ (fun V hv₁ hv₂ => hmin V
      (mem_filter.mpr ⟨mem_univ _,hv₁,hv₂⟩)) P
  rintro ⟨d,hd,hle⟩ U hu hv
  rw [← cap_eq]
  exact hle.trans (hd.2 (cap_mem hs U hu hv))

end CommonGeneratorThresholds
