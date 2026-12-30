module

public import CommonGeneratorThresholds.ZhouLaws

@[expose] public section
noncomputable section

namespace CommonGeneratorThresholds.GraphSplit
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Table (ι : Type) := ι → ι → ℝ

def cost (W D : Table ι) : ℝ := ∑ i, ∑ j, W i j * D i j

def arc (U : Finset ι) (i j : ι) : ℝ := if i ∈ U ∧ j ∉ U then 1 else 0

def cap (W : Table ι) (U : Finset ι) := cost W (arc U)

def Inside (S A : Finset ι) : Prop := A.Nonempty ∧ A ⊂ S

def Feasible (S : Finset ι) (t : ℝ) (W : Table ι) : Prop :=
  ∀ A, Inside S A → t ≤ cap W A

def Regular (S : Finset ι) (W : Table ι) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i j, W i j = W j i) ∧
  (∀ i j, i ∉ S → i ≠ j → W i j = 0)

variable {S U V : Finset ι} {W : Table ι} {t : ℝ} {x u v : ι}

theorem cap_eq (W : Table ι) (A : Finset ι) :
    cap W A = ∑ i ∈ A, ∑ j ∈ Aᶜ, W i j := by
  simp only [cap,cost,arc,mul_ite,mul_one,mul_zero,ite_and]
  simp_rw [← ite_sum_zero, ← sum_filter]
  simp [Finset.compl_eq_univ_sdiff, filter_notMem_eq_sdiff]

theorem cap_compl (hs : ∀ i j, W i j = W j i) (U : Finset ι) :
    cap W Uᶜ = cap W U := by
  rw [cap_eq,compl_compl,cap_eq,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs _ _

theorem cap_diff (hn : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (hu : u ∈ U) (hv : u ∈ V) (hx : x ∉ U) (hy : x ∉ V) (hp : 0 < W x u) :
    cap W (U \ V) + cap W (V \ U) < cap W U + cap W V := by
  have e : (V \ U)ᶜ = U ∪ Vᶜ := by ext; simp; tauto
  rw [← cap_compl hs (V \ U),e,← cap_compl hs V]
  have h (i j : ι) :
      W i j * arc (U \ V) i j + W i j * arc (U ∪ Vᶜ) i j ≤
        W i j * arc U i j + W i j * arc Vᶜ i j := by
    by_cases a : i ∈ U <;> by_cases b : i ∈ V <;>
      by_cases c : j ∈ U <;> by_cases d : j ∈ V <;>
      simp [arc,a,b,c,d,hn]
  simp only [cap,cost,← sum_add_distrib]
  refine sum_lt_sum (fun i _ => sum_le_sum (fun j _ => h i j)) ⟨x,mem_univ _, ?_⟩
  exact sum_lt_sum (fun j _ => h x j) ⟨u,mem_univ _, by simp [arc,hu,hv,hx,hy,hp]⟩

theorem cap_submodular (hn : ∀ i j, 0 ≤ W i j) (U V : Finset ι) :
    cap W (U ∩ V) + cap W (U ∪ V) ≤ cap W U + cap W V := by
  simp only [cap,cost,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases a : i ∈ U <;> by_cases b : i ∈ V <;>
    by_cases c : j ∈ U <;> by_cases d : j ∈ V <;>
    simp [arc,a,b,c,d,hn]

/-- Tight cuts containing one positive neighbour are closed under union.
If their union exhausted the surviving vertices, uncrossing the two
differences would yield a strict saving on the edge from the removed vertex. -/
theorem tight_union (hR : Regular (insert x S) W) (hF : Feasible S t W)
    (hx : x ∉ S) (hu : 0 < W x u) (hU : Inside S U) (hV : Inside S V)
    (huU : u ∈ U) (huV : u ∈ V) (heU : cap W U = t) (heV : cap W V = t) :
    Inside S (U ∪ V) ∧ cap W (U ∪ V) = t := by
  have hb : Inside S (U ∪ V) := by
    refine ⟨⟨u,mem_union_left _ huU⟩,union_subset hU.2.1 hV.2.1,fun hall => ?_⟩
    have h₁ : Inside S (U \ V) := by
      refine ⟨?_,Finset.ssubset_of_subset_of_ssubset sdiff_subset hU.2⟩
      obtain ⟨i,hi,hni⟩ := not_subset.mp hV.2.2
      exact ⟨i,mem_sdiff.mpr ⟨(mem_union.mp (hall hi)).resolve_right hni,hni⟩⟩
    have h₂ : Inside S (V \ U) := by
      refine ⟨?_,Finset.ssubset_of_subset_of_ssubset sdiff_subset hV.2⟩
      obtain ⟨i,hi,hni⟩ := not_subset.mp hU.2.2
      exact ⟨i,mem_sdiff.mpr ⟨(mem_union.mp (hall hi)).resolve_left hni,hni⟩⟩
    have hi := cap_diff hR.1 hR.2.1 huU huV (fun h => hx (hU.2.1 h))
      (fun h => hx (hV.2.1 h)) hu
    linarith [hF _ h₁,hF _ h₂]
  refine ⟨hb,le_antisymm ?_ (hF _ hb)⟩
  have hi : Inside S (U ∩ V) := ⟨⟨u,mem_inter.mpr ⟨huU,huV⟩⟩,
    Finset.ssubset_of_subset_of_ssubset inter_subset_left hU.2⟩
  linarith [cap_submodular hR.1 U V,hF _ hi]

theorem split_partner (hR : Regular (insert x S) W) (hF : Feasible S t W)
    (hx : x ∉ S) (hu : 0 < W x u) (hm : u ∈ S) :
    ∃ v ∈ S, 0 < W x v ∧
      ∀ U, Inside S U → u ∈ U → v ∈ U → t < cap W U := by
  classical
  let T := univ.filter fun U => Inside S U ∧ u ∈ U ∧ cap W U = t
  by_cases hn : T.Nonempty
  · obtain ⟨U,hU,hmax⟩ := exists_max_image T Finset.card hn
    obtain ⟨hU₁,hU₂,hU₃⟩ := (mem_filter.mp hU).2
    have hV : Inside S (S \ U) := by
      obtain ⟨i,hi,hni⟩ := not_subset.mp hU₁.2.2
      exact ⟨⟨i,mem_sdiff.mpr ⟨hi,hni⟩⟩,sdiff_subset,fun h =>
        (mem_sdiff.mp (h hm)).2 hU₂⟩
    have hv : ∃ v ∈ S \ U, 0 < W x v := by
      by_contra! hb
      have eq : cap W (S \ U) = ∑ i ∈ S \ U, ∑ j ∈ U, W i j := by
        rw [cap_eq]; symm
        refine sum_congr rfl fun i hi => sum_subset ?_ ?_
        · intro j hj
          exact mem_compl.mpr fun h => (mem_sdiff.mp h).2 hj
        intro j hj hnj
        have hj' : j ∉ S := fun h => mem_compl.mp hj (mem_sdiff.mpr ⟨h,hnj⟩)
        rw [hR.2.1]
        by_cases e : j = x
        · subst j; exact le_antisymm (hb i hi) (hR.1 _ _)
        exact hR.2.2 _ _ (by simp [e,hj']) (fun h => hj' (h ▸ (mem_sdiff.mp hi).1))
      have hl := hF _ hV
      rw [eq] at hl
      have hk : cap W U = ∑ i ∈ Uᶜ, ∑ j ∈ U, W i j := by
        rw [← cap_compl hR.2.1,cap_eq,compl_compl]
      rw [hk] at hU₃
      have hh : insert x (S \ U) ⊆ Uᶜ := by
        refine insert_subset (mem_compl.mpr fun h => hx (hU₁.2.1 h)) ?_
        exact fun i h => mem_compl.mpr (mem_sdiff.mp h).2
      have hi := sum_le_sum_of_subset_of_nonneg (f:=fun i => ∑ j ∈ U, W i j)
        hh (fun i _ _ => sum_nonneg fun _ _ => hR.1 _ _)
      rw [sum_insert (by simp [hx])] at hi
      have hp : 0 < ∑ j ∈ U, W x j := sum_pos' (fun _ _ => hR.1 _ _) ⟨u,hU₂,hu⟩
      linarith
    obtain ⟨v,hv,hp⟩ := hv
    refine ⟨v,(mem_sdiff.mp hv).1,hp,fun V hV' huV hvV =>
      (hF _ hV').lt_of_ne (fun he => ?_)⟩
    have h := tight_union hR hF hx hu hU₁ hV' hU₂ huV hU₃ he.symm
    have ht : U ∪ V ∈ T := mem_filter.mpr ⟨mem_univ _,h.1,mem_union_left _ hU₂,h.2⟩
    exact (card_lt_card (show U ⊂ U ∪ V from
      ⟨subset_union_left,fun h => (mem_sdiff.mp hv).2 (h (mem_union_right _ hvV))⟩)).not_ge
        (hmax _ ht)
  refine ⟨u,hm,hu,fun U hU huU _ => (hF _ hU).lt_of_ne fun he => ?_⟩
  exact hn ⟨U,mem_filter.mpr ⟨mem_univ _,hU,huU,he.symm⟩⟩

end CommonGeneratorThresholds.GraphSplit
