module

public import CommonGeneratorThresholds.GraphPotential

@[expose] public section
noncomputable section

namespace CommonGeneratorThresholds.GraphSplit
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A local bound for the increase in a profile gives a global cut bound.
Loops are permitted during vertex elimination and contribute zero. -/
theorem marginal_cut (P : RawPoint ι)
    (h : ∀ (S : Set ι) (x u v : ι), u ∈ S → v ∈ S →
      2 * (P.profile (insert x S) - P.profile S) + P.profile {u,v} ≤
        P.profile {x,u} + P.profile {x,v})
    (t : ℝ) (S : Finset ι) (W : Table ι)
    (hR : Regular S W) (hF : Feasible S t W) :
    2 * t * P.profile S ≤ cost W (fun i j => P.profile {i,j}) := by
  induction S using Finset.induction_on generalizing W with
  | empty =>
    rw [coe_empty,show P.profile ∅ = 0 by simp [RawPoint.profile],mul_zero]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hR.1 i j) (P.profile_nonneg _)
  | @insert x S hx ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp only [insert_empty_eq,coe_singleton,P.profile_singleton,mul_zero]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (hR.1 i j) (P.profile_nonneg _)
    have hf : Feasible S t W := by
      intro U hU
      exact hF U ⟨hU.1,Finset.ssubset_of_ssubset_of_subset hU.2 (subset_insert _ _)⟩
    let D (i j : ι) := P.profile {i,j}
    have hd (i j) : D i j = D j i := by simp only [D,Set.pair_comm i j]
    let r := P.profile (insert x (↑S : Set ι)) - P.profile S
    have hr : 0 ≤ r := sub_nonneg.mpr (P.profile_mono (Set.subset_insert _ _))
    obtain ⟨A,ha,hb,hc⟩ := eliminate (r:=r) hR hf hx hd
      (fun u hu v hv => h (↑S) x u v hu hv)
    have ht : t ≤ cap W {x} := by
      obtain ⟨y,hy⟩ := hs
      refine hF _ ⟨singleton_nonempty _,singleton_subset_iff.mpr (mem_insert_self ..),?_⟩
      intro he
      exact hx ((mem_singleton.mp (he (mem_insert_of_mem hy))) ▸ hy)
    rw [coe_insert]
    have hh : 2*t*P.profile S ≤ cost W D - 2*r*cap W {x} := (ih A ha hb).trans hc
    have hl := mul_le_mul_of_nonneg_left ht hr
    unfold D r at hh
    unfold r at hl
    linarith only [hh,hl]

end CommonGeneratorThresholds.GraphSplit
