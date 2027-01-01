module

public import CommonGeneratorThresholds.RawMask
public import OAI.LinearAlgebra.SpectralBooks.FinitePriceSpace
public import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
public import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- The array profile and the diagonal price of the finite placement
agree, even for singleton and empty supports. -/
theorem RawPoint.placement [Nontrivial ι] (P : RawPoint ι) (S : Finset ι) :
    letI := wirePseudoMetric P.toSite 1 (by norm_num)
    (finitePlacementPrices P.toSite 1 (by norm_num)).diagonal S = P.profile S := by
  let := wirePseudoMetric P.toSite 1 (by norm_num)
  by_cases h : S.Nonempty
  · let σ : Fin S.card ↪ ι := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hs (i : ι) : i ∈ S ↔ ∃ j, σ j = i := by
      constructor
      · intro hi
        exact ⟨S.equivFin ⟨i,hi⟩,by simp [σ]⟩
      rintro ⟨j,rfl⟩
      exact (S.equivFin.symm j).property
    rw [P.profile_mask S h, SpectralPlacementPrices.diagonal, ite_eq_left h]
    change 1 * Real.logb 2 (P.toSite.val (ofRaw ((Raw.diagonal (Fin S.card) ℚ (Fin 2)).group σ)) : ℝ)
        = _
    rw [Raw.ofRaw_group_diagonal_eq_mask σ S hs, one_mul]
  rw [SpectralPlacementPrices.diagonal,ite_eq_right h,RawPoint.profile,
    ite_eq_right (show ¬ (↑S : Set ι).Nonempty from h)]

theorem raw_marginal (P : RawPoint ι) (S : Set ι) (x u v : ι) (hu : u ∈ S) (hv : v ∈ S) :
    2 * (P.profile (insert x S) - P.profile S) + P.profile {u,v} ≤
      P.profile {x,u} + P.profile {x,v} := by
  let := P.vertices
  let := wirePseudoMetric P.toSite 1 (by norm_num)
  let W := finitePlacementPrices P.toSite 1 (by norm_num)
  have he (T : Finset ι) : W.diagonal T = P.profile T := P.placement _
  have hp (i j : ι) : dist i j = P.profile {i,j} := by
    rw [← W.diagonal_pair,he]
    simp
  have htri := W.diagonal_triangle_le_half_perimeter x u v
  rw [he,dist_comm v x,hp,hp,hp] at htri
  simp only [Finset.coe_insert,Finset.coe_singleton] at htri
  by_cases hx : x ∈ S
  · rw [Set.insert_eq_of_mem hx,sub_self,mul_zero,zero_add,← hp,← hp,← hp,dist_comm x u]
    exact dist_triangle u x v
  have hs : ({u,v} : Finset ι) ⊆ S.toFinset := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [Set.mem_toFinset]
    rcases hi with rfl|rfl
    · exact hu
    · exact hv
  have h := W.diminishingIncrements (Finset.insert_nonempty _ _) hs
    (show x ∉ S.toFinset by simpa using hx)
  rw [he,he,he,he] at h
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.coe_toFinset] at h
  linarith only [htri,h]

end CommonGeneratorThresholds
