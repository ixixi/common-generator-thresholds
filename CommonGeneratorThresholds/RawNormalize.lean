module

public import CommonGeneratorThresholds.RawPadding
public import CommonGeneratorThresholds.RawGrouping
public import OAI.LinearAlgebra.SpectralBooks.SubsetNormalizedPoint

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds

open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical NNReal

section
variable {S O : Type} [Fintype S] [Fintype O] [Nontrivial S]

/-- The binary shared label on the entire site set is the natural number two. -/
theorem site_bit_full (S : Type) [Fintype S] [Nontrivial S] :
    ofRaw (⟨fun _ => Bool,inferInstance,sharedBit Set.univ⟩ : Raw S ℚ) =
      ((2 : ℕ) : TensorClass.{0} S ℚ) := by
  have h : sharedBit (Set.univ : Set S) = (Raw.diagonal S ℚ Bool).coeff := by
    funext x
    have e : copyBit (Set.univ : Set S) = (fun b _ => b) := by funext b s; simp [copyBit]
    simp only [sharedBit,signals,e,Raw.diagonal]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with h g g
    · rfl
    · exact (g h.symm).elim
    · exact (h g.symm).elim
    · rfl
  rw [h]
  exact (ofRaw_diagonal_eq_natCast S ℚ Bool).trans (by simp)

/-- The binary exponent used in the normalization theorem is exactly the original
price on the occupied sites. -/
theorem RawPoint.site_exponent (P : RawPoint (S ⊕ O)) :
    subsetDiagonalExponent P.toSite =
      P.profile ((Sum.inl : S → S ⊕ O) '' Set.univ) := by
  rw [profile, ite_eq_left (Set.univ_nonempty.image _), ← P.padded_bit]
  have e : ofRaw (Raw.supportDiagonal S O ℚ (Fin 2)) =
      withTrivialHom O (ofRaw (⟨fun _ => Bool,inferInstance,sharedBit Set.univ⟩ : Raw S ℚ)) := by
    rw [site_bit_full,withTrivialHom_natCast]
    rfl
  unfold subsetDiagonalExponent
  rw [e]
  rfl

theorem RawPoint.normalize_sum (P : RawPoint (S ⊕ O))
    (h : 0 < P.profile ((Sum.inl : S → S ⊕ O) '' Set.univ)) :
    ∃ Q : RawPoint S, ∀ B : Set S, P.profile ((Sum.inl : S → S ⊕ O) '' B) =
      P.profile ((Sum.inl : S → S ⊕ O) '' Set.univ) * Q.profile B := by
  rw [← P.site_exponent] at h
  refine ⟨fromSite (normalizedSubsetPoint P.toSite h),fun B => ?_⟩
  rw [← P.site_exponent]
  by_cases hB : B.Nonempty
  · rw [profile,profile,ite_eq_left (hB.image _),ite_eq_left hB,← P.padded_bit]
    have hprice := normalizedSubsetPoint_price P.toSite h
      (ofRaw (⟨fun _ => Bool,inferInstance,sharedBit B⟩ : Raw S ℚ)) 1
    rw [one_mul,one_mul] at hprice
    exact hprice
  simp [profile,Set.image_nonempty,hB]

end

/-- Relabel the occupied sites and their complement, including the case of
an empty complement. The empty subset keeps price zero. -/
theorem raw_normalize {ι : Type} [Fintype ι] (P : RawPoint ι)
    (S : Set ι) [Fintype S] [Nontrivial S] : 0 < P.profile S →
      ∃ Q : RawPoint S, ∀ B : Set S, P.profile (Subtype.val '' B) = P.profile S * Q.profile B := by
  intro h
  let g := Equiv.Set.sumCompl S
  obtain ⟨R,hR⟩ := raw_grouping P g g.surjective
  have he (B : Set S) : R.profile ((Sum.inl : S → S ⊕ (Sᶜ : Set ι)) '' B) =
      P.profile (Subtype.val '' B) := by
    unfold RawPoint.profile
    simp only [hR,P.grouped_bit,Set.image_nonempty,Set.image_image]
    rfl
  have hf : R.profile ((Sum.inl : S → S ⊕ (Sᶜ : Set ι)) '' Set.univ) = P.profile S := by
    rw [he, Set.image_univ, Subtype.range_coe]
  obtain ⟨Q,hQ⟩ := R.normalize_sum (hf.symm ▸ h)
  exact ⟨Q,fun B => by rw [← he, hQ, hf]⟩

end CommonGeneratorThresholds
