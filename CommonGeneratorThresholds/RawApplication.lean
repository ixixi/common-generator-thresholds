module

public import CommonGeneratorThresholds.RawLabels

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests Filter
open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J]

abbrev SharedSupport (ι : Type) := {S : Set ι // ∀ i, ∃ k, k ∈ S ∧ k ≠ i}

def sharedLegs (ι : Type) (S : SharedSupport ι) : ι → Prop := S.val

variable {w : J → ι → Prop} {a : J → ℝ}

theorem grouped_price [DecidableEq ι] (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) (a : J → ℝ) :
    supportPrice (sharedLegs ι) (fun S => supportTotal w a S.val) = supportPrice w a := by
  funext p
  simp only [supportPrice,supportTotal,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let B : SharedSupport ι := ⟨w j,hw j⟩
  rw [Fintype.sum_eq_single B]
  · simp [sharedLegs,B]
  intro S h
  exact ite_eq_right (fun he => h (Subtype.ext (Eq.symm he)))

/-- Aggregate parallel labels before taking floors as in Definition 2.30. -/
theorem ZhouLaws.support_limit (Z : ZhouLaws) [DecidableEq ι] [Nontrivial ι]
    (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) (ha : ∀ j, 0 ≤ a j) :
    Tendsto (fun n : ℕ => Real.logb 2
      (rank (labelTensor (sharedLegs ι)
        (fun S => 2^⌊(n:ℝ)*supportTotal w a S.val⌋₊))) / n)
      atTop (nhds (realPriceMax w a)) := by
  have he : realPriceMax (sharedLegs ι) (fun S => supportTotal w a S.val) = realPriceMax w a := by
    unfold realPriceMax
    exact congrArg (fun F : Profile ι → ℝ => sSup (F '' rawProfiles ι)) (grouped_price hw a)
  rw [← he]
  exact Z.label_limit (w:=sharedLegs ι) (a:=fun S => supportTotal w a S.val)
    (fun S => S.property) (fun S => total_nonneg w ha S.val)

variable {κ : Type} [Fintype κ]

theorem ZhouLaws.retract_profile (Z : ZhouLaws) (P : RawPoint ι) (e : ι ↪ κ)
    (g : κ → ι) (hg : Function.LeftInverse g e) :
    ∃ Q : RawPoint κ, (∀ S, Q.profile S = P.profile (g '' S)) ∧
      (∀ S, Q.profile (e '' S) = P.profile S) ∧ Q.profile (Set.range e) = 1 := by
  obtain ⟨Q,hQ⟩ := Z.group_profile P g hg.surjective
  refine ⟨Q,hQ,?_,?_⟩
  · intro S
    rw [hQ,Set.image_image,show (fun x => g (e x)) = id from hg.comp_eq_id,Set.image_id]
  rw [hQ,← Set.range_comp,hg.comp_eq_id,Set.range_id,P.profile_full]

theorem ZhouLaws.extend_profile (Z : ZhouLaws) (P : RawPoint ι) (e : ι ↪ κ) :
    ∃ Q : RawPoint κ, ∀ S, Q.profile (e '' S) = P.profile S := by
  let := P.vertices
  obtain ⟨Q,_,hQ,_⟩ := Z.retract_profile P e _ (Function.leftInverse_invFun e.injective)
  exact ⟨Q,hQ⟩

theorem ZhouLaws.full_triangle (Z : ZhouLaws) (a b c f : ℝ) :
    IsGreatest ((fun p => pairCost p none (some false) (some true) a b c + f * p Set.univ) ''
      rawProfiles (Option Bool)) (rawTriangle a b c + f) := by
  have h := Z.triangle_max a b c
  constructor
  · obtain ⟨p,hp,he⟩ := h.1
    refine ⟨p,hp,?_⟩
    dsimp only at he ⊢
    rw [(zhou_spectral Z).one hp,mul_one,he]
  rintro _ ⟨p,hp,rfl⟩
  dsimp only
  rw [(zhou_spectral Z).one hp,mul_one]
  exact add_le_add_left (h.2 ⟨p,hp,rfl⟩) _

end CommonGeneratorThresholds
