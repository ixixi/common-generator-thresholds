module

public import CommonGeneratorThresholds.VerifiedSpectrum
public import CommonGeneratorThresholds.VerifiedMulti

@[expose] public section

/-! Witnesses and direct corollaries for the finite transitions and the spectral comparison. -/
noncomputable section
namespace CommonGeneratorThresholds.Verified
open InvariantTensorRank Tensor Word Requests Multi
open scoped Classical
universe u

section
variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
  {n h : ℕ}

theorem partition_upper (hn : 0 < n) (t : ℝ) :
    let _ := allPartitions n
    let f := partitionDegree n
    let b := partitionMult I n
    wordCost.{u} I n t ≤
      ∑ l ∈ Finset.univ.filter (fun l => (f l : ℝ) ≤ t ∧ ∀ i, 0 < b l i),
        multRank (b l false) (f l) (b l true) := by
  let _ := allPartitions n
  obtain ⟨D⟩ := rational_coordinates (I := I) tableau_degrees tableau_schur_weyl hn
  exact schur_support_upper D t

variable [∀ i, DecidableEq (I i)] (Z : ∀ i, Reference (I i) h)

theorem sharp_witness (hn : 9 ≤ h+1)
    (hd : ∀ i, 1 < Fintype.card (I i))
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ h+1) :
    ∃ X, Invariant X ∧ rank X = secondDegree (h+1) ∧ X ∉ LinearMap.range (morph ℚ Z) :=
  CommonGeneratorThresholds.sharp_witness Z spectrum hn hd hu
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (e : Bool ↪ ι)

theorem pair_outside (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (hl : ∀ b, 1 < Fintype.card (I (e b)))
    (Z : ∀ i, Reference (I i) h) :
    ∃ Y : (∀ i, Fin (h+1) → I i) → ℚ, Invariant Y ∧ rank Y ≤ secondDegree (h+1) ∧
      project Z Y ≠ Y :=
  Multi.pair_outside e spectrum hn hd hl Z

theorem multi_jump (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (hl : ∀ b, 1 < Fintype.card (I (e b)))
    {s : ℝ} (hs : 1 ≤ s) (hu : s < secondDegree (h+1)) :
    wordCost.{u} I (h+1) s < wordCost.{u} I (h+1) (secondDegree (h+1)) :=
  Multi.multi_jump e spectrum hn hd hl hs hu
end

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem retract_profile (P : RawPoint ι) (e : ι ↪ κ)
    (g : κ → ι) (hg : Function.LeftInverse g e) :
    ∃ Q : RawPoint κ, (∀ S, Q.profile S = P.profile (g '' S)) ∧
      (∀ S, Q.profile (e '' S) = P.profile S) ∧ Q.profile (Set.range e) = 1 :=
  zhou_laws.retract_profile P e g hg

theorem extend_profile (P : RawPoint ι) (e : ι ↪ κ) :
    ∃ Q : RawPoint κ, ∀ S, Q.profile (e '' S) = P.profile S :=
  zhou_laws.extend_profile P e
end

end CommonGeneratorThresholds.Verified
