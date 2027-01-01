module

public import InvariantTensorRank.Asymptotic
public import OAI.LinearAlgebra.SpectralBooks.StrassenRank

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {I : ι → Type} [∀ i, Fintype (I i)] (X : (∀ i, I i) → ℚ)

/-- A restriction of the size-n diagonal is exactly a length-n decomposition.
External scalar coefficients may be placed in a single fixed leg. -/
theorem site_diagonal_iff (n : ℕ) :
    (Raw.mk I inferInstance X).Restricts (Raw.diagonal ι ℚ (Fin n)) ↔
      Tensor.Decomposes X n := by
  have hd : (Raw.diagonal ι ℚ (Fin n)).coeff =
      Crossing.basisTensor (A := fun _ : ι => Fin n) (fun a : Fin n => fun _ => a) := by
    funext y
    simp only [Raw.diagonal, Crossing.basisTensor]
    congr!
  change Crossing.IsRestriction (A := fun _ : ι => Fin n) X (Raw.diagonal ι ℚ (Fin n)).coeff ↔ _
  rw [hd,Crossing.restriction_basisTensor_iff]
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨fun _ => 1, fun j i x => M i x j, fun x => by simpa using hM x⟩
  rintro ⟨a,u,hu⟩
  let i₀ := Classical.arbitrary ι
  refine ⟨fun i x j => (if i = i₀ then a j else 1) * u j i x, fun x => ?_⟩
  simp only [hu,Finset.prod_mul_distrib,Fintype.prod_ite_eq']

/-- The grouped power used in the rank sequence represents the semiring power,
including its zeroth term. -/
theorem site_ofRaw_power (n : ℕ) :
    ofRaw (Raw.mk (fun i => Fin n → I i) inferInstance (Tensor.power X n)) =
      ofRaw (Raw.mk I inferInstance X) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,← ofRaw_one]
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (fun i => Equiv.ofUnique (Fin 0 → I i) PUnit)
    intro x
    simp [Tensor.power,Raw.one]
  | succ n ih =>
    rw [pow_succ',← ih,← ofRaw_mul]
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (fun i => (Fin.consEquiv (fun _ : Fin (n+1) => I i)).symm)
    intro x
    exact Fin.prod_univ_succ (fun j => X (fun i => x i j))

theorem site_le_natCast_iff (n : ℕ) :
    ofRaw (Raw.mk I inferInstance X) ≤ (n : TensorClass.{0} ι ℚ) ↔
      Tensor.Decomposes X n := by
  rw [← ofRaw_diagonal_fin_eq_natCast,ofRaw_le_iff,site_diagonal_iff]

variable [DecidableEq ι]

/-- The least available diagonal size equals the rank defined by decompositions. -/
theorem site_rank_eq :
    SiteTensor.rank (ofRaw (Raw.mk I inferInstance X)) = Tensor.rank X := by
  apply le_antisymm
  · exact rank_le_of_le ((site_le_natCast_iff X _).mpr (Tensor.rank_spec X))
  · exact Tensor.rank_le ((site_le_natCast_iff X _).mp (le_rank _))

/-- This equality also covers powers of a zero array or of an empty format. -/
theorem site_rank_power_eq (n : ℕ) :
    SiteTensor.rank (ofRaw (Raw.mk I inferInstance X) ^ n) = Tensor.rank (Tensor.power X n) := by
  rw [← site_ofRaw_power,site_rank_eq]

/-- The infima use the same positive powers, ranks, and inverse exponents. -/
theorem site_asymptotic_eq :
    SiteTensor.asymptoticRank (ofRaw (Raw.mk I inferInstance X)) = Tensor.asymptoticRank X := by
  unfold SiteTensor.asymptoticRank Tensor.asymptoticRank
  apply iInf_congr
  intro n
  rw [site_rank_power_eq,Tensor.rootRank,Nat.cast_succ]

end CommonGeneratorThresholds
