module

public import CommonGeneratorThresholds.SchurTensor
public import CommonGeneratorThresholds.WeylDimension

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

variable {F : (ℕ → ℕ) → ℕ}

/-- The degrees appearing in the threshold formula are the dimensions of
the rational Specht modules with the corresponding partition labels. -/
theorem partitionDegree_eq_spechtModule {n : ℕ} (x : YoungLabel n) :
    partitionDegree n x = Module.finrank ℚ (TauCeti.spechtModule x.property.partition) := by
  rw [degree_known tableau_degrees n, Function.comp_apply, x.property.tableauDegree_eq,
    TauCeti.finrank_spechtModule, x.property.ofPartition_partition]

/-- The decomposition holds with a single action at each tensor degree,
including zero multiplicities and alphabets with a single letter. -/
theorem schur_decomposition (H : YoungDegrees F) (n d : ℕ) :
    SchurDecomposition (rationalYoungAction H n) d :=
  rationalYoungAction_decomposition H n d fun x =>
    schurMultiplicity_eq_weylModule ℚ x d

/-- Schur--Weyl in the rational coordinates of the matrix threshold theorem. -/
theorem schur_weyl (H : YoungDegrees F) : SchurWeyl F :=
  ⟨weyl_character, fun n _ =>
    ⟨rationalYoungAction H n, rationalYoungAction_complex H n,
      fun d _ => schur_decomposition H n d⟩⟩

theorem tableau_schur_weyl : SchurWeyl tableauDegree :=
  schur_weyl tableau_degrees

end CommonGeneratorThresholds
