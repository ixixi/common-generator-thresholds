module

public import CommonGeneratorThresholds.SchurAction

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

open Module Equiv
open scoped Matrix Classical TensorProduct DirectSum

/-- A decomposition of a model into copies of all the models forces the
diagonal multiplicity to be one as soon as the identity is present. -/
theorem simple_multiplicities {ι : Type} [Fintype ι] [DecidableEq ι] (f m : ι → ℕ) (i : ι)
    (hf : ∀ j, 0 < f j) (hi : 0 < m i)
    (hs : f i = ∑ j, f j * m j) (j : ι) :
    m j = if j = i then 1 else 0 := by
  have hle := Finset.single_le_sum (f := fun j => f j * m j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← hs] at hle
  have hm : m i = 1 := by
    have hi' := (Nat.mul_le_mul_left_iff (hf i)).mp
      (show f i * m i ≤ f i * 1 by simpa using hle)
    omega
  by_cases hji : j = i
  · simpa [hji] using hm
  rw [ite_eq_right hji]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hm, mul_one] at hs
  have hsum : ∑ k ∈ Finset.univ.erase i, f k * m k = 0 := by omega
  have hj := Finset.single_le_sum (f := fun k => f k * m k)
    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
  rw [hsum] at hj
  exact (Nat.eq_zero_of_le_zero hj |> Nat.mul_eq_zero.mp).resolve_left (hf j).ne'

variable {n d : ℕ} {F : (ℕ → ℕ) → ℕ} {ι : Type}
  {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]

/-- Split the direct sum in a rational basis and reindex partitions by their
padded row sequences. The same simple-module bases work for every alphabet. -/
theorem schur_decomposition_of_equiv [Fintype ι] (e : YoungLabel n ≃ ι)
    (R : ∀ i, Representation ℚ (Perm (Fin n)) (V i))
    (T : Representation ℚ (Perm (Fin n)) (schurPower ℚ n d))
    (hT : ∀ σ v, T σ v = schurPermutation ℚ d σ v)
    (E : (Representation.directSum fun i =>
      (R i).tprod (Representation.trivial ℚ (Perm (Fin n)) (W i))).Equiv T)
    (B : ∀ x : YoungLabel n, Basis (Fin (F x.val)) ℚ (V (e x)))
    (C : ∀ x : YoungLabel n, Basis (Fin (schurMultiplicity ℚ x d)) ℚ (W (e x))) :
    SchurDecomposition (F := F) (n := n) (fun x => actionMatrix (R (e x)) (B x)) d := by
  let D := DirectSum.linearEquivFunOnFintype ℚ ι (fun i => V i ⊗[ℚ] W i)
  let P := LinearEquiv.piCongrLeft ℚ (fun i => V i ⊗[ℚ] W i) e
  let A := LinearEquiv.piCongrRight fun x => schurBlockCoordinates (B x) (C x)
  refine ⟨E.symm.toLinearEquiv.trans (D.trans (P.symm.trans A)), ?_⟩
  intro σ v
  rw [← hT]
  funext x j
  have he := Representation.IntertwiningMap.isIntertwining T _ E.symm.toIntertwiningMap σ v
  simp only [LinearEquiv.trans_apply, Representation.Equiv.toLinearEquiv_apply, he]
  exact schurBlockCoordinates_action (R (e x)) (B x) (C x) σ
    (E.symm.toIntertwiningMap v (e x)) j

end CommonGeneratorThresholds
