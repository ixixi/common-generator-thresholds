module

public import CommonGeneratorThresholds.MultiWindowProject

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

universe u
variable {I : ι → Type} [∀ i, Fintype (I i)]

/-- Every independent kernel witness forces an additional generator. -/
theorem kernel_bound {J : Type} [Fintype J] (A B : Submodule ℚ ((∀ i, I i) → ℚ)) (hab : A ≤ B)
    (π : ((∀ i, I i) → ℚ) →ₗ[ℚ] ((∀ i, I i) → ℚ))
    (hr : ∀ x, rank (π x) ≤ rank x) (ha : ∀ x ∈ A, π x = x)
    (Y : J → (∀ i, I i) → ℚ) (hb : ∀ j, Y j ∈ B) (hk : ∀ j, π (Y j) = 0)
    (hy : LinearIndependent ℚ Y) :
    commonCost A + Fintype.card J ≤ commonCost B := by
  obtain ⟨S,⟨hp,hs⟩,hc⟩ := commonCost_spec B
  let T := Submodule.span ℚ (S : Set ((∀ i, I i) → ℚ))
  let F := π.domRestrict T
  have he : LinearMap.range F = Submodule.span ℚ (π '' (S : Set _)) := by
    rw [show F = π.domRestrict T by rfl,LinearMap.range_domRestrict]
    exact Submodule.map_span _ _
  obtain ⟨s,hsub,hcard,hspan,hi⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (π '' (S : Set _))
  have hu : commonCost A ≤ finrank ℚ (LinearMap.range F) := by
    rw [he,← hcard]
    apply commonCost_le
    constructor
    · intro y h
      obtain ⟨x,hx,rfl⟩ := hsub h
      refine le_antisymm ((hr x).trans_eq (hp x hx)) (Nat.one_le_iff_ne_zero.mpr ?_)
      exact fun hh => hi.ne_zero h ((rank_zero_iff _).mp hh)
    rw [hspan,← he]
    intro x hx
    exact ⟨⟨x,hs (hab hx)⟩,ha x hx⟩
  let v : J → LinearMap.ker F := fun j => ⟨⟨Y j,hs (hb j)⟩,hk j⟩
  have hv : LinearIndependent ℚ v :=
    LinearIndependent.of_comp (T.subtype.comp (LinearMap.ker F).subtype) hy
  have hpos := hv.fintype_card_le_finrank
  have hle := F.finrank_range_add_finrank_ker.le.trans (finrank_span_finset_le_card _)
  rw [hc] at hle
  exact (Nat.add_le_add hu hpos).trans hle

/-- A nonzero kernel witness forces at least one extra generator. -/
theorem kernel_jump (A B : Submodule ℚ ((∀ i, I i) → ℚ)) (hab : A ≤ B)
    (π : ((∀ i, I i) → ℚ) →ₗ[ℚ] ((∀ i, I i) → ℚ))
    (hr : ∀ x, rank (π x) ≤ rank x) (ha : ∀ x ∈ A, π x = x)
    {Y : (∀ i, I i) → ℚ} (hb : Y ∈ B) (hk : π Y = 0) (hy : Y ≠ 0) :
    commonCost A < commonCost B := by
  have hi : LinearIndependent ℚ (fun _ : Unit => Y) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    simpa [hy] using hc
  have h := kernel_bound A B hab π hr ha _ (fun _ => hb) (fun _ => hk) hi
  simpa using h

variable [∀ i, DecidableEq (I i)] (Z : ∀ i, Reference (I i) h)

theorem project_rows (X : (∀ i, Fin (h+1) → I i) → ℚ) (i : ι)
    (x : ∀ i, Fin (h+1) → I i) :
    row (project Z X) i x ∈ LinearMap.range (coordMap ℚ true (Z i)) := by
  let u := fun j (t : Fin (h+1) → I j) =>
    localProj (Z j) (@Pi.single (Fin (h+1) → I j) (fun _ => ℚ) _ (fun a b => Classical.propDecidable (a = b)) t 1)
  let a := fun y => X y * ∏ j ∈ Finset.univ.erase i, u j (y j) (x j)
  have he : row (project Z X) i x = ∑ y, a y • u i (y i) := by
    funext t
    change localMap X (J := fun j => Fin (h+1) → I j) (fun j w v => u j v w)
      (Function.update x i t) = _
    rw [localMap,Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self,Pi.smul_apply,
      smul_eq_mul,← mul_assoc]
    unfold a
    exact congrArg (· * _) (congrArg (X y * ·) (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]))
  rw [he]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (local_range _ _)

theorem project_basis (q : Label Z) : project Z (basisTerm ℚ q) = basisTerm ℚ q := by
  have he : basisTerm ℚ q = ∑ t, atom ℚ q (fun _ => t) := by
    funext x
    simp [basisTerm,atom,Finset.sum_apply]
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  funext x
  change induce (atom ℚ q (fun _ => t)) (fun i => localProj (Z i)) x = _
  let _ : ∀ i, DecidableEq (Fin (h+1) → I i) := fun _ a b => Classical.propDecidable (a=b)
  change test (fun y => ∏ i, factor ℚ (q i) t (y i)) (fun i y => localProj (Z i) (Pi.single y 1) (x i)) = _
  rw [test_pure (fun i => factor ℚ (q i) t)]
  refine Finset.prod_congr rfl fun i _ => ?_
  let f := factor ℚ (q i) t
  have h : (∑ y, f y • Pi.single y (1:ℚ)) = f := by
    funext w
    simp [Finset.sum_apply,Pi.single_apply]
  have hm := congrArg (fun v => localProj (Z i) v (x i)) h
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hm
  exact hm.trans (congrFun (local_fixed _ (factor_coord (q i) t)) _)

theorem project_hull [∀ i, Nonempty (I i)] (HS : MatrixSpectrumInput)
    (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    {s : ℝ} (hs : 1 ≤ s) (hu : s < secondDegree (h+1))
    (X : (∀ i, Fin (h+1) → I i) → ℚ) (hx : X ∈ hull (fullFamily.{u} I (h+1)) s) :
    project Z X = X := by
  rw [window_hull Z HS hn hd hs hu,window] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨q,rfl⟩ := hy
    exact project_basis Z q.val
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add,h1,h2]
  | smul _ _ _ h => rw [map_smul,h]

end CommonGeneratorThresholds.Multi
