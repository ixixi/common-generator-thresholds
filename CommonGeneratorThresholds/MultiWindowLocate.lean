module

public import CommonGeneratorThresholds.MultiWindowModel

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [CharZero K] {Z : ∀ i, Reference (I i) h}

def locate (K : Type*) [Field K] [CharZero K] (q : Label Z) :
    ((∀ i, Fin (h+1) → I i) → K) →ₗ[K] ((marks q → Fin (h+1)) → K) where
  toFun X := trim (marks q) (Fin.last h) (localMap X (J := fun _ => Fin (h+1))
    (fun i t w => position K (q i) t (Pi.single w 1)))
  map_add' X Y := by funext y; simp [trim,localMap,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by funext y; simp [trim,localMap,Finset.mul_sum,mul_assoc]

theorem locate_bound (q : Label Z) (X : (∀ i, Fin (h+1) → I i) → K) :
    asymptoticRank (locate K q X) ≤ asymptoticRank X :=
  (trim_bound (marks q) (Fin.last h) (localMap X (J := fun _ => Fin (h+1))
    (fun i t w => position K (q i) t (Pi.single w 1)))).trans (localMap_asymptotic _ _)

theorem locate_atom (q r : Label Z) (t : ι → Fin (h+1)) (y : marks q → Fin (h+1)) :
    locate K q (atom K r t) y =
      if r = q then ∏ i : marks q, balance K (y i) (t i) else 0 := by
  change test (fun x => ∏ i, factor K (r i) (t i) (x i))
    (fun i w => position K (q i) (fill (Fin.last h) y i) (Pi.single w 1)) = _
  rw [test_pure (fun i => factor K (r i) (t i))]
  simp_rw [position_linear,position_factor]
  by_cases he : r = q
  · subst r
    simp only [ite_true]
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
    change ∏ i ∈ marks q, balance K (fill (Fin.last h) y i) (t i) = _
    rw [← Finset.prod_attach (marks q)]
    exact Finset.prod_congr rfl fun i _ => by simp [fill]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [DecidableEq ι] [CharZero K] in
theorem atom_perm (q : Label Z) (t : ι → Fin (h+1)) (σ : Perm (Fin (h+1))) :
    (fun x => atom K q t (fun i => x i ∘ σ)) = atom K q (σ ∘ t) := by
  funext x
  refine Finset.prod_congr rfl fun i _ => ?_
  cases q i <;> simp [factor,profile_perm]

theorem locate_symmetric (q : Label Z) {X : (∀ i, Fin (h+1) → I i) → K}
    (hi : Invariant X) (hx : X ∈ model K Z) : symmetricPosition (locate K q X) := by
  intro σ y
  have he : (fun x => X (fun i => x i ∘ σ)) = X := funext (hi σ)
  refine Eq.trans (congrArg (fun V => locate K q V (σ ∘ y)) he.symm) ?_
  clear hi he
  change X ∈ Submodule.span K _ at hx
  induction hx using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨r,w,rfl⟩ := hX
    unfold point
    rw [atom_perm,locate_atom,locate_atom]
    simp [balance]
  | zero => change locate K q 0 _ = locate K q 0 _; rw [map_zero]; rfl
  | add X Y _ _ hx hy =>
    have he : (fun x : ∀ i, Fin (h+1) → I i => (X+Y) (fun i => x i ∘ σ)) =
        (fun x : ∀ i, Fin (h+1) → I i => X (fun i => x i ∘ σ)) + (fun x : ∀ i, Fin (h+1) → I i => Y (fun i => x i ∘ σ)) := rfl
    rw [he,map_add,map_add,Pi.add_apply,Pi.add_apply,hx,hy]
  | smul c X _ hx =>
    have he : (fun x : ∀ i, Fin (h+1) → I i => (c • X) (fun i => x i ∘ σ)) =
        c • (fun x : ∀ i, Fin (h+1) → I i => X (fun i => x i ∘ σ)) := rfl
    rw [he,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,hx]

def readout (K : Type*) [Field K] [CharZero K] (q : Label Z) :
    ((∀ i, Fin (h+1) → I i) → K) →ₗ[K] ((marks q → Fin h) → K) where
  toFun X := contrast (locate K q X)
  map_add' X Y := by funext y; simp [contrast,test,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by funext y; simp [contrast,test,Finset.mul_sum,mul_assoc]

theorem readout_bound (q : Label Z) (X : (∀ i, Fin (h+1) → I i) → K) :
    asymptoticRank (readout K q X) ≤ asymptoticRank X :=
  (localMap_asymptotic (locate K q X) (J := fun _ => Fin h)
    (fun _ a t => vertex K t a)).trans (locate_bound _ _)

theorem readout_atom (q r : Label Z) (t : ι → Fin (h+1)) (x : marks q → Fin h) :
    readout K q (atom K r t) x =
      if r = q then ∏ i : marks q, vertex K (t i) (x i) else 0 := by
  change test (locate K q (atom K r t)) (fun i y => vertex K y (x i)) = _
  by_cases he : r = q
  · subst r
    have he : locate K q (atom K q t) =
        (fun y => ∏ i : marks q, balance K (y i) (t i)) := by funext y; simp [locate_atom]
    rw [he,test_pure (fun (i : marks q) y => balance K y (t i)),ite_eq_left rfl]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [vertex,mul_sub,Finset.sum_sub_distrib,balance,eq_comm]
  simp [test,locate_atom,he]

theorem readout_point (q r : Label Z) (x : marks q → Fin h) (y : marks r → Fin h) :
    readout K q (point K r y) x =
      if h : r = q then (if x = h ▸ y then 1 else 0) else 0 := by
  rw [point,readout_atom]
  by_cases he : r = q
  · subst r
    simp [fill,vertex,Finset.prod_boole,← funext_iff,eq_comm]
  simp [he]

theorem readout_basis (q r : Label Z) :
    readout K q (basisTerm K r) = if r = q then simplex K h ↥(marks q) else 0 := by
  have he : basisTerm K r = ∑ t, atom K r (fun _ => t) := by
    funext x
    simp [basisTerm,atom,Finset.sum_apply]
  funext x
  rw [he,map_sum,Finset.sum_apply]
  by_cases hx : r = q <;> simp [readout_atom,hx,simplex]

end CommonGeneratorThresholds.Multi
