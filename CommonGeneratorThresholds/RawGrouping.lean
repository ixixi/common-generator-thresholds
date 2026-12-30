module

public import CommonGeneratorThresholds.ZhouLaws

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests
open scoped Classical

variable {ι κ : Type} {I J : ι → Type}

abbrev GroupDigits (g : ι → κ) (I : ι → Type) (v : κ) :=
  ∀ i : {i // g i = v}, I i.val

def rawGroupEquiv (g : ι → κ) (I : ι → Type) :
    (∀ i, I i) ≃ (∀ v, GroupDigits g I v) where
  toFun x _ i := x i.val
  invFun x i := x (g i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext v i
    rcases i with ⟨i,rfl⟩
    rfl

def groupInclusion (g : ι → κ) (I J : ι → Type) (v : κ) :
    (GroupDigits g I v ⊕ GroupDigits g J v) → GroupDigits g (fun i => I i ⊕ J i) v
  | .inl x => fun i => .inl (x i)
  | .inr y => fun i => .inr (y i)

theorem groupInclusion_injective (g : ι → κ) (hg : Function.Surjective g)
    (I J : ι → Type) (v : κ) : Function.Injective (groupInclusion g I J v) := by
  obtain ⟨j,hj⟩ := hg v
  rintro (x|y) (u|w) h
  · exact congrArg Sum.inl (funext fun i => Sum.inl.inj (congrFun h i))
  · exact (Sum.inl_ne_inr (congrFun h ⟨j,hj⟩)).elim
  · exact (Sum.inr_ne_inl (congrFun h ⟨j,hj⟩)).elim
  · exact congrArg Sum.inr (funext fun i => Sum.inr.inj (congrFun h i))

variable [Fintype ι] [Fintype κ] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem grouped_add (g : ι → κ) (X : (∀ i, I i) → ℚ) (Y : (∀ i, J i) → ℚ) :
    groupedArray g (arraySum X Y) =
      fun y => ∑ x, if (fun v => groupInclusion g I J v (x v)) = y then
        arraySum (groupedArray g X) (groupedArray g Y) x else 0 := by
  funext y
  simp only [groupedArray,arraySum,ite_add_zero,Finset.sum_add_distrib,Finset.ite_sum_zero]
  congr 1
  · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Fintype.sum_equiv (rawGroupEquiv g I) _ _ (fun a => ?_)
    rw [Fintype.sum_eq_single (fun v => Sum.inl (rawGroupEquiv g I a v))]
    · rw [ite_eq_left rfl]
      exact if_congr (rawGroupEquiv g (fun i => I i ⊕ J i)).eq_symm_apply rfl rfl
    intro b hb
    simp [hb.symm]
  · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Fintype.sum_equiv (rawGroupEquiv g J) _ _ (fun a => ?_)
    rw [Fintype.sum_eq_single (fun v => Sum.inr (rawGroupEquiv g J a v))]
    · rw [ite_eq_left rfl]
      exact if_congr (rawGroupEquiv g (fun i => I i ⊕ J i)).eq_symm_apply rfl rfl
    intro b hb
    simp [hb.symm]


omit [∀ i, Fintype (J i)] in
theorem grouped_restriction (g : ι → κ) (X : (∀ i, I i) → ℚ)
    (M : ∀ i, J i → I i → ℚ) :
    groupedArray g (localMap X M) =
    localMap (groupedArray g X)
      (fun v (y : GroupDigits g J v) x => ∏ i, M i.val (y i) (x i)) := by
  funext y
  unfold groupedArray localMap
  refine Fintype.sum_equiv (rawGroupEquiv g I) _ _ (fun a => ?_)
  congr 1
  rw [← Fintype.prod_fiberwise g]
  refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => ?_))
  rcases i with ⟨i,rfl⟩
  rfl

theorem grouped_bound (P : RawPoint κ) (g : ι → κ) (X : (∀ i, I i) → ℚ)
    (M : ∀ i, J i → I i → ℚ) :
    P.eval (groupedArray g (localMap X M)) ≤ P.eval (groupedArray g X) := by
  rw [grouped_restriction]
  apply P.restriction


theorem raw_grouping (P : RawPoint κ) (g : ι → κ) (hg : Function.Surjective g) :
    ∃ Q : RawPoint ι, ∀ {I : ι → Type} [∀ i, Fintype (I i)] (X : (∀ i, I i) → ℚ),
      Q.eval X = P.eval (groupedArray g X) := by
  let := P.vertices
  refine ⟨{
    vertices := Function.Surjective.nontrivial hg
    eval := fun X => P.eval (groupedArray g X)
    nonneg := fun X => P.nonneg _
    zero := P.zero
    constant := ?_
    additive_nonzero := ?_
    binary_nonzero := ?_
    restriction := ?_ },fun _ => rfl⟩
  · let e (v : κ) : GroupDigits g (fun _ => Unit) v ≃ Unit := Equiv.ofUnique _ _
    exact (P.reindex (fun _ : κ → Unit => (1 : ℚ)) e).trans P.constant
  · intro I J _ _ X Y _ _
    rw [grouped_add g X Y,P.extension _ _ (groupInclusion_injective g hg _ _),P.additive]
  · intro I J _ _ X Y _ _
    let e (v : κ) : GroupDigits g (fun i => I i × J i) v ≃ GroupDigits g I v × GroupDigits g J v :=
      ⟨fun x => (fun i => (x i).1, fun i => (x i).2),fun x i => (x.1 i,x.2 i),
       fun _ => rfl,fun _ => rfl⟩
    exact (P.reindex (box (groupedArray g X) (groupedArray g Y)) e).trans (P.binary _ _)
  let d₀ : DecidableEq ι := inferInstance
  intro d I J _ _ X M
  have hd : d = d₀ := Subsingleton.elim _ _
  subst d
  exact grouped_bound P g X M

end CommonGeneratorThresholds
