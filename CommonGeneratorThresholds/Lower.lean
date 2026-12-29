module

public import CommonGeneratorThresholds.Panel

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests
open scoped Classical
universe u

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype J] {n q : ℕ}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {z : ∀ i, I i} {g : J → ∀ i, I i} {m : (∀ i, I i) → ℕ} {s : ℝ}

def Dummies (d : Fin q) (w : J → ι → Prop) (i : ι) (y : J → Fin q) :=
  ∀ j, ¬ w j i → y j = d

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype J] in
theorem aligned_iff (d : Fin q) {w : J → ι → Prop} (hw : ∀ j, ∃ i, w j i)
    (y : ι → J → Fin q) :
    (∃ a, (fun i => view d w i a) = y) ↔
      (∀ i, Dummies d w i (y i)) ∧ Aligned w y := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨fun i j hj => ite_eq_right hj,fun j _ _ hi hk => (ite_eq_left hi).trans (ite_eq_left hk).symm⟩
  rintro ⟨hd,ha⟩
  choose l hl using hw
  refine ⟨fun j => y (l j) j,?_⟩
  funext i j
  by_cases hi : w j i
  · exact (ite_eq_left hi).trans (ha j _ _ (hl j) hi)
  exact (ite_eq_right hi).trans (hd i j hi).symm

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [∀ i, Fintype (I i)] in
theorem selection_injective (E : (J ⊕ Sigma (Extras z)) × Fin q ↪ Fin n) (d : Fin q) (i : ι)
    {a b : Extras z i → Fin q} {x y : J → Fin q}
    (hx : Dummies d (active z g) i x) (hy : Dummies d (active z g) i y)
    (he : rowWord z g E i a x = rowWord z g E i b y) : a = b ∧ x = y := by
  refine ⟨panel_injective z g E d i
    ((row_profile z g E i a x d).symm.trans ((congrArg profile he).trans
      (row_profile z g E i b y d))),?_⟩
  funext j
  by_cases hj : active z g j i
  · have hh := congrFun he (domains z E (j,x j))
    rw [row_inside,row_inside,ite_eq_left rfl] at hh
    by_contra hn
    rw [ite_eq_right hn] at hh
    exact hj hh
  exact (hx j hj).trans (hy j hj).symm

def selected (z : ∀ i, I i) (g : J → ∀ i, I i)
    (E : (J ⊕ Sigma (Extras z)) × Fin q ↪ Fin n) (d : Fin q)
    (i : ι) (x : (Extras z i → Fin q) × (J → Fin q)) (w : Fin n → I i) : ℚ :=
  if Dummies d (active z g) i x.2 ∧ w = rowWord z g E i x.1 x.2 then 1 else 0

omit [Nonempty ι] [Fintype J] in
theorem selected_apply [DecidableEq J] (E : (J ⊕ Sigma (Extras z)) × Fin q ↪ Fin n)
    (d : Fin q) (X : (∀ i, Fin n → I i) → ℚ)
    (x : ∀ i, (Extras z i → Fin q) × (J → Fin q)) :
    localMap X (selected z g E d) x =
      if ∀ i, Dummies d (active z g) i (x i).2 then
        X (fun i => rowWord z g E i (x i).1 (x i).2) else 0 := by
  unfold localMap
  split_ifs with h
  · rw [Fintype.sum_eq_single (fun i => rowWord z g E i (x i).1 (x i).2)]
    · simp [selected,h]
    intro y hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right (fun he => hi he.2)))
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero
    (Finset.mem_univ i) (ite_eq_right fun he => hi he.1))

variable (E : (Tickets m ⊕ Sigma (Extras z)) × Fin q ↪ Fin n) (d : Fin q)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] in
theorem panel_feasible (a : ∀ i, Extras z i → Fin q) :
    feasible (fun i => panelProfile z Sigma.fst E d i (a i)) z m := by
  refine ⟨fun i => (panel z Sigma.fst E d a).word i (fun _ => d),
    fun j => domains z E (j,d), ?_,?_⟩
  · intro j k _ h _ _
    exact (Prod.mk.inj ((domains z E).injective h)).1
  intro j i _
  rw [(panel z Sigma.fst E d a).inside,ite_eq_left rfl]

omit [Nonempty ι] [DecidableEq ι] in
theorem agreement_value {w : J → ι → Prop} (hw : ∀ j, ∃ i, w j i)
    (d : Fin q) (y : ι → J → Fin q) :
    broadcast d w ℚ y = if (∀ i, Dummies d w i (y i)) ∧ Aligned w y then 1 else 0 := by
  rw [broadcast_value _ _ hw]
  have h := aligned_iff d hw y
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (h.mp h₁)).elim
  · exact (h₁ (h.mpr h₂)).elim
  rfl

theorem selected_joint (hg : shared z (M := Tickets m) Sigma.fst)
    (a : ∀ i, Extras z i → Fin q) :
    joint (fun i => Extras z i → Fin q) (sharing d z ℚ m) a =
    localMap (allIncidences ℚ n z m (fun i => panelProfile z Sigma.fst E d i (a i)))
      (selected z Sigma.fst E d) := by
  funext x
  let y := fun i => (x i).2
  let b := fun i => (x i).1
  let p := fun i => panelProfile z Sigma.fst E d i (a i)
  let u := fun i => rowWord z Sigma.fst E i (b i) (y i)
  rw [selected_apply, joint]
  have hG : sharing d z ℚ m y =
      if (∀ i, Dummies d (incidenceGraph z m) i (y i)) ∧ Aligned (incidenceGraph z m) y
      then 1 else 0 := agreement_value (incident hg) d y
  have he : allIncidences ℚ n z m p u =
      if b = a ∧ Aligned (incidenceGraph z m) y then 1 else 0 := by
    by_cases hba : b = a
    · subst a
      have hv := congrFun (unpad p (unlabelled p z ℚ m))
        (fun i => (panel z Sigma.fst E d b).word i (y i))
      change allIncidences ℚ n z m p u = _ at hv
      rw [hv,private_value _ (panel_private _ _ _ _ _) hg]
      simp
    have hn : (fun i => profile (u i)) ≠ p := by
      intro he
      apply hba
      funext i
      exact panel_injective z Sigma.fst E d i
        ((row_profile z Sigma.fst E i _ (y i) d).symm.trans (congrFun he i))
    rw [allIncidences,pad_apply,dite_eq_right hn,ite_eq_right (fun h => hba h.1)]
  rw [hG,he]
  by_cases heq : b = a <;> by_cases hd : ∀ i, Dummies d (incidenceGraph z m) i (y i) <;>
    dsimp only [b,y,incidenceGraph] at heq hd ⊢ <;> simp [heq,hd]

include E in
theorem star_slices_lower (hn : 0 < n) (hg : (z,m) ∈ groups I s) :
    rank (broadcast d (plusGraph z m) ℚ) ≤ wordCost.{u} I n ((n:ℝ)^s) := by
  let X := fun a : ∀ i, Extras z i → Fin q =>
    allIncidences ℚ n z m (fun i => panelProfile z Sigma.fst E d i (a i))
  have hl : Submodule.span ℚ (Set.range X) ≤ hull (fullFamily.{u} I n) ((n:ℝ)^s) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact incidence_mem_hull hn hg
  have hh := slice_transport X _ id _ (selected_joint E d hg.1)
  obtain ⟨S,⟨hp,hs⟩,hc⟩ := commonCost_spec (hull (fullFamily.{u} I n) ((n:ℝ)^s))
  rw [← (star_ranks ℚ (Extras z) d (incident hg.1)).1]
  exact hh.trans ((rank_of_slices_le X S ⟨hp,hl.trans hs⟩).trans_eq hc)

end CommonGeneratorThresholds
