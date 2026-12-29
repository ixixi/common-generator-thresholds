module

public import CommonGeneratorThresholds.Upper

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv
open scoped Classical

variable {ι J D : Type} [Fintype J] [Nonempty ι] {n : ℕ}
  {I : ι → Type} {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
  {g : J → ∀ i, I i} {e : J × D ↪ Fin n}

def Private (L : Layout p z g e) :=
  ∀ a : Exterior e, ∀ i k, L.ref i a ≠ z i → L.ref k a ≠ z k → i = k

/-- Once private positions are unavailable, saturation on every single leg
forces all domains to be hit. -/
theorem private_complete (L : Layout p z g e) (hp : Private L) (hg : shared z g)
    {a : J → Tag e} (hc : compatible L g a) : complete g g a := by
  have h (r : J) : ∃ j, a r = Sum.inr j := by
    cases he : a r with
    | inr j => exact ⟨j,rfl⟩
    | inl b =>
      obtain ⟨i,hi,_⟩ := hg r (Classical.arbitrary ι)
      obtain ⟨k,hk,hki⟩ := hg r i
      have ht (i) (ha : active z g r i) : L.ref i b ≠ z i := by
        have hh := hc.2 r i ha
        rw [he] at hh
        exact fun h => ha (hh.trans h)
      exact (hki (hp b k i (ht k hk) (ht i hi))).elim
  choose F hF using h
  have he (r i) (hr : active z g r i) : g r i = g (F r) i := by
    have h := hc.2 r i hr
    rw [hF] at h
    exact h
  have hsur (i j) (hj : active z g j i) : ∃ r, F r = j ∧ active z g r i := by
    let f : {r // active z g r i} → {r // active z g r i} :=
      fun r => ⟨F r.val,fun h => r.property ((he _ _ r.property).trans h)⟩
    have hf : Function.Injective f := by
      intro r s h
      have he' : F r.val = F s.val := congrArg Subtype.val h
      exact Subtype.ext (hc.1 _ _ i (by rw [hF,hF,he']) r.property s.property)
    obtain ⟨r,hr⟩ := Finite.surjective_of_injective hf ⟨j,hj⟩
    exact ⟨r.val,congrArg Subtype.val hr,r.property⟩
  have hs : Function.Surjective F := by
    intro j
    obtain ⟨i,hi,_⟩ := hg j (Classical.arbitrary ι)
    obtain ⟨r,hr,_⟩ := hsur i j hi
    exact ⟨r,hr⟩
  have hi : Function.Injective F := Finite.injective_iff_surjective.mpr hs
  intro j
  obtain ⟨r,rfl⟩ := hs j
  refine ⟨r,hF _,funext fun i => ?_⟩
  by_cases hr : active z g r i
  · exact he r i hr
  by_cases hf : active z g (F r) i
  · obtain ⟨b,hb,hb'⟩ := hsur i _ hf
    exact (hr ((hi hb) ▸ hb')).elim
  exact (not_ne_iff.mp hr).trans (not_ne_iff.mp hf).symm

def Aligned (w : J → ι → Prop) (y : ι → J → D) :=
  ∀ j i k, w j i → w j k → y i j = y k j

omit [Fintype J] [Nonempty ι] in
theorem agree_iff {a : J → Tag e} (hc : complete g g a) [Fintype J] (y : ι → J → D) :
    agree z g y a ↔ Aligned (active z g) y := by
  constructor
  · intro h j i k hi hk
    obtain ⟨r,hr,he⟩ := hc j
    exact h r j hr i k (by simpa only [active,he] using hi) (by simpa only [active,he] using hk)
  intro h r j hr i k hi hk
  obtain ⟨b,hb,he⟩ := complete_full hc r
  have hj : b = j := Sum.inr.inj (hb.symm.trans hr)
  subst b
  exact h j i k (by simpa only [active,he] using hi) (by simpa only [active,he] using hk)

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {m : (∀ i, I i) → ℕ} {E : Tickets m × D ↪ Fin n}
  (L : Layout p z (J := Tickets m) Sigma.fst E)

/- The count in rel6, Factors.count_complete, with an arbitrary domain type. -/
omit [Nonempty ι] in
theorem tag_count :
    (Finset.univ.filter fun a : Tickets m → Tag E =>
      complete (J := Tickets m) Sigma.fst Sigma.fst a ∧ compatible L Sigma.fst a).card =
      ∏ v, (m v).factorial := by
  let S := Finset.univ.filter fun a : Tickets m → Tag E =>
    complete (J := Tickets m) Sigma.fst Sigma.fst a ∧ compatible L Sigma.fst a
  let A := ∀ v, Perm (Fin (m v))
  let F : A → S := fun σ => ⟨Sum.inr ∘ sigmaCongrRight σ,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by
      intro j
      obtain ⟨v,t⟩ := j
      exact ⟨⟨v,(σ v).symm t⟩,by simp,rfl⟩,
      fun _ _ _ he _ _ => (sigmaCongrRight σ).injective (Sum.inr.inj he),
      fun _ _ _ => rfl⟩⟩
  have hi : Function.Injective F := by
    intro σ τ h
    funext v
    apply Equiv.ext
    intro a
    have he : (⟨v,σ v a⟩ : Tickets m) = ⟨v,τ v a⟩ :=
      Sum.inr.inj (congrFun (congrArg Subtype.val h) ⟨v,a⟩)
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using he
  have hs : Function.Surjective F := by
    intro a
    have hc := (Finset.mem_filter.mp a.property).2.1
    have hf (v) (x : Fin (m v)) : ∃ y : Fin (m v), a.val ⟨v,x⟩ = Sum.inr ⟨v,y⟩ := by
      obtain ⟨⟨w,b⟩,ha,he⟩ := complete_full hc ⟨v,x⟩
      change v = w at he
      subst w
      exact ⟨b,ha⟩
    choose f hf using hf
    have hsur (v) : Function.Surjective (f v) := by
      intro t
      obtain ⟨⟨w,b⟩,ha,he⟩ := hc ⟨v,t⟩
      change w = v at he
      subst w
      refine ⟨b,?_⟩
      simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using Sum.inr.inj ((hf _ _).symm.trans ha)
    let σ := fun v => Equiv.ofBijective (f v) ⟨(Finite.injective_iff_surjective).mpr (hsur v),hsur v⟩
    exact ⟨σ,Subtype.ext (funext fun j => (hf j.1 j.2).symm)⟩
  have h := Fintype.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)
  simpa only [A,Fintype.card_coe,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin]
    using h.symm

theorem private_value (hp : Private L) (hg : shared z (M := Tickets m) Sigma.fst)
    (y : ι → Tickets m → D) :
    unlabelled p z ℚ m (fun i => L.word i (y i)) =
      if Aligned (incidenceGraph z m) y then 1 else 0 := by
  let c := ((∏ v, (m v).factorial : ℕ) : ℚ)
  have hn : c ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hn
  change (c • unlabelled p z ℚ m) _ = _
  rw [show c • unlabelled p z ℚ m = diagram p z ℚ m from (diagram_eq_factor p z ℚ m hg).symm,
    diagram,incidence_tags L _ y ℚ hg]
  split_ifs with h
  · rw [mul_one,Finset.sum_boole]
    unfold c
    rw [← tag_count L]
    congr 2
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ha => ⟨private_complete L hp hg ha.1,ha.1⟩,
      fun ha => ⟨ha.2,(agree_iff ha.1 _).mpr h⟩⟩
  rw [mul_zero]
  exact Finset.sum_eq_zero (fun a _ => ite_eq_right fun ha =>
    h ((agree_iff (private_complete L hp hg ha.1) _).mp ha.2))

end CommonGeneratorThresholds
