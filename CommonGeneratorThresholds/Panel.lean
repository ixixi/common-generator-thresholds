module

public import CommonGeneratorThresholds.Private

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv
open scoped Classical

variable {ι J : Type} {n q : ℕ} {I : ι → Type} (z : ∀ i, I i)
  (g : J → ∀ i, I i) (E : (J ⊕ Sigma (Extras z)) × Fin q ↪ Fin n)

def domains : J × Fin q ↪ Fin n :=
  ⟨fun x => E (.inl x.1,x.2), by
    intro x y h
    have he := Prod.mk.inj (E.injective h)
    exact Prod.ext (Sum.inl.inj he.1) he.2⟩

def pockets (i : ι) : Extras z i × Fin q ↪ Fin n :=
  ⟨fun x => E (.inr ⟨i,x.1⟩,x.2), by
    intro x y h
    have he := Prod.mk.inj (E.injective h)
    exact Prod.ext (by simpa using Sum.inr.inj he.1) he.2⟩

theorem separated (i : ι) (x : Extras z i × Fin q) :
    pockets z E i x ∉ Set.range (domains z E) := by
  rintro ⟨y,hy⟩
  cases (Prod.mk.inj (E.injective hy)).1

def background (i : ι) (a : Extras z i → Fin q) : Fin n → I i :=
  Function.extend (pockets z E i) (fun x => if x.2 < a x.1 then x.1.val else z i) (fun _ => z i)

def rowWord (i : ι) (a : Extras z i → Fin q) (y : J → Fin q) : Fin n → I i :=
  Function.extend (domains z E) (fun x => if x.2 = y x.1 then g x.1 i else z i)
    (background z E i a)

theorem row_inside (i : ι) (a : Extras z i → Fin q) (y : J → Fin q) (j : J) (b : Fin q) :
    rowWord z g E i a y (domains z E (j,b)) = if b = y j then g j i else z i :=
  (domains z E).injective.extend_apply _ _ _

theorem row_outside (i : ι) (a : Extras z i → Fin q) (y : J → Fin q) (x : Fin n)
    (h : x ∉ Set.range (domains z E)) :
    rowWord z g E i a y x = background z E i a x := Function.extend_apply' _ _ _ h

theorem row_pocket (i : ι) (a : Extras z i → Fin q) (y : J → Fin q)
    (b : Extras z i) (k : Fin q) :
    rowWord z g E i a y (pockets z E i (b,k)) = if k < a b then b.val else z i := by
  rw [row_outside z g E _ _ _ _ (separated z E i _)]
  exact (pockets z E i).injective.extend_apply _ _ _

theorem row_profile (i : ι) (a : Extras z i → Fin q) (y : J → Fin q) (d : Fin q) :
    profile (rowWord z g E i a y) = profile (rowWord z g E i a (fun _ => d)) := by
  have he : rowWord z g E i a y = rowWord z g E i a (fun _ => d) ∘ shift (domains z E) d y := by
    funext x
    by_cases h : x ∈ Set.range (domains z E)
    · obtain ⟨⟨j,b⟩,rfl⟩ := h
      rw [Function.comp_apply,shift_apply,row_inside,row_inside]
      rw [show (fun a b : Fin q => Classical.propDecidable (a = b)) = instDecidableEqFin q from Subsingleton.elim _ _]
      have hh : swap d (y j) b = d ↔ b = y j := by
        rw [← (swap d (y j)).injective.eq_iff (a := b) (b := y j),swap_apply_right]
      exact if_congr hh.symm rfl rfl
    rw [Function.comp_apply,show shift (domains z E) d y x = x from shift_outside _ _ _ ⟨x,h⟩,
      row_outside z g E _ _ _ _ h,row_outside z g E _ _ _ _ h]
  rw [he,profile_perm]

def panelProfile (d : Fin q) (i : ι) (a : Extras z i → Fin q) :=
  profile (rowWord z g E i a (fun _ => d))

def panel (d : Fin q) (a : ∀ i, Extras z i → Fin q) :
    Layout (fun i => panelProfile z g E d i (a i)) z g (domains z E) where
  word i y := ⟨rowWord z g E i (a i) y,row_profile z g E i _ _ d⟩
  ref i x := background z E i (a i) x.val
  inside i y j b := by
    change rowWord z g E i (a i) y _ = _
    rw [row_inside]
    split_ifs <;> rfl
  outside i y x := row_outside z g E i _ y _ x.property

theorem panel_private (d : Fin q) (a : ∀ i, Extras z i → Fin q) :
    Private (panel z g E d a) := by
  intro x i k hi hk
  have h (i) (he : (panel z g E d a).ref i x ≠ z i) : x.val ∈ Set.range (pockets z E i) := by
    by_contra hn
    apply he
    change background z E i (a i) x.val = _
    rw [background,Function.extend_apply' _ _ _ hn]
  obtain ⟨u,hu⟩ := h i hi
  obtain ⟨v,hv⟩ := h k hk
  exact congrArg Sigma.fst (Sum.inr.inj (Prod.mk.inj (E.injective (hu.trans hv.symm))).1)

variable [Fintype J] [∀ i, DecidableEq (I i)]

theorem letter_fiber (i : ι) (a : Extras z i → Fin q) (y : J → Fin q) (b : Extras z i) :
    Fintype.card {x // rowWord z g E i a y x = b.val} =
      Fintype.card {j // g j i = b.val} + (a b).val := by
  let R := {j // g j i = b.val} ⊕ Fin (a b).val
  let f : R → Fin n := Sum.elim (fun j => domains z E (j.val,y j.val))
    (fun k => pockets z E i (b,⟨k.val,k.isLt.trans (a b).isLt⟩))
  have h (r : R) : rowWord z g E i a y (f r) = b.val := by
    rcases r with j|k
    · change rowWord z g E i a y (domains z E (j.val,y j.val)) = _
      rw [row_inside]
      exact (ite_eq_left rfl).trans j.property
    change rowWord z g E i a y (pockets z E i (b,_)) = _
    rw [row_pocket,ite_eq_left (show _ < a b from k.isLt)]
  let F : R → {x // rowWord z g E i a y x = b.val} := fun r => ⟨f r,h r⟩
  have hi : Function.Injective F := by
    intro r s he
    have he' : f r = f s := congrArg Subtype.val he
    rcases r with j|k <;> rcases s with j'|k'
    · exact congrArg Sum.inl (Subtype.ext (Prod.mk.inj ((domains z E).injective he')).1)
    · exact (separated z E i _ ⟨_,he'⟩).elim
    · exact (separated z E i _ ⟨_,he'.symm⟩).elim
    exact congrArg Sum.inr (Fin.ext (congrArg (@Fin.val q) (Prod.mk.inj ((pockets z E i).injective he')).2))
  have hs : Function.Surjective F := by
    rintro ⟨x,hx⟩
    by_cases hd : x ∈ Set.range (domains z E)
    · obtain ⟨⟨j,k⟩,rfl⟩ := hd
      rw [row_inside] at hx
      split at hx
      · rename_i hk
        exact ⟨.inl ⟨j,hx⟩,Subtype.ext (congrArg (fun t => domains z E (j,t)) hk.symm)⟩
      exact (b.property hx.symm).elim
    by_cases hp : x ∈ Set.range (pockets z E i)
    · obtain ⟨⟨c,k⟩,rfl⟩ := hp
      rw [row_pocket] at hx
      split at hx
      · rename_i hk
        have he : c = b := Subtype.ext hx
        subst c
        exact ⟨.inr ⟨k.val,hk⟩,rfl⟩
      exact (b.property hx.symm).elim
    rw [row_outside z g E _ _ _ _ hd,background,Function.extend_apply' _ _ _ hp] at hx
    exact (b.property hx.symm).elim
  simpa only [R,Fintype.card_sum,Fintype.card_fin] using
    (Fintype.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)).symm

theorem panel_injective (d : Fin q) (i : ι) : Function.Injective (panelProfile z g E d i) := by
  intro a b he
  obtain ⟨σ,hσ⟩ := perm_of_profile he
  funext c
  apply Fin.ext
  have hh : Fintype.card {x // rowWord z g E i a (fun _ => d) x = c.val} =
      Fintype.card {x // rowWord z g E i b (fun _ => d) x = c.val} := by
    rw [← hσ,Fintype.card_subtype,Fintype.card_subtype]
    exact Finset.card_bij' (fun x _ => σ x) (fun x _ => σ.symm x)
      (fun x h => by simpa using h) (fun x h => by simpa using h) (by simp) (by simp)
  rw [letter_fiber,letter_fiber] at hh
  exact Nat.add_left_cancel hh

end CommonGeneratorThresholds
