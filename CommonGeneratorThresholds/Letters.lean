module

public import CommonGeneratorThresholds.Rectangular

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {h n : ℕ}

def contents (n d : ℕ) := (n + d - 1).choose (d - 1)
def letters (n d : ℕ) := d * contents (n-1) d - contents n d

theorem card_contents (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :
    Fintype.card (Sym A n) = contents n (Fintype.card A) := by
  have hD := Fintype.card_pos (α := A)
  rw [Sym.card_sym_eq_choose, Nat.add_comm _ n, contents,
    ← Nat.choose_symm (show n ≤ n+Fintype.card A-1 by omega),
    show n+Fintype.card A-1-n = Fintype.card A-1 by omega]

omit [Fintype A] [DecidableEq A] in
theorem occurs_iff (a : A) (x : Fin n → A) : a ∈ profile x ↔ ∃ j, x j = a := by
  change a ∈ Finset.univ.val.map x ↔ _
  simp

structure Reference (A : Type) [Fintype A] [DecidableEq A] (h : ℕ) where
  base : Sym A (h+1) → A
  occurs (p) : base p ∈ p
  often (p) (x : Content p) :
    (h+1) / Fintype.card A ≤ (Finset.univ.filter (fun j => x.val j = base p)).card

def references (A : Type) [Fintype A] [Nonempty A] [DecidableEq A] (h : ℕ) :
    Reference A h := by
  have hf (p : Sym A (h+1)) : ∃ a : A, a ∈ p ∧
      (h+1) / Fintype.card A ≤ (Finset.univ.filter (fun j => rep p j = a)).card := by
    by_cases hd : Fintype.card A ≤ h+1
    · obtain ⟨a,ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (rep p)
        (n := (h+1) / Fintype.card A) (by rw [Fintype.card_fin]; exact Nat.mul_div_le _ _)
      obtain ⟨j,hj⟩ := Finset.card_pos.mp ((Nat.div_pos hd Fintype.card_pos).trans_le ha)
      exact ⟨a,by rw [← profile_rep p,occurs_iff]; exact ⟨j,(Finset.mem_filter.mp hj).2⟩, ha⟩
    exact ⟨rep p 0, by simpa only [profile_rep] using (occurs_iff _ (rep p)).mpr ⟨0,rfl⟩,
      by rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _⟩
  choose z hz ht using hf
  refine ⟨z,hz,fun p x => ?_⟩
  obtain ⟨σ,hσ⟩ := perm_of_profile (x.property.trans (profile_rep _).symm)
  rw [← hσ]
  refine (ht p).trans (le_of_eq ?_)
  exact Finset.card_bij' (fun a _ => σ.symm a) (fun a _ => σ a)
    (fun a h => by simpa using h) (fun a h => by simpa using h) (by simp) (by simp)

abbrev Extra (z : Reference A h) := Σ p : Sym A (h+1), {a : A // a ≠ z.base p ∧ a ∈ p}
abbrev Present (A : Type) (h : ℕ) := Σ p : Sym A (h+1), {a : A // a ∈ p}

def removeLetter (A : Type) [DecidableEq A] (h : ℕ) :
    Present A h ≃ A × Sym A h where
  toFun x := (x.2.val,x.1.erase _ x.2.property)
  invFun x := ⟨Sym.cons x.1 x.2, x.1, Sym.mem_cons_self _ _⟩
  left_inv := by
    rintro ⟨p,⟨a,ha⟩⟩
    apply Sigma.ext (Sym.cons_erase ha)
    exact (Subtype.heq_iff_coe_eq (by simp [Sym.cons_erase ha])).2 rfl
  right_inv := by
    rintro ⟨a,p⟩
    simp [Sym.erase_cons_head]

def separateBase (z : Reference A h) :
    Present A h ≃ Sym A (h+1) ⊕ Extra z where
  toFun x := if ha : x.2.val = z.base x.1 then .inl x.1
             else .inr ⟨x.1,x.2.val,ha,x.2.property⟩
  invFun x := match x with
    | .inl p => ⟨p,z.base p,z.occurs p⟩
    | .inr y => ⟨y.1,y.2.val,y.2.property.2⟩
  left_inv := by
    rintro ⟨p,⟨a,ha⟩⟩
    by_cases he : a = z.base p
    · subst a; simp
    simp [he]
  right_inv := by
    rintro (p|⟨p,⟨a,ha⟩⟩)
    · simp
    simp [ha.1]

theorem card_extra [Nonempty A] (z : Reference A h) :
    Fintype.card (Extra z) = letters (h+1) (Fintype.card A) := by
  have he := Fintype.card_congr ((separateBase z).symm.trans (removeLetter A h))
  rw [Fintype.card_sum,Fintype.card_prod,card_contents,card_contents] at he
  rw [letters,Nat.add_sub_cancel,← he,Nat.add_sub_cancel_left]

theorem exchange_word (z : Reference A h) (u : Extra z) (j : Fin h) :
    ∃ x : Fin (h+1) → A, profile x = u.1 ∧ x j.castSucc = u.2.val ∧
      x (Fin.last h) = z.base u.1 := by
  have he (a) : a ∈ u.1 ↔ ∃ k, rep u.1 k = a := by
    simpa only [profile_rep] using occurs_iff a (rep u.1)
  obtain ⟨a,ha⟩ := (he _).mp u.2.property.2
  obtain ⟨b,hb⟩ := (he _).mp (z.occurs u.1)
  have hn : a ≠ b := fun hh => u.2.property.1 (ha.symm.trans (hh ▸ hb))
  let f : Bool → Fin (h+1) := fun t => if t then Fin.last h else j.castSucc
  let g : Bool → Fin (h+1) := fun t => if t then b else a
  have hf : Function.Injective f := by
    intro x y; cases x <;> cases y <;> simp [f,Fin.castSucc_ne_last,Ne.symm j.castSucc_ne_last]
  have hg : Function.Injective g := by
    intro x y; cases x <;> cases y <;> simp [g,hn,Ne.symm hn]
  obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair f g hf hg
  exact ⟨rep u.1 ∘ σ, (profile_perm _ _).trans (profile_rep _),
    (congrArg (rep u.1) (hσ false)).trans ha, (congrArg (rep u.1) (hσ true)).trans hb⟩

end CommonGeneratorThresholds
