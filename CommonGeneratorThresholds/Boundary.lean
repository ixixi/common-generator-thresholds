module

public import CommonGeneratorThresholds.FirstPrice

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u
variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] {n : ℕ} {t : ℝ}

omit [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] in
theorem two_orbits (p : ∀ i, Sym (I i) n) (i : Bool) (hi : Subsingleton (I i))
    (x y : ∀ i, Content (p i)) :
    ∃ σ : Perm (Fin n), (fun j => act (p j) σ (y j)) = x := by
  obtain ⟨σ,hσ⟩ := perm_of_profile ((x (!i)).property.trans (y (!i)).property.symm)
  refine ⟨σ, funext fun j => Subtype.ext ?_⟩
  by_cases he : j = i
  · subst j; exact Subsingleton.elim _ _
  rw [show j = !i by cases i <;> cases j <;> simp_all]
  exact hσ

omit [∀ i, Nonempty (I i)] in
theorem trivial_price (hi : ∃ i, Fintype.card (I i) = 1) (n : ℕ) (ht : 1 ≤ t) :
    wordCost.{u} I n t = wordCount I n := by
  obtain ⟨i,hi⟩ := hi
  have h : Subsingleton (I i) := Fintype.card_le_one_iff_subsingleton.mp hi.le
  obtain ⟨j,_,hj⟩ := exists_nat_pow_near ht (show (1:ℝ) < 2 by norm_num)
  apply word_low _ ht hj
  intro p K _ _ X hx _
  let y : ∀ i, Content (p i) := fun i => ⟨rep _,profile_rep _⟩
  refine ⟨X y,funext fun x => ?_⟩
  obtain ⟨σ,rfl⟩ := two_orbits p i h x y
  exact hx σ y

omit [∀ i, DecidableEq (I i)] in
theorem first_window (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2-ε) < (firstWidth I n : ℝ)^2 := by
  let B := widthFactor I 2
  filter_upwards [eventually_ge_atTop B,separate_rate (2*B) (2-ε) 2] with n hn hr
  have he := (width_floor (widthFactor_pos I 2) hn).2
  by_contra! h
  have hh := hr (firstWidth I n) (by norm_num) he (by simpa using h)
  linarith

theorem binary_counts (n : ℕ) : contents n 2 = n+1 ∧ letters (n+1) 2 = n := by
  have he (m : ℕ) : contents m 2 = m+1 := by simp [contents]
  rw [letters,he,he,he]
  omega

omit [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem binary_formula (hd : ∀ i, Fintype.card (I i) = 2) (h : ℕ) (ht : (h:ℝ) ≤ t) :
    firstFormula I (h+1) t = (h+2)^2 + multRank h h h := by
  simp only [firstFormula,hd,(binary_counts _).1,(binary_counts _).2,
    Nat.add_sub_cancel,ht,ite_true,pow_two]

theorem binary_recovery (hd : ∀ i, Fintype.card (I i) = 2) :
    ∀ᶠ h : ℕ in atTop,
      wordCost.{u} I (h+1) h = (h+2)^2 + multRank h h h ∧
      wordCost.{u} I (h+1) (h+1) = wordCost.{u} I (h+1) h ∧
      wordCost.{u} I (h+1) h - (h+2)^2 = multRank h h h := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (first_transition.{u} I)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (first_window I (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop 1]
    with h hn hm hp
  obtain ⟨_,_,he⟩ := hN (h+1) (by omega)
  have hw : (h:ℝ)+1 < (firstWidth I (h+1) : ℝ)^2 := by simpa [show (2:ℝ)-1=1 by norm_num] using hM (h+1) (by omega)
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hp
  have ha := (he h hh (by linarith)).2.trans (binary_formula hd h le_rfl)
  have hb := (he (h+1) (by linarith) hw).2.trans (binary_formula hd h (by linarith))
  exact ⟨ha,hb.trans ha.symm,by rw [ha,Nat.add_sub_cancel_left]⟩

end CommonGeneratorThresholds
