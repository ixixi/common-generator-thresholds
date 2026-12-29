module

public import CommonGeneratorThresholds.MultiWindowRead

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {Z : ∀ i, Reference (I i) h} {A : Type} [Fintype A] [DecidableEq A] {z : Reference A h}

def rawFactor (K : Type*) [Field K] (q : Slot z)
    (t : Fin (h+1)) (x : Fin (h+1) → A) : K :=
  match q with
  | .inl p => if profile x = p then 1 else 0
  | .inr u => if profile x = u.1 then testLetter K (x t) u.2.val else 0

def unmark (q : Slot z) : Slot z :=
  match q with
  | .inl p => .inl p
  | .inr u => .inl u.1

def mean (K : Type*) [Field K] (q : Slot z) : K :=
  match q with
  | .inl _ => 0
  | .inr u => frequency K u.1 u.2.val / (h+1 : K)

def rawTerm (K : Type*) [Field K] (q : Label Z) (x : ∀ i, Fin (h+1) → I i) : K :=
  ∑ t, ∏ i, rawFactor K (q i) t (x i)

def mix (K : Type*) [Field K] (s : Finset ι) (q : Label Z) (x : ∀ i, Fin (h+1) → I i) : K :=
  ∑ t, ∏ i, if i ∈ s then factor K (q i) t (x i) else rawFactor K (q i) t (x i)

theorem mix_empty (K : Type*) [Field K] (q : Label Z) : mix K ∅ q = rawTerm K q := by
  ext; simp [mix,rawTerm]

theorem mix_univ (K : Type*) [Field K] (q : Label Z) : mix K Finset.univ q = basisTerm K q := by
  ext; simp [mix,basisTerm]

theorem mean_factor (K : Type*) [Field K] (q : Slot z)
    (t : Fin (h+1)) (x : Fin (h+1) → A) :
    factor K q t x = rawFactor K q t x - mean K q * rawFactor K (unmark q) t x := by
  cases q <;> simp [factor,rawFactor,unmark,mean]
  split <;> simp

theorem mix_insert (K : Type*) [Field K] (q : Label Z) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    mix K (insert i s) q = mix K s q -
      mean K (q i) • mix K s (Function.update q i (unmark (q i))) := by
  ext x
  simp only [mix,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => if j ∈ s then factor K (q j) t (x j)
        else rawFactor K (q j) t (x j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => if j ∈ s then
        factor K (Function.update q i (unmark (q i)) j) t (x j)
        else rawFactor K (Function.update q i (unmark (q i)) j) t (x j)) (Finset.mem_univ i)]
  simp only [hi,Finset.mem_insert, true_or, ite_true,ite_false,Function.update_self]
  let a j := if j ∈ s then factor K (q j) t (x j) else rawFactor K (q j) t (x j)
  have ha : (∏ j ∈ Finset.univ.erase i, if j = i ∨ j ∈ s then factor K (q j) t (x j)
        else rawFactor K (q j) t (x j)) = ∏ j ∈ Finset.univ.erase i, a j := by
    apply Finset.prod_congr rfl
    exact fun j hj => by simp [(Finset.mem_erase.mp hj).1,a]
  have hb : (∏ j ∈ Finset.univ.erase i, if j ∈ s then
        factor K (Function.update q i (unmark (q i)) j) t (x j)
        else rawFactor K (Function.update q i (unmark (q i)) j) t (x j)) =
        ∏ j ∈ Finset.univ.erase i, a j := by
    apply Finset.prod_congr rfl
    exact fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1,a]
  rw [ha,hb,mean_factor,sub_mul,mul_assoc]

theorem raw_span (K : Type*) [Field K] (s : Finset ι) (q : Label Z) :
    mix K s q ∈ Submodule.span K (Set.range (rawTerm K (Z := Z))) := by
  induction s using Finset.induction_on generalizing q with
  | empty => rw [mix_empty]; exact Submodule.subset_span ⟨q,rfl⟩
  | @insert i s hi ih =>
    rw [mix_insert K q hi]
    exact Submodule.sub_mem _ (ih q) (Submodule.smul_mem _ _ (ih _))

theorem centered_span (K : Type*) [Field K] (s : Finset ι) (q : Label Z) :
    mix K sᶜ q ∈ Submodule.span K (Set.range (basisTerm K (Z := Z))) := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    rw [Finset.compl_empty,mix_univ]
    exact Submodule.subset_span ⟨q,rfl⟩
  | @insert i s hi ih =>
    have he : insert i (insert i s)ᶜ = sᶜ := by ext j; by_cases hj : j = i <;> simp [hj,hi]
    have h (r : Label Z) := mix_insert K r (s := (insert i s)ᶜ) (i := i) (by simp)
    let r := Function.update q i (unmark (q i))
    have hr : mean K (r i) = 0 := by
      simp only [r,Function.update_self]
      cases q i <;> rfl
    have hu := h r
    rw [he,hr,zero_smul,sub_zero] at hu
    have hv := h q
    rw [he] at hv
    rw [(eq_sub_iff_add_eq.mp hv).symm,← hu]
    exact Submodule.add_mem _ (ih q) (Submodule.smul_mem _ _ (ih _))

variable [CharZero K]

theorem basis_all_window (K : Type*) [Field K] [CharZero K] (hh : 3 ≤ h)
    {u : ℝ} (hu : ↑(h+1 : ℕ) ≤ u) (q : Label Z) : basisTerm K q ∈ window K Z u := by
  by_cases hm : (marks q).card = 1
  · have hs : basisTerm K q = 0 := by
      by_contra he
      have h1 := one_le_asymptotic he
      rw [basis_rank K hh q, hm] at h1
      norm_num [degree] at h1
    rw [hs]
    exact Submodule.zero_mem _
  have hd : degree h (marks q).card ≤ u := by
    apply le_trans _ hu
    unfold degree
    split_ifs <;> first | exact (beta_bounds hh).2 | push_cast; linarith [Nat.cast_nonneg (α:=ℝ) h]
  exact Submodule.subset_span ⟨⟨q,hm,hd⟩,rfl⟩

theorem raw_window (K : Type*) [Field K] [CharZero K] (Z : ∀ i, Reference (I i) h)
    (hh : 3 ≤ h) {u : ℝ} (hu : ↑(h+1 : ℕ) ≤ u) :
    window K Z u = Submodule.span K (Set.range (rawTerm K (Z := Z))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    simpa [mix_univ] using raw_span K Finset.univ q.val
  have h : Submodule.span K (Set.range (basisTerm K (Z := Z))) ≤ window K Z u :=
    Submodule.span_le.mpr (by rintro _ ⟨q,rfl⟩; exact basis_all_window K hh hu q)
  refine le_trans (Submodule.span_le.mpr ?_) h
  rintro _ ⟨q,rfl⟩
  simpa [mix_empty] using centered_span K Finset.univ q

theorem raw_single (K : Type*) [Field K] [CharZero K] (hh : 3 ≤ h) (q : Label Z)
    (hm : (marks q).card = 1) :
    ∃ r : Label Z, marks r = ∅ ∧ ∃ c : K, rawTerm K q = c • rawTerm K r := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hm
  let r := Function.update q i (unmark (q i))
  have ho (j : ι) (hne : j ≠ i) : (q j).isRight = false := by
    have h1 : j ∉ marks q := by simp [hi,hne]
    simpa [marks] using h1
  have hr : marks r = ∅ := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [marks,r,Finset.mem_filter,Function.update_self]
      cases q i <;> simp [unmark]
    simp [marks,r,Function.update_of_ne hj,ho j hj]
  have he : mix K {i} q = basisTerm K q := by
    ext x
    refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp [hj]
    have hf := ho j hj
    cases hhq : q j <;> simp [hhq,rawFactor,factor,hj] at hf ⊢
  have hz : basisTerm K q = 0 := by
    by_contra h0
    have h1 := one_le_asymptotic h0
    rw [basis_rank K hh q, hm] at h1
    norm_num [degree] at h1
  refine ⟨r,hr,mean K (q i),?_⟩
  have hv := mix_insert K q (s := ∅) (i := i) (by simp)
  rw [Finset.insert_empty,he,hz,mix_empty,mix_empty] at hv
  exact sub_eq_zero.mp hv.symm

def rawList (K : Type*) [Field K] (Z : ∀ i, Reference (I i) h) :=
  Set.range fun q : {q : Label Z // (marks q).card ≠ 1} => rawTerm K q.val

theorem raw_list_span (K : Type*) [Field K] [CharZero K] (Z : ∀ i, Reference (I i) h)
    (hh : 3 ≤ h) {u : ℝ} (hu : ↑(h+1 : ℕ) ≤ u) :
    window K Z u = Submodule.span K (rawList K Z) := by
  rw [raw_window K Z hh hu]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    by_cases hm : (marks q).card = 1
    · obtain ⟨r,hr,c,he⟩ := raw_single K hh q hm
      rw [he]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨r,by simp [hr]⟩,rfl⟩)
    exact Submodule.subset_span ⟨⟨q,hm⟩,rfl⟩
  exact Submodule.span_mono (by rintro _ ⟨q,rfl⟩; exact ⟨q.val,rfl⟩)

end CommonGeneratorThresholds.Multi
