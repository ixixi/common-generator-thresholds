module

public import CommonGeneratorThresholds.Normal

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv
open scoped Classical

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {h n : ℕ}
    {K : Type*} [Field K]

def constantUnit (K : Type*) [Field K] (p : ∀ i, Sym (I i) n) (x : ∀ i, Fin n → I i) : K :=
  if (fun i => profile (x i)) = p then 1 else 0

def overlap (K : Type*) [Field K] (p : ∀ i, Sym (I i) n) (a : ∀ i, I i)
    (x : ∀ i, Fin n → I i) : K :=
  if (fun i => profile (x i)) = p then ∑ j, ∏ i, testLetter K (x i j) (a i) else 0

omit [∀ i, Fintype (I i)] in
theorem constant_invariant (K : Type*) [Field K] (p : ∀ i, Sym (I i) n) :
    Invariant (constantUnit K p) := by
  intro σ x
  change constantUnit K p (fun i => x i ∘ σ) = _
  simp only [constantUnit,profile_perm]

omit [∀ i, Fintype (I i)] in
theorem overlap_invariant (K : Type*) [Field K] (p : ∀ i, Sym (I i) n)
    (a : ∀ i, I i) : Invariant (overlap K p a) := by
  intro σ x
  change overlap K p a (fun i => x i ∘ σ) = _
  simp only [overlap,profile_perm,Function.comp_apply]
  exact if_congr Iff.rfl (Equiv.sum_comp σ (fun j => ∏ i, testLetter K (x i j) (a i))) rfl

theorem center_sum [CharZero K] (x y : Fin (h+1) → K) (X Y : K)
    (hx : ∑ j, x j = X) (hy : ∑ j, y j = Y) :
    ∑ j : Fin h, (x j.castSucc - x (Fin.last h)) * (y j.castSucc - Y / (h+1 : K)) =
      (∑ j, x j * y j) - X * Y / (h+1 : K) := by
  have hn : (h+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
  have ht : ∑ j, (y j - Y / (h+1 : K)) = 0 := by
    rw [Finset.sum_sub_distrib,hy]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ hn,sub_self]
  have he : ∑ j, (x j - x (Fin.last h)) * (y j - Y / (h+1 : K)) =
      (∑ j, x j * y j) - X * Y / (h+1 : K) := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,ht,mul_zero,sub_zero]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hx,mul_div_assoc]
  rw [Fin.sum_univ_castSucc] at he
  simpa only [sub_self,zero_mul,add_zero] using he

abbrev Blocks (I : Bool → Type) (h : ℕ) (i : Bool) := Sym (I i) (h+1)
abbrev Marked (z : ∀ i, Reference (I i) h) (i : Bool) := Extra (z i)

variable (z : ∀ i, Reference (I i) h)

def morph (K : Type*) [Field K] (z : ∀ i, Reference (I i) h) :=
  assemble (P := Blocks I h) (R := Marked z) (W := fun i => Fin (h+1) → I i)
    (J := Fin h) (fun i => coordMap K i (z i))

def centered (K : Type*) [Field K] (z : ∀ i, Reference (I i) h) (r : ∀ i, Marked z i) :=
  morph K z (0,elem K r)

def correction (K : Type*) [Field K] (z : ∀ i, Reference (I i) h) (r : ∀ i, Marked z i) :=
  (∏ i, frequency K (r i).1 (r i).2.val) / (h+1 : K)

theorem morph_rank [CharZero K] (X) :
    rank (morph K z X) = rank X.1 + h * rank X.2 := by
  unfold morph
  rw [assemble_rank _ (fun i => coord_injective _ i (z i)),Fintype.card_fin]

theorem morph_left (K : Type*) [Field K] (p : ∀ i, Blocks I h i) :
    morph K z (elem K p,0) = constantUnit K p := by
  funext x
  unfold morph
  rw [assemble_left]
  simp [coordMap,Pi.single_apply,Finset.prod_boole,← funext_iff,constantUnit]

theorem centered_eq (K : Type*) [Field K] [CharZero K] (r : ∀ i, Marked z i) :
    centered K z r =
      overlap K (fun i => (r i).1) (fun i => (r i).2.val) -
        correction K z r • constantUnit K (fun i => (r i).1) := by
  funext x
  unfold centered morph
  rw [assemble_right]
  simp [coordMap,Pi.single_apply,ite_and]
  simp only [constantUnit,overlap]
  by_cases hp : (fun i => profile (x i)) = (fun i => (r i).1)
  · have hx (i) : profile (x i) = (r i).1 := congrFun hp i
    simp only [ite_true,mul_one,correction,Fintype.prod_bool,variation,hx,Bool.false_eq_true,
      ite_false]
    rw [mul_comm (frequency K _ _),Finset.sum_congr rfl
      (fun j _ => mul_comm (testLetter K (x true j) _) (testLetter K (x false j) _))]
    simp_rw [mul_comm (testLetter K (x true _) _ - _)]
    exact center_sum (fun j => testLetter K (x false j) (r false).2.val)
      (fun j => testLetter K (x true j) (r true).2.val) _ _
      (frequency_sum (hx false) _) (frequency_sum (hx true) _)
  simp only [hp,ite_false,mul_zero,sub_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  cases i <;> simp [variation,hi]

theorem centered_invariant (K : Type*) [Field K] [CharZero K] (r : ∀ i, Marked z i) :
    Invariant (centered K z r) := by
  rw [centered_eq]
  intro σ x
  simp only [Pi.sub_apply,Pi.smul_apply,overlap_invariant _ _ _ σ x,constant_invariant _ _ σ x]

theorem centered_rank (K : Type*) [Field K] [CharZero K] (r : ∀ i, Marked z i) :
    asymptoticRank (centered K z r) = h := by
  rw [two_rank,centered,morph_rank]
  simp [rank_elem,(rank_zero_iff _).mpr rfl]

include z in
theorem constant_rank (K : Type*) [Field K] [CharZero K] (p : ∀ i, Blocks I h i) :
    asymptoticRank (constantUnit K p) = 1 := by
  rw [two_rank,← morph_left z,morph_rank]
  simp [rank_elem,(rank_zero_iff _).mpr rfl]

theorem cast_centered (K : Type*) [Field K] [CharZero K] (r : ∀ i, Marked z i) :
    algebraMap ℚ K ∘ centered ℚ z r = centered K z r := by
  rw [centered_eq,centered_eq]
  funext x
  have hi (p : Prop) [Decidable p] (a b : ℚ) :
      algebraMap ℚ K (if p then a else b) =
        if p then algebraMap ℚ K a else algebraMap ℚ K b := by split <;> rfl
  simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,overlap,
    correction,constantUnit,frequency,testLetter,hi,map_mul,map_sub,map_sum,map_prod,
    map_div₀,map_add,map_natCast,map_zero,map_one]

end CommonGeneratorThresholds
