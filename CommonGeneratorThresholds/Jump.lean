module

public import CommonGeneratorThresholds.Boundary

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u
variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] {h : ℕ}

theorem extra_nonempty {A : Type} [Fintype A] [DecidableEq A] (z : Reference A h)
    (hd : 1 < Fintype.card A) (hh : 1 ≤ h) : Nonempty (Extra z) := by
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp hd
  cases h with
  | zero => omega
  | succ k =>
    let p : Sym A (k+1+1) := Sym.cons a (Sym.cons b (Sym.replicate k a))
    by_cases he : a = z.base p
    · exact ⟨p,b,by rw [← he]; exact hab.symm,by simp [p]⟩
    exact ⟨p,a,he,Sym.mem_cons_self _ _⟩

theorem multiplication_positive {R : Bool → Type} [∀ i, Fintype (R i)]
    (hr : ∀ i, Nonempty (R i)) (hh : 1 ≤ h) :
    0 < rank (multiplication ℚ R (Fin h)) := by
  let r := fun i => Classical.choice (hr i)
  let x : ∀ i, augmented (fun i => R i × Fin h) (∀ i, R i) i
    | none => r
    | some i => (r i,⟨0,hh⟩)
  apply Nat.pos_of_ne_zero
  intro hz
  have he := congrFun ((rank_zero_iff _).mp hz) x
  simp [multiplication,sliceFamily,joint,x,equalityMatrix] at he

theorem strict_jump (hd : ∀ i, 1 < Fintype.card (I i)) :
    ∀ᶠ n in atTop,
      (∀ t : ℝ, 1 ≤ t → t < ((n-1:ℕ):ℝ) → wordCost.{u} I n t = wordCount I n) ∧
      wordCount I n < wordCost.{u} I n (n-1:ℕ) := by
  filter_upwards [first_transition.{u} I, first_window I (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop 2] with n hn hw h
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨_,_,he⟩ := hn
    let Z (i) := references (I i) m
    have hm : 1 ≤ m := by omega
    have h' : (m:ℝ) < (firstWidth I (m+1) : ℝ)^2 := by
      rw [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Nat.cast_add,Nat.cast_one] at hw
      linarith
    simp only [Nat.add_sub_cancel]
    constructor
    · intro t ht ht'
      rw [(he _ ht (ht'.trans h')).2,first_formula Z,ite_eq_right ht'.not_ge,add_zero]
    rw [(he m (by exact_mod_cast hm) h').2,first_formula Z,ite_eq_left le_rfl]
    exact Nat.lt_add_of_pos_right
      (multiplication_positive (fun i => extra_nonempty (Z i) (hd i) hm) hm)

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem omega_fixed (a b c : ℕ) :
    omegaQ a b c = Real.logb 2 (asymptoticRank
      (multiplication ℚ (fun i => dimensions a c i → Bool) (Fin b → Bool))) := by
  unfold omegaQ tau rectangular
  rw [← (star_ranks ℚ (dimensions a c) false (w := parallel (Fin b))
    (fun _ => ⟨false,trivial⟩)).2,broadcast_parallel]
  rfl

theorem binary_exponent (hd : ∀ i, Fintype.card (I i) = 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(omegaQ 1 1 1 - ε) ≤ (wordCost.{u} I n n : ℝ) ∧
      (wordCost.{u} I n n : ℝ) ≤ (n:ℝ)^(omegaQ 1 1 1 + ε) := by
  have h := polynomial_cost_rate.{u} I (show (0:ℝ) ≤ 1 by norm_num) hε
  rw [phi_two I _ (fun i => by rw [hd]; decide)] at h
  simpa [hd] using h

end CommonGeneratorThresholds
