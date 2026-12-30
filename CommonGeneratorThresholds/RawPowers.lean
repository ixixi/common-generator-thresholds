module

public import CommonGeneratorThresholds.RawWeights

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests Filter
open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J]

variable [DecidableEq ι] [DecidableEq J]

/-- Embed the labels of each occurrence into the available slots in a block power. -/
theorem bitCopies_power (w : J → ι → Prop) (m M : J → ℕ) (b : ℕ)
    (h : ∀ j, m j ≤ b*M j) :
    rank (edgeTensor (bitCopies w m)) ≤ rank (power (edgeTensor (bitCopies w M)) b) := by
  let E (j) : Fin (m j) ↪ Fin b × Fin (M j) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h j))
  let F (i) (x : {u // bitCopies w m u i} → Bool)
      (k : Fin b) (u : {u // bitCopies w M u i}) : Bool :=
    Function.extend (E u.1.1) (fun t => x ⟨⟨u.1.1,t⟩,u.2⟩) (fun _ => false) (k,u.1.2)
  have he : edgeTensor (bitCopies w m) = pull (power (edgeTensor (bitCopies w M)) b) F := by
    funext x
    unfold pull power edgeTensor
    split
    · rename_i hx
      obtain ⟨y,rfl⟩ := hx
      symm
      refine Finset.prod_eq_one (fun k _ => ite_eq_left ⟨fun u =>
        Function.extend (E u.1) (fun t => y ⟨u.1,t⟩) (fun _ => false) (k,u.2),rfl⟩)
    rename_i hx
    symm
    by_contra hn
    have hy (k : Fin b) : ∃ y : (Σ j, Fin (M j)) → Bool,
        (fun i (u : {u // bitCopies w M u i}) => y u.val) = fun i => F i (x i) k := by
      by_contra hy
      exact hn (Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hy))
    choose y hy using hy
    apply hx
    refine ⟨fun u => y (E u.1 u.2).1 ⟨u.1,(E u.1 u.2).2⟩,?_⟩
    funext i u
    rcases u with ⟨⟨j,t⟩,hj⟩
    exact (congrFun (congrFun (hy (E j t).1) i) ⟨⟨j,(E j t).2⟩,hj⟩).trans
      ((E j).injective.extend_apply (fun s => x i ⟨⟨j,s⟩,hj⟩) (fun _ => false) t)
  rw [he]
  exact rank_pull _ _

omit [Fintype J] [DecidableEq J] in
theorem bitCopies_blocks {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) (n : ℕ) {K : ℕ} (hK : 0 < K) (j : J) :
    roundedDown a n j ≤ (n / K + 1)*roundedUp a K j := by
  have hb : n ≤ (n / K + 1)*K := by
    have h := Nat.mod_add_div n K
    have h' := Nat.mod_lt n hK
    rw [add_mul,one_mul,mul_comm]
    omega
  have he : (n:ℝ) ≤ ((n / K + 1 : ℕ):ℝ) * K := by exact_mod_cast hb
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  refine le_trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (ha j))) ?_
  refine (mul_le_mul_of_nonneg_right he (ha j)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem bitCopies_pos (w : J → ι → Prop) (m : J → ℕ) :
    0 < asymptoticRank (edgeTensor (bitCopies w m)) := by
  refine zero_lt_one.trans_le (one_le_asymptotic ?_)
  intro h
  have e := congrFun h (fun _ _ => false)
  change edgeTensor _ _ = 0 at e
  rw [edgeTensor,ite_eq_left ⟨fun _ => false,rfl⟩] at e
  exact one_ne_zero e

end CommonGeneratorThresholds
