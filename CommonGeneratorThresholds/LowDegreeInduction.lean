module

public import CommonGeneratorThresholds.LowDegreeShapes
public import CommonGeneratorThresholds.LowDegreeConjugate

@[expose] public section
namespace CommonGeneratorThresholds

variable {F : (ℕ → ℕ) → ℕ}

namespace LowDegree

variable {x : ℕ → ℕ} {n : ℕ}

private theorem second_succ (hn : 9 ≤ n) :
    secondDegree (n + 1) = secondDegree n + (n - 1) := by
  unfold secondDegree
  rw [show n + 1 - 3 = n - 3 + 1 by omega, Nat.add_mul, Nat.mul_add]
  omega

private theorem second_add_two (hn : 9 ≤ n) :
    secondDegree (n + 2) ≤ secondDegree n + secondDegree n := by
  rw [second_succ (show 9 ≤ n + 1 by omega), second_succ hn]
  have h := Nat.mul_le_mul_left n (show 6 ≤ n - 3 by omega)
  unfold secondDegree
  omega

/-- Splitting at two corners suffices for the lower bound. -/
theorem interior_degree (H : YoungDegrees F)
    (branch : ∀ {m : ℕ} {u v w : ℕ → ℕ}, RowShape u (m + 1) → RowShape v m →
      RowShape w m → v ≤ u → w ≤ u → v ≠ w → F v + F w ≤ F u)
    (hn : 9 ≤ n) (hx : RowShape x n) (hi : Interior x n) : secondDegree n ≤ F x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : n = 9 ∨ n = 10
    · exact base H h hx hi
    match n with
    | 0 | 1 => omega
    | n + 2 =>
      have hn' : 9 ≤ n := by omega
      have hn₁ : 9 ≤ n + 1 := by omega
      rcases two_corners hn' hx hi with ⟨y,z,hy,hz,hyx,hzx,hne⟩ |
        ⟨t,y,z,ht,htx,hy,hz,hyt,hzt,hne,hiy,hiz⟩
      · have hl (u : ℕ → ℕ) (hu : RowShape u (n + 1)) (hux : u ≤ x) :
            n + 1 - 1 ≤ F u := by
          by_cases hiu : Interior u (n + 1)
          · exact (Nat.sub_le _ _).trans ((second_degree_gt hn₁).le.trans
              (ih _ (by omega) hn₁ hu hiu))
          have h₁ := (degree_pair H hn₁).2.1
          rcases outside_parent hn₁ hi hu hux hiu with rfl|rfl
          · exact h₁.ge
          · rw [young_conjugate H (by omega), h₁]
        refine le_trans ?_ (branch hx hy hz hyx hzx hne)
        rw [second_succ hn₁]
        rcases interior_parent hn₁ hx hi hy hz hyx hzx hne with hiy|hiz
        · exact Nat.add_le_add (ih _ (by omega) hn₁ hy hiy) (hl z hz hzx)
        · rw [Nat.add_comm]
          exact Nat.add_le_add (hl y hy hyx) (ih _ (by omega) hn₁ hz hiz)
      exact (second_add_two hn').trans ((Nat.add_le_add
        (ih _ (by omega) hn' hy hiy) (ih _ (by omega) hn' hz hiz)).trans
        ((branch ht hy hz hyt hzt hne).trans (H.branching ht hx htx)))

end LowDegree

theorem low_degrees_of_branch (H : YoungDegrees F)
    (branch : ∀ {n : ℕ} {x y z : ℕ → ℕ}, RowShape x (n + 1) → RowShape y n →
      RowShape z n → y ≤ x → z ≤ x → y ≠ z → F y + F z ≤ F x) :
    LowDegrees F := by
  refine ⟨young_conjugate H, fun hn x hx h => LowDegree.outside hn hx ?_⟩
  exact fun hi => h.not_ge (LowDegree.interior_degree H branch hn hx hi)

end CommonGeneratorThresholds
