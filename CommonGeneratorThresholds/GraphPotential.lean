module

public import CommonGeneratorThresholds.GraphReduce

@[expose] public section
noncomputable section

namespace CommonGeneratorThresholds.GraphSplit
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mass (W : Table ι) : ℝ := cost W (fun _ _ => 1)

def credit (D : Table ι) (x : ι) (r : ℝ) (W : Table ι) : ℝ :=
  cost W D - 2 * r * cap W {x}

omit [DecidableEq ι] [Fintype ι] in
private theorem closed_all {α : Sort*} {P : Table ι → α → Prop}
    (h : ∀ a, IsClosed {W | P W a}) : IsClosed {W | ∀ a, P W a} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter h

omit [DecidableEq ι] [Fintype ι] in
private theorem closed_and {P Q : Table ι → Prop}
    (h : IsClosed {W | P W}) (k : IsClosed {W | Q W}) : IsClosed {W | P W ∧ Q W} :=
  h.inter k

omit [DecidableEq ι] in
theorem continuous_cost (D : Table ι) : Continuous (fun W => cost W D) := by
  unfold cost
  fun_prop

variable {S : Finset ι} {W D : Table ι} {x : ι} {t r : ℝ}

/-- Among the tables satisfying the remaining cut bounds, minimize edge mass
subject to the cost budget after accounting for the vertex under removal. -/
theorem min_mass (hR : Regular (insert x S) W) (hF : Feasible S t W) (D : Table ι) (r : ℝ) :
    ∃ A, Regular (insert x S) A ∧ Feasible S t A ∧ credit D x r A ≤ credit D x r W ∧
      ∀ B, Regular (insert x S) B → Feasible S t B → credit D x r B ≤ credit D x r A →
        mass A ≤ mass B := by
  let T := {A | Regular (insert x S) A ∧ Feasible S t A ∧
    credit D x r A ≤ credit D x r W ∧ mass A ≤ mass W}
  have hm : Continuous (mass (ι:=ι)) := continuous_cost _
  have hc : Continuous (credit D x r) :=
    (continuous_cost D).sub (continuous_const.mul (continuous_cost _))
  have hT : IsClosed T := by
    unfold T Regular Feasible
    refine closed_and (closed_and ?_ (closed_and ?_ ?_)) (closed_and ?_
      (closed_and (isClosed_le hc continuous_const) (isClosed_le hm continuous_const)))
    · exact closed_all fun i => closed_all fun j => isClosed_le continuous_const (by fun_prop)
    · exact closed_all fun i => closed_all fun j => isClosed_eq (by fun_prop) (by fun_prop)
    · exact closed_all fun i => closed_all fun j => closed_all fun _ => closed_all fun _ =>
        isClosed_eq (by fun_prop) continuous_const
    exact closed_all fun U => closed_all fun _ => isClosed_le continuous_const (continuous_cost _)
  have hK : IsCompact T := by
    refine (isCompact_Icc (a:=(0 : Table ι)) (b:=fun _ _ => mass W)).of_isClosed_subset hT ?_
    intro A hA
    have hn := hA.1.1
    refine ⟨hn,fun i j => le_trans ?_ hA.2.2.2⟩
    simp only [mass,cost,mul_one]
    exact (single_le_sum (f:= A i) (fun _ _ => hn _ _) (mem_univ j)).trans
      (single_le_sum (f:=fun i => ∑ j, A i j) (fun _ _ => sum_nonneg (fun _ _ => hn _ _)) (mem_univ i))
  obtain ⟨A,hA,ha⟩ := hK.exists_isMinOn ⟨W,hR,hF,le_rfl,le_rfl⟩ hm.continuousOn
  refine ⟨A,hA.1,hA.2.1,hA.2.2.1,fun B hb hf hc' => ?_⟩
  rcases le_total (mass B) (mass W) with h|h
  · exact ha ⟨hb,hf,hc'.trans hA.2.2.1,h⟩
  exact hA.2.2.2.trans h

/-- Pair incident edges until no positive edge at x is left. The amount
removed is real, so compact minimization replaces an iteration count. -/
theorem eliminate (hR : Regular (insert x S) W) (hf : Feasible S t W) (hx : x ∉ S)
    (hs : ∀ i j, D i j = D j i)
    (hD : ∀ u ∈ S, ∀ v ∈ S, 2 * r + D u v ≤ D x u + D x v) :
    ∃ A, Regular S A ∧ Feasible S t A ∧ cost A D ≤ cost W D - 2 * r * cap W {x} := by
  obtain ⟨A,hA,hF,hc,hm⟩ := min_mass hR hf D r
  have h0 (u : ι) (hne : x ≠ u) : A x u = 0 := by
    by_contra ha
    have hu : 0 < A x u := (hA.1 x u).lt_of_ne (Ne.symm ha)
    have hU : u ∈ S := by
      by_contra h
      exact ha ((hA.2.1 x u).trans (hA.2.2 u x (by simp [hne.symm,h]) hne.symm))
    obtain ⟨v,hV,hv,hp⟩ := split_partner hA hF hx hu hU
    obtain ⟨a,ha',h₁,h₂,h₃⟩ := choose_amount hu hv hp
    have hne' : x ≠ v := fun h => hx (h.symm ▸ hV)
    have hC : credit D x r (move A x u v a) ≤ credit D x r A := by
      unfold credit cap
      rw [move_cost,move_cost,hs v u,hs u x,hs v x]
      simp only [arc,mem_singleton,hne.symm,hne'.symm,not_true_eq_false,and_false,
        false_and,true_and,not_false_eq_true,ite_false,ite_true]
      linarith only [mul_le_mul_of_nonneg_left (hD u hU v hV) ha'.le]
    have hl := hm _ (move_regular hA hx hU hV ha'.le h₁ h₂)
      (move_feasible hF hx h₃) hC
    rw [mass,mass,move_cost] at hl
    linarith
  have hZ : cap A {x} = 0 := by
    rw [cap_eq,sum_singleton]
    exact sum_eq_zero fun j hj => h0 j (Ne.symm (by simpa using hj))
  unfold credit at hc
  rw [hZ,mul_zero,sub_zero] at hc
  refine ⟨A,⟨hA.1,hA.2.1,?_⟩,hF,hc⟩
  intro i j hi hij
  by_cases e : i = x
  · subst i; exact h0 _ hij
  exact hA.2.2 _ _ (by simp [e,hi]) hij

end CommonGeneratorThresholds.GraphSplit
