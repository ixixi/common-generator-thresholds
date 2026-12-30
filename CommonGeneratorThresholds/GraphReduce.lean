module

public import CommonGeneratorThresholds.GraphSplit

@[expose] public section
noncomputable section

namespace CommonGeneratorThresholds.GraphSplit
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def charge (a b : ι) (r : ℝ) (i j : ι) : ℝ := if i = a ∧ j = b then r else 0

def move (W : Table ι) (x u v : ι) (r : ℝ) : Table ι := fun i j =>
  W i j + (charge u v r i j + charge v u r i j) -
    (charge x u r i j + charge u x r i j + charge x v r i j + charge v x r i j)

theorem charge_cost (a b : ι) (r : ℝ) (D : Table ι) :
    cost (charge a b r) D = r * D a b := by
  simp [cost,charge,ite_mul,ite_and]

theorem move_cost (W : Table ι) (x u v : ι) (r : ℝ) (D : Table ι) :
    cost (move W x u v r) D =
      cost W D + r * (D u v + D v u - (D x u + D u x + D x v + D v x)) := by
  unfold move
  simp only [cost,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  have h (a b : ι) : (∑ i, ∑ j, charge a b r i j * D i j) = r * D a b := charge_cost _ _ _ _
  simp only [h]
  ring

variable {S U : Finset ι} {W : Table ι} {t r : ℝ} {x u v : ι}

omit [Fintype ι] in
theorem move_regular (hR : Regular (insert x S) W) (hx : x ∉ S)
    (hu : u ∈ S) (hv : v ∈ S) (hr : 0 ≤ r) (ha : 2 * r ≤ W x u) (hb : 2 * r ≤ W x v) :
    Regular (insert x S) (move W x u v r) := by
  have hxu : x ≠ u := fun h => hx (h.symm ▸ hu)
  have hxv : x ≠ v := fun h => hx (h.symm ▸ hv)
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j hi hij => ?_⟩
  · have ch (a b : ι) : 0 ≤ charge a b r i j := by unfold charge; split <;> simp [hr]
    unfold move
    apply sub_nonneg.mpr
    refine le_trans ?_ (le_add_of_nonneg_right (add_nonneg (ch u v) (ch v u)))
    have h := hR.1 i j
    have h₁ := hR.2.1 i j
    unfold charge
    split_ifs <;> grind
  · unfold move
    rw [hR.2.1 i j]
    simp only [charge,and_comm]
    ring
  have hi' := mem_insert.not.mp hi
  have h₁ : i ≠ u := fun h => hi' (.inr (h.symm ▸ hu))
  have h₂ : i ≠ v := fun h => hi' (.inr (h.symm ▸ hv))
  have h₃ : i ≠ x := fun h => hi' (.inl h)
  simp [move,charge,h₁,h₂,h₃,hR.2.2 i j hi hij]

theorem choose_amount (ha : 0 < W x u) (hb : 0 < W x v)
    (hp : ∀ U, Inside S U → u ∈ U → v ∈ U → t < cap W U) :
    ∃ r : ℝ, 0 < r ∧ 2 * r ≤ W x u ∧ 2 * r ≤ W x v ∧
    ∀ U, Inside S U → u ∈ U → v ∈ U → 2 * r ≤ cap W U - t := by
  classical
  let T := univ.filter fun U => Inside S U ∧ u ∈ U ∧ v ∈ U
  let A := insert (W x u) (insert (W x v) (T.image fun U => cap W U - t))
  obtain ⟨a,ha',hm⟩ := exists_min_image A id (by exact ⟨_,mem_insert_self ..⟩)
  have h : 0 < a := by
    simp only [A,mem_insert,mem_image] at ha'
    rcases ha' with rfl|rfl|⟨U,hU,rfl⟩
    · exact ha
    · exact hb
    obtain ⟨hU,hu,hv⟩ := (mem_filter.mp hU).2
    exact sub_pos.mpr (hp U hU hu hv)
  refine ⟨a/2, by positivity, ?_⟩
  rw [show (2:ℝ)*(a/2) = a by ring]
  refine ⟨hm _ (mem_insert_self ..),hm _ (mem_insert_of_mem (mem_insert_self ..)),?_⟩
  exact fun U hU hu hv => hm _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hU,hu,hv⟩))))

theorem move_feasible (hf : Feasible S t W) (hx : x ∉ S)
    (hc : ∀ U, Inside S U → u ∈ U → v ∈ U → 2 * r ≤ cap W U - t) :
    Feasible S t (move W x u v r) := by
  intro U hU
  have hx' : x ∉ U := fun h => hx (hU.2.1 h)
  have h := hf _ hU
  rw [cap,move_cost]
  unfold cap at h hc
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [arc,hx',hu,hv] <;> first | exact h | linarith [hc U hU hu hv]

end CommonGeneratorThresholds.GraphSplit
