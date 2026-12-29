module

public import CommonGeneratorThresholds.MultiWindowTest

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

abbrev alph (A B : Type) : Bool → Type
  | false => A
  | true => B

instance alphFintype (A B : Type) [Fintype A] [Fintype B] (b : Bool) : Fintype (alph A B b) := by
  cases b
  · exact inferInstanceAs (Fintype A)
  exact inferInstanceAs (Fintype B)

instance alphNonempty (A B : Type) [Nonempty A] [Nonempty B] (b : Bool) : Nonempty (alph A B b) := by
  cases b
  · exact inferInstanceAs (Nonempty A)
  exact inferInstanceAs (Nonempty B)

instance alphDecidableEq (A B : Type) [DecidableEq A] [DecidableEq B] (b : Bool) : DecidableEq (alph A B b) := by
  cases b
  · exact inferInstanceAs (DecidableEq A)
  exact inferInstanceAs (DecidableEq B)

variable {P : Bool → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  [∀ i, DecidableEq (P i)] [CharZero K]

theorem row_matrix (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : Fintype.card (P true) + 2 ≤ h+1) (Z : ∀ i, Reference (P i) h)
    {X : (∀ i, Fin (h+1) → P i) → K} (hi : Invariant X) (hx : asymptoticRank X < secondDegree (h+1))
    (w : Fin (h+1) → P false) : (fun a => X (both w a)) ∈ LinearMap.range (coordMap K true (Z true)) := by
  have hm : min (Fintype.card (P false)) (Fintype.card (P true)) + 2 ≤ h+1 :=
    (Nat.add_le_add_right (min_le_right _ _) 2).trans hd
  have hr := sharp_space Z HS hn hm (le_max_left 1 (asymptoticRank X))
    (max_lt (by exact_mod_cast (show 1 < secondDegree (h+1) from
      lt_trans (by omega) (second_degree_gt hn))) hx) hi (le_max_right _ _)
  generalize max 1 (asymptoticRank X) = t at hr
  clear hi hx
  induction hr using Submodule.span_induction with
  | mem U hU =>
    rcases Finset.mem_union.mp hU with hc|hc
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
      refine ⟨(if profile w = p false then (1:K) else 0) • Pi.single (.inl (p true)) 1,?_⟩
      funext a
      by_cases e : profile w = p false <;> simp [e,coord_inl,constantUnit,bool_eq,both]
    split at hc
    · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hc
      let v (j : Fin h) := coordMap K false (Z false) (Pi.single (.inr (r false,j)) 1) w
      refine ⟨∑ j, v j • Pi.single (.inr (r true,j)) 1,?_⟩
      funext a
      unfold centered morph
      rw [assemble_right]
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.prod_bool,both,v]
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]; congr!
    simp at hc
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul c _ _ h1 => exact Submodule.smul_mem _ c h1

variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)]

theorem row_window (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1) (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1)
    (Z : ∀ i, Reference (I i) h) {X : (∀ i, Fin (h+1) → I i) → K}
    (hi : Invariant X) (hx : asymptoticRank X < secondDegree (h+1))
    (i : ι) (x : ∀ i, Fin (h+1) → I i) :
    row X i x ∈ LinearMap.range (coordMap K true (Z i)) := by
  let P := alph (∀ i, I i) (I i)
  let R : ∀ b, Reference (P b) h := both (P := fun b => Reference (P b) h)
    (references _ _) (Z i)
  let F := fun (a : Fin (h+1) → ∀ i, I i) k j => a j k
  let G := fun a => Function.update x i a
  let Y := cutting (P := fun b => Fin (h+1) → P b) X {i}ᶜ F G
  have he (a b) : Y (both a b) = X (Function.update (F a) i b) := by
    apply congrArg X
    funext k
    by_cases hk : k = i
    · subst k; simp [G,both]
    simp [hk,both]
  have hy : Invariant Y := by
    intro σ y
    simp only [cutting,Y]
    rw [← hi σ (fun k => if k ∈ ({i} : Finset ι)ᶜ then F (y false) k else G (y true) k)]
    apply congrArg X
    funext k j
    by_cases hk : k = i
    · subst k; simp [G]
    simp [hk,F]
  let w : Fin (h+1) → P false := fun j i => x i j
  have hrow : row X i x = fun a => Y (both w a) := by
    funext a
    exact (he _ _).symm
  rw [hrow]
  exact row_matrix (P := P) HS hn (hd i) R hy ((cutting_bound _ _ _ _).trans_lt hx) _

end CommonGeneratorThresholds.Multi
