module

public import CommonGeneratorThresholds.MultiWindowTrim

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {B : Type} [Fintype B] [DecidableEq B] [CharZero K] {z : Reference B h}

def dual (K : Type*) [Field K] [CharZero K] (z : Reference B h) :=
  Classical.choose ((coordMap K true z).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coord_injective K true z)))

theorem dual_comp (K : Type*) [Field K] [CharZero K] (z : Reference B h) :
    (dual K z).comp (coordMap K true z) = LinearMap.id :=
  Classical.choose_spec ((coordMap K true z).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coord_injective K true z)))

theorem dual_apply (v : Coord z → K) : dual K z (coordMap K true z v) = v := by
  rw [← LinearMap.comp_apply,dual_comp]; rfl

def slotOf (c : Coord z) : Slot z :=
  match c with
  | .inl p => .inl p
  | .inr (u,_) => .inr u

def loc (q : Slot z) (j : Fin h) : Coord z :=
  match q with
  | .inl p => .inl p
  | .inr u => .inr (u,j)

omit [CharZero K] in
theorem basis_factor (q : Slot z) (j : Fin h) :
    factor K q j.castSucc = coordMap K true z (Pi.single (loc q j) 1) := by
  funext x
  cases q with
  | inl p => exact (coord_inl K true z p x).symm
  | inr u => exact (coord_inr K true z u j x).symm

theorem last_factor (u : Extra z) :
    factor K (.inr u : Slot z) (Fin.last h) =
      -∑ j : Fin h, factor K (.inr u : Slot z) j.castSucc := by
  funext x
  have h0 := factor_zero (K := K) u x
  rw [Fin.sum_univ_castSucc] at h0
  simpa [Finset.sum_apply] using eq_neg_of_add_eq_zero_right h0

theorem factor_coord (q : Slot z) (t : Fin (h+1)) :
    factor K q t ∈ LinearMap.range (coordMap K true z) := by
  cases q with
  | inl p => exact ⟨_,funext (coord_inl K true z p)⟩
  | inr u =>
    induction t using Fin.lastCases with
    | last =>
      rw [last_factor]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun j _ =>
        ⟨_,(basis_factor (.inr u : Slot z) j).symm⟩))
    | cast j => exact ⟨_,(basis_factor (.inr u : Slot z) j).symm⟩

theorem dual_factor (q r : Slot z) (a : Fin h) (t : Fin (h+1)) :
    dual K z (factor K q t) (loc r a) =
      if q = r then (if r.isRight then vertex K t a else 1) else 0 := by
  cases q with
  | inl p =>
    have he : factor K (.inl p : Slot z) t = coordMap K true z (Pi.single (.inl p) 1) :=
      (funext (coord_inl K true z p)).symm
    rw [he,dual_apply]
    cases r <;> simp [loc,Pi.single_apply,eq_comm]
  | inr u =>
    induction t using Fin.lastCases with
    | last =>
      rw [last_factor,map_neg,map_sum,Pi.neg_apply,Finset.sum_apply]
      simp_rw [basis_factor,dual_apply]
      cases r <;> simp [loc,Pi.single_apply,vertex,Ne.symm (Fin.castSucc_ne_last _),ite_and,eq_comm]
      split <;> simp
    | cast j =>
      rw [basis_factor,dual_apply]
      cases r <;> simp [loc,Pi.single_apply,vertex,ite_and,eq_comm]

def balance (K : Type*) [Field K] (a t : Fin (h+1)) : K :=
  (if a = t then 1 else 0) - 1 / (h+1 : K)

def position (K : Type*) [Field K] [CharZero K] (q : Slot z) (a : Fin (h+1))
    (w : (Fin (h+1) → B) → K) : K :=
  match q with
  | .inl p => dual K z w (.inl p)
  | .inr u => ∑ j : Fin h, dual K z w (.inr (u,j)) * balance K a j.castSucc

theorem position_factor (q r : Slot z) (a t : Fin (h+1)) :
    position K r a (factor K q t) =
      if q = r then (if r.isRight then balance K a t else 1) else 0 := by
  cases r with
  | inl p =>
    cases q with
    | inl b =>
      have he : factor K (.inl b : Slot z) t = coordMap K true z (Pi.single (.inl b) 1) :=
        (funext (coord_inl K true z b)).symm
      simp [position,he,dual_apply,Pi.single_apply,eq_comm]
    | inr u =>
      induction t using Fin.lastCases with
      | last =>
        simp only [position,last_factor,map_neg,map_sum]
        simp_rw [basis_factor,dual_apply]
        simp [loc]
      | cast j => simp [position,basis_factor,dual_apply,loc]
  | inr u =>
    have he (j : Fin h) := dual_factor (K := K) q (.inr u : Slot z) j t
    simp only [loc,Sum.isRight_inr,ite_true] at he
    simp only [position,he,Sum.isRight_inr,ite_true]
    split_ifs with hq
    · induction t using Fin.lastCases with
      | last =>
        have hn : (h+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
        have hx : ∑ t : Fin (h+1), balance K a t = 0 := by
          simp [balance,Finset.sum_sub_distrib,nsmul_eq_mul,mul_inv_cancel₀ hn]
        rw [Fin.sum_univ_castSucc] at hx
        simp only [vertex,Ne.symm (Fin.castSucc_ne_last _),ite_false,ite_true,zero_sub,
          neg_one_mul,Finset.sum_neg_distrib]
        exact neg_eq_of_add_eq_zero_right hx
      | cast j => simp [vertex]
    simp

theorem position_linear (q : Slot z) (a : Fin (h+1)) (w : (Fin (h+1) → B) → K) :
    (∑ t, w t * position K q a (Pi.single t 1)) = position K q a w := by
  have hw : (∑ t, w t • Pi.single t (1:K)) = w := by
    funext y
    simp [Pi.single_apply,Finset.sum_apply]
  have hl (i : Coord z) : ∑ t, w t * dual K z (Pi.single t 1) i = dual K z w i := by
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      congrArg (fun y => dual K z y i) hw
  cases q with
  | inl p => exact hl _
  | inr u =>
    simp only [position,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hl]

end CommonGeneratorThresholds.Multi
