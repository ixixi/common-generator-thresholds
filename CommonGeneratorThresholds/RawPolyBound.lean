module

public import CommonGeneratorThresholds.RawPolyDefs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open InvariantTensorRank Tensor
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem width_update {i j : ι} (hij : i ≠ j) (d : ι → ℕ) (n : ℕ) :
    width i (Function.update d j n) = rest i j d + n := by
  unfold width rest
  rw [← Finset.sum_erase_add _ (Function.update d j n)
    (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩), Function.update_self]
  exact congrArg (· + n) (Finset.sum_congr rfl fun k hk =>
    Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _)

theorem rest_comm (i j : ι) (d : ι → ℕ) : rest i j d = rest j i d := by
  unfold rest
  rw [Finset.erase_right_comm]

theorem width_add (i : ι) (d : ι → ℕ) : width i d + d i = ∑ k, d k :=
  Finset.sum_erase_add _ d (Finset.mem_univ _)

theorem width_mono {i : ι} {d e : ι → ℕ} (h : ∀ k, k ≠ i → d k ≤ e k) :
    width i d ≤ width i e :=
  Finset.sum_le_sum fun k hk => h k (Finset.mem_erase.mp hk).1

private theorem poly_le (P : RawPoint ι) (i : ι) (d e : ι → ℕ) {L : ℕ}
    (hL : width i d < L) (h : ∀ k, k ≠ i → d k ≤ e k) (N : ℕ) :
    P.eval (poly i d N) ≤ P.eval (poly i e L) := by
  let M (k : ι) (a : Fin N) (b : Fin L) : ℚ :=
    if b.val = a.val ∧ (k ≠ i → a.val ≤ d k) then 1 else 0
  have he : localMap (poly i e L) M = poly i d N := by
    funext x
    simp only [localMap,M,Finset.prod_boole,mul_ite,mul_one,mul_zero,Finset.mem_univ,true_implies]
    by_cases hs : ∀ k, k ≠ i → (x k).val ≤ d k
    · by_cases ht : ∀ k, (x k).val < L
      · let y (k : ι) : Fin L := ⟨(x k).val,ht k⟩
        rw [Fintype.sum_eq_single y]
        · rw [ite_eq_left (fun k => ⟨rfl,hs k⟩)]
          have hb : ∀ k, k ≠ i → (y k).val ≤ e k :=
            fun k hk => (hs k hk).trans (h k hk)
          unfold poly
          exact if_congr ((and_iff_right hb).trans (and_iff_right hs).symm) rfl rfl
        intro z hz
        exact ite_eq_right (fun hp => hz (funext fun k => Fin.ext (hp k).1))
      have hn : (x i).val ≠ width i (fun k => (x k).val) := by
        intro hv
        apply ht
        intro k
        by_cases hk : k = i
        · subst k
          exact hv.trans_lt ((width_mono hs).trans_lt hL)
        exact (hs k hk).trans_lt ((Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)).trans_lt hL)
      conv_rhs => unfold poly
      rw [ite_eq_right (fun hp => hn hp.2)]
      refine Finset.sum_eq_zero fun y _ => ite_eq_right ?_
      intro hp
      exact ht (fun k => (hp k).1 ▸ (y k).isLt)
    conv_rhs => unfold poly
    rw [ite_eq_right (fun hp => hs hp.1)]
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right (fun hp => hs (fun k => (hp k).2))
  rw [← he]
  exact P.restriction _ _

theorem poly_eval (P : RawPoint ι) (i : ι) (d : ι → ℕ) {L : ℕ} (hL : width i d < L) :
    P.eval (poly i d L) = value P i d :=
  le_antisymm (poly_le P i d d (Nat.lt_succ_self _) (fun _ _ => le_rfl) L)
    (poly_le P i d d hL (fun _ _ => le_rfl) _)

theorem value_mono (P : RawPoint ι) (i : ι) {d e : ι → ℕ}
    (h : ∀ k, k ≠ i → d k ≤ e k) : value P i d ≤ value P i e :=
  poly_le P i d e ((width_mono h).trans_lt (Nat.lt_succ_self _)) h _

theorem value_pos (P : RawPoint ι) (i : ι) (d : ι → ℕ) : 0 < value P i d := by
  refine zero_lt_one.trans_le (P.entry (fun _ => 0) ?_)
  simp [poly,width]

/-- Interpolation at distinct rational points gives a decomposition with one term
per output coefficient. -/
private theorem interpolation (i : ι) (d : ι → ℕ) :
    let L := width i d + 1
    ∃ M : ι → Fin L → Fin L → ℚ, localMap (signals (fun a : Fin L => fun _ : ι => a)) M =
      poly i d L := by
  let L := width i d + 1
  let v (t : Fin L) : ℚ := (t.val : ℚ)
  let V := Matrix.vandermonde v
  have hv : Function.Injective v := by
    intro a b hab
    apply Fin.ext
    unfold v at hab
    exact_mod_cast hab
  have hi : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  let M (k : ι) (a t : Fin L) : ℚ :=
    if k = i then V⁻¹ a t else if a.val ≤ d k then v t ^ a.val else 0
  refine ⟨M, ?_⟩
  funext x
  have hs : localMap (signals (fun a : Fin L => fun _ : ι => a)) M x =
      ∑ t, ∏ k, M k (x k) t := by
    simp only [localMap,signals,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by simp
  rw [hs]
  by_cases hx : ∀ k, k ≠ i → (x k).val ≤ d k
  · let b : Fin L := ⟨width i (fun k => (x k).val), Nat.lt_succ_of_le (width_mono hx)⟩
    calc
      _ = (V⁻¹ * V) (x i) b := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have he : M i (x i) t = V⁻¹ (x i) t := by simp [M]
        rw [he, show V t b = v t ^ b.val by rfl]
        change _ = _ * v t ^ (∑ k ∈ Finset.univ.erase i, (x k).val)
        rw [← Finset.prod_pow_eq_pow_sum]
        congr 1
        exact Finset.prod_congr rfl fun k hk => by
          have hki := (Finset.mem_erase.mp hk).1
          simp [M,hki,hx k hki]
      _ = _ := by
        rw [hi,Matrix.one_apply,poly]
        exact if_congr (Fin.ext_iff.trans (and_iff_right hx).symm) rfl rfl
  rw [poly,ite_eq_right (fun h => hx h.1)]
  push Not at hx
  obtain ⟨k,hk,hx⟩ := hx
  exact Finset.sum_eq_zero fun t _ => Finset.prod_eq_zero (Finset.mem_univ k)
    (by simp [M,hk,hx.not_ge])

theorem value_le (P : RawPoint ι) (i : ι) (d : ι → ℕ) : value P i d ≤ (width i d : ℝ) + 1 := by
  obtain ⟨M,he⟩ := interpolation i d
  unfold value
  rw [← he]
  exact (P.restriction _ M).trans_eq (by rw [P.diagonal,Fintype.card_fin]; push_cast; rfl)

end CommonGeneratorThresholds.CP
