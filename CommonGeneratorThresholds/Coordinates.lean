module

public import CommonGeneratorThresholds.Letters

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {h n : ℕ}
  {K : Type*} [Field K]

def testLetter (K : Type*) [Field K] (a b : A) : K := if a = b then 1 else 0
def frequency (K : Type*) [Field K] (p : Sym A n) (a : A) : K :=
  ∑ j, testLetter K (rep p j) a

omit [Fintype A] in
theorem frequency_sum {x : Fin n → A} {p : Sym A n} (hp : profile x = p) (a : A) :
    ∑ j, testLetter K (x j) a = frequency K p a := by
  obtain ⟨σ,hσ⟩ := perm_of_profile (hp.trans (profile_rep _).symm)
  rw [← hσ]
  exact Equiv.sum_comp σ (fun j => testLetter K (rep p j) a)

abbrev Coord (z : Reference A h) := Sym A (h+1) ⊕ (Extra z × Fin h)

def variation (K : Type*) [Field K] (i : Bool) (z : Reference A h) (u : Extra z)
    (j : Fin h) (x : Fin (h+1) → A) : K :=
  if profile x = u.1 then
    testLetter K (x j.castSucc) u.2.val -
    if i then frequency K u.1 u.2.val / (h+1 : K) else testLetter K (x (Fin.last h)) u.2.val
  else 0

def coordMap (K : Type*) [Field K] (i : Bool) (z : Reference A h) :
    (Coord z → K) →ₗ[K] ((Fin (h+1) → A) → K) where
  toFun v x := v (.inl (profile x)) +
    ∑ u : Extra z, ∑ j, v (.inr (u,j)) * variation K i z u j x
  map_add' _ _ := by
    funext x
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,Finset.mul_sum,mul_assoc]

theorem coord_inl (K : Type*) [Field K] (i : Bool) (z : Reference A h)
    (p : Sym A (h+1)) (x) :
    coordMap K i z (Pi.single (.inl p) 1) x = if profile x = p then 1 else 0 := by
  simp [coordMap,Pi.single_apply]

theorem coord_inr (K : Type*) [Field K] (i : Bool) (z : Reference A h)
    (u : Extra z) (j : Fin h) (x) :
    coordMap K i z (Pi.single (.inr (u,j)) 1) x = variation K i z u j x := by
  simp [coordMap,Pi.single_apply,ite_and]

theorem variation_swap (K : Type*) [Field K] (i : Bool) (z : Reference A h) (u v : Extra z)
    (j k : Fin h) {x : Fin (h+1) → A} (hp : profile x = u.1) (hj : x j.castSucc = u.2.val)
    (hl : x (Fin.last h) = z.base u.1) :
    variation K i z v k x - variation K i z v k (x ∘ swap j.castSucc (Fin.last h)) =
      if v = u then ((if k = j then 1 else 0) + if i then 0 else 1) else 0 := by
  by_cases he : u.1 = v.1
  · have hne : z.base u.1 ≠ v.2.val := by rw [he]; exact v.2.property.1.symm
    have hh : u.2.val = v.2.val ↔ v = u := by
      constructor
      · exact fun h => Sigma.ext he.symm ((Subtype.heq_iff_coe_eq (by simp [he])).2 h.symm)
      rintro rfl
      rfl
    by_cases hk : k = j
    · subst k
      simp only [variation,profile_perm,hp,ite_eq_left he,ite_true,Function.comp_apply,
        swap_apply_left,swap_apply_right,hj,hl,testLetter,hh,hne,ite_false]
      split_ifs <;> ring
    have hcast : k.castSucc ≠ j.castSucc := fun h => hk (Fin.castSucc_injective _ h)
    simp only [variation,profile_perm,hp,ite_eq_left he,Function.comp_apply,
      swap_apply_right,swap_apply_of_ne_of_ne hcast k.castSucc_ne_last,hj,hl,testLetter,hh,
      hne,ite_false,hk]
    split_ifs <;> ring
  have hne : v ≠ u := fun h => he (congrArg Sigma.fst h.symm)
  simp [variation,profile_perm,hp,he,hne]

theorem coord_injective (K : Type*) [Field K] [CharZero K] (i : Bool) (z : Reference A h) :
    Function.Injective (coordMap K i z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv' (u : Extra z) (j : Fin h) : v (.inr (u,j)) = 0 := by
    let f (k) := v (.inr (u,k))
    have H (j : Fin h) : f j + (∑ k, f k) * (if i then 0 else 1) = 0 := by
      obtain ⟨x,hp,hj,hl⟩ := exchange_word z u j
      have hh := sub_eq_zero.mpr ((congrFun hv x).trans
        (congrFun hv (x ∘ swap j.castSucc (Fin.last h))).symm)
      simp only [coordMap,LinearMap.coe_mk,AddHom.coe_mk,profile_perm,add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib,← mul_sub,variation_swap K i z u _ j _ hp hj hl] at hh
      simpa [f,mul_add,Finset.sum_add_distrib,Finset.sum_mul,ite_mul] using hh
    cases i
    · have hs := Finset.sum_eq_zero (s := Finset.univ) (fun k _ => H k)
      simp [Finset.sum_add_distrib] at hs
      have ht : (∑ k, f k) * (h+1 : K) = 0 := by
        rw [mul_add,mul_one,mul_comm _ (h : K),add_comm]
        exact hs
      have he := (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Nat.succ_ne_zero h)
      simpa [he,f] using H j
    simpa [f] using H j
  funext t
  rcases t with p|⟨u,j⟩
  · simpa [coordMap,profile_rep,hv'] using congrFun hv (rep p)
  exact hv' u j

end CommonGeneratorThresholds
