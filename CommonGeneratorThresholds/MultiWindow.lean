module

public import CommonGeneratorThresholds.Consequences

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

/-- In the basis indexed by all but the last position, the last vertex
of the centred simplex is minus the sum of all other vertices. -/
def vertex (K : Type*) [Field K] (t : Fin (h+1)) (a : Fin h) : K :=
  (if t = a.castSucc then 1 else 0) - if t = Fin.last h then 1 else 0

def simplex (K : Type*) [Field K] (h : ℕ) (ι : Type) [Fintype ι] (x : ι → Fin h) : K :=
  ∑ t : Fin (h+1), ∏ i, vertex K t (x i)

omit [DecidableEq ι] in
theorem simplex_value [Nonempty ι] (x : ι → Fin h) :
    simplex K h ι x = (if ∀ i j, x i = x j then 1 else 0) + (-1 : K)^Fintype.card ι := by
  rw [simplex, Fin.sum_univ_castSucc]
  simp only [vertex, Fin.castSucc_inj,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _),
    ite_false,ite_true, sub_zero,zero_sub,Finset.prod_const,Finset.card_univ,Finset.prod_boole,
    Finset.mem_univ,true_implies]
  congr 1
  obtain ⟨i⟩ := ‹Nonempty ι›
  split_ifs with hc
  · simp [fun j => hc i j |>.symm]
  have h' (a : Fin h) : ¬∀ j, a = x j := fun e => hc fun j k => (e j).symm.trans (e k)
  simp [h']

omit [Fintype ι] [DecidableEq ι] in
theorem third {a b : Fin h} (hh : 3 ≤ h) : ∃ t : Fin h, t ≠ a ∧ t ≠ b := by
  by_contra! hn
  have hs : (Finset.univ : Finset (Fin h)) ⊆ {a,b} := by
    intro t _
    by_cases ht : t = a
    · simp [ht]
    simp [hn t ht]
  have hc := Finset.card_le_card hs
  have hb := Finset.card_insert_le a ({b} : Finset (Fin h))
  rw [Finset.card_univ,Fintype.card_fin] at hc
  rw [Finset.card_singleton] at hb
  omega

/-- In each two-coordinate slice, varying a coordinate while avoiding
the other coordinate leaves its value unchanged. -/
def PairRule (C : (ι → Fin h) → K) : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ (x : ι → Fin h) (t : Fin h), x i ≠ x j → t ≠ x j →
    C (Function.update x i t) = C x

omit [Fintype ι] in
omit [Field K] in
theorem pair_change {C : (ι → Fin h) → K} (hh : 3 ≤ h) (hc : PairRule C)
    {i j : ι} (hij : i ≠ j) {x : ι → Fin h} (hx : x i ≠ x j) {a b : Fin h} (he : a ≠ b) :
    C (Function.update (Function.update x i a) j b) = C x := by
  obtain ⟨t,ht,ht'⟩ := third (a := x j) (b := b) hh
  have h₁ := hc i j hij x t hx ht
  have h₂ := hc j i hij.symm (Function.update x i t) b
    (by simp [Function.update_of_ne hij.symm,Ne.symm ht]) (by simp [Ne.symm ht'])
  have h₃ := hc i j hij (Function.update (Function.update x i t) j b) a
    (by simp [Function.update_of_ne hij,ht']) (by simp [he])
  rw [Function.update_comm hij.symm,Function.update_idem] at h₃
  exact h₃.trans (h₂.trans h₁)

omit [Fintype ι] in
omit [Field K] in
theorem pair_single {C : (ι → Fin h) → K} (hh : 3 ≤ h) (hc : PairRule C)
    {x : ι → Fin h} {i j : ι} (hx : x i ≠ x j) {k : ι} (hki : k ≠ i)
    (hkj : k ≠ j) (a : Fin h) : C (Function.update x k a) = C x := by
  by_cases ha : a = x i
  · by_cases hk : x k = x j
    · obtain ⟨t,ht,ht'⟩ := third (a := x i) (b := x j) hh
      have h₁ := hc _ _ hki x t (hk ▸ Ne.symm hx) ht
      have h₂ := hc _ _ hkj (Function.update x k t) a
        (by simp [Function.update_of_ne hkj.symm,ht'])
        (by simp [Function.update_of_ne hkj.symm,ha,hx])
      rwa [Function.update_idem,h₁] at h₂
    exact hc _ _ hkj x a hk (ha ▸ hx)
  by_cases hk : x k = x i
  · by_cases hb : a = x j
    · obtain ⟨t,ht,ht'⟩ := third (a := x j) (b := x i) hh
      have h₁ := hc _ _ hkj x t (hk ▸ hx) ht
      have h₂ := hc _ _ hki (Function.update x k t) a
        (by simp [Function.update_of_ne hki.symm,ht'])
        (by simp [Function.update_of_ne hki.symm,ha])
      rwa [Function.update_idem,h₁] at h₂
    exact hc _ _ hkj x a (hk ▸ hx) hb
  exact hc _ _ hki x a hk ha

omit [Field K] in
theorem pair_normal {C : (ι → Fin h) → K} (hh : 3 ≤ h) (hc : PairRule C)
    {x : ι → Fin h} {i j : ι} (hx : x i ≠ x j)
    {a b : Fin h} (hab : a ≠ b) :
    C (Function.update (fun _ => b) i a) = C x := by
  have hij : i ≠ j := fun e => hx (congrArg x e)
  let z := Function.update (Function.update x i a) j b
  let y := Function.update (fun _ : ι => b) i a
  have hzi : z i = a := by simp [z,Function.update_of_ne hij]
  have hzj : z j = b := by simp [z]
  have hyi : y i = a := by simp [y]
  have hyj : y j = b := by simp [y,Function.update_of_ne hij.symm]
  have aux (s : Finset ι) : C (fun k => if k ∈ s then y k else z k) = C z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s _ ih =>
      let w := fun l => if l ∈ s then y l else z l
      have hwi : w i = a := by simp [w,hyi,hzi]
      have hwj : w j = b := by simp [w,hyj,hzj]
      have he : (fun l => if l ∈ insert k s then y l else z l) = Function.update w k (y k) := by
        funext l
        by_cases hl : l = k
        · subst l; simp
        simp [w,hl]
      rw [he]
      refine Eq.trans ?_ ih
      change C _ = C w
      by_cases hi : k = i
      · subst k; rw [hyi,← hwi, Function.update_eq_self]
      by_cases hj : k = j
      · subst k; rw [hyj,← hwj, Function.update_eq_self]
      exact pair_single hh hc (by rw [hwi,hwj]; exact hab) hi hj _
  have hz : C y = C z := by simpa only [Finset.mem_univ,ite_true] using aux Finset.univ
  exact hz.trans (pair_change hh hc hij hx hab)

omit [Field K] in
theorem mixed_unique {C : (ι → Fin h) → K} (hh : 3 ≤ h) (hc : PairRule C)
    {x y : ι → Fin h} {i j k l : ι} (hx : x i ≠ x j) (hy : y k ≠ y l) : C x = C y := by
  let a := x i
  let b := x j
  have hab : a ≠ b := hx
  rw [← pair_normal hh hc hx hab, ← pair_normal hh hc hy hab]
  by_cases e : i = k
  · rw [e]
  let z := Function.update (fun _ : ι => b) i a
  have hz : z k ≠ z i := by simp [z,Function.update_of_ne (Ne.symm e),Ne.symm hab]
  exact (pair_normal hh hc hz hab).symm


def FlipRule (C : (ι → Fin h) → K) : Prop :=
  ∀ (i : ι) (a b : Fin h), a ≠ b →
    let x := Function.update (fun _ => a) i b
    C x = (-1 : K)^(Fintype.card ι - 1) * (C x - C (fun _ => a))

omit [DecidableEq ι] in
theorem sign_square (l : ℕ) : (-1 : K)^l * (-1)^l = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem simplex_normal [Nonempty ι] {C : (ι → Fin h) → K} (hh : 3 ≤ h)
    (hc : PairRule C) (hf : FlipRule C) : ∃ c : K, C = c • simplex K h ι := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ht (a : Fin h) : ∃ b : Fin h, a ≠ b := by
    obtain ⟨b,hb,_⟩ := third (a := a) (b := a) hh
    exact ⟨b,hb.symm⟩
  cases subsingleton_or_nontrivial ι with
  | inl hs =>
    refine ⟨0,?_⟩
    rw [zero_smul]
    funext x
    obtain ⟨b,hb⟩ := ht (x i)
    have he := hf i _ _ hb
    have h1 : Fintype.card ι = 1 := Fintype.card_eq_one_iff.mpr ⟨i,fun _ => Subsingleton.elim _ _⟩
    have hx : (fun _ : ι => x i) = x := funext fun j => congrArg x (Subsingleton.elim _ _)
    simp only [hx,h1,tsub_self,pow_zero,one_mul,eq_sub_iff_add_eq,add_eq_left] at he
    exact he
  | inr ht₁ =>
    obtain ⟨j,hj⟩ := exists_ne i
    let a : Fin h := ⟨0, by omega⟩
    obtain ⟨b,hb⟩ := ht a
    let z := Function.update (fun _ : ι => a) i b
    have hz : z j ≠ z i := by simp [z,Function.update_of_ne hj,hb]
    let l := Fintype.card ι
    have hl : l = l-1+1 := (Nat.sub_add_cancel Fintype.card_pos).symm
    refine ⟨(-1 : K)^l * C z,?_⟩
    funext x
    rw [Pi.smul_apply,smul_eq_mul,simplex_value]
    by_cases hx : ∀ i j, x i = x j
    · let v := x i
      obtain ⟨w,hw⟩ := ht v
      let y := Function.update (fun _ : ι => v) i w
      have hy : y j ≠ y i := by simp [y,Function.update_of_ne hj,hw]
      have he : C y = (-1 : K)^(l-1) * (C y - C x) := by
        have hh' : (fun _ : ι => v) = x := funext (hx i)
        exact (hf i _ _ hw).trans (by rw [show x = (fun _ : ι => v) from hh'.symm])
      have hsign : (-1 : K)^(l-1) = -(-1 : K)^l := by
        nth_rw 2 [hl]
        rw [pow_succ,mul_neg_one,neg_neg]
      rw [mixed_unique hh hc hy hz, hsign] at he
      rw [ite_eq_left hx]
      change C x = _ * (1 + (-1 : K)^l)
      linear_combination -((-1 : K)^l) * he - C x * sign_square (K := K) l
    push Not at hx
    obtain ⟨k,m,hkm⟩ := hx
    rw [mixed_unique hh hc hkm hz, ite_eq_right (fun e => hkm (e k m)),zero_add,mul_right_comm,
      sign_square,one_mul]

end CommonGeneratorThresholds.Multi
