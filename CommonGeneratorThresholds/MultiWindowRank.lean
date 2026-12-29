module

public import CommonGeneratorThresholds.MultiWindow

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {I : ι → Type} [∀ i, Fintype (I i)] {P : Bool → Type} [∀ i, Fintype (P i)]

/-- The two sides of a cut can be sampled with repetitions. -/
def cutting (X : (∀ i, I i) → K) (s : Finset ι)
    (f : P false → ∀ i, I i) (g : P true → ∀ i, I i) (x : ∀ i, P i) : K :=
  X (fun i => if i ∈ s then f (x false) i else g (x true) i)

theorem cutting_rank (X : (∀ i, I i) → K) (s : Finset ι)
    (f : P false → ∀ i, I i) (g : P true → ∀ i, I i) :
    rank (cutting (P := P) X s f g) ≤ rank X := by
  obtain ⟨a,u,hu⟩ := rank_spec X
  let v : Fin (rank X) → ∀ i, P i → K := fun j i => match i with
    | false => fun y => ∏ k ∈ s, u j k (f y k)
    | true => fun y => ∏ k ∈ sᶜ, u j k (g y k)
  refine rank_le ⟨a,v,fun x => ?_⟩
  rw [cutting,hu]
  refine Finset.sum_congr rfl fun j _ => congrArg (a j * ·) ?_
  rw [Fintype.prod_bool,mul_comm,← Finset.prod_mul_prod_compl s]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => by simp [hi])
    (Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi])

theorem cutting_bound (X : (∀ i, I i) → K) (s : Finset ι)
    (f : P false → ∀ i, I i) (g : P true → ∀ i, I i) :
    asymptoticRank (cutting (P := P) X s f g) ≤ asymptoticRank X := by
  refine ciInf_mono (root_bdd _) fun n => Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  apply Nat.cast_le.mpr
  let F := fun (y : Fin (n+1) → P false) i t => f (y t) i
  let G := fun (y : Fin (n+1) → P true) i t => g (y t) i
  have he : power (cutting (P := P) X s f g) (n+1) =
      cutting (P := fun i => Fin (n+1) → P i) (power X (n+1)) s F G := by
    funext x
    simp only [power,cutting]
    refine Finset.prod_congr rfl fun t _ => congrArg X ?_
    funext i
    by_cases hi : i ∈ s <;> simp [F,G,hi]
  rw [he]
  exact cutting_rank _ _ _ _

theorem rank_relabel {J : Type} [Fintype J] [DecidableEq J] {A : Type} [Fintype A]
    (X : (ι → A) → K) (e : ι ≃ J) :
    rank (fun y : J → A => X (y ∘ e)) ≤ rank X := by
  obtain ⟨a,u,hu⟩ := rank_spec X
  refine rank_le ⟨a,fun j i => u j (e.symm i),fun y => ?_⟩
  simp only [hu]
  refine Finset.sum_congr rfl fun j _ => congrArg (a j * ·) ?_
  exact Fintype.prod_equiv e _ _ (by intro i; rw [e.symm_apply_apply]; rfl)

theorem asymptotic_relabel {J : Type} [Fintype J] [DecidableEq J] {A : Type} [Fintype A]
    (X : (ι → A) → K) (e : ι ≃ J) :
    asymptoticRank (fun y : J → A => X (y ∘ e)) ≤ asymptoticRank X := by
  refine ciInf_mono (root_bdd _) fun n => Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  exact Nat.cast_le.mpr (rank_relabel (power X (n+1)) e)

theorem simplex_relabel {J : Type} [Fintype J] [DecidableEq J] (K : Type*) [Field K]
    (h : ℕ) (e : ι ≃ J) :
    asymptoticRank (simplex K h ι) = asymptoticRank (simplex K h J) := by
  have eqn {A B : Type} [Fintype A] [Fintype B] (f : A ≃ B) :
      (fun y : B → Fin h => simplex K h A (y ∘ f)) = simplex K h B := by
    funext y
    exact Finset.sum_congr rfl fun t _ => Equiv.prod_comp f (fun i => vertex K t (y i))
  apply le_antisymm
  · simpa only [eqn] using (asymptotic_relabel (simplex K h J) e.symm)
  simpa only [eqn] using (asymptotic_relabel (simplex K h ι) e)

theorem simplex_bound (K : Type*) [Field K] (h : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    asymptoticRank (simplex K h ι) ≤ ↑(h+1 : ℕ) := by
  refine (asymptotic_le_rank _).trans (Nat.cast_le.mpr (rank_le ?_))
  exact ⟨fun _ => 1,fun t _ => vertex K t,fun x => by simp [simplex]⟩

theorem matrix_simplex (K : Type*) [Field K] (h : ℕ) :
    asymptoticRank (simplex K h Bool) ≤ h := by
  rw [two_rank,(matrix_rank _).1]
  exact Nat.cast_le.mpr ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))

theorem simplex_lower [Nontrivial ι] [CharZero K] (hh : 3 ≤ h) :
    (h : ℝ) ≤ asymptoticRank (simplex K h ι) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let f := fun (a : Fin h) (_ : ι) => a
  let X := cutting (P := fun _ => Fin h) (simplex K h ι) {i} f f
  refine le_trans ?_ (cutting_bound (P := fun _ => Fin h) _ {i} f f)
  change _ ≤ asymptoticRank X
  rw [(matrix_rank _).2,Matrix.rank_eq_finrank_span_cols]
  let k := (-1 : K) ^ Fintype.card ι
  have he (a b : Fin h) : (asMatrix X).col a b = (if a = b then 1 else 0) + k := by
    change simplex K h ι (fun t => if t ∈ ({i} : Finset ι) then b else a) = _
    rw [simplex_value]
    by_cases he : a = b
    · simp [he,k]
    have hn : ¬∀ r s : ι, (if r ∈ ({i} : Finset ι) then b else a) =
        if s ∈ ({i} : Finset ι) then b else a := fun hx => he (by simpa [hij.symm] using hx j i)
    rw [ite_eq_right hn,ite_eq_right he]
  have hc : LinearIndependent K (asMatrix X).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    let z := (∑ b, c b) * k
    have hh' (b : Fin h) : c b + z = 0 := by
      have hb := congrFun hc b
      simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,he,Pi.zero_apply] at hb
      simpa [mul_add,Finset.sum_add_distrib,z,Finset.sum_mul] using hb
    have hs : z = -(h : K) * z * k := by
      have hsum : (∑ b, c b) = -(h : K) * z := by
        simp [fun b => eq_neg_of_add_eq_zero_left (hh' b),nsmul_eq_mul]
      exact congrArg (· * k) hsum
    have hs' : z = (h : K) ^ 2 * z := by
      have hx : k * k = 1 := sign_square _
      calc
        z = -(h : K) * (-(h : K) * z * k) * k := by rw [← hs,← hs]
        _ = _ := by linear_combination (h : K)^2 * z * hx
    have hne : (h : K)^2 ≠ 1 := by exact_mod_cast (show h^2 ≠ 1 by nlinarith)
    have hz := (mul_eq_zero.mp (show ((h : K)^2-1) * z = 0 by rw [sub_mul,one_mul,← hs',sub_self])).resolve_left
      (sub_ne_zero.mpr hne)
    simpa [hz] using hh' a
  exact Nat.cast_le.mpr (by rw [finrank_span_eq_card hc,Fintype.card_fin])

theorem simplex_large (K : Type*) [Field K] (hh : 3 ≤ h) (hs : 4 ≤ Fintype.card ι) :
    asymptoticRank (simplex K h ι) = ↑(h+1 : ℕ) := by
  refine le_antisymm (simplex_bound _ _ _) ?_
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s,_,hc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (show 2 ≤ (Finset.univ : Finset ι).card by
      rw [Finset.card_univ]; omega)
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp (show 1 < sᶜ.card by
    rw [Finset.card_compl]; omega)
  have hk' := Finset.mem_compl.mp hk
  have hl' := Finset.mem_compl.mp hl
  let u : Fin h := ⟨0, by omega⟩
  obtain ⟨v,hv,_⟩ := third (a := u) (b := u) hh
  let f := Fin.lastCases (motive := fun _ : Fin (h+1) => ι → Fin h)
    (fun t => if t = i then v else u) (fun a _ => a)
  let g := Fin.lastCases (motive := fun _ : Fin (h+1) => ι → Fin h)
    (fun t => if t = k then v else u) (fun a _ => a)
  let X := cutting (P := fun _ => Fin (h+1)) (simplex K h ι) s f g
  refine le_trans ?_ (cutting_bound (P := fun _ => Fin (h+1)) _ s f g)
  change _ ≤ asymptoticRank X
  rw [(matrix_rank _).2,Matrix.rank_eq_finrank_span_cols]
  let z := (-1 : K)^Fintype.card ι
  have he (a : Fin (h+1)) (b : Fin h) : (asMatrix X).col a b.castSucc =
      (if a = b.castSucc then 1 else 0) + z := by
    change simplex K h ι (fun t => if t ∈ s then f b.castSucc t else g a t) = _
    rw [simplex_value]
    refine congrArg (· + z) ?_
    suffices (∀ r t : ι, (if r ∈ s then f b.castSucc r else g a r) =
        (if t ∈ s then f b.castSucc t else g a t)) ↔ a = b.castSucc by simp only [this]
    induction a using Fin.lastCases with
    | last =>
      have hne : Fin.last h ≠ b.castSucc := Ne.symm b.castSucc_ne_last
      exact ⟨fun e => (hv (by simpa [g,hk',hl',hkl.symm] using e k l)).elim,fun e => (hne e).elim⟩
    | cast a =>
      constructor
      · intro e
        simpa [f,g,hi,hk'] using e k i
      intro e
      obtain rfl := Fin.castSucc_injective _ e
      simp [f,g]
  have ht (a : Fin (h+1)) : (asMatrix X).col a (Fin.last h) = z := by
    change simplex K h ι (fun t => if t ∈ s then f (Fin.last h) t else g a t) = _
    rw [simplex_value,ite_eq_right,zero_add]
    intro e
    exact hv (by simpa [f,hi,hj,hij.symm] using e i j)
  have hd : LinearIndependent K (asMatrix X).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc' a
    have hz : z ≠ 0 := by unfold z; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have h0 := congrFun hc' (Fin.last h)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ht,Pi.zero_apply,← Finset.sum_mul] at h0
    have h1 (b : Fin h) : c b.castSucc = 0 := by
      have hb := congrFun hc' b.castSucc
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,Pi.zero_apply,
        mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h0] at hb
      simpa using hb
    have h2 := (mul_eq_zero.mp h0).resolve_right hz
    induction a using Fin.lastCases with
    | last => simpa [Fin.sum_univ_castSucc,h1] using h2
    | cast a => exact h1 a
  exact Nat.cast_le.mpr (by rw [finrank_span_eq_card hd,Fintype.card_fin])

def beta (h : ℕ) := asymptoticRank (simplex ℚ h (Fin 3))

theorem beta_bounds (hh : 3 ≤ h) : (h : ℝ) ≤ beta h ∧ beta h ≤ ↑(h+1 : ℕ) :=
  ⟨simplex_lower hh,simplex_bound _ _ _⟩

def degree (h l : ℕ) : ℝ :=
  if l = 0 then 1 else if l = 1 then 0 else
    if l = 2 then h else if l = 3 then beta h else ↑(h+1 : ℕ)

theorem simplex_degree [Nontrivial ι] (K : Type*) [Field K] [CharZero K] (hh : 3 ≤ h) :
    asymptoticRank (simplex K h ι) = degree h (Fintype.card ι) := by
  have hs := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial ι)
  by_cases h2 : Fintype.card ι = 2
  · let e := Fintype.equivOfCardEq (α := ι) (β := Bool) (by simp [h2])
    rw [simplex_relabel _ _ e,h2]
    exact le_antisymm (matrix_simplex _ _) (simplex_lower hh)
  by_cases h3 : Fintype.card ι = 3
  · let e := Fintype.equivOfCardEq (α := ι) (β := Fin 3) (by simp [h3])
    rw [simplex_relabel _ _ e,h3]
    have he : algebraMap ℚ K ∘ simplex ℚ h (Fin 3) = simplex K h (Fin 3) := by
      funext x
      simp only [simplex,vertex,Function.comp_apply,map_sum,map_prod,map_sub,apply_ite (algebraMap ℚ K),map_one,map_zero]
    rw [← he,arbitrary_extension]
    rfl
  rw [simplex_large _ hh (by omega)]
  simp [degree,h2,h3,show Fintype.card ι ≠ 0 by omega,show Fintype.card ι ≠ 1 by omega]

end CommonGeneratorThresholds.Multi
