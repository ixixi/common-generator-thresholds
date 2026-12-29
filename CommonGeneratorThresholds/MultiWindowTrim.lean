module

public import CommonGeneratorThresholds.MultiWindowPair

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {A : Type} [Fintype A] {s : Finset ι}

def fill (d : A) (x : s → A) (i : ι) : A := if h : i ∈ s then x ⟨i,h⟩ else d

def trim (s : Finset ι) (d : A) (X : (ι → A) → K) (x : s → A) := X (fill d x)

def widen (s : Finset ι) (X : (s → A) → K) (x : ι → A) := X (fun i => x i)

theorem trim_rank (s : Finset ι) (d : A) (X : (ι → A) → K) :
    rank (trim s d X) ≤ rank X := by
  obtain ⟨a,u,hu⟩ := rank_spec X
  refine rank_le ⟨fun j => a j * ∏ i ∈ sᶜ, u j i d,fun j i => u j i,fun x => ?_⟩
  rw [trim,hu]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,← Finset.prod_mul_prod_compl s,mul_comm (∏ i ∈ sᶜ, u j i d),← Finset.prod_attach s]
  exact congrArg (a j * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i hi => by simp [fill])
    (Finset.prod_congr rfl fun i hi => by simp [fill,Finset.mem_compl.mp hi]))

theorem trim_bound (s : Finset ι) (d : A) (X : (ι → A) → K) :
    asymptoticRank (trim s d X) ≤ asymptoticRank X := by
  refine ciInf_mono (root_bdd _) fun n => Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  apply Nat.cast_le.mpr
  have he : power (trim s d X) (n+1) = trim s (fun _ => d) (power X (n+1)) := by
    funext x
    refine Finset.prod_congr rfl fun t _ => congrArg X ?_
    funext i
    by_cases hi : i ∈ s <;> simp [fill,hi]
  rw [he]
  exact trim_rank _ _ _

theorem widen_rank (s : Finset ι) (X : (s → A) → K) :
    rank (widen s X) ≤ rank X := by
  obtain ⟨a,u,hu⟩ := rank_spec X
  refine rank_le ⟨a,fun j i x => if hi : i ∈ s then u j ⟨i,hi⟩ x else 1,fun x => ?_⟩
  rw [widen,hu]
  refine Finset.sum_congr rfl fun j _ => congrArg (a j * ·) ?_
  exact Finset.prod_attach_eq_prod_dite s (fun i => u j i (x i))

theorem widen_bound (s : Finset ι) (X : (s → A) → K) :
    asymptoticRank (widen s X) ≤ asymptoticRank X := by
  refine ciInf_mono (root_bdd _) fun n => Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  exact Nat.cast_le.mpr (widen_rank s (power X (n+1)))

variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {B : Type} [Fintype B] [DecidableEq B] [CharZero K]
  {z : Reference B h} {Z : ∀ i, Reference (I i) h}

theorem factor_zero (u : Extra z) (x : Fin (h+1) → B) :
    ∑ t, factor K (.inr u : Slot z) t x = 0 := by
  by_cases hp : profile x = u.1
  · have hn : (h+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
    simp only [factor,hp,ite_true,Finset.sum_sub_distrib,frequency_sum hp,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ hn,
      sub_self]
  simp [factor,hp]

def factorMap (d : Fin h) (q : Slot z) (x : Fin (h+1) → B) (a : Fin h) : K :=
  match q with
  | .inl _ => if a = d then factor K q (Fin.last h) x else 0
  | .inr _ => factor K q a.castSucc x

theorem factor_map (d : Fin h) (q : Slot z) (x : Fin (h+1) → B) (t : Fin (h+1)) :
    (∑ a, (if q.isRight = true then vertex K t a else 1) * factorMap d q x a) = factor K q t x := by
  cases q with
  | inl p => simp [factorMap,factor]
  | inr u =>
    induction t using Fin.lastCases with
    | last =>
      have hz := factor_zero (K := K) u x
      rw [Fin.sum_univ_castSucc] at hz
      simp only [factorMap,Sum.isRight_inr,ite_true,vertex,Ne.symm (Fin.castSucc_ne_last _),
        ite_false,zero_sub,neg_one_mul,Finset.sum_neg_distrib]
      exact neg_eq_of_add_eq_zero_right hz
    | cast a => simp [factorMap,vertex]

theorem basis_bound (hh : 3 ≤ h) (q : Label Z) :
    asymptoticRank (basisTerm K q) ≤ asymptoticRank (simplex K h ↥(marks q)) := by
  let d : Fin h := ⟨0,by omega⟩
  let f : ∀ i, (Fin (h+1) → I i) → Fin h → K := fun i => factorMap d (q i)
  let T := widen (marks q) (simplex K h ↥(marks q))
  have he : basisTerm K q = localMap T f := by
    funext x
    simp only [T,localMap,widen,simplex,Finset.sum_mul,basisTerm]
    rw [Finset.sum_comm (f := fun (a : ι → Fin h) t =>
      (∏ i : marks q, vertex K t (a i)) * ∏ i, f i (x i) (a i))]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [← factor_map d _ _ t, Fintype.prod_sum, Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun a _ => congrArg (· * _) ?_
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
    exact (Finset.prod_attach (marks q) (fun i => vertex K t (a i))).symm
  rw [he]
  exact (localMap_asymptotic _ _).trans (widen_bound _ _)

end CommonGeneratorThresholds.Multi
