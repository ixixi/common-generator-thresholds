module

public import CommonGeneratorThresholds.MultiWindowContrast

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

def bit (a : Fin (h+1)) (t : Fin (h+1)) := decide (t = a)
def pairBit (a c : Fin (h+1)) (t : Fin (h+1)) := (bit a t,bit c t)

theorem pair_first {a b c : Fin (h+1)} (ha : a ≠ c) (hb : b ≠ c) :
    profile (pairBit a c) = profile (pairBit b c) := by
  rw [← profile_perm (pairBit a c) (swap a b)]
  congr 1
  funext t
  simp [pairBit,bit,swap_apply_eq_iff,swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem pair_second {a c d : Fin (h+1)} (hc : a ≠ c) (hd : a ≠ d) :
    profile (pairBit a c) = profile (pairBit a d) := by
  rw [← profile_perm (pairBit a c) (swap c d)]
  congr 1
  funext t
  simp [pairBit,bit,swap_apply_eq_iff,swap_apply_of_ne_of_ne hc hd]

theorem pair_bit_rule (z : Reference (Bool × Bool) h)
    {F : (Fin (h+1) → Bool × Bool) → K} (hf : F ∈ LinearMap.range (coordMap K true z))
    {a b c d : Fin (h+1)} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    F (pairBit a c) - F (pairBit b c) = F (pairBit a d) - F (pairBit b d) := by
  obtain ⟨v,rfl⟩ := hf
  have h₁ := pair_first hac hbc
  have h₂ := pair_second hac had
  have h₃ := pair_first had hbd
  simp only [coordMap,LinearMap.coe_mk,AddHom.coe_mk,← h₁,← h₂,← h₃,
    add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [variation,← h₁,← h₂,← h₃]
  by_cases ht : j.castSucc = a ∨ j.castSucc = b
  · have hc : j.castSucc ≠ c := by rcases ht with e|e <;> grind
    have hd : j.castSucc ≠ d := by rcases ht with e|e <;> grind
    simp [pairBit,bit,hc,hd]
  push Not at ht
  simp [pairBit,bit,ht]

def binary (Y : (ι → Fin (h+1)) → K) :=
  localMap Y (J := fun _ => Fin (h+1) → Bool)
    (fun _ w t => if w t then 1 else 0)

theorem binary_invariant {Y : (ι → Fin (h+1)) → K} (hi : symmetricPosition Y) :
    Invariant (binary Y) := by
  intro σ x
  let e : Perm (ι → Fin (h+1)) :=
    ⟨fun y => σ ∘ y,fun y => σ.symm ∘ y,by intro y; funext j; simp,
      by intro y; funext j; simp⟩
  refine Fintype.sum_equiv e _ _ fun y => ?_
  change _ = Y (σ ∘ y) * _
  rw [hi]
  rfl

theorem binary_bit (Y : (ι → Fin (h+1)) → K) (y : ι → Fin (h+1)) :
    binary Y (fun i => bit (y i)) = Y y := by
  simp [binary,localMap,bit,Finset.prod_boole,← funext_iff]

theorem two_positions (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1) [CharZero K]
    {Y : (ι → Fin (h+1)) → K} (hi : symmetricPosition Y)
    (hx : asymptoticRank Y < secondDegree (h+1)) : disjointRule Y := by
  intro i j hij a b c d hac had hbc hbd y
  let P := alph (ι → Bool) (Bool × Bool)
  let s := ({i,j} : Finset ι)ᶜ
  let F := fun (w : Fin (h+1) → ι → Bool) (k : ι) (t : Fin (h+1)) => w t k
  let G := fun (w : Fin (h+1) → Bool × Bool) (k : ι) (t : Fin (h+1)) =>
    if k = i then (w t).1 else (w t).2
  let X := cutting (P := fun b => Fin (h+1) → P b) (binary Y) s F G
  have hX : Invariant X := by
    intro σ p
    simp only [X,cutting]
    rw [← binary_invariant hi σ (fun k => if k ∈ s then F (p false) k else G (p true) k)]
    apply congrArg (binary Y)
    funext k t
    by_cases hk : k ∈ s <;> simp [hk,F,G]
  have hX' : asymptoticRank X < secondDegree (h+1) :=
    (cutting_bound _ _ _ _).trans_lt ((localMap_asymptotic _ _).trans_lt hx)
  let w : Fin (h+1) → P false := fun t k => bit (y k) t
  have he (r t) : X (both w (pairBit r t)) =
      Y (Function.update (Function.update y j t) i r) := by
    rw [← binary_bit Y (Function.update (Function.update y j t) i r)]
    apply congrArg (binary Y)
    funext k l
    by_cases hk : k = i
    · subst k; simp [s,G,F,both,pairBit]
    by_cases hk' : k = j
    · subst k; simp [s,G,F,both,pairBit,hk]
    simp [s,F,w,hk,hk',both]
  simp only [← he]
  exact pair_bit_rule _ (row_matrix (P := P) HS hn
    (by change Fintype.card (Bool × Bool) + 2 ≤ h+1; simp; omega)
    (fun _ => references _ _) hX hX' w) hac had hbc hbd

theorem contrast_shape (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1) [Nonempty ι] [CharZero K]
    {Y : (ι → Fin (h+1)) → K} (hi : symmetricPosition Y)
    (hx : asymptoticRank Y < secondDegree (h+1)) :
    ∃ c : K, contrast Y = c • simplex K h ι :=
  simplex_normal (by omega) (pair_rule (two_positions HS hn hi hx)) (flip_rule hi)

end CommonGeneratorThresholds.Multi
