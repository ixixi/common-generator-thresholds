module

public import CommonGeneratorThresholds.Kruskal
public import CommonGeneratorThresholds.JumpArithmetic

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {I : ι → Type} [∀ i, Fintype (I i)] {i j k : ι}
  {p : Profile ι} {Z : SpectralInput}

structure Triple (i j k : ι) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

def tripleCost (p : Profile ι) (i j k : ι) (x y z f : ℝ) :=
  pairCost p i j k x y z + f * p {i,j,k}

def triMap (i j : ι) (v : ι) : Option Bool :=
  if v = i then none else some (decide (v ≠ j))

def triEmb {i j k : ι} (h : Triple i j k) : Option Bool ↪ ι where
  toFun u := u.elim i (fun b => if b then k else j)
  inj' := by
    rintro (_|(_|_)) (_|(_|_)) <;>
      simp [h.ij,h.ik,h.jk,h.ij.symm,h.ik.symm,h.jk.symm]

omit [Fintype ι] in
theorem tri_map_surjective (h : Triple i j k) : Function.Surjective (triMap i j) := by
  rintro (_|(_|_))
  · exact ⟨i,by simp [triMap]⟩
  · exact ⟨j,by simp [triMap,h.ij.symm]⟩
  exact ⟨k,by simp [triMap,h.ik.symm,h.jk.symm]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem triple_univ :
    ({none,some false,some true} : Set (Option Bool)) = Set.univ := by
  ext x
  rcases x with _|(_|_) <;> simp

omit [DecidableEq ι] in
theorem triple_subset (h : Triple i j k) (hp : p ∈ Z.points ι) {x y z f : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    tripleCost p i j k x y z f ≤ Z.psi x y z + f := by
  let e := triEmb h
  obtain ⟨q,hq,he⟩ := Z.subset hp e
  have ht := (Z.triangle x y z hx hy hz).2 ⟨q,hq,rfl⟩
  dsimp only at ht
  have h0 : 0 ≤ pairCost q none (some false) (some true) x y z := by
    exact add_nonneg (add_nonneg (mul_nonneg hx (Z.bounds hq _).1)
      (mul_nonneg hy (Z.bounds hq _).1)) (mul_nonneg hz (Z.bounds hq _).1)
  have hab := he {none,some false}
  have hac := he {none,some true}
  have hbc := he {some false,some true}
  simp only [Set.image_insert_eq,Set.image_singleton] at hab hac hbc
  have hh : pairCost p i j k x y z =
      p (Set.range e) * pairCost q none (some false) (some true) x y z := by
    change pairCost p (e none) (e (some false)) (e (some true)) _ _ _ = _
    rw [pairCost,hab,hac,hbc,pairCost]
    ring
  rw [tripleCost,hh]
  exact add_le_add ((mul_le_of_le_one_left h0 (Z.bounds hp _).2).trans ht)
    (mul_le_of_le_one_right hf (Z.bounds hp _).2)

omit [Fintype ι] [DecidableEq ι] in
theorem triple_group {q : Profile (Option Bool)} (hq : q ∈ Z.points (Option Bool))
    (g : ι → Option Bool) (hi : g i = none) (hj : g j = some false) (hk : g k = some true)
    (x y z f : ℝ) : tripleCost (fun S => q (g '' S)) i j k x y z f =
      pairCost q none (some false) (some true) x y z + f := by
  simp [tripleCost,pairCost,hi,hj,hk,triple_univ,Z.one hq]

theorem triple_tau (Z : SpectralInput) [Nontrivial ι] (h : Triple i j k)
    {w : J → ι → Prop} (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) {x y z f : ℕ}
    (he : ∀ p, edgePrice p w = tripleCost p i j k x y z f) :
    tau w = Z.psi x y z + f := by
  have hs := spectral_tau Z hw
  apply le_antisymm
  · obtain ⟨p,hp,hv⟩ := hs.1
    dsimp only at hv
    rw [← hv,he]
    exact triple_subset h hp (by positivity) (by positivity) (by positivity) (by positivity)
  obtain ⟨q,hq,hv⟩ := (Z.triangle x y z (by positivity) (by positivity) (by positivity)).1
  have hb := hs.2 ⟨_,Z.group hq _ (tri_map_surjective h),rfl⟩
  dsimp only at hb hv
  rw [he,triple_group hq (triMap i j) (by simp [triMap]) (by simp [triMap,h.ij.symm])
    (by simp [triMap,h.ik.symm,h.jk.symm]),hv] at hb
  exact hb


def tripleGraph (i j k : ι) (x y z f : ℕ) :
    Fin x ⊕ Fin y ⊕ Fin z ⊕ Fin f → ι → Prop
  | .inl _ => ({i,j} : Set ι)
  | .inr (.inl _) => ({i,k} : Set ι)
  | .inr (.inr (.inl _)) => ({j,k} : Set ι)
  | .inr (.inr (.inr _)) => ({i,j,k} : Set ι)

omit [Fintype ι] [DecidableEq ι] in
theorem triple_graph_price (p : Profile ι) (i j k : ι) (x y z f : ℕ) :
    edgePrice p (tripleGraph i j k x y z f) = tripleCost p i j k x y z f := by
  simp [edgePrice,tripleGraph,Fintype.sum_sum_type,tripleCost,pairCost,add_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem triple_graph_allowed (h : Triple i j k) (hi : i ∈ leaves I) (hj : j ∈ leaves I)
    (hk : k ∈ leaves I) (x y z f : ℕ) : Allowed I (tripleGraph i j k x y z f) := by
  have hh (S : Set ι) (u v : ι) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
      (r : ι) : ∃ t, S t ∧ t ≠ r := by
    by_cases hr : u = r
    · exact ⟨v,hv,hr ▸ hne.symm⟩
    exact ⟨u,hu,hr⟩
  constructor
  · rintro (_|_|_|_)
    · exact hh {i,j} i j (by simp) (by simp) h.ij
    · exact hh {i,k} i k (by simp) (by simp) h.ik
    · exact hh {j,k} j k (by simp) (by simp) h.jk
    exact hh {i,j,k} i j (by simp) (by simp) h.ij
  rintro (_|_|_|_) v
  · change v ∈ ({i,j} : Set ι) → v ∈ leaves I
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl) <;> assumption
  · change v ∈ ({i,k} : Set ι) → v ∈ leaves I
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl) <;> assumption
  · change v ∈ ({j,k} : Set ι) → v ∈ leaves I
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl) <;> assumption
  change v ∈ ({i,j,k} : Set ι) → v ∈ leaves I
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro (rfl|rfl|rfl) <;> assumption

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
theorem triple_cases (hB : leaves I = {i,j,k}) {w : J → ι → Prop} (hw : Allowed I w)
    (l : J) : ({t | w l t} : Set ι) = {i,j} ∨ ({t | w l t} : Set ι) = {i,k} ∨
      ({t | w l t} : Set ι) = {j,k} ∨ ({t | w l t} : Set ι) = {i,j,k} := by
  have H : ({t | w l t} : Set ι) ⊆ {i,j,k} := by rw [← hB]; exact hw.2 l
  have E (t : ι) := hw.1 l t
  simp only [Set.subset_def,Set.mem_insert_iff,Set.mem_singleton_iff] at H
  change ∀ a, w l a → a = i ∨ a = j ∨ a = k at H
  have h (t : ι) : (w l t) ↔ (t = i ∧ w l i) ∨ (t = j ∧ w l j) ∨ (t = k ∧ w l k) := by
    constructor
    · intro ht
      rcases H t ht with rfl|rfl|rfl <;> tauto
    rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;> assumption
  have hh (t : ι) : i ≠ t ∧ w l i ∨ j ≠ t ∧ w l j ∨ k ≠ t ∧ w l k := by
    obtain ⟨u,hu,hut⟩ := E t
    rcases H u hu with rfl|rfl|rfl <;> tauto
  have ha : (w l i ∧ w l j ∧ ¬w l k) ∨ (w l i ∧ ¬w l j ∧ w l k) ∨
      (¬w l i ∧ w l j ∧ w l k) ∨ (w l i ∧ w l j ∧ w l k) := by
    have hi := hh i
    have hj := hh j
    have hk := hh k
    simp only [ne_eq,not_true_eq_false,false_and,false_or,or_false] at hi hj hk
    tauto
  rcases ha with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · left; apply Set.ext; intro t; change w l t ↔ t ∈ ({i,j}:Set ι); simp [h t,a,b,c]
  · right; left; apply Set.ext; intro t; change w l t ↔ t ∈ ({i,k}:Set ι); simp [h t,a,b,c]
  · right; right; left; apply Set.ext; intro t; change w l t ↔ t ∈ ({j,k}:Set ι); simp [h t,a,b,c]
  right; right; right; apply Set.ext; intro t; change w l t ↔ t ∈ ({i,j,k}:Set ι); simp [h t,a,b,c]

end CommonGeneratorThresholds
