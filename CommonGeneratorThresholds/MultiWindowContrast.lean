module

public import CommonGeneratorThresholds.MultiWindowRows

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

def symmetricPosition (Y : (ι → Fin (h+1)) → K) : Prop :=
  ∀ (σ : Perm (Fin (h+1))) y, Y (σ ∘ y) = Y y

def contrast (Y : (ι → Fin (h+1)) → K) (x : ι → Fin h) : K :=
  test Y (fun i t => vertex K t (x i))

theorem flip_rule {Y : (ι → Fin (h+1)) → K} (hi : symmetricPosition Y) :
    FlipRule (contrast Y) := by
  intro i a b hab
  let σ := swap a.castSucc (Fin.last h)
  let x := Function.update (fun _ : ι => a) i b
  let f := fun (k : ι) (t : Fin (h+1)) => vertex K t (x k)
  let g := fun (_ : ι) (t : Fin (h+1)) => vertex K t a
  let z := fun k : ι => if k = i then (1 : K) else -1
  have hc : test Y f = test Y (fun k t => f k (σ t)) := by
    let e : Perm (ι → Fin (h+1)) :=
      ⟨fun y => σ ∘ y,fun y => σ.symm ∘ y,by intro y; funext j; simp,
        by intro y; funext j; simp⟩
    symm
    refine Fintype.sum_equiv e _ _ fun y => ?_
    change _ = Y (σ ∘ y) * _
    rw [hi]
    rfl
  have hp : (∏ k, z k) = (-1 : K)^(Fintype.card ι - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hz (k : ι) (hk : k ∈ Finset.univ.erase i) : z k = -1 := by
      simp [z,(Finset.mem_erase.mp hk).1]
    rw [Finset.prod_congr rfl hz]
    simp [z,Finset.card_erase_of_mem]
  change test Y f = _ * (test Y f - test Y g)
  rw [test_split Y f g (i := i) (by intro k hk; simp [f,x,g,hk]),← hp,← test_scale,hc]
  congr 1
  funext k t
  have h₁ : σ t = a.castSucc ↔ t = Fin.last h := by simp [σ,swap_apply_eq_iff]
  have h₂ : σ t = Fin.last h ↔ t = a.castSucc := by simp [σ,swap_apply_eq_iff]
  have h₃ : σ t = b.castSucc ↔ t = b.castSucc := by
    simp [σ,swap_apply_eq_iff,swap_apply_of_ne_of_ne (show b.castSucc ≠ a.castSucc by simp [hab.symm])
      b.castSucc_ne_last]
  by_cases hk : k = i
  · subst k
    simp [f,x,g,z,vertex,h₂,h₃]
  simp [f,x,g,z,hk,vertex,h₁,h₂,sub_eq_add_neg,add_comm]

theorem test_difference (Y : (ι → Fin (h+1)) → K) (f : ι → Fin (h+1) → K)
    (i : ι) (a b : Fin (h+1))
    (hf : ∀ t, f i t = (if t = a then 1 else 0) - if t = b then 1 else 0) :
    test Y f = test (fun y => Y (Function.update y i a) - Y (Function.update y i b))
      (Function.update f i (fun t => if t = b then 1 else 0)) := by
  refine test_congr_one _ _ _ _ i (fun k hk => by rw [Function.update_of_ne hk]) ?_
  intro y
  simp [row,hf,mul_sub,Finset.sum_sub_distrib]

def disjointRule (Y : (ι → Fin (h+1)) → K) : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ (a b c d : Fin (h+1)), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∀ y, Y (Function.update (Function.update y j c) i a) -
          Y (Function.update (Function.update y j c) i b) =
          Y (Function.update (Function.update y j d) i a) -
          Y (Function.update (Function.update y j d) i b)

theorem pair_rule {Y : (ι → Fin (h+1)) → K} (hy : disjointRule Y) :
    PairRule (contrast Y) := by
  intro i j hij x t hx ht
  let f := fun (k : ι) (a : Fin (h+1)) => vertex K a (Function.update x i t k)
  let g := fun (k : ι) (a : Fin (h+1)) => vertex K a (x k)
  apply sub_eq_zero.mp
  change test Y f - test Y g = 0
  rw [test_split Y f g (i := i) (fun k hk => by simp [f,g,hk]),
      test_difference _ _ i t.castSucc (x i).castSucc (by intro a; simp [f,g,vertex]),
      test_difference _ _ j (x j).castSucc (Fin.last h) (by intro a; simp [f,vertex,hij.symm])]
  have hz := hy i j hij t.castSucc (x i).castSucc (x j).castSucc (Fin.last h)
    (by simp [ht]) t.castSucc_ne_last (by simp [hx]) (x i).castSucc_ne_last
  simp [test,hz]

end CommonGeneratorThresholds.Multi
