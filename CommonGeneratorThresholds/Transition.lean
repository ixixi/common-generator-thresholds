module

public import CommonGeneratorThresholds.Overlap

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter
open scoped Classical

universe u
variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {h n : ℕ}
    {K : Type u} [Field K] {m : (∀ i, I i) → ℕ} {z : ∀ i, I i}
    {p : ∀ i, Sym (I i) n}

theorem single_diagram (K : Type*) [Field K] (p : ∀ i, Sym (I i) n)
    (hg : shared z (M := Tickets m) Sigma.fst) (hm : ∑ v, m v ≤ 1) :
    unlabelled p z K m = diagram p z K m := by
  have he : ∏ v, (m v).factorial = 1 := by
    apply Finset.prod_eq_one
    intro v _
    have hv : m v ≤ 1 :=
      (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans hm
    interval_cases m v <;> rfl
  rw [diagram_eq_factor _ _ _ _ hg,he,Nat.cast_one,one_smul]

theorem empty_diagram (K : Type*) [Field K] (p : ∀ i, Sym (I i) n)
    (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) [IsEmpty (Tickets m)] :
    pad p (diagram p z K m) = constantUnit K p := by
  funext x
  rw [pad_apply,constantUnit]
  split_ifs with hp
  · rw [diagram,incidence_sum]
    have he (f : Tickets m → Fin n) (y : ∀ i, Content (p i)) :
        legal p z (M := Tickets m) Sigma.fst f y :=
      ⟨fun j => isEmptyElim j,fun j => isEmptyElim j⟩
    simp [he]
  rfl

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem active_both (hg : shared z (M := Tickets m) Sigma.fst) (e : Tickets m) (i) :
    e.1 i ≠ z i := by
  change incidenceGraph z m e i
  rw [two_shared (w := incidenceGraph z m) hg]
  trivial

theorem one_diagram (K : Type*) [Field K] (p : ∀ i, Sym (I i) n)
    (hg : shared z (M := Tickets m) Sigma.fst) [Subsingleton (Tickets m)] (e : Tickets m) :
    pad p (diagram p z K m) = overlap K p e.1 := by
  funext x
  rw [pad_apply,overlap]
  split_ifs with hp
  · rw [diagram,incidence_sum]
    let _ : DecidableEq (Tickets m) := fun a b => Classical.propDecidable (a=b)
    let b : (Tickets m → Fin n) ≃ Fin n :=
      ⟨fun f => f e,fun j _ => j,fun f => funext fun j => congrArg f (Subsingleton.elim _ _),
        fun _ => rfl⟩
    refine Fintype.sum_equiv b (fun f => if legal p z (M := Tickets m) Sigma.fst f
      (fun i => ⟨x i,congrFun hp i⟩) then (1:K) else 0)
      (fun j => ∏ i, testLetter K (x i j) (e.1 i)) fun f => ?_
    have he : legal p z (M := Tickets m) Sigma.fst f (fun i => ⟨x i,congrFun hp i⟩) ↔
        ∀ i, x i (f e) = e.1 i := by
      refine ⟨fun hh i => (hh.2 e i (active_both hg e i)).symm,fun hh =>
        ⟨fun _ _ _ _ _ _ => Subsingleton.elim _ _,?_⟩⟩
      intro j i _
      rw [Subsingleton.elim j e]
      exact (hh i).symm
    simp only [testLetter,Finset.prod_boole,Finset.mem_univ,true_implies,he]
    rfl
  rfl

variable (Z : ∀ i, Reference (I i) h)

def bases (Z : ∀ i, Reference (I i) h) (p : ∀ i, Blocks I h i) := fun i => (Z i).base (p i)

theorem diagram_mem [CharZero K] (p : ∀ i, Blocks I h i)
    (hg : shared (bases Z p) (M := Tickets m) Sigma.fst) (hf : feasible p (bases Z p) m)
    (hm : ∑ v, m v ≤ 1) :
    pad p (unlabelled p (bases Z p) K m) ∈ LinearMap.range (morph K Z) := by
  rw [single_diagram K p hg hm]
  cases isEmpty_or_nonempty (Tickets m) with
  | inl h =>
    rw [empty_diagram]
    exact ⟨_,morph_left Z K p⟩
  | inr h =>
    let e : Tickets m := Classical.choice h
    let _ : Subsingleton (Tickets m) := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [ticket_count]; exact hm)
    obtain ⟨x,f,hx⟩ := hf
    have ho (i) : e.1 i ∈ p i := by
      have he := (occurs_iff _ (x i).val).mpr
        (show ∃ j, (x i).val j = e.1 i from ⟨f e,(hx.2 e i (active_both hg e i)).symm⟩)
      rwa [(x i).property] at he
    let r : ∀ i, Marked Z i := fun i => ⟨p i,e.1 i,active_both hg e i,ho i⟩
    rw [one_diagram K p hg e]
    have he : centered K Z r = overlap K p e.1 - correction K Z r • constantUnit K p :=
      centered_eq Z K r
    rw [← sub_add_cancel (overlap K p e.1) (correction K Z r • constantUnit K p),← he]
    exact Submodule.add_mem _ ⟨_,rfl⟩ (Submodule.smul_mem _ _ ⟨_,morph_left Z K p⟩)

def firstWidth (I : Bool → Type) [∀ i, Fintype (I i)] (n : ℕ) := n / widthFactor I 2

omit [∀ i, DecidableEq (I i)] in
theorem firstWidth_eq (I : Bool → Type) [∀ i, Fintype (I i)] (n : ℕ) :
    firstWidth I n = n / (4 * (4 * (Fintype.card (I false) + Fintype.card (I true)))) := by
  norm_num [firstWidth,widthFactor,Fintype.sum_bool]
  ring_nf

variable [∀ i, Nonempty (I i)]

theorem first_block [CharZero K] (hn : Ready.{u} I 2 (h+1)) (p : ∀ i, Blocks I h i)
    {X : (∀ i, Content (p i)) → K} (hi : contentInvariant p X)
    (hx : asymptoticRank X < (firstWidth I (h+1) : ℝ)^2) :
    pad p X ∈ LinearMap.range (morph K Z) := by
  have hz : regular p (bases Z p) := fun i => (Z i).often _
  have hq : 1 ≤ firstWidth I (h+1) := (width_floor (widthFactor_pos I 2) hn.1).1
  have hr : asymptoticRank X ≤ ((↑(h+1) : ℝ)^⌈(2:ℝ)⌉₊) := by
    norm_num
    refine hx.le.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact_mod_cast Nat.div_le_self (h+1) (widthFactor I 2)
  obtain ⟨S,c,hs,he⟩ := hn.2.2 K p _ X hz hi hr
  have hpad : pad p X = ∑ a ∈ S, c a • pad p (unlabelled p (bases Z p) K a) := by
    funext x
    rw [he]
    simp only [Finset.sum_apply,Pi.smul_apply,pad_apply]
    split <;> simp
  rw [hpad]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  obtain ⟨_,hg,hf⟩ := (hs m hm).1
  apply diagram_mem Z p hg hf
  let d : Fin (firstWidth I (h+1)) := ⟨0,hq⟩
  have hh := extraction_size (I := I) (s := 2) (Nat.div_mul_le_self (h+1) (widthFactor I 2))
  have hu := (unlabelled_lower d hz hs he (by intro i; rw [Fintype.card_fin]; exact hh i) hm).2
  unfold sharing at hu
  rw [width_rate K (incident hg),Fintype.card_fin,two_shared (w := incidenceGraph (bases Z p) m) hg,parallel_rate,ticket_count,
    Real.rpow_natCast] at hu
  by_contra! h
  exact (hx.not_ge ((pow_le_pow_right₀ (by exact_mod_cast hq) h).trans hu))

theorem first_normal [CharZero K] (hn : Ready.{u} I 2 (h+1))
    {X : (∀ i, Fin (h+1) → I i) → K} (hi : Invariant X)
    (hx : asymptoticRank X < (firstWidth I (h+1) : ℝ)^2) :
    ∃ Y, morph K Z Y = X := by
  change X ∈ LinearMap.range (morph K Z)
  rw [pad_sum X]
  refine Submodule.sum_mem _ fun p _ => first_block Z hn p ?_ ?_
  · exact fun σ y => hi σ (fun i => (y i).val)
  exact (asymptotic_pull _ _).trans_lt hx

end CommonGeneratorThresholds
