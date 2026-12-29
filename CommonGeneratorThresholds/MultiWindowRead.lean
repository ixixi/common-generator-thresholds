module

public import CommonGeneratorThresholds.MultiWindowLocate

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [CharZero K] {Z : ∀ i, Reference (I i) h}

theorem simplex_all (K : Type*) [Field K] [CharZero K] (hh : 3 ≤ h) :
    asymptoticRank (simplex K h ι) = degree h (Fintype.card ι) := by
  cases isEmpty_or_nonempty ι with
  | inl e =>
    have he : simplex K h ι ≠ 0 := by
      intro hz
      have hv := congrFun hz (fun i => isEmptyElim i)
      have hn : (h+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
      simp [simplex,hn] at hv
    have h1 : degree h (Fintype.card ι) = 1 := by simp [degree]
    rw [h1]
    refine le_antisymm ((asymptotic_le_rank _).trans ?_) (one_le_asymptotic he)
    exact Nat.cast_le_one.mpr (rank_le ⟨fun _ => (h+1 : K),fun _ _ _ => 1,fun x => by
      simp [simplex]⟩)
  | inr e =>
    cases subsingleton_or_nontrivial ι with
    | inl hs =>
      have h1 : Fintype.card ι = 1 := Fintype.card_eq_one_iff.mpr
        ⟨Classical.choice e,fun _ => Subsingleton.elim _ _⟩
      have hz : simplex K h ι = 0 := by
        funext x
        simp [simplex_value,h1]
      have ht := asymptotic_le_rank (simplex K h ι)
      rw [(rank_zero_iff _).mpr hz,Nat.cast_zero] at ht
      simpa [degree,h1] using le_antisymm ht (asymptotic_nonneg _)
    | inr hnt => exact simplex_degree K hh

theorem simplex_ne (K : Type*) [Field K] [CharZero K] (hh : 3 ≤ h)
    (hc : Fintype.card ι ≠ 1) : simplex K h ι ≠ 0 := by
  have hβ := (beta_bounds hh).1
  have h3 : (3:ℝ) ≤ h := by exact_mod_cast hh
  have hpos : 0 < degree h (Fintype.card ι) := by
    unfold degree
    split_ifs <;> first | positivity | linarith
  intro hz
  have hs := asymptotic_le_rank (simplex K h ι)
  rw [simplex_all K hh,(rank_zero_iff _).mpr hz,Nat.cast_zero] at hs
  exact hpos.not_ge hs

theorem basis_rank (K : Type*) [Field K] [CharZero K] (hh : 3 ≤ h) (q : Label Z) :
    asymptoticRank (basisTerm K q) = degree h (marks q).card := by
  have he : asymptoticRank (simplex K h ↥(marks q)) = degree h (marks q).card := by
    rw [simplex_all K hh,Fintype.card_coe]
  rw [← he]
  have h1 := readout_bound q (basisTerm K q)
  rw [readout_basis,ite_eq_left rfl] at h1
  exact le_antisymm (basis_bound hh q) h1

theorem basis_independent (K : Type*) [Field K] [CharZero K] (Z : ∀ i, Reference (I i) h)
    (hh : 3 ≤ h) (u : ℝ) :
    LinearIndependent K (fun q : {q : Label Z // Admissible u q} => basisTerm K q.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have he := congrArg (readout K q.val) hc
  simp only [map_sum,map_smul,readout_basis,map_zero] at he
  rw [Finset.sum_eq_single q] at he
  · rw [ite_eq_left rfl] at he
    exact (smul_eq_zero.mp he).resolve_right (simplex_ne K hh (by rw [Fintype.card_coe]; exact q.property.1))
  · intro r _ hr
    rw [ite_eq_right (show r.val ≠ q.val from fun h => hr (Subtype.ext h)),smul_zero]
  simp

theorem window_dimension (K : Type*) [Field K] [CharZero K] (Z : ∀ i, Reference (I i) h)
    (hh : 3 ≤ h) (u : ℝ) :
    finrank K (window K Z u) = Fintype.card {q : Label Z // Admissible u q} :=
  finrank_span_eq_card (basis_independent K Z hh u)

theorem restore {X : (∀ i, Fin (h+1) → I i) → K} (hx : X ∈ model K Z) :
    X = ∑ q : Label Z, ∑ y : marks q → Fin h, readout K q X y • point K q y := by
  change X ∈ Submodule.span K _ at hx
  induction hx using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨r,x,rfl⟩ := hX
    rw [Finset.sum_eq_single r]
    · simp [readout_point]
    · intro q _ hq; simp [readout_point,Ne.symm hq]
    simp
  | zero => simp
  | add X Y _ _ hx hy =>
    simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | smul c X _ hx =>
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,← smul_smul,← Finset.smul_sum]
    exact congrArg (c • ·) hx

omit [DecidableEq ι] in
theorem basis_invariant (K : Type*) [Field K] (q : Label Z) : Invariant (basisTerm K q) := by
  intro σ x
  refine Fintype.sum_equiv σ _ _ fun t => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  change factor K (q i) t (x i ∘ σ) = factor K (q i) (σ t) (x i)
  cases q i <;> simp [factor,profile_perm]

omit [DecidableEq ι] in
theorem cast_basis (K : Type*) [Field K] [CharZero K] (q : Label Z) :
    algebraMap ℚ K ∘ basisTerm ℚ q = basisTerm K q := by
  funext x
  simp only [basisTerm,Function.comp_apply,map_sum,map_prod]
  refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => ?_
  cases q i <;> simp only [factor,frequency,testLetter,apply_ite (algebraMap ℚ K),
    map_div₀,map_sub,map_sum,map_add,map_natCast,map_zero,map_one]

end CommonGeneratorThresholds.Multi
