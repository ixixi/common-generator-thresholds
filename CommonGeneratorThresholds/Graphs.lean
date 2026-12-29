module

public import CommonGeneratorThresholds.Compare

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι J M : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype M] [DecidableEq M]
  [Fintype J] [DecidableEq J] {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {s : ℝ} {z : ∀ i, I i} {m : (∀ i, I i) → ℕ} {w : J → ι → Prop} {v : M → ι → Prop}

omit [Nonempty ι] in
theorem tau_mono (hw : ∀ j, ∃ i, w j i) (e : M ↪ J) (he : w ∘ e = v) :
    tau v ≤ tau w := by
  subst v
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (width_pos ℚ (fun j => hw (e j)) false)) (broadcast_mono ℚ false w hw e).2

omit [Nonempty ι] in
theorem edge_reindex (hw : ∀ j, ∃ i, w j i) (e : M ≃ J) (he : w ∘ e = v) :
    tau v = tau w ∧ ∀ (Q : Type) [Fintype Q] (d : Q),
      rank (broadcast d v ℚ) = rank (broadcast d w ℚ) := by
  have hv : ∀ j, ∃ i, v j i := he ▸ (show ∀ j, ∃ i, (w ∘ e) j i from fun j => hw (e j))
  have he' : v ∘ e.symm = w := by rw [← he]; ext; simp
  refine ⟨le_antisymm (tau_mono hw e.toEmbedding he) (tau_mono hv e.symm.toEmbedding he'),?_⟩
  intro Q _ d
  have ha := (broadcast_mono ℚ d w hw e.toEmbedding).1
  have hb := (broadcast_mono ℚ d v hv e.symm.toEmbedding).1
  rw [show w ∘ e.toEmbedding = v from he] at ha
  rw [show v ∘ e.symm.toEmbedding = w from he'] at hb
  exact le_antisymm ha hb

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype M] [DecidableEq M] in
theorem star_reindex {A B : ι → Type} (e : M ≃ J) (he : w ∘ e = v) (f : ∀ i, A i ≃ B i) :
    starEdges B w ∘ sumCongr e (sigmaCongrRight f) = starEdges A v := by
  subst v
  funext x i
  cases x <;> cases i <;> rfl

abbrev StarCount (I : ι → Type) [∀ i, Fintype (I i)] (i : ι) :=
  Fin (Fintype.card (I i) - 1)

def Allowed (I : ι → Type) [∀ i, Fintype (I i)] (w : J → ι → Prop) :=
  (∀ j i, ∃ k, w j k ∧ k ≠ i) ∧ ∀ j i, w j i → 1 < Fintype.card (I i)

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (I i)] in
theorem allowed_of_shared (hg : shared z (M := Tickets m) Sigma.fst) :
    Allowed I (incidenceGraph z m) :=
  ⟨hg,fun _ _ h => Fintype.one_lt_card_iff.mpr ⟨_,_,h⟩⟩

omit [Fintype J] [DecidableEq J] [∀ i, DecidableEq (I i)] [Fintype ι] [DecidableEq ι] in
theorem allowed_incident (ha : Allowed I w) : ∀ j, ∃ i, w j i := by
  intro j
  obtain ⟨i,hi,_⟩ := ha.1 j (Classical.arbitrary ι)
  exact ⟨i,hi⟩

omit [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
theorem graph_presentation (z : ∀ i, I i) (ha : Allowed I w) :
    ∃ (m : (∀ i, I i) → ℕ) (e : Tickets m ≃ J),
      shared z (M := Tickets m) Sigma.fst ∧ w ∘ e = incidenceGraph z m := by
  let b := fun (j : J) (i : ι) (h : w j i) =>
    Fintype.exists_ne_of_one_lt_card (ha.2 j i h) (z i)
  let g := fun (j : J) (i : ι) => if h : w j i then (b j i h).choose else z i
  have hg (j i) : g j i ≠ z i ↔ w j i := by
    unfold g
    split_ifs with h
    · exact iff_of_true (b j i h).choose_spec h
    simp [h]
  obtain ⟨m,e,he⟩ := ticket_equiv g
  have hh (a : Tickets m) (i : ι) : w (e a) i ↔ a.1 i ≠ z i := by
    rw [← hg,show g (e a) = a.1 from congrFun he a]
  refine ⟨m,e,fun j i => ?_,funext fun j => funext fun i => propext (hh j i)⟩
  obtain ⟨k,hk,hki⟩ := ha.1 (e j) i
  exact ⟨k,(hh j k).mp hk,hki⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem extra_equiv (z : ∀ i, I i) (i : ι) : Nonempty (Extras z i ≃ StarCount I i) :=
  ⟨Fintype.equivOfCardEq ((extras_card z i).trans (Fintype.card_fin _).symm)⟩

theorem graph_realized (z : ∀ i, I i) (ha : Allowed I w) (ht : tau w ≤ s) :
    ∃ m, (z,m) ∈ groups I s ∧ tau (plusGraph z m) = tau (starEdges (StarCount I) w) ∧
      ∀ (Q : Type) [Fintype Q] (d : Q),
        rank (broadcast d (plusGraph z m) ℚ) = rank (broadcast d (starEdges (StarCount I) w) ℚ) := by
  obtain ⟨m,e,hg,he⟩ := graph_presentation z ha
  have hw := allowed_incident ha
  refine ⟨m,⟨hg,(edge_reindex hw e he).1.le.trans ht⟩,?_⟩
  exact edge_reindex (star_incident _ hw) _
    (star_reindex e he (fun i => (extra_equiv z i).some))

theorem graph_of_group (ha : (z,m) ∈ groups I s) :
    Allowed I (incidenceGraph z m) ∧ tau (incidenceGraph z m) ≤ s ∧
    tau (plusGraph z m) = tau (starEdges (StarCount I) (incidenceGraph z m)) ∧
    ∀ (Q : Type) [Fintype Q] (d : Q),
      rank (broadcast d (plusGraph z m) ℚ) =
        rank (broadcast d (starEdges (StarCount I) (incidenceGraph z m)) ℚ) := by
  refine ⟨allowed_of_shared ha.1,ha.2,?_⟩
  exact edge_reindex (star_incident _ (incident ha.1)) _
    (star_reindex (Equiv.refl _) rfl (fun i => (extra_equiv z i).some))

omit [Nonempty ι] in
theorem full_leg (K : Type*) [Field K] (i : ι) (ha : ∀ j, w j i)
    (hh : ∀ j, ∃ k, w j k ∧ k ≠ i) {Q : Type} [Fintype Q] (d : Q) :
    asymptoticRank (broadcast d w K) = (Fintype.card Q:ℝ)^Fintype.card J ∧
    rank (broadcast d w K) = Fintype.card Q ^ Fintype.card J := by
  have h := broadcast_lower d w K i hh
  rw [Fintype.card_subtype,Finset.filter_true_of_mem (fun j _ => ha j),Finset.card_univ] at h
  have h' := broadcast_upper K d w
  have hu : (rank (broadcast d w K):ℝ) ≤ (Fintype.card Q:ℝ) ^ Fintype.card J :=
    by exact_mod_cast h'
  exact ⟨le_antisymm ((asymptotic_le_rank _).trans hu) h,
    le_antisymm h' (by exact_mod_cast (h.trans (asymptotic_le_rank _)))⟩

omit [Nonempty ι] in
theorem full_leg_tau (i : ι) (ha : ∀ j, w j i) (hh : ∀ j, ∃ k, w j k ∧ k ≠ i) :
    tau w = Fintype.card J := by
  unfold tau
  rw [(full_leg ℚ i ha hh false).1,Fintype.card_bool,Nat.cast_ofNat,Real.logb_pow]
  simp

omit [Nonempty ι] in
theorem empty_star (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) (he : IsEmpty (Tickets m)) :
    tau (plusGraph z m) = ∑ i, ((Fintype.card (I i) - 1 : ℕ) : ℝ) := by
  have ha : ∀ j, plusGraph z m j none := by rintro (j|j); exact isEmptyElim j; trivial
  have hh : ∀ j, ∃ k, plusGraph z m j k ∧ k ≠ none := by
    rintro (j|j)
    · exact isEmptyElim j
    exact ⟨some j.1,rfl,by simp⟩
  rw [full_leg_tau none ha hh]
  simp only [Fintype.card_sum,Fintype.card_eq_zero_iff.mpr he,zero_add,
    Fintype.card_sigma,extras_card,Nat.cast_sum]

variable [∀ i, Nonempty (I i)]

theorem phi_zero (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] :
    Phi I le_rfl = ∑ i, ((Fintype.card (I i) - 1 : ℕ) : ℝ) := by
  obtain ⟨z,m,hg,ht⟩ := (phi_spec I (s := 0) le_rfl).1
  rw [ht]
  refine empty_star _ _ (Fintype.card_eq_zero_iff.mp ?_)
  rw [ticket_count]
  have h := short_of_tau hg.1 hg.2
  simpa using h

end CommonGeneratorThresholds
