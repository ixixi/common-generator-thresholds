module

public import CommonGeneratorThresholds.Matrix

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {J M : Type} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
  {P R : Bool → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (R i)]

def equalityMatrix (K : Type*) [Field K] (J : Type) (x : Bool → J) : K :=
  if x false = x true then 1 else 0

def multiplication (K : Type*) [Field K] (P : Bool → Type) (J : Type) :=
  sliceFamily (joint P (equalityMatrix K J))

def dimensions (a c : ℕ) (i : Bool) := if i then Fin c else Fin a

instance dimensionsFinite (a c : ℕ) (i : Bool) : Fintype (dimensions a c i) := by
  cases i <;> simp [dimensions] <;> infer_instance

instance dimensionsDecidable (a c : ℕ) (i : Bool) : DecidableEq (dimensions a c i) := by
  cases i <;> simp [dimensions] <;> infer_instance

theorem dimensions_card (a c : ℕ) (i : Bool) :
    Fintype.card (dimensions a c i) = if i then c else a := by
  cases i
  · exact Fintype.card_fin a
  · exact Fintype.card_fin c

def multRank (a h c : ℕ) := rank (multiplication ℚ (dimensions a c) (Fin h))

omit [DecidableEq J] [DecidableEq M] in
theorem multiplication_le (e : ∀ i, P i ≃ R i) (f : J ≃ M) :
    rank (multiplication ℚ P J) ≤ rank (multiplication ℚ R M) := by
  have he : equalityMatrix ℚ J = pull (equalityMatrix ℚ M) (fun _ => f) := by
    funext x
    simp [equalityMatrix,pull]
  unfold multiplication
  rw [he]
  exact joint_mono _ _ (fun i => (e i).toEmbedding)

omit [DecidableEq J] in
theorem multRank_eq (P : Bool → Type) [∀ i, Fintype (P i)] (J : Type) [Fintype J] :
    rank (multiplication ℚ P J) =
      multRank (Fintype.card (P false)) (Fintype.card J) (Fintype.card (P true)) := by
  let A := dimensions (Fintype.card (P false)) (Fintype.card (P true))
  have he (i) : Fintype.card (P i) = Fintype.card (A i) := by
    unfold A
    rw [dimensions_card]
    cases i <;> rfl
  let e := fun i => Fintype.equivOfCardEq (he i)
  exact le_antisymm (multiplication_le e (Fintype.equivFin J))
    (multiplication_le (fun i => (e i).symm) (Fintype.equivFin J).symm)

def parallel (J : Type) (_ : J) (_ : Bool) := True

omit [Fintype J] [DecidableEq J] in
theorem two_shared {w : J → Bool → Prop} (h : ∀ j i, ∃ k, w j k ∧ k ≠ i) :
    w = parallel J := by
  funext j i
  apply propext
  refine iff_of_true ?_ trivial
  obtain ⟨k,hk,hki⟩ := h j (!i)
  have he : k = i := by cases k <;> cases i <;> simp_all
  exact he ▸ hk

omit [Fintype J] [DecidableEq J] in
theorem parallel_shared (J : Type) : ∀ j i, ∃ k, parallel J j k ∧ k ≠ i :=
  fun _ i => ⟨!i,trivial,Bool.not_ne_self _⟩

theorem parallel_rate (J : Type) [Fintype J] [DecidableEq J] :
    tau (parallel J) = Fintype.card J :=
  full_leg_tau false (fun _ => trivial) (fun j => parallel_shared J j false)

omit [DecidableEq J] in
theorem broadcast_parallel (J : Type) [Fintype J] (K : Type*) [Field K]
    {Q : Type} [Fintype Q] (d : Q) :
    broadcast d (parallel J) K = equalityMatrix K (J → Q) := by
  funext x
  rw [broadcast_value _ _ (fun _ => ⟨false,trivial⟩),equalityMatrix]
  have h : (∃ y, (fun i => view d (parallel J) i y) = x) ↔ x false = x true := by
    constructor
    · rintro ⟨y,rfl⟩
      rfl
    intro he
    refine ⟨x false,?_⟩
    funext i j
    cases i <;> simp [view,parallel,he]
  split_ifs with ha hb hb
  · rfl
  · exact (hb (h.mp ha)).elim
  · exact (ha (h.mpr hb)).elim
  rfl

def rectangular (a b c : ℕ) := starEdges (dimensions a c) (parallel (Fin b))

def omegaQ (a b c : ℕ) := tau (rectangular a b c)

theorem rectangular_rank (a b c : ℕ) {Q : Type} [Fintype Q] (d : Q) :
    rank (broadcast d (rectangular a b c) ℚ) =
      multRank (Fintype.card Q ^ a) (Fintype.card Q ^ b) (Fintype.card Q ^ c) := by
  unfold rectangular
  rw [← (star_ranks ℚ (dimensions a c) d
      (w := parallel (Fin b)) (fun _ => ⟨false,trivial⟩)).1,broadcast_parallel]
  change rank (multiplication ℚ (fun i => dimensions a c i → Q) (Fin b → Q)) = _
  rw [multRank_eq]
  simp only [Fintype.card_fun,Fintype.card_fin]
  rw [dimensions_card,dimensions_card]; rfl

theorem rectangular_rate (a b c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(omegaQ a b c) ≤ multRank (n^a) (n^b) (n^c) ∧
      (multRank (n^a) (n^b) (n^c) : ℝ) ≤ (n:ℝ)^(omegaQ a b c + ε) := by
  obtain ⟨N,hN⟩ := width_rank_rate (w := rectangular a b c)
    (star_incident _ (fun _ => ⟨false,trivial⟩)) hε
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h
  have hh := hN (Fin n) ⟨0,h⟩ (by simpa)
  rw [rectangular_rank,Fintype.card_fin] at hh
  exact hh

theorem omega_middle_mono (a c : ℕ) : Monotone (fun b => omegaQ a b c) := by
  intro b r h
  let e : Fin b ↪ Fin r := ⟨Fin.castLE h,fun _ _ he => Fin.ext (congrArg (@Fin.val r) he)⟩
  apply tau_mono (w := rectangular a r c) (star_incident _ (fun _ => ⟨false,trivial⟩))
    (e.sumMap (.refl _))
  funext x i
  cases x <;> cases i <;> rfl

variable (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] {s : ℝ}

omit [∀ i, Nonempty (I i)] [∀ i, DecidableEq (I i)] in
theorem parallel_star (J : Type) [Fintype J] [DecidableEq J] :
    tau (starEdges (StarCount I) (parallel J)) =
      omegaQ (Fintype.card (I false) - 1) (Fintype.card J) (Fintype.card (I true) - 1) := by
  let A := dimensions (Fintype.card (I false) - 1) (Fintype.card (I true) - 1)
  have hf (i) : Fintype.card (StarCount I i) = Fintype.card (A i) := by
    cases i <;> simp [StarCount,A,dimensions]
  unfold omegaQ rectangular
  exact (edge_reindex (star_incident A (w := parallel (Fin (Fintype.card J)))
    (fun _ => ⟨false,trivial⟩)) _ (star_reindex (Fintype.equivFin J) rfl
      (fun i => Fintype.equivOfCardEq (hf i)))).1

theorem phi_two (hs : 0 ≤ s) (hd : ∀ i, 1 < Fintype.card (I i)) :
    Phi I hs = omegaQ (Fintype.card (I false) - 1) ⌊s⌋₊ (Fintype.card (I true) - 1) := by
  obtain ⟨⟨z,m,hg,ht⟩,hmax⟩ := phi_spec I hs
  obtain ⟨ha,he,hp,_⟩ := graph_of_group hg
  rw [two_shared ha.1,parallel_rate] at he
  rw [two_shared ha.1,parallel_star] at hp
  apply le_antisymm
  · rw [ht,hp]
    exact omega_middle_mono _ _ (Nat.le_floor he)
  have hw : Allowed I (parallel (Fin ⌊s⌋₊)) := ⟨parallel_shared _,fun _ i _ => hd i⟩
  obtain ⟨m',hg',h',_⟩ := graph_realized z hw
    (show tau (parallel (Fin ⌊s⌋₊)) ≤ s by rw [parallel_rate,Fintype.card_fin]; exact Nat.floor_le hs)
  rw [parallel_star,Fintype.card_fin] at h'
  exact h'.ge.trans (hmax _ _ hg')

theorem phi_trivial (hs : 0 ≤ s) (hd : ∃ i, Fintype.card (I i) = 1) :
    Phi I hs = ∑ i, ((Fintype.card (I i) - 1 : ℕ) : ℝ) := by
  obtain ⟨z,m,hg,ht⟩ := (phi_spec I hs).1
  obtain ⟨i,hi⟩ := hd
  have ha := (graph_of_group hg).1
  have h : IsEmpty (Tickets m) := by
    constructor
    intro j
    have hh := ha.2 j i (by rw [two_shared ha.1]; trivial)
    omega
  exact ht.trans (empty_star _ _ h)

end CommonGeneratorThresholds
