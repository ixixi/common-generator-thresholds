module

public import CommonGeneratorThresholds.Application

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests
open scoped Classical

variable {ι J Q : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype Q] {I : ι → Type} [∀ i, Fintype (I i)] {w : J → ι → Prop} {r L : ℕ}

/-- Parallel copies of the edge on all nontrivial alphabets. -/
def fullEdge (I : ι → Type) [∀ i, Fintype (I i)] (r : ℕ) (_ : Fin r) (i : ι) : Prop :=
  1 < Fintype.card (I i)

omit [Fintype ι] [DecidableEq ι] in
theorem full_edge_allowed
    (h : ∃ i j, i ≠ j ∧ 1 < Fintype.card (I i) ∧ 1 < Fintype.card (I j)) (r : ℕ) :
    Allowed I (fullEdge I r) := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  refine ⟨fun _ k => ?_, fun _ _ h => h⟩
  by_cases hk : k = i
  · subst k
    exact ⟨j, hj, hij.symm⟩
  exact ⟨i, hi, Ne.symm hk⟩

theorem full_edge_tau
    (h : ∃ i j, i ≠ j ∧ 1 < Fintype.card (I i) ∧ 1 < Fintype.card (I j)) (r : ℕ) :
    tau (fullEdge I r) = r := by
  have ha := full_edge_allowed h r
  obtain ⟨i,_,_,hi,_⟩ := h
  rw [full_leg_tau i (fun _ => hi) (fun j => ha.1 j i), Fintype.card_fin]

/-- Move the scalar from each dummy row into one active factor, extending a
short decomposition by zero terms to a prescribed index set. -/
theorem active_decomposition {B D : Type} [Fintype B] [Fintype D]
    (X : (ι → D) → ℚ) (active : ι → Prop) [DecidablePred active]
    (dummy : D) (i₀ : ι) (hi₀ : active i₀)
    (hs : ∀ x, X x ≠ 0 → ∀ i, ¬active i → x i = dummy)
    (h : rank X ≤ Fintype.card B) :
    ∃ G : B → ι → D → ℚ, ∀ x, X x = ∑ z, ∏ i,
      if active i then G z i (x i) else if x i = dummy then 1 else 0 := by
  obtain ⟨e⟩ : Nonempty (Fin (rank X) ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨a,u,hu⟩ := rank_spec X
  let c := fun k => a k * ∏ i, if active i then 1 else u k i dummy
  let g := fun k i x => (if i = i₀ then c k else 1) * u k i x
  let G := Function.extend e g (fun _ _ _ => (0 : ℚ))
  refine ⟨G, fun x => ?_⟩
  by_cases hx : ∀ i, ¬active i → x i = dummy
  · rw [hu x]
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro z hz
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      simp only [ite_eq_left hi₀, G, Function.extend_apply' _ _ _ hz]
    · intro k
      have hp (i) : (if active i then G (e k) i (x i) else if x i = dummy then 1 else 0) =
          (if i = i₀ then c k else 1) * (if active i then u k i (x i) else 1) := by
        by_cases hi : active i
        · simp only [ite_eq_left hi,G,e.injective.extend_apply,g]
        have hn : i ≠ i₀ := fun he => hi (he.symm ▸ hi₀)
        simp [hi,hx i hi,hn]
      simp only [hp,Finset.prod_mul_distrib,Fintype.prod_ite_eq']
      dsimp only [c]
      rw [mul_assoc,← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : active i
      · simp [hi]
      simp [hi,hx i hi]
  · have hz : X x = 0 := by_contra fun h => hx (hs x h)
    push Not at hx
    obtain ⟨i,hi,hx⟩ := hx
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun z _ => Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi,hx]

/-- Each block of at most `|Q|^r` pure terms comes from one copy of the diagonal. -/
theorem full_edge_blocks (d : Q) (ha : Allowed I w) (i₀ : ι)
    (hi₀ : 1 < Fintype.card (I i₀))
    (h : rank (broadcast d w ℚ) ≤ L * Fintype.card Q ^ r) :
    ∃ F : Fin L → ι → (J → Q) → (Fin r → Q) → ℚ,
      broadcast d w ℚ = ∑ b, localMap (broadcast d (fullEdge I r) ℚ) (F b) := by
  let active := fun i => 1 < Fintype.card (I i)
  let dummy : J → Q := fun _ => d
  have hs : ∀ x, broadcast d w ℚ x ≠ 0 → ∀ i, ¬active i → x i = dummy := by
    intro x hx i hi
    rw [broadcast_value _ _ (fun j => (ha.1 j i₀).imp fun _ h => h.1)] at hx
    split at hx
    · rename_i hx'
      obtain ⟨y,rfl⟩ := hx'
      funext j
      exact ite_eq_right (fun hj => hi (ha.2 j i hj))
    contradiction
  obtain ⟨G,hG⟩ := active_decomposition (B := Fin L × (Fin r → Q))
    (broadcast d w ℚ) active dummy i₀ hi₀ hs (by simpa using h)
  let F := fun (b : Fin L) i x (y : Fin r → Q) =>
    if active i then G (b,y) i x else if x = dummy then 1 else 0
  refine ⟨F, ?_⟩
  funext x
  rw [hG, Fintype.sum_prod_type, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [localMap,broadcast,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext; simp) (fun y _ => ?_)
  rw [Fintype.sum_eq_single (fun i => view d (fullEdge I r) i y)]
  · simp only [ite_true,one_mul]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : active i
    · have hv : view d (fullEdge I r) i y = y := by
        funext j
        exact ite_eq_left hi
      simp [F,hv,hi]
    simp [F,hi]
  intro z hz
  simp [Ne.symm hz]

/-- Extend each family of local maps by the identity on the star digits. -/
theorem joint_local_sum {U V P : ι → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
    [∀ i, Fintype (P i)] (X : (∀ i, U i) → ℚ) (F : Fin L → ∀ i, V i → U i → ℚ) :
    rank (sliceFamily (joint P (∑ b, localMap X (F b)))) ≤
      L * rank (sliceFamily (joint P X)) := by
  let Y := fun b => sliceFamily (joint P (localMap X (F b)))
  have he : sliceFamily (joint P (∑ b, localMap X (F b))) = ∑ b, Y b := by
    funext x
    simp only [Finset.sum_apply, Y, sliceFamily, joint]
    split <;> simp
  rw [he]
  refine (rank_sum _ _).trans ?_
  suffices ∀ b, rank (Y b) ≤ rank (sliceFamily (joint P X)) by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun b => rank (Y b))
      (rank (sliceFamily (joint P X))) (fun b _ => this b)
  intro b
  let G := fun i (y : P i × V i) (x : P i × U i) =>
    (if y.1 = x.1 then (1:ℚ) else 0) * F b i y.2 x.2
  refine slice_transport _ _ id G (fun p => ?_)
  rw [joint_local]
  funext y
  simp only [joint,localMap,G,Finset.prod_mul_distrib,Finset.prod_boole,
    Finset.mem_univ,true_implies,id_eq]
  simp only [← funext_iff]
  split <;> simp

/-- A finite-width comparison using the number of blocks in a rational decomposition. -/
theorem full_edge_rank (d : Q) (ha : Allowed I w) (i₀ : ι)
    (hi₀ : 1 < Fintype.card (I i₀))
    (h : rank (broadcast d w ℚ) ≤ L * Fintype.card Q ^ r) :
    rank (broadcast d (starEdges (StarCount I) w) ℚ) ≤
      L * rank (broadcast d (starEdges (StarCount I) (fullEdge I r)) ℚ) := by
  have hw : ∀ j, ∃ i, w j i := fun j => (ha.1 j i₀).imp fun _ h => h.1
  have hd : ∀ j, ∃ i, fullEdge I r j i := fun _ => ⟨i₀,hi₀⟩
  obtain ⟨F,hF⟩ := full_edge_blocks d ha i₀ hi₀ h
  rw [← (star_ranks ℚ (StarCount I) d hw).1,← (star_ranks ℚ (StarCount I) d hd).1,hF]
  exact joint_local_sum (P := fun i => StarCount I i → Q) _ F

/-- Exponent comparison at the closed integer threshold, using the ordinary
ranks only at sufficiently large widths. -/
theorem full_edge_compare (ha : Allowed I w) (i₀ : ι)
    (hi₀ : 1 < Fintype.card (I i₀)) (ht : tau w ≤ r) :
    tau (starEdges (StarCount I) w) ≤ tau (starEdges (StarCount I) (fullEdge I r)) := by
  let A := StarCount I
  let D := fullEdge I r
  have hw : ∀ j, ∃ i, w j i := fun j => (ha.1 j i₀).imp fun _ h => h.1
  have hd : ∀ j, ∃ i, D j i := fun _ => ⟨i₀,hi₀⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / 3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := width_rank_rate hw hη
  obtain ⟨M,hM⟩ := width_rank_rate (star_incident A hd) hη
  obtain ⟨T,hT⟩ := eventual_power 2 hη
  let n := N + M + T + 2
  let d : Fin n := ⟨0, by unfold n; omega⟩
  have hn : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by unfold n; omega)
  have hn' : 0 < (n : ℝ) := by linarith
  let L := ⌈(n:ℝ)^η⌉₊
  have hL : (L:ℝ) ≤ (n:ℝ)^(η + η) := by
    have hpow := hT n (by unfold n; omega)
    rw [Real.rpow_add hn']
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^η)).le.trans (by nlinarith)
  have hb : rank (broadcast d w ℚ) ≤ L * Fintype.card (Fin n) ^ r := by
    have h := (hN _ d (by rw [Fintype.card_fin]; unfold n; omega)).2
    rw [Fintype.card_fin] at h ⊢
    have h' := h.trans (Real.rpow_le_rpow_of_exponent_le hn.le (add_le_add_left ht η))
    rw [Real.rpow_add hn',Real.rpow_natCast,mul_comm] at h'
    exact_mod_cast h'.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have hbase := width_rational (star_incident A hw) d
  rw [Fintype.card_fin] at hbase
  have hupper := (hM _ d (by rw [Fintype.card_fin]; unfold n; omega)).2
  rw [Fintype.card_fin] at hupper
  have hc : (n:ℝ) ^ tau (starEdges A w) ≤ (n:ℝ) ^ (tau (starEdges A D) + ε) := by
    rw [← hbase]
    refine (asymptotic_le_rank _).trans ?_
    refine (Nat.cast_le.mpr (full_edge_rank d ha i₀ hi₀ hb)).trans ?_
    rw [Nat.cast_mul]
    refine (mul_le_mul hL hupper (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hn']
    congr 1
    unfold η
    ring
  exact le_of_not_gt (fun h => (Real.rpow_lt_rpow_of_exponent_lt hn h).not_ge hc)

/-- At every integer threshold, including zero, one graph attains the maximum.
No numeric triangle formula or weighted graph bound is needed. -/
theorem phi_full_edge [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    (h : ∃ i j, i ≠ j ∧ 1 < Fintype.card (I i) ∧ 1 < Fintype.card (I j)) (r : ℕ) :
    Phi I (Nat.cast_nonneg r) = tau (starEdges (StarCount I) (fullEdge I r)) := by
  have hΦ := phi_spec I (Nat.cast_nonneg r)
  apply le_antisymm
  · obtain ⟨i,_,_,hi,_⟩ := h
    obtain ⟨z,m,hg,he⟩ := hΦ.1
    obtain ⟨ha,ht,hstar,_⟩ := graph_of_group hg
    rw [he,hstar]
    exact full_edge_compare ha i hi ht
  · let z := fun i => Classical.arbitrary (I i)
    obtain ⟨m,hg,he,_⟩ := graph_realized z (full_edge_allowed h r) (full_edge_tau h r).le
    rw [← he]
    exact hΦ.2 z m hg

theorem full_edge_width {Q : Type} [Fintype Q] (d : Q)
    (h : ∃ i j, i ≠ j ∧ 1 < Fintype.card (I i) ∧ 1 < Fintype.card (I j)) (r : ℕ) :
    rank (broadcast d (fullEdge I r) ℚ) = Fintype.card Q ^ r := by
  have ha := full_edge_allowed h r
  obtain ⟨i,_,_,hi,_⟩ := h
  rw [(full_leg ℚ i (fun _ => hi) (fun j => ha.1 j i) d).2,Fintype.card_fin]

theorem phi_full_edge_bounds [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    (h : ∃ i j, i ≠ j ∧ 1 < Fintype.card (I i) ∧ 1 < Fintype.card (I j))
    {s : ℝ} (hs : 0 ≤ s) :
    tau (starEdges (StarCount I) (fullEdge I ⌊s⌋₊)) ≤ Phi I hs ∧
      Phi I hs ≤ tau (starEdges (StarCount I) (fullEdge I ⌈s⌉₊)) := by
  have hΦ := phi_spec I hs
  constructor
  · let z := fun i => Classical.arbitrary (I i)
    have ht := (full_edge_tau h ⌊s⌋₊).le.trans (Nat.floor_le hs)
    obtain ⟨m,hg,he,_⟩ := graph_realized z (full_edge_allowed h _) ht
    rw [← he]
    exact hΦ.2 z m hg
  · obtain ⟨i,_,_,hi,_⟩ := h
    obtain ⟨z,m,hg,he⟩ := hΦ.1
    obtain ⟨ha,ht,hstar,_⟩ := graph_of_group hg
    rw [he,hstar]
    exact full_edge_compare ha i hi (ht.trans (Nat.le_ceil s))

end CommonGeneratorThresholds
