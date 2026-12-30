module

public import CommonGeneratorThresholds.ThreeEvents
public import CommonGeneratorThresholds.BestAssignment

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Word Requests
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

omit [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem assignment_upper (Z : SpectralInput) (h : ThreeMass I m p q)
    {i j k : ι} (hd : Triple i j k) (he : leaves I = {i,j,k}) (hy : z ≤ y) (hx : y ≤ x) (f : ℕ) :
    tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) ≤ assignmentValue m p q x y z f := by
  obtain ⟨l,a,b,hl,ht,hs,ha,hb⟩ := h.data
  have hw := triple_graph_allowed hd (I:=I) (by simp [he]) (by simp [he]) (by simp [he]) x y z f
  obtain ⟨r,hr,hr'⟩ := (price_of_star Z hw).1
  rw [← hr']
  dsimp only
  rw [triple_graph_price]
  exact best_assignment_upper Z hl ht hs ha hb h.order hd he hr hy hx

omit [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem best_assignment (Z : SpectralInput) {i j k : ι} (h : Lightest I i m (p+q))
    (hd : Triple i j k) (he : leaves I = {i,j,k}) (ha : mass I j = p) (hb : mass I k = q)
    (hq : q ≤ p) (hy : z ≤ y) (hx : y ≤ x) (f : ℕ) :
    tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) = assignmentValue m p q x y z f :=
  le_antisymm (assignment_upper Z ⟨hq,i,j,k,h,hd,he,ha,hb⟩ hd he hy hx f)
    (assigned_lower Z h hd he ha (hy.trans hx) hy f)

theorem three_law (Z : SpectralInput) (h : ThreeMass I m p q) : ThreeLaw I m p q := by
  obtain ⟨i,j,k,hi,hd,he,ha,hb⟩ := h.data
  refine ⟨h,fun n => ?_,fun hs hx hy ht => mass_lower Z h hs hx hy ht,?_⟩
  · rw [phiValue_eq _ (Nat.cast_nonneg _),phi_envelope_integer Z hi h.nontrivial,Nat.cast_add]
  intro s hs
  obtain ⟨x,y,z,f,l,a,b,r,hy,hx,hd',he',hr,ht,hv,_⟩ := three_maximum Z hd he hs
  exact ⟨x,y,z,f,hy,hx,ht,(phiValue_eq I hs).le.trans
    (hv.le.trans (best_assignment_upper Z hi hd he ha hb h.order hd' he' hr hy hx))⟩

end CommonGeneratorThresholds
