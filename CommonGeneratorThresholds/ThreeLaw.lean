module

public import CommonGeneratorThresholds.ThreeMass

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical

/-- The gain after grouping the center with the lightest leaf. -/
def shifted (p q x y z : ℕ) := gain ((x:ℝ)+p) ((y:ℝ)+q) z

def assignmentValue (m p q x y z f : ℕ) :=
  max (envelope m ((p:ℝ)+q) ((x:ℝ)+y+f)) ((x:ℝ)+y+f+((p:ℝ)+q)+shifted p q x y z)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f : ℕ} {s : ℝ}

omit [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
/-- The two groupings use the very same assignment, with the largest spoke at j. -/
theorem assigned_lower (Z : SpectralInput) {i j k : ι} (h : Lightest I i m (p+q))
    (hd : Triple i j k) (he : leaves I = {i,j,k}) (ha : mass I j = p)
    (hx : z ≤ x) (hy : z ≤ y) (f : ℕ) :
    assignmentValue m p q x y z f ≤ tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) :=
  max_le (assigned_first Z h hd he x y z f) (assigned_second Z h hd he ha hx hy f)

theorem mass_lower (Z : SpectralInput) (h : ThreeMass I m p q) (hs : 0 ≤ s)
    (hx : z ≤ x) (hy : z ≤ y) (ht : (x:ℝ)+y+f+gain x y z ≤ s) :
    assignmentValue m p q x y z f ≤ phiValue I s := by
  obtain ⟨i,j,k,hi,hd,he,ha,_⟩ := h.data
  have : Nontrivial ι := ⟨i,j,hd.ij⟩
  have hw := triple_graph_allowed hd hi.active (by simp [he]) (by simp [he]) x y z f
  have ht' := triple_tau Z hd hw.1 (fun r => triple_graph_price r i j k x y z f)
  rw [Z.triangle_value _ _ _ (by positivity) (by exact_mod_cast hx)
    (by exact_mod_cast hy)] at ht'
  rw [phiValue_eq I hs]
  unfold gain at ht
  exact (assigned_lower Z hi hd he ha hx hy f).trans (star_le_phi hs hw (by linarith only [ht,ht']))

variable (I) in
/-- Reduction used to separate graph arguments from the scalar maximization. -/
structure ThreeLaw (m p q : ℕ) : Prop where
  weights : ThreeMass I m p q
  integers (n : ℕ) : phiValue I n = envelope m ((p:ℝ)+q) n
  lower {s : ℝ} {x y z f : ℕ} : 0 ≤ s → z ≤ x → z ≤ y → (x:ℝ)+y+f+gain x y z ≤ s →
    assignmentValue m p q x y z f ≤ phiValue I s
  witness {s : ℝ} : 0 ≤ s →
    ∃ x y z f : ℕ, z ≤ y ∧ y ≤ x ∧ (x:ℝ)+y+f+gain x y z ≤ s ∧
      phiValue I s ≤ assignmentValue m p q x y z f

theorem input_weight_le (ht : (x:ℝ)+y+f+gain x y z ≤ s) : x+y+f ≤ ⌊s⌋₊ := by
  apply Nat.le_floor
  push_cast
  have hv := gain_nonneg (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg y) (Nat.cast_nonneg z)
  linarith

theorem ThreeLaw.alternative (h : ThreeLaw I m p q) (hs : 0 ≤ s) :
    phiValue I s = phiValue I ⌊s⌋₊ ∨
    ∃ x y z f : ℕ, z ≤ y ∧ y ≤ x ∧ (x:ℝ)+y+f+gain x y z ≤ s ∧
      phiValue I s = (x:ℝ)+y+f+((p:ℝ)+q)+shifted p q x y z := by
  rcases (phiValue_mono I (Nat.floor_le hs)).eq_or_lt with h'|h'
  · exact .inl h'.symm
  right
  obtain ⟨x,y,z,f,hy,hx,ht,hv⟩ := h.witness hs
  have hv' := h.lower hs (hy.trans hx) hy ht
  have hl := phiValue_mono I (Nat.cast_le (α:=ℝ) |>.mpr (input_weight_le ht))
  rw [h.integers] at hl
  push_cast at hl
  refine ⟨x,y,z,f,hy,hx,ht,?_⟩
  rw [assignmentValue] at hv hv'
  exact le_antisymm ((le_max_iff.mp hv).resolve_left (not_le.mpr (lt_of_le_of_lt hl h')))
    ((max_le_iff.mp hv').2)

theorem ThreeLaw.large (h : ThreeLaw I m p q) {n : ℕ} (hn : 2*m ≤ n) :
    phiValue I n = (n:ℝ) + ((p:ℝ)+q) := by
  obtain ⟨hm,_,_,hr⟩ := h.weights.positive
  rw [h.integers,envelope_large (by positivity) (by exact_mod_cast hr)
    (by exact_mod_cast hn),add_comm]

theorem ThreeLaw.base (h : ThreeLaw I m p q) (n : ℕ) :
    (n:ℝ) + ((p:ℝ)+q) ≤ phiValue I n := by
  have hv := h.lower (x:=0) (y:=0) (z:=0) (f:=n) (Nat.cast_nonneg n) le_rfl le_rfl
    (by simp [gain])
  have h0 := (max_le_iff.mp hv).2
  simpa [shifted,gain] using h0

end CommonGeneratorThresholds
