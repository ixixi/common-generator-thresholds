module

public import CommonGeneratorThresholds.MatrixWindowJump

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical
universe u

variable {L : Type} [Fintype L] {f : L → ℕ} {b : L → Bool → ℕ}
    {I : Bool → Type} [∀ i, Fintype (I i)] {n : ℕ} {K : Type*} [Field K]
    (D : SchurData I n f b) {s t : ℝ}

/-- The second non-linear degree for the symmetric group at lengths at least nine. -/
def secondDegree (n : ℕ) := n * (n - 3) / 2

/-- External representation-theoretic inputs. The labels are the row,
the standard shape and the two-row shape with second part two.
The equalities for multiplicities are the row and one-box Pieri identities.
No threshold or rank of a word tensor is part of these data. -/
structure SpechtData (I : Bool → Type) [∀ i, Fintype (I i)] (n : ℕ)
    (f : L → ℕ) (b : L → Bool → ℕ) where
  rows : L → ℕ
  row : L
  standard : L
  two : L
  support : ∀ l i, 0 < b l i ↔ rows l ≤ Fintype.card (I i)
  two_rows : rows two = 2
  row_degree : f row = 1
  standard_degree : f standard = n - 1
  two_degree : f two = n.choose 2 - n.choose 1
  degrees : ∀ l, f l = 1 ∨ f l = n - 1 ∨ secondDegree n ≤ f l
  linear : ∀ l, f l = 1 → l = row ∨ rows l = n
  minimal : ∀ l, f l = n - 1 → l = standard ∨ rows l = n - 1
  row_mult : ∀ i, b row i = (Fintype.card (I i)).multichoose n
  pieri : ∀ i, b row i + b standard i =
    (Fintype.card (I i)).multichoose 1 * (Fintype.card (I i)).multichoose (n-1)

/-- A fixed family of classical representation-theoretic results, used only
where a finite-length sharp endpoint is claimed. -/
def MatrixSpectrumInput : Prop :=
  ∀ (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] (n : ℕ), 9 ≤ n →
    ∃ (L : Type) (_ : Fintype L) (f : L → ℕ) (b : L → Bool → ℕ),
      Nonempty (SchurData I n f b) ∧ Nonempty (SpechtData I n f b)

theorem second_degree_eq (hn : 9 ≤ n) : n.choose 2 - n.choose 1 = secondDegree n := by
  rw [Nat.choose_two_right,Nat.choose_one_right,secondDegree,
    show n-1 = (n-3)+2 by omega,Nat.mul_add]
  omega

theorem second_degree_gt (hn : 9 ≤ n) : n < secondDegree n := by
  have hh := Nat.mul_le_mul_left n (show 6 ≤ n-3 by omega)
  unfold secondDegree
  omega

variable (E : SpechtData I n f b) [∀ i, Nonempty (I i)]

theorem count_multichoose (n : ℕ) (d : ℕ) (hd : 0 < d) : d.multichoose n = contents n d := by
  rw [Nat.multichoose_eq, Nat.add_comm d n, contents,
    ← Nat.choose_symm (show n ≤ n + d - 1 by omega),
    show n + d - 1 - n = d - 1 by omega]

include E in
omit [Fintype L] in
theorem specht_multiplicity (i : Bool) :
    b E.row i = contents n (Fintype.card (I i)) ∧
    b E.standard i = letters n (Fintype.card (I i)) := by
  have hd := Fintype.card_pos (α := I i)
  have hr := (E.row_mult i).trans (count_multichoose n _ hd)
  have hm := E.pieri i
  rw [hr,count_multichoose (n-1) _ hd,Nat.multichoose_eq, Nat.choose_one_right] at hm
  simp only [Nat.add_sub_cancel] at hm
  exact ⟨hr,by unfold letters; omega⟩

include E in
omit [Fintype L] [∀ i, Nonempty (I i)] in
theorem specht_small (hn : 9 ≤ n)
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ n)
    (l : L) (hs : ∀ i, 0 < b l i) (hl : f l < secondDegree n) :
    l = E.row ∨ l = E.standard := by
  have hr := le_min ((E.support _ _).mp (hs false)) ((E.support _ _).mp (hs true))
  rcases E.degrees l with he | he | he
  · exact Or.inl ((E.linear l he).resolve_right (by omega))
  · exact Or.inr ((E.minimal l he).resolve_right (by omega))
  exact (hl.not_ge he).elim

include E D in
theorem sharp_dimension (hn : 9 ≤ n)
    (hu : min (Fintype.card (I false)) (Fintype.card (I true)) + 2 ≤ n)
    (ht : 1 ≤ t) (hu' : t < (secondDegree n : ℝ)) :
    finrank ℚ (hull (fullFamily.{u} I n) t) =
      contents n (Fintype.card (I false)) * contents n (Fintype.card (I true)) +
      if ((n-1 : ℕ) : ℝ) ≤ t then
        letters n (Fintype.card (I false)) * letters n (Fintype.card (I true)) else 0 := by
  rw [schur_dimension D]
  have hne : E.row ≠ E.standard := by
    intro h
    have hh := E.row_degree
    rw [h,E.standard_degree] at hh
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({E.row,E.standard} : Finset L))]
  · rw [Finset.sum_pair hne,E.row_degree,E.standard_degree,Nat.cast_one,ite_eq_left ht,
      (specht_multiplicity E _).1,(specht_multiplicity E _).1,
      (specht_multiplicity E _).2,(specht_multiplicity E _).2]
  intro l _ hl
  split
  · rename_i h
    by_cases hs : ∀ i, 0 < b l i
    · have he := specht_small E hn hu l hs (Nat.cast_lt.mp (h.trans_lt hu'))
      exact (hl (by simpa using he)).elim
    push Not at hs
    obtain ⟨i,hi⟩ := hs
    cases i <;> simp [Nat.eq_zero_of_le_zero hi]
  rfl

include E D in
omit [∀ i, Nonempty (I i)] in
theorem sharp_jump (hn : 9 ≤ n) (hd : ∀ i, 1 < Fintype.card (I i))
    (ht : t < (secondDegree n : ℝ)) :
    wordCost.{u} I n t < wordCost.{u} I n (secondDegree n) := by
  rw [schur_strict D ht.le]
  have he := E.two_degree.trans (second_degree_eq hn)
  refine ⟨E.two,by rw [he]; exact ht,by rw [he],fun i => ?_⟩
  rw [E.support,E.two_rows]
  exact hd i

end CommonGeneratorThresholds
