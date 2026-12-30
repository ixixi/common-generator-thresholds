module

public import CommonGeneratorThresholds.MatrixBoundaryRate
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical

variable {F : (ℕ → ℕ) → ℕ} {n d : ℕ} {x : ℕ → ℕ}

theorem shape_row (n : ℕ) : RowShape (rowPair n 0) n := by
  constructor
  · intro a b hab
    unfold rowPair
    split_ifs <;> omega
  intro k hk
  by_cases h : k = 0
  · simp [h,show n = 0 by omega]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [Finset.sum_range_succ']
  simp [rowPair]

theorem degree_pair (H : YoungDegrees F) (hn : 9 ≤ n) :
    F (rowPair n 0) = 1 ∧ F (rowPair n 1) = n-1 ∧
    F (rowPair n 2) = n.choose 2 - n.choose 1 := by
  have h (j : ℕ) (hj : 1 ≤ j) (hn' : 2*j ≤ n) := by
    have hx := shape_pair hj hn'
    have he := young_factor H hx (show n - rowPair n j 0 = j by simp [rowPair]; omega)
    rw [H.row (shape_tail hx) (by simp [shiftedRows,rowPair]),one_mul] at he
    exact he
  refine ⟨H.row (shape_row n) (by simp [rowPair]),?_,?_⟩
  · simpa [rowPair] using h 1 le_rfl (by omega)
  have hh := h 2 (by omega) (by omega)
  norm_num [Finset.prod_range_succ,Nat.factorial,rowPair] at hh
  rw [second_degree_eq hn,secondDegree]
  rw [show n-2-1=n-3 by omega,show n-2+2=n by omega] at hh
  rw [mul_comm n]
  omega


theorem delta_row_asc (n d : ℕ) :
    rowDelta (rowPair n 0) (d+1) = (n+1).ascFactorial d * rowDelta 0 d := by
  rw [delta_split,Nat.ascFactorial_eq_prod_range]
  have he : shiftedRows (rowPair n 0) = 0 := by
    ext i
    simp [shiftedRows,rowPair]
  rw [he]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => by simp [rowPair]; omega)

theorem delta_zero_step (d : ℕ) :
    rowDelta 0 (d+1) = d.factorial * rowDelta 0 d := by
  simpa [show shiftedRows 0 = 0 from rfl] using delta_split 0 d

theorem zero_delta_pos (d : ℕ) : 0 < rowDelta 0 d := by
  induction d with
  | zero => simp [rowDelta]
  | succ d hd => rw [delta_zero_step]; exact Nat.mul_pos (Nat.factorial_pos _) hd

theorem delta_row_multi (n : ℕ) (hd : 0 < d) :
    rowDelta (rowPair n 0) d = d.multichoose n * rowDelta 0 d := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [delta_row_asc,delta_zero_step,Nat.ascFactorial_eq_factorial_mul_choose,Nat.multichoose_eq,
    show d+1+n-1=n+d by omega,← Nat.choose_symm (show n ≤ n+d by omega),Nat.add_sub_cancel_left]
  ring


theorem delta_standard (hn : 1 ≤ n) (d : ℕ) :
    rowDelta (rowPair n 1) (d+2) =
      ((n-1)*(n+1).ascFactorial d)*((d+1)*rowDelta 0 (d+1)) := by
  rw [delta_split,Finset.prod_range_succ',Nat.ascFactorial_eq_prod_range]
  have he : shiftedRows (rowPair n 1) = rowPair 1 0 := by
    ext i
    simp [shiftedRows,rowPair]
  rw [he,delta_row_multi 1 (by omega),Nat.multichoose_eq,Nat.choose_one_right,Nat.add_sub_cancel]
  congr 1
  rw [show rowPair n 1 0 + (0+1) - rowPair n 1 (0+1)=n-1 by simp [rowPair]]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => by simp [rowPair]; omega)

theorem delta_one_box (hn : 1 ≤ n) (d : ℕ) :
    rowDelta (rowPair n 0) (d+2) + rowDelta (rowPair n 1) (d+2) =
      (d+2)*rowDelta (rowPair (n-1) 0) (d+2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [delta_standard hn,delta_row_asc,delta_row_asc,Nat.succ_sub_one,Nat.ascFactorial_succ,
    Nat.ascFactorial_succ,← Nat.succ_ascFactorial (n+1) d]
  simp only [Nat.succ_eq_add_one]
  ring


def rowCount (x : ℕ → ℕ) (n : ℕ) := Nat.findGreatest (fun i => 0 < x (i-1)) n

theorem rowCount_iff (hx : RowShape x n) (d : ℕ) :
    rowCount x n ≤ d ↔ x d = 0 := by
  constructor
  · intro h
    by_cases hd : n ≤ d
    · exact shape_vanish hx hd
    by_contra! hn
    have hv : d+1 ≤ rowCount x n := Nat.le_findGreatest (by omega) (by simpa using Nat.pos_of_ne_zero hn)
    omega
  intro hd
  by_contra! h
  have h' : 0 < x (rowCount x n-1) := Nat.findGreatest_of_ne_zero (P:=fun i => 0 < x (i-1)) (n:=n) rfl (by omega : rowCount x n ≠ 0)
  have hv : x (rowCount x n - 1) ≤ x d := hx.decreasing (by omega)
  omega

variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
  {L : Type} {X : L → ℕ → ℕ} {b : L → Bool → ℕ}

theorem weyl_row_label (W : WeylData I n X b) {l : L} (he : X l = rowPair n 0)
    (i : Bool) : b l i = (Fintype.card (I i)).multichoose n := by
  have hd := Fintype.card_pos (α:=I i)
  have hy := W.weyl l i (by simp [he,rowPair,hd.ne'])
  rw [he,delta_row_multi n hd] at hy
  exact Nat.eq_of_mul_eq_mul_right (zero_delta_pos _) hy


theorem weyl_pieri (W : WeylData I n X b) (hn : 1 ≤ n) {l s : L}
    (he : X l = rowPair n 0) (hs : X s = rowPair n 1) (i : Bool) :
    b l i + b s i = (Fintype.card (I i)).multichoose 1 *
      (Fintype.card (I i)).multichoose (n-1) := by
  have hd := Fintype.card_pos (α:=I i)
  have hy := W.weyl l i (by simp [he,rowPair,hd.ne'])
  have hh := W.support s i
  have hz := W.weyl s i
  rw [hs] at hh hz
  rw [he] at hy
  rw [Nat.multichoose_eq,Nat.choose_one_right,Nat.add_sub_cancel]
  generalize Fintype.card (I i) = d at hd hy hh hz ⊢
  match d with
  | 0 => omega
  | 1 =>
    have hv : b s i = 0 := Nat.eq_zero_of_not_pos (by rw [hh]; simp [rowPair])
    simp [hv,Nat.multichoose_eq] at *
    simpa [rowDelta] using hy
  | d+2 =>
    have hw := hz (by simp [rowPair])
    apply Nat.eq_of_mul_eq_mul_right (zero_delta_pos (d+2))
    rw [add_mul,hy,hw,delta_one_box hn,mul_assoc,← delta_row_multi _ (by omega)]


/-- The transpose of the shape with at most two rows. -/
def columnPair (n j i : ℕ) := if i < j then 2 else if i < n-j then 1 else 0

/-- Standard label facts for small degrees. Only pure partitions occur here.
The endpoint n(n-3)/2 is excluded. -/
structure LowDegrees (F : (ℕ → ℕ) → ℕ) : Prop where
  conjugate : ∀ {n j : ℕ}, 2*j ≤ n → F (columnPair n j) = F (rowPair n j)
  small : ∀ {n : ℕ}, 9 ≤ n → ∀ x, RowShape x n → F x < n*(n-3)/2 →
    ∃ j : ℕ, j ≤ 1 ∧ (x = rowPair n j ∨ x = columnPair n j)

theorem low_degree_cases (H : YoungDegrees F) (U : LowDegrees F)
    (hn : 9 ≤ n) (hx : RowShape x n) :
    (F x = 1 ∧ (x = rowPair n 0 ∨ rowCount x n = n)) ∨
    (F x = n-1 ∧ (x = rowPair n 1 ∨ rowCount x n = n-1)) ∨ secondDegree n ≤ F x := by
  by_cases h : secondDegree n ≤ F x
  · exact .inr (.inr h)
  obtain ⟨j,hj,hx'⟩ := U.small hn x hx (lt_of_not_ge h)
  have ht : F x = F (rowPair n j) := by
    rcases hx' with h|h
    · exact congrArg _ h
    rw [h,U.conjugate (by omega)]
  have hc : x = rowPair n j ∨ rowCount x n = n-j := by
    rcases hx' with he|he
    · exact .inl he
    right
    apply le_antisymm ((rowCount_iff hx _).mpr (by rw [he]; unfold columnPair; split_ifs <;> omega))
    by_contra! ht
    have hz := (rowCount_iff hx _).mp le_rfl
    rw [he] at hz ht
    unfold columnPair at hz ht
    split_ifs at hz
  obtain ⟨h₀,h₁,_⟩ := degree_pair H hn
  interval_cases j
  · exact .inl ⟨ht.trans h₀,hc⟩
  exact .inr (.inl ⟨ht.trans h₁,hc⟩)


theorem specht_from_degrees [Fintype L] (H : YoungDegrees F) (U : LowDegrees F)
    (W : WeylData I n X b) (hi : Function.Injective X) (hn : 9 ≤ n) :
    Nonempty (SpechtData I n (F ∘ X) b) := by
  obtain ⟨l,hl⟩ := W.complete _ (shape_row n)
  obtain ⟨s,hs⟩ := W.complete _ (shape_pair (j:=1) (by omega) (by omega))
  have ht := shape_pair (j:=2) (n:=n) (by omega) (by omega)
  obtain ⟨t,he⟩ := W.complete _ ht
  obtain ⟨h₀,h₁,h₂⟩ := degree_pair H hn
  have hh (i : L) := low_degree_cases H U hn (W.shape i)
  have hd := second_degree_gt hn
  refine ⟨fun i => rowCount (X i) n,l,s,t,
    fun i j => (W.support _ _).trans (rowCount_iff (W.shape i) _).symm,?_,
    by simpa [hl] using h₀,by simpa [hs] using h₁,by simpa [he] using h₂,
    ?_,?_,?_,weyl_row_label W hl,weyl_pieri W (by omega) hl hs⟩
  · rw [he]
    apply le_antisymm ((rowCount_iff ht 2).mpr (by simp [rowPair]))
    by_contra! hv
    have hz := (rowCount_iff ht 1).mp (by omega)
    simp [rowPair] at hz
  · intro i
    rcases hh i with h|h|h
    · exact .inl h.1
    · exact .inr (.inl h.1)
    exact .inr (.inr h)
  · intro i hh'
    change F (X i) = 1 at hh'
    rcases hh i with h|h|h
    · exact h.2.imp_left (fun h' => hi (h'.trans hl.symm))
    · omega
    · omega
  · intro i hh'
    change F (X i) = n-1 at hh'
    rcases hh i with h|h|h
    · omega
    · exact h.2.imp_left (fun h' => hi (h'.trans hs.symm))
    · omega

end CommonGeneratorThresholds
