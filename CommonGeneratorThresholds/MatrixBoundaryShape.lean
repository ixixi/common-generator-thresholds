module

public import CommonGeneratorThresholds.MatrixWindowSum

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Equiv Filter Module
open scoped Classical

universe u

/-- A partition padded with zeros. The first row has index zero. -/
structure RowShape (x : ℕ → ℕ) (n : ℕ) : Prop where
  decreasing : Antitone x
  total : ∀ k, n ≤ k → ∑ i ∈ Finset.range k, x i = n

def shiftedRows (x : ℕ → ℕ) := fun i => x (i+1)

def rowPair (n j : ℕ) (i : ℕ) :=
  if i = 0 then n-j else if i = 1 then j else 0

/-- Alternating product of the shifted row lengths in the dimension formulas. -/
def rowDelta (x : ℕ → ℕ) (r : ℕ) :=
  ∏ i ∈ Finset.range r, ∏ k ∈ Finset.range i, (x k + i - (x i + k))

def rowFactorials (x : ℕ → ℕ) (r : ℕ) :=
  ∏ i ∈ Finset.range r, (x i + r - 1 - i).factorial

/-- Dimension results for simple symmetric group modules. The one-box
inequality is the restriction of a constituent in Young's branching rule. -/
structure YoungDegrees (F : (ℕ → ℕ) → ℕ) : Prop where
  positive : ∀ {x n}, RowShape x n → 0 < F x
  bounded : ∀ {x n}, RowShape x n → F x ≤ n.factorial
  row : ∀ {x n}, RowShape x n → x 1 = 0 → F x = 1
  frobenius : ∀ {x n} (r : ℕ), RowShape x n → x r = 0 →
    F x * rowFactorials x r = n.factorial * rowDelta x r
  branching : ∀ {x y n}, RowShape x n → RowShape y (n+1) → x ≤ y → F x ≤ F y

/-- Classical Schur--Weyl multiplicities in the same labels as the degrees.
The label set contains every partition of the specified size. -/
structure WeylData (I : Bool → Type) [∀ i, Fintype (I i)] (n : ℕ)
    {L : Type} (x : L → ℕ → ℕ) (b : L → Bool → ℕ) : Prop where
  shape : ∀ l, RowShape (x l) n
  complete : ∀ y, RowShape y n → ∃ l, x l = y
  support : ∀ l i, 0 < b l i ↔ x l (Fintype.card (I i)) = 0
  weyl : ∀ l i, x l (Fintype.card (I i)) = 0 →
    b l i * rowDelta 0 (Fintype.card (I i)) = rowDelta (x l) (Fintype.card (I i))

/-- A common degree function at all sizes. No rank budget appears in the input. -/
def MatrixDimensionInput : Prop :=
  ∀ (I : Bool → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)],
    ∃ F, YoungDegrees F ∧ ∀ n : ℕ, 0 < n →
      ∃ (L : Type) (_ : Fintype L) (x : L → ℕ → ℕ) (b : L → Bool → ℕ),
        Nonempty (SchurData I n (F ∘ x) b) ∧ WeylData I n x b

variable {x : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ} {n d j : ℕ}

theorem shape_vanish (hx : RowShape x n) {k : ℕ} (hk : n ≤ k) : x k = 0 := by
  have h := hx.total (k+1) (by omega)
  rw [Finset.sum_range_succ,hx.total _ hk] at h
  omega

theorem shape_row_le (hx : RowShape x n) (i : ℕ) : x i ≤ n := by
  rw [← hx.total (n+i+1) (by omega)]
  exact Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

theorem shape_tail (hx : RowShape x n) : RowShape (shiftedRows x) (n - x 0) := by
  let t := n - x 0
  have h0 := shape_row_le hx 0
  have hs : ∑ i ∈ Finset.range n, shiftedRows x i = t := by
    have h := hx.total (n+1) (by omega)
    rw [Finset.sum_range_succ'] at h
    unfold shiftedRows t
    omega
  have htail : Antitone (shiftedRows x) := fun i j h => hx.decreasing (Nat.succ_le_succ h)
  have hz (k : ℕ) (hk : t ≤ k) : shiftedRows x k = 0 := by
    by_cases hkn : n ≤ k
    · exact shape_vanish hx (by omega : n ≤ k+1)
    by_contra! h
    have ha : ∑ i ∈ Finset.range (k+1), 1 ≤ ∑ i ∈ Finset.range (k+1), shiftedRows x i :=
      Finset.sum_le_sum fun i hi =>
        (Nat.one_le_iff_ne_zero.mpr h).trans (htail (by simpa using Finset.mem_range.mp hi))
    have hb := ha.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show k + 1 ≤ n by omega)) (fun _ _ _ => Nat.zero_le _))
    simp [hs] at hb
    omega
  have he (k) (hk : t ≤ k) :
      ∑ i ∈ Finset.range t, shiftedRows x i = ∑ i ∈ Finset.range k, shiftedRows x i :=
    Finset.sum_subset (Finset.range_mono hk) fun i _ hi =>
      hz i (by simpa using hi)
  exact ⟨htail,fun k hk => (he _ hk).symm.trans ((he n (by omega)).trans hs)⟩

theorem shape_width (hx : RowShape x n) (hd : x d = 0) : n ≤ d * x 0 := by
  have he : ∑ i ∈ Finset.range d, x i = n := by
    rw [← hx.total (d+n) (by omega)]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    exact Nat.eq_zero_of_le_zero ((hx.decreasing (by simpa using hi : d ≤ i)).trans hd.le)
  rw [← he]
  simpa using (Finset.sum_le_sum (s := Finset.range d) (f := x) (g := fun _ => x 0)
    fun i _ => hx.decreasing (Nat.zero_le i))

theorem shape_pair (hj : 1 ≤ j) (hn : 2*j ≤ n) : RowShape (rowPair n j) n := by
  constructor
  · intro a b hab
    unfold rowPair
    split_ifs <;> omega
  intro k hk
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [Nat.add_comm,Finset.sum_range_succ',Finset.sum_range_succ']
  simp [rowPair,show j ≤ n by omega]

/-- Delete a last box below the first row. -/
theorem shape_trim (hx : RowShape x (n+1)) (h : x 0 < n+1) :
    ∃ y, RowShape y n ∧ y ≤ x ∧ y 0 = x 0 := by
  let S := (Finset.range (n+1)).filter fun i => x i ≠ 0
  have hx1 : x 1 ≠ 0 := fun h1 => by
    have he := shape_width hx h1
    omega
  have hn : 1 < n+1 := by
    have hc := hx.decreasing (Nat.zero_le 1)
    omega
  have hs : S.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,hx1⟩⟩
  let m := S.max' hs
  have hm : 1 ≤ m := Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,hx1⟩)
  have hpos := (Finset.mem_filter.mp (S.max'_mem hs)).2
  change x m ≠ 0 at hpos
  have hz (k) (hk : m < k) : x k = 0 := by
    by_cases hkn : n+1 ≤ k
    · exact shape_vanish hx hkn
    by_contra hne
    exact hk.not_ge (Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by omega),hne⟩))
  let y := fun i => if i = m then x i - 1 else x i
  have hy : Antitone y := by
    intro i k hik
    have he := hx.decreasing hik
    by_cases hmk : m < k
    · simp [y,hz k hmk]
    unfold y
    split_ifs <;> omega
  have he (k) (hk : n+1 ≤ k) : ∑ i ∈ Finset.range k, y i = n := by
    have hh (i) : x i = y i + if i = m then 1 else 0 := by
      unfold y
      split_ifs <;> subst_vars <;> omega
    have hb := hx.total k hk
    have hmk : m < k := (Finset.mem_range.mp (Finset.mem_filter.mp
      (S.max'_mem hs)).1).trans_le hk
    simp_rw [hh,Finset.sum_add_distrib] at hb
    simpa [hmk] using hb
  have hk : y n = 0 := by
    by_contra hne
    have ha := Finset.sum_le_sum (s := Finset.range (n+1)) (f := fun _ => 1)
      (g := y) fun i hi => (Nat.one_le_iff_ne_zero.mpr hne).trans
        (hy (by simpa using Finset.mem_range.mp hi))
    simp [he (n+1) le_rfl] at ha
  refine ⟨y,⟨hy,fun k hkn => ?_⟩,fun i => by simp [y]; split <;> omega,by simp [y,show 0 ≠ m by omega]⟩
  rcases hkn.eq_or_lt with hkn|hkn
  · subst k
    have hh := he (n+1) le_rfl
    simpa [Finset.sum_range_succ,hk] using hh
  exact he k hkn

theorem shape_subdegree (H : YoungDegrees F) (hx : RowShape x n) (hj : j ≤ n - x 0) :
    ∃ y, RowShape y (x 0 + j) ∧ y 0 = x 0 ∧ F y ≤ F x := by
  induction n generalizing x with
  | zero =>
    have h := shape_row_le hx 0
    exact ⟨x,by rw [show x 0 + j = 0 by omega]; exact hx,rfl,le_rfl⟩
  | succ n ih =>
    have h := shape_row_le hx 0
    by_cases he : x 0 + j = n+1
    · exact ⟨x,by rw [he]; exact hx,rfl,le_rfl⟩
    obtain ⟨y,hy,hle,h0⟩ := shape_trim hx (by omega)
    obtain ⟨z,hz,hz0,hzF⟩ := ih hy (by omega)
    exact ⟨z,by rwa [h0] at hz,hz0.trans h0,hzF.trans (H.branching hy hx hle)⟩

end CommonGeneratorThresholds
