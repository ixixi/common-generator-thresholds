module

public import CommonGeneratorThresholds.RawPolyLocal

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical

variable {ι : Type} [Fintype ι] {i j : ι} {s L : ℕ}

abbrev Slot (s L : ℕ) := Fin s × Fin L

/-- All unmarked legs retain their coordinates and have tag zero. -/
def active (i j : ι) (d : ι → ℕ) (x : ι → Slot s L) : Prop :=
  ∀ k, k ≠ i → k ≠ j → (x k).1.val = 0 ∧ (x k).2.val ≤ d k

def totalShared (i j : ι) (x : ι → Slot s L) := rest i j (fun k => (x k).2.val)

/-- A simultaneous family of local coefficient tables. The degree argument is
the sum of the unmarked coordinates, which remain separate tensor legs. -/
def slices (i j : ι) (d : ι → ℕ) (F : ℕ → Slot s L → Slot s L → ℚ)
    (x : ι → Slot s L) : ℚ :=
  if active i j d x then F (totalShared i j x) (x i) (x j) else 0

theorem totalShared_le {d : ι → ℕ} {x : ι → Slot s L} (h : active i j d x) :
    totalShared i j x ≤ rest i j d :=
  shared_le fun k hi hj => (h k hi hj).2

theorem slices_congr (i j : ι) (d : ι → ℕ) {F G : ℕ → Slot s L → Slot s L → ℚ}
    (h : ∀ r, r ≤ rest i j d → ∀ z y, F r z y = G r z y) :
    slices i j d F = slices i j d G := by
  funext x
  unfold slices
  split
  · rename_i hx
    exact h _ (totalShared_le hx) _ _
  rfl

theorem slices_update {k : ι} (hk : k = i ∨ k = j) (d : ι → ℕ)
    (F : ℕ → Slot s L → Slot s L → ℚ) (x : ι → Slot s L) (t : Slot s L) :
    slices i j d F (Function.update x k t) =
      if active i j d x then F (totalShared i j x)
        (Function.update x k t i) (Function.update x k t j) else 0 := by
  have he (l : ι) (hi : l ≠ i) (hj : l ≠ j) : Function.update x k t l = x l :=
    Function.update_of_ne (by rcases hk with rfl|rfl <;> assumption) _ _
  have ha : active i j d (Function.update x k t) ↔ active i j d x := by
    unfold active
    constructor <;> intro h l hi hj <;> simpa only [he l hi hj] using h l hi hj
  have ht : totalShared i j (Function.update x k t) = totalShared i j x := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have h₁ := Finset.mem_erase.mp hl
    simp only [he l (Finset.mem_erase.mp h₁.2).1 h₁.1]
  rw [slices, ht, ha]

theorem slices_left_le (P : RawPoint ι) (hij : i ≠ j) (d : ι → ℕ)
    (F G : ℕ → Slot s L → Slot s L → ℚ) (R : Slot s L → Slot s L → ℚ)
    (h : ∀ r, r ≤ rest i j d → ∀ z y, G r z y = ∑ t, F r t y * R z t) :
    P.eval (slices i j d G) ≤ P.eval (slices i j d F) := by
  refine le_trans (le_of_eq ?_) (apply_axis_le P (slices i j d F) i R)
  apply congrArg (P.eval (I := fun _ => Slot s L))
  funext x
  simp only [slices_update (i := i) (j := j) (Or.inl rfl), Function.update_self,
    Function.update_of_ne hij.symm]
  rw [slices]
  by_cases hx : active i j d x
  · simpa only [ite_eq_left hx] using h _ (totalShared_le hx) (x i) (x j)
  simp [hx]

theorem slices_right_le (P : RawPoint ι) (hij : i ≠ j) (d : ι → ℕ)
    (F G : ℕ → Slot s L → Slot s L → ℚ) (R : Slot s L → Slot s L → ℚ)
    (h : ∀ r, r ≤ rest i j d → ∀ z y, G r z y = ∑ t, F r z t * R y t) :
    P.eval (slices i j d G) ≤ P.eval (slices i j d F) := by
  refine le_trans (le_of_eq ?_) (apply_axis_le P (slices i j d F) j R)
  apply congrArg (P.eval (I := fun _ => Slot s L))
  funext x
  simp only [slices_update (i := i) (j := j) (Or.inr rfl), Function.update_self,
    Function.update_of_ne hij]
  rw [slices]
  by_cases hx : active i j d x
  · simpa only [ite_eq_left hx] using h _ (totalShared_le hx) (x i) (x j)
  simp [hx]

theorem slices_grade_le (P : RawPoint ι) (hij : i ≠ j) (d : ι → ℕ)
    (F G : ℕ → Slot s L → Slot s L → ℚ) (u v : Slot s L → ℤ)
    (h : ∀ r, r ≤ rest i j d → ∀ z y,
      (F r z y ≠ 0 → 0 ≤ u z + v y) ∧ G r z y = if u z + v y = 0 then F r z y else 0) :
    P.eval (slices i j d G) ≤ P.eval (slices i j d F) := by
  refine le_trans (le_of_eq ?_) (pair_grade_le P hij (slices i j d F) u v ?_)
  · apply congrArg (P.eval (I := fun _ => Slot s L))
    funext x
    by_cases hx : active i j d x
    · simpa only [slices, ite_eq_left hx] using (h _ (totalShared_le hx) (x i) (x j)).2
    simp [slices,hx]
  intro x hx
  unfold slices at hx
  split at hx
  · rename_i ha
    exact (h _ (totalShared_le ha) (x i) (x j)).1 hx
  contradiction

/-- A block can have the original or the exchanged input and output. -/
def sector (N : Fin s → ℕ) (op : Fin s → Bool) (r : ℕ) (z y : Slot s L) : ℚ :=
  if z.1 = y.1 then
    if op z.1 then
      if z.2.val ≤ N z.1 ∧ y.2.val = r + z.2.val then 1 else 0
    else if y.2.val ≤ N z.1 ∧ z.2.val = r + y.2.val then 1 else 0
  else 0

theorem tag_slices (hij : i ≠ j) (d : ι → ℕ) (N : Fin s → ℕ) (op : Fin s → Bool)
    (A : Fin s → (ι → Fin L) → ℚ)
    (hA : ∀ b, A b = if op b then poly j (Function.update d i (N b)) L
      else poly i (Function.update d j (N b)) L) :
    tag i j A = slices i j d (sector N op) := by
  funext x
  have he : active i j d x ↔
      (∀ k, k ≠ i → k ≠ j → (x k).1.val = 0) ∧
      (∀ k, k ≠ i → k ≠ j → (x k).2.val ≤ d k) := by
    exact ⟨fun h => ⟨fun k hi hj => (h k hi hj).1, fun k hi hj => (h k hi hj).2⟩,
      fun h k hi hj => ⟨h.1 k hi hj,h.2 k hi hj⟩⟩
  have hc : (∀ k, k ≠ j → k ≠ i → (x k).2.val ≤ d k) ↔
      (∀ k, k ≠ i → k ≠ j → (x k).2.val ≤ d k) :=
    ⟨fun h k hi hj => h k hj hi, fun h k hj hi => h k hi hj⟩
  have hs (e : ι → ℕ) : rest j i e = rest i j e := by rw [rest, rest, Finset.erase_right_comm]
  rw [tag, slices, he, sector, hA]
  by_cases ht : (x i).1 = (x j).1
  · by_cases hb : ∀ k, k ≠ i → k ≠ j → (x k).1.val = 0
    · rw [ite_eq_left ⟨ht,hb⟩, ite_eq_left ht, and_iff_right hb]
      by_cases ho : op (x i).1 = true
      · rw [ite_eq_left ho, ite_eq_left ho, poly_pair hij.symm]
        simp only [hc, hs]
        unfold totalShared
        split_ifs <;> grind
      rw [ite_eq_right ho, ite_eq_right ho, poly_pair hij]
      unfold totalShared
      split_ifs <;> grind
    simp [ht,hb]
  simp [ht]

end CommonGeneratorThresholds.CP
