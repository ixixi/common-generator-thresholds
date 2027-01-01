module

public import CommonGeneratorThresholds.RawPolySlices
public import CommonGeneratorThresholds.RawPolyBound

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- Reverse both distinguished coordinates in the middle interval. This
exchanges the input and output there while keeping all shared legs fixed. -/
def tripleZ (a n : ℕ) (z : Slot 3 (a + n + 1)) : Fin (a + (3*n + a + 2) + 1) :=
  ⟨if z.1 = 0 then z.2.val else if z.1 = 1 then n+1+a+(n-z.2.val)
     else 2*(n+1)+a+z.2.val, by have := z.2.isLt; split_ifs <;> omega⟩

def tripleY (a n : ℕ) (y : Slot 3 (a + n + 1)) : Fin (a + (3*n + a + 2) + 1) :=
  ⟨if y.1 = 0 then y.2.val else if y.1 = 1 then n+1+(a+n-y.2.val)
     else 2*(n+1)+a+y.2.val, by have := y.2.isLt; split_ifs <;> omega⟩

def tripleTable (a n r : ℕ) (z y : Slot 3 (a + n + 1)) : ℚ :=
  if (z.1 = 1 → z.2.val ≤ n) ∧ (y.1 ≠ 1 → y.2.val ≤ n) ∧
      (tripleZ a n z).val = r + (tripleY a n y).val then 1 else 0

theorem triple_grade (a n r : ℕ) (hr : r ≤ a) (z y : Slot 3 (a + n + 1)) :
    let u : ℤ := if z.1 = 1 then -1 else 0
    let v : ℤ := if y.1 = 1 then 1 else 0
    (tripleTable a n r z y ≠ 0 → 0 ≤ u + v) ∧
    sector (fun _ => n) (fun b => decide (b = 1)) r z y =
      if u + v = 0 then tripleTable a n r z y else 0 := by
  obtain ⟨b,z⟩ := z
  obtain ⟨c,y⟩ := y
  have hz := z.isLt
  have hy := y.isLt
  fin_cases b <;> fin_cases c <;>
    norm_num [sector, tripleTable, tripleZ, tripleY] <;>
    first | omega | split_ifs <;> first | rfl | omega

/-- Embed the three intervals by a separate coordinate selection on each leg. -/
theorem triple_select_le (P : RawPoint ι) {i j : ι} (hij : i ≠ j) (d : ι → ℕ) (n : ℕ) :
    P.eval (slices i j d (tripleTable (rest i j d) n)) ≤
      value P i (Function.update d j (3*n + rest i j d + 2)) := by
  let a := rest i j d
  let b := 3*n + a + 2
  let L := a + n + 1
  let f (k : ι) (x : Slot 3 L) : Fin (a + b + 1) :=
    if k = i then tripleZ a n x else if k = j then tripleY a n x
    else ⟨x.2.val, by have := x.2.isLt; unfold L at this; unfold b; omega⟩
  let p (k : ι) (x : Slot 3 L) : Prop := if k = i then x.1 = 1 → x.2.val ≤ n
    else if k = j then x.1 ≠ 1 → x.2.val ≤ n else x.1.val = 0
  unfold value
  rw [width_update hij]
  refine le_trans (le_of_eq ?_) (select_le P (poly i (Function.update d j b) (a+b+1)) f p)
  apply congrArg (P.eval (I := fun _ => Slot 3 L))
  funext x
  have hf (k : ι) (hi : k ≠ i) (hj : k ≠ j) : (f k (x k)).val = (x k).2.val := by
    simp [f,hi,hj]
  have hi : f i (x i) = tripleZ a n (x i) := by simp [f]
  have hj : f j (x j) = tripleY a n (x j) := by simp [f,hij.symm]
  have hs : rest i j (fun k => (f k (x k)).val) = totalShared i j x := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have h₁ := Finset.mem_erase.mp hk
    exact hf k (Finset.mem_erase.mp h₁.2).1 h₁.1
  have hp : (∀ k, p k (x k)) ↔
      ((x i).1 = 1 → (x i).2.val ≤ n) ∧ ((x j).1 ≠ 1 → (x j).2.val ≤ n) ∧
      ∀ k, k ≠ i → k ≠ j → (x k).1.val = 0 := by
    constructor
    · intro h
      exact ⟨by simpa [p] using h i, by simpa [p,hij.symm] using h j,
        fun k hi hj => by simpa [p,hi,hj] using h k⟩
    rintro ⟨hz,hy,hs⟩ k
    by_cases hi : k = i
    · simpa [p,hi] using hz
    by_cases hj : k = j
    · simpa [p,hj,hij.symm] using hy
    simpa [p,hi,hj] using hs k hi hj
  have hb (hy : (x j).1 ≠ 1 → (x j).2.val ≤ n) : (tripleY a n (x j)).val ≤ b := by
    unfold tripleY b
    dsimp only
    split_ifs <;> omega
  have hh : (∀ k, k ≠ i → k ≠ j → (f k (x k)).val ≤ d k) ↔
      (∀ k, k ≠ i → k ≠ j → (x k).2.val ≤ d k) := by
    constructor <;> intro h k hk hl <;> simpa only [hf k hk hl] using h k hk hl
  change slices i j d (tripleTable a n) x = _
  simp only [slices, poly_pair hij, hp, hi, hj, hs, tripleTable, hh, active]
  split_ifs <;> grind

theorem tripling_le (P : RawPoint ι) {i j : ι} (hij : i ≠ j) (d : ι → ℕ) (n : ℕ) :
    let L := rest i j d + n + 1
    P.eval (tag i j ![poly i (Function.update d j n) L, poly j (Function.update d i n) L,
      poly i (Function.update d j n) L]) ≤ value P i (Function.update d j (3*n + rest i j d + 2)) := by
  dsimp only
  rw [tag_slices hij d (fun _ => n) (fun b => decide (b = 1)) _
    (by intro b; fin_cases b <;> simp)]
  exact le_trans (slices_grade_le P hij d (tripleTable (rest i j d) n) _
    (fun z => if z.1 = 1 then -1 else 0) (fun y => if y.1 = 1 then 1 else 0)
    (triple_grade _ n)) (triple_select_le P hij d n)

end CommonGeneratorThresholds.CP
