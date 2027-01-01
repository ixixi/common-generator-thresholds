module

public import CommonGeneratorThresholds.RawPolySlices
public import CommonGeneratorThresholds.RawPolyBound

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP
open InvariantTensorRank Tensor
open scoped Classical

variable {ι : Type} [Fintype ι] {L : ℕ}

/-- A shared bit duplicates the two distinguished coordinates. -/
theorem duplicate_le (P : RawPoint ι) (i j : ι) (X : (ι → Fin L) → ℚ) :
    P.eval (tag i j (fun _ : Fin 2 => X)) ≤ (2 : ℝ) ^ P.profile {i,j} * P.eval X := by
  let f (b : Fin 2) := decide (b ≠ 0)
  have hf : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f]
  have he : (2 : ℝ) ^ P.profile {i,j} = P.eval (sharedBit {i,j}) := by
    rw [RawPoint.profile, ite_eq_left (Set.insert_nonempty _ _)]
    exact Real.rpow_logb (by norm_num) (by norm_num) (P.bit_pos (Set.insert_nonempty _ _))
  rw [he, ← P.binary]
  refine le_trans (le_of_eq ?_) (P.pull_bound _ (fun _ (x : Slot 2 L) => (f x.1, x.2)))
  apply congrArg (P.eval (I := fun _ => Slot 2 L))
  funext x
  simp only [pull, box, sharedBit, signals]
  rw [Fintype.sum_eq_single (f (x i).1)]
  · rw [ite_mul, one_mul, zero_mul, tag]
    have eq : ((x i).1 = (x j).1 ∧ (∀ k, k ≠ i → k ≠ j → (x k).1.val = 0)) ↔
        copyBit {i,j} (f (x i).1) = (fun k => f (x k).1) := by
      constructor
      · rintro ⟨ht,hx⟩
        funext k
        by_cases hi : k = i
        · simp [copyBit,hi]
        by_cases hj : k = j
        · simp [copyBit,hj,ht]
        have hz : (x k).1 = 0 := Fin.ext (hx k hi hj)
        simp [copyBit,hi,hj,hz,f]
      intro h
      refine ⟨hf (by simpa [copyBit] using congrFun h j), ?_⟩
      intro k hi hj
      have hz : f (x k).1 = f 0 := by simpa [copyBit,hi,hj,f] using (congrFun h k).symm
      exact congrArg Fin.val (hf hz)
    split_ifs <;> first | rfl | tauto
  intro b hb
  exact ite_eq_right fun h => hb (by simpa [copyBit] using congrFun h i)

/-- The doubled convolution after the first change of coordinates (on the
output). The first output sector adds the second copy shifted up by one. -/
def outTable (n r : ℕ) (z y : Slot 2 L) : ℚ :=
  if y.2.val ≤ n+1 then
    if z.1 = 0 then
      if z.2.val = r + y.2.val + y.1.val then 1 else 0
    else if z.1 = y.1 ∧ z.2.val = r + y.2.val then 1 else 0
  else 0

def outMap (z t : Slot 2 L) : ℚ :=
  if z.1 = 0 then
    if z.2.val = t.2.val + t.1.val then 1 else 0
  else if z = t then 1 else 0

theorem outTable_eq (a n r : ℕ) (hr : r ≤ a) (z y : Slot 2 (a + n + 3)) :
    outTable n r z y = ∑ t, sector (fun _ => n+1) (fun _ => false) r t y * outMap z t := by
  by_cases hy : y.2.val ≤ n+1
  · let v : Slot 2 (a + n + 3) := (y.1, ⟨r + y.2.val, by omega⟩)
    rw [Fintype.sum_eq_single v]
    · have hev : z = v ↔ z.1 = y.1 ∧ z.2.val = r + y.2.val :=
        ⟨fun h => by subst z; exact ⟨rfl,rfl⟩, fun h => Prod.ext h.1 (Fin.ext h.2)⟩
      simp [outTable, sector, outMap, hy, hev, show v.1 = y.1 from rfl,
        show v.2.val = r + y.2.val from rfl]
    intro t ht
    have ht' : ¬(t.1 = y.1 ∧ t.2.val = r + y.2.val) :=
      fun h => ht (Prod.ext h.1 (Fin.ext h.2))
    by_cases ht0 : t.1 = y.1
    · have ht1 : t.2.val ≠ r + y.2.val := fun h => ht' ⟨ht0,h⟩
      simp [sector,ht0,hy,ht1]
    simp [sector,ht0]
  simp [outTable,sector,hy]

/-- The second transformation uses the quotient lifts and the differences
of consecutive basis vectors. A padded input outside its sector maps to zero. -/
def inMap (a n : ℕ) (y t : Slot 2 (a + n + 3)) : ℚ :=
  if y.1 = 0 then
    if y.2.val ≤ n+1 then if t = y then 1 else 0
    else if y.2.val = n+2 then if t = (1,⟨n+1,by omega⟩) then 1 else 0
    else 0
  else if h : y.2.val ≤ n then
    (if t = y then 1 else 0) - (if t = (0,⟨y.2.val+1,by omega⟩) then 1 else 0)
  else 0

def detTable (n r : ℕ) (z y : Slot 2 L) : ℚ :=
  if z.1 = y.1 then
    if y.2.val ≤ (if z.1 = 0 then n+2 else n) ∧ z.2.val = r + y.2.val then 1 else 0
  else if y.1 = 0 ∧ y.2.val = n+2 ∧ z.2.val = r + n + 1 then 1 else 0

theorem detTable_eq (a n r : ℕ) (z y : Slot 2 (a + n + 3)) :
    detTable n r z y = ∑ t, outTable n r z t * inMap a n y t := by
  obtain ⟨b,z⟩ := z
  obtain ⟨c,y⟩ := y
  fin_cases b <;> fin_cases c
  all_goals
    by_cases h : y.val ≤ n
    all_goals
      by_cases h' : y.val ≤ n+1
      all_goals
        by_cases h'' : y.val = n+2
        all_goals
          first | omega | simp [inMap,h,h',h'',mul_sub,Finset.sum_sub_distrib,mul_ite,
            detTable,outTable, Nat.add_assoc]
        all_goals first | omega | (split_ifs <;> first | rfl | omega)

theorem det_grade (n r : ℕ) (z y : Slot 2 L) :
    let u : ℤ := if z.1 = 0 then 0 else 1
    let v : ℤ := if y.1 = 0 then 0 else -1
    (detTable n r z y ≠ 0 → 0 ≤ u + v) ∧
    sector (fun b => if b = 0 then n+2 else n) (fun _ => false) r z y =
      if u + v = 0 then detTable n r z y else 0 := by
  obtain ⟨b,z⟩ := z
  obtain ⟨c,y⟩ := y
  fin_cases b <;> fin_cases c <;> norm_num [detTable,sector]

theorem determinant_le (P : RawPoint ι) {i j : ι} (hij : i ≠ j) (d : ι → ℕ) (n : ℕ) :
    let L := rest i j d + n + 3
    P.eval (tag i j ![poly i (Function.update d j (n+2)) L, poly i (Function.update d j n) L]) ≤
      (2 : ℝ) ^ P.profile {i,j} * value P i (Function.update d j (n+1)) := by
  let L := rest i j d + n + 3
  have hL : width i (Function.update d j (n+1)) < L := by
    rw [width_update hij]
    unfold L
    omega
  dsimp only
  rw [← poly_eval P _ _ hL]
  refine le_trans ?_ (duplicate_le P i j (poly i (Function.update d j (n+1)) L))
  rw [tag_slices hij d (fun b : Fin 2 => if b = 0 then n+2 else n) (fun _ => false) _
      (by intro b; fin_cases b <;> simp),
    tag_slices hij d (fun _ : Fin 2 => n+1) (fun _ => false)
      (fun _ => poly i (Function.update d j (n+1)) L) (fun _ => rfl)]
  refine le_trans (slices_grade_le P hij d (detTable n) _
    (fun z => if z.1 = 0 then 0 else 1) (fun y => if y.1 = 0 then 0 else -1)
    (fun r _ => det_grade n r)) ?_
  refine le_trans (slices_right_le P hij d (outTable n) _ (inMap (rest i j d) n)
    (fun r _ => detTable_eq _ n r)) ?_
  exact slices_left_le P hij d _ _ outMap (outTable_eq _ n)

end CommonGeneratorThresholds.CP
