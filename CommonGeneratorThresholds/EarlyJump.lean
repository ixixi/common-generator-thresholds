module

public import CommonGeneratorThresholds.KruskalArithmetic
public import CommonGeneratorThresholds.JumpRates

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

/-- The integer comparison and the three cases of the graph bound. -/
structure EarlyInput (F : ℝ → ℝ) : Prop where
  floor (s : ℝ) : 0 ≤ s → envelope 1 2 ⌊s⌋₊ ≤ F s
  integral (n : ℕ) : F n = envelope 1 2 n
  move (f : ℕ) : (f:ℝ) + 49/8 ≤ F ((f:ℝ) + 9/2)
  bound (s : ℝ) : 0 ≤ s → ∃ x y z f : ℕ, z ≤ y ∧ y ≤ x ∧
    (x:ℝ) + y + f + gain x y z ≤ s ∧
    (z = 0 → F s ≤ envelope 1 2 ⌊s⌋₊) ∧
    (z = 1 → F s ≤ (x:ℝ) + y + f + 2) ∧
    (x = 2 → y = 2 → z = 2 → f = 0 → F s ≤ 49/8)

variable {F : ℝ → ℝ} {s : ℝ}

theorem early_envelope {n : ℕ} (hn : 2 ≤ n) :
    envelope 1 2 n = (n:ℝ) + 2 := by
  rw [envelope_large (by norm_num) (by norm_num)
    (by simpa using (show (2:ℝ) ≤ n by exact_mod_cast hn)), add_comm]

/-- Below five, the only case with at least two copies of each pair is the
doubled triangle without any triple. -/
theorem early_double {x y z f : ℕ} (hz : 2 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (hb : (x:ℝ) + y + f + gain x y z ≤ s) (hs : s < 5) :
    x = 2 ∧ y = 2 ∧ z = 2 ∧ f = 0 ∧ 9/2 ≤ s := by
  have ht : x + y + f < 5 := by
    have hsum : (x:ℝ) + y + f < 5 := by
      linarith [gain_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z)]
    exact_mod_cast hsum
  have he : x = 2 ∧ y = 2 ∧ z = 2 ∧ f = 0 := by omega
  rcases he with ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  norm_num [gain] at hb
  linarith

theorem early_upper (h : EarlyInput F) (hs : 0 ≤ s) (ht : s < 5) :
    F s ≤ envelope 1 2 ⌊s⌋₊ ∨ 9/2 ≤ s ∧ F s ≤ 49/8 := by
  obtain ⟨x, y, z, f, hy, hx, hb, h0, h1, h2⟩ := h.bound s hs
  by_cases hz : z = 0
  · exact Or.inl (h0 hz)
  by_cases hunit : z = 1
  · have hsum : x+y+f ≤ ⌊s⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith [gain_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z)]
    left
    rw [early_envelope (by omega)]
    refine (h1 hunit).trans ?_
    exact add_le_add_left (by exact_mod_cast hsum) _
  obtain ⟨ex, ey, ez, ef, he⟩ := early_double (by omega) hy hx hb ht
  exact Or.inr ⟨he, h2 ex ey ez ef⟩

theorem early_floor (h : EarlyInput F) (hs : 0 ≤ s) (ht : s < 9/2) :
    F s = envelope 1 2 ⌊s⌋₊ := by
  refine le_antisymm ?_ (h.floor s hs)
  exact (early_upper h hs (by linarith)).resolve_right (fun hb => ht.not_ge hb.1)

theorem early_interval {n : ℕ} (hn : (n:ℝ) ≤ s) (hn' : s < (n:ℝ)+1) :
    ⌊s⌋₊ = n := by
  refine le_antisymm ?_ (Nat.le_floor hn)
  have hs := (Nat.cast_nonneg n).trans hn
  have he : (⌊s⌋₊:ℝ) < ((n+1:ℕ):ℝ) := by
    rw [Nat.cast_add_one]
    exact (Nat.floor_le hs).trans_lt hn'
  exact Nat.le_of_lt_succ (by exact_mod_cast he)

theorem early_last (h : EarlyInput F) (hm : Monotone F) (hs : 9/2 ≤ s) (ht : s < 5) :
    F s = 49/8 := by
  refine le_antisymm ?_ ?_
  · rcases early_upper h (by linarith) ht with he | he
    · have hn : ⌊s⌋₊ = 4 := early_interval (by norm_num; linarith) (by norm_num; linarith)
      rw [hn] at he
      norm_num [envelope] at he
      linarith
    exact he.2
  have hl := h.move 0
  norm_num at hl
  exact hl.trans (hm hs)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

theorem early_table (h : EarlyInput (phiValue I)) (hs : 0 ≤ s) (ht : s < 5) :
    phiValue I s = if s < 1 then 3 else if s < 2 then 25/8
      else if s < 9/2 then (⌊s⌋₊:ℝ) + 2 else 49/8 := by
  split
  · rename_i h1
    rw [early_floor h hs (by linarith), Nat.floor_eq_zero.mpr h1]
    norm_num [envelope]
  split
  · have hn : ⌊s⌋₊ = 1 := early_interval (by norm_num; linarith) (by norm_num; linarith)
    rw [early_floor h hs (by linarith), hn]
    norm_num [envelope]
  split
  · rename_i h9
    rw [early_floor h hs h9]
    exact early_envelope (Nat.le_floor (by norm_num; linarith))
  exact early_last h (phiValue_mono I) (by linarith) ht

theorem early_table_cells (h : EarlyInput (phiValue I)) :
    (∀ s : ℝ, 0 ≤ s → s < 1 → phiValue I s = 3) ∧
    (∀ s : ℝ, 1 ≤ s → s < 2 → phiValue I s = 25/8) ∧
    (∀ s : ℝ, 2 ≤ s → s < 3 → phiValue I s = 4) ∧
    (∀ s : ℝ, 3 ≤ s → s < 4 → phiValue I s = 5) ∧
    (∀ s : ℝ, 4 ≤ s → s < 9/2 → phiValue I s = 6) ∧
    (∀ s : ℝ, 9/2 ≤ s → s < 5 → phiValue I s = 49/8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => early_last h (phiValue_mono I)⟩
  · intro s hs ht
    rw [early_table h hs (by linarith), ite_eq_left ht]
  · intro s hs ht
    rw [early_table h (by linarith) (by linarith), ite_eq_right hs.not_gt, ite_eq_left ht]
  · intro s hs ht
    have hn : ⌊s⌋₊ = 2 := early_interval (by norm_num; linarith) (by norm_num; linarith)
    rw [early_floor h (by linarith) (by linarith), hn]
    norm_num [envelope]
  · intro s hs ht
    have hn : ⌊s⌋₊ = 3 := early_interval (by norm_num; linarith) (by norm_num; linarith)
    rw [early_floor h (by linarith) (by linarith), hn]
    norm_num [envelope]
  intro s hs ht
  have hn : ⌊s⌋₊ = 4 := early_interval (by norm_num; linarith) (by norm_num; linarith)
  rw [early_floor h (by linarith) ht, hn]
  norm_num [envelope]

theorem early_nine_halves (h : EarlyInput (phiValue I)) : IsPhiJump I (9/2) := by
  refine ⟨by norm_num, 6, ?_, ?_⟩
  · rw [early_last h (phiValue_mono I) le_rfl (by norm_num)]
    norm_num
  intro t ht ht'
  have he : phiValue I t = phiValue I ⌊t⌋₊ := by rw [early_floor h ht ht', h.integral]
  have hf : ⌊t⌋₊ ≤ 4 := by
    have hlt : (⌊t⌋₊:ℝ) < 5 := (Nat.floor_le ht).trans_lt (by linarith)
    have : ⌊t⌋₊ < 5 := by exact_mod_cast hlt
    omega
  rw [he]
  refine (phiValue_mono I (Nat.cast_le.mpr hf)).trans ?_
  rw [h.integral]
  norm_num [envelope]

/-- A jump before the doubled triangle becomes admissible must be integral. -/
theorem first_fractional (h : EarlyInput (phiValue I)) :
    IsLeast {s : ℝ | IsPhiJump I s ∧ s ≠ (⌊s⌋₊:ℝ)} (9/2) := by
  refine ⟨⟨early_nine_halves h, ?_⟩, ?_⟩
  · have hn : ⌊(9:ℝ)/2⌋₊ = 4 := early_interval (by norm_num) (by norm_num)
    rw [hn]
    norm_num
  rintro s ⟨⟨hs, c, hc, hsmall⟩, hne⟩
  by_contra! hlt
  have ht := hsmall ⌊s⌋₊ (by positivity) (lt_of_le_of_ne (Nat.floor_le hs.le) (Ne.symm hne))
  rw [h.integral] at ht
  rw [early_floor h hs.le hlt] at hc
  exact hc.not_ge ht

theorem early_move (h : EarlyInput (phiValue I)) {n : ℕ} (hn : 4 ≤ n) :
    (n:ℝ) + 2 + 1/8 ≤ phiValue I (n + 1/2) := by
  have hu := h.move (n-4)
  rw [Nat.cast_sub hn] at hu
  norm_num at hu
  rw [show (n:ℝ) - 4 + 9/2 = n + 1/2 by ring] at hu
  linarith

theorem early_half_jump (h : EarlyInput (phiValue I)) {n : ℕ} (hn : 4 ≤ n) :
    ∃ r : ℝ, (n:ℝ) < r ∧ r ≤ n + 1/2 ∧ IsPhiJump I r := by
  refine phi_jump_between I (by positivity) (by linarith) ?_
  rw [h.integral, early_envelope (by omega)]
  linarith [early_move h hn]

theorem early_fractional_iff (h : EarlyInput (phiValue I)) (ht : s < 5) :
    IsPhiJump I s ∧ s ≠ (⌊s⌋₊:ℝ) ↔ s = 9/2 := by
  constructor
  · intro hs
    have hl : 9/2 ≤ s := (first_fractional h).2 hs
    refine le_antisymm ?_ hl
    by_contra! hlt
    obtain ⟨_, c, hc, he⟩ := hs.1
    have hp := he (9/2) (by norm_num) hlt
    rw [early_last h (phiValue_mono I) hl ht] at hc
    rw [early_last h (phiValue_mono I) le_rfl (by norm_num)] at hp
    exact hc.not_ge hp
  rintro rfl
  exact (first_fractional h).1

theorem early_counterexample (h : EarlyInput (phiValue I)) :
    phiValue I ⌊(9:ℝ)/2⌋₊ = 6 ∧ phiValue I (9/2) = 49/8 ∧
      phiValue I ⌊(9:ℝ)/2⌋₊ < phiValue I (9/2) := by
  have hn : ⌊(9:ℝ)/2⌋₊ = 4 := early_interval (by norm_num) (by norm_num)
  rw [hn, h.integral, early_last h (phiValue_mono I) le_rfl (by norm_num)]
  norm_num [envelope]

end CommonGeneratorThresholds
