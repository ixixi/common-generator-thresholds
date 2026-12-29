module

public import CommonGeneratorThresholds.JumpBudget
public import CommonGeneratorThresholds.JumpCount

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter

/-- Pointwise estimates on a closed unit interval. -/
def JumpBounds (F : ℝ → ℝ) (m R : ℕ) : Prop :=
  ∀ n : ℕ, max 10 (2*m) ≤ n → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    (n:ℝ) + R + (max (√θ - ((R:ℝ)+3)/√n) 0)^2 ≤ F (n+θ) ∧
    F (n+θ) ≤ (n:ℝ) + R + θ

/-- The sharper upper estimate excludes the next integer. -/
def SharpJumpBounds (F : ℝ → ℝ) (m R : ℕ) : Prop :=
  ∀ n : ℕ, max 10 (3*m) ≤ n → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
    F (n+θ) ≤ (n:ℝ) + R + (max (√θ - 1/(4*√n)) 0)^2

variable {F : ℝ → ℝ} {m R : ℕ}

theorem jump_deficit (h : JumpBounds F m R) {n : ℕ} (hn : max 10 (2*m) ≤ n)
    {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ (n:ℝ)+R+θ-F (n+θ) ∧ (n:ℝ)+R+θ-F (n+θ) ≤ 2*((R:ℝ)+3)/√n := by
  obtain ⟨hl, hu⟩ := h n hn θ hθ h1
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  let d := ((R:ℝ)+3)/√n
  have hd : 0 ≤ d := by unfold d; positivity
  change (n:ℝ)+R+(max (√θ-d) 0)^2 ≤ _ at hl
  rw [mul_div_assoc]
  change _ ≤ 2*d
  have hs := sq_sqrt hθ
  have ht := sqrt_le_one.mpr h1
  rcases le_total (√θ) d with he | he
  · rw [max_eq_right (sub_nonpos.mpr he)] at hl
    nlinarith [sqrt_nonneg θ]
  rw [max_eq_left (sub_nonneg.mpr he)] at hl
  nlinarith [mul_le_mul_of_nonneg_right ht hd, sq_nonneg d]

theorem jump_asymptotic (h : JumpBounds F m R) :
    ∀ᶠ s : ℝ in atTop, 0 ≤ s+R-F s ∧ s+R-F s ≤ 3*((R:ℝ)+3)/√s := by
  filter_upwards [eventually_ge_atTop (↑(max 10 (2*m)) : ℝ)] with s hs
  let n := ⌊s⌋₊
  have hn : max 10 (2*m) ≤ n := Nat.le_floor hs
  have hpos : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsl : (n:ℝ) ≤ s := Nat.floor_le ((Nat.cast_nonneg _).trans hs)
  have hsu : s < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hs' : 0 < s := by linarith
  have hsd : 2*√s ≤ 3*√n := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    nlinarith [sq_sqrt hs'.le, sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have herr : 2*((R:ℝ)+3)/√n ≤ 3*((R:ℝ)+3)/√s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hsd (by positivity : 0 ≤ (R:ℝ)+3)]
  obtain ⟨hl, hu⟩ := jump_deficit h hn (sub_nonneg.mpr hsl) (by linarith)
  rw [add_sub_cancel] at hl hu
  constructor <;> linarith

theorem penalty_square {n : ℝ} (hn : 0 ≤ n) :
    (1/(4*√n))^2 = 1/(16*n) := by
  rw [div_pow, one_pow, mul_pow, sq_sqrt hn]
  norm_num

theorem sharp_deficit (h : JumpBounds F m R) (h' : SharpJumpBounds F m R)
    {θ : ℝ} (hθ : 0 < θ) (h1 : θ < 1) :
    ∀ᶠ n : ℕ in atTop, √θ/(4*√n) ≤ √θ/(2*√n)-1/(16*(n:ℝ)) ∧
      √θ/(2*√n)-1/(16*(n:ℝ)) ≤ (n:ℝ)+R+θ-F (n+θ) ∧
      (n:ℝ)+R+θ-F (n+θ) ≤ 2*((R:ℝ)+3)/√n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1/(16*θ))
  filter_upwards [eventually_ge_atTop (max 10 (3*m)), eventually_ge_atTop N] with n hn hn'
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnθ : 1/(16*θ) ≤ n := hN.le.trans (by exact_mod_cast hn')
  have he : 1/(4*√n) ≤ √θ := by
    apply le_sqrt_of_sq_le
    rw [penalty_square hn0.le, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hnθ
    linarith
  have hu := h' n hn θ hθ.le h1
  rw [max_eq_left (sub_nonneg.mpr he)] at hu
  refine ⟨?_, ?_, (jump_deficit h (by omega : max 10 (2*m) ≤ n) hθ.le h1.le).2⟩
  · have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ 1/(4*√n) by positivity)
    rw [← sq, penalty_square hn0.le] at hh
    rw [show √θ/(2*√n) = 2*(√θ*(1/(4*√n))) by ring,
        show √θ/(4*√n) = √θ*(1/(4*√n)) by ring]
    linarith only [hh]
  rw [show √θ/(2*√n) = 2*(√θ*(1/(4*√n))) by ring]
  linarith only [hu, sq_sqrt hθ.le, penalty_square hn0.le]

theorem plateau_window (h : JumpBounds F m R) (h' : SharpJumpBounds F m R)
    {n : ℕ} (hn : max 10 (3*m) ≤ n) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1/(16*(n:ℝ)) → F (n+θ) = (n:ℝ)+R) ∧
    (∀ θ : ℝ, ((R:ℝ)+3)^2/n < θ → θ ≤ 1 → (n:ℝ)+R < F (n+θ)) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (10:ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
  have hn' : max 10 (2*m) ≤ n := by omega
  constructor
  · intro θ hl hu
    have h1 : θ < 1 := hu.trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith)
    have he : √θ ≤ 1/(4*√n) :=
      sqrt_le_iff.mpr ⟨by positivity, by rwa [penalty_square hn0.le]⟩
    have hup := h' n hn θ hl h1
    rw [max_eq_right (sub_nonpos.mpr he), zero_pow (by decide : 2 ≠ 0), add_zero] at hup
    exact le_antisymm hup ((le_add_of_nonneg_right (sq_nonneg _)).trans (h n hn' θ hl h1.le).1)
  intro θ hl hu
  have hθ : 0 < θ := lt_of_le_of_lt (by positivity) hl
  have he : ((R:ℝ)+3)/√n < √θ := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow,
      sq_sqrt hn0.le, sq_sqrt hθ.le]
    exact hl
  have hL := (h n hn' θ hθ.le hu).1
  rw [max_eq_left (sub_nonneg.mpr he.le)] at hL
  exact (lt_add_of_pos_right _ (sq_pos_of_pos (sub_pos.mpr he))).trans_le hL

/-- Supremum over all closed intervals on which the initial value persists. -/
def plateauLength (F : ℝ → ℝ) (n : ℕ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ ∀ u : ℝ, 0 ≤ u → u ≤ t → F (n+u) = F n}

theorem initial_plateau (h : JumpBounds F m R) (h' : SharpJumpBounds F m R) :
    ∀ᶠ n : ℕ in atTop, 1/(16*(n:ℝ)) ≤ plateauLength F n ∧
      plateauLength F n ≤ ((R:ℝ)+3)^2/n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((R:ℝ)+3)^2)
  filter_upwards [eventually_ge_atTop (max 10 (3*m)), eventually_ge_atTop N] with n hn hn'
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hl, hu⟩ := plateau_window h h' hn
  have he : F n = (n:ℝ)+R := by simpa using hl 0 le_rfl (by positivity)
  let S := {t : ℝ | 0 ≤ t ∧ ∀ u : ℝ, 0 ≤ u → u ≤ t → F (n+u) = F n}
  have hm : 1/(16*(n:ℝ)) ∈ S :=
    ⟨by positivity, fun u h0 h1 => (hl u h0 h1).trans he.symm⟩
  have hb : ∀ t ∈ S, t ≤ ((R:ℝ)+3)^2/n := by
    intro t ht
    by_contra! ht'
    have hc : ((R:ℝ)+3)^2/n < 1 := by
      rw [div_lt_iff₀ hn0, one_mul]
      exact hN.trans_le (by exact_mod_cast hn')
    have hs := hu (min t 1) (lt_min ht' hc) (min_le_right _ _)
    rw [ht.2 _ (le_min ht.1 zero_le_one) (min_le_left _ _), he] at hs
    exact lt_irrefl _ hs
  exact ⟨le_csSup ⟨_, hb⟩ hm, csSup_le ⟨_, hm⟩ hb⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

theorem many_jumps (h : JumpBounds (phiValue I) m R) {n : ℕ} (hn : max 10 (2*m) ≤ n) :
    ⌈√n/(2*((R:ℝ)+3))⌉₊ - 1 ≤ (phiJumps I n).ncard := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < 2*((R:ℝ)+3)/√n := by positivity
  rw [show √n/(2*((R:ℝ)+3)) = 1/(2*((R:ℝ)+3)/√n) by rw [one_div, inv_div]]
  apply phi_jump_count I (R := R) hd
  intro θ hθ h1
  obtain ⟨hl, hu⟩ := jump_deficit h hn hθ h1
  constructor <;> linarith

theorem many_jumps_growth (h : JumpBounds (phiValue I) m R) :
    ∀ᶠ n : ℕ in atTop, √n/(4*((R:ℝ)+3)) ≤ ((phiJumps I n).ncard:ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((4*((R:ℝ)+3))^2)
  filter_upwards [eventually_ge_atTop (max 10 (2*m)), eventually_ge_atTop N] with n hn hn'
  have h1 : 1 ≤ √n/(4*((R:ℝ)+3)) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_sqrt_of_sq_le (hN.le.trans (by exact_mod_cast hn'))
  have hb : ⌈√n/(2*((R:ℝ)+3))⌉₊ ≤ (phiJumps I n).ncard+1 := by
    have := many_jumps h hn
    omega
  have he := Nat.ceil_le.mp hb
  rw [Nat.cast_add_one, show √n/(2*((R:ℝ)+3)) = 2*(√n/(4*((R:ℝ)+3))) by field_simp; ring] at he
  linarith

end CommonGeneratorThresholds
