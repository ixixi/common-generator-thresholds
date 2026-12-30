module

public import CommonGeneratorThresholds.ThreeEvents
public import CommonGeneratorThresholds.ThreeTarget

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Filter Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {m p q x y z f n : ℕ} {s : ℝ}

def codeWidth (D : ℝ) := ⌊2*D⌋₊+1

def shortCode {w D : ℝ} {x : ℕ} (hx : |(x:ℝ)-w| ≤ D) : Fin (codeWidth D) :=
  ⟨⌊(x:ℝ)-w+D⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp hx).2]))⟩

theorem shortCode_inj {w D : ℝ} (hx : |(x:ℝ)-w| ≤ D) (hy : |(y:ℝ)-w| ≤ D)
    (he : shortCode hx = shortCode hy) : x = y := by
  have hl : ⌊(x:ℝ)-w+D⌋₊ = ⌊(y:ℝ)-w+D⌋₊ := congrArg Fin.val he
  have hx' := Nat.floor_le (show 0 ≤ (x:ℝ)-w+D by linarith [(abs_le.mp hx).1])
  have hy' := Nat.floor_le (show 0 ≤ (y:ℝ)-w+D by linarith [(abs_le.mp hy).1])
  have hx'' := Nat.lt_floor_add_one ((x:ℝ)-w+D)
  have hy'' := Nat.lt_floor_add_one ((y:ℝ)-w+D)
  rw [hl] at hx' hx''
  have h1 : (x:ℝ) < y+1 := by linarith
  have h2 : (y:ℝ) < x+1 := by linarith
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h1))
    (Nat.le_of_lt_succ (by exact_mod_cast h2))

abbrev eventBox (C : ℝ) (n : ℕ) :=
  Fin (codeWidth (C*√n)) × Fin (codeWidth (C*n^((3:ℝ)/4))) × Fin (codeWidth (C*√n))

def boxCode {a C : ℝ} (hn : x+y ≤ n) (hl : LocalCandidate a C n x y z) :
    eventBox C n :=
  (shortCode (x:=x+y) (w:=n) (by
      rw [Nat.cast_add,abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hn)),neg_sub]
      exact hl.1),
    shortCode hl.2.1,shortCode (by rw [abs_of_pos hl.2.2.1]; exact hl.2.2.2 :
      |(z:ℝ)-x*y/(x+y:ℝ)| ≤ C*√n))

theorem boxCode_inj {a C : ℝ} {X Y Z : ℕ}
    (hn : x+y ≤ n) (hl : LocalCandidate a C n x y z)
    (hn' : X+Y ≤ n) (hl' : LocalCandidate a C n X Y Z)
    (he : boxCode hn hl = boxCode hn' hl') : x=X ∧ y=Y ∧ z=Z := by
  unfold boxCode at he
  simp only [Prod.mk.injEq] at he
  have hS := shortCode_inj _ _ he.1
  have hX : x = X := by
    have ht := he.2.1
    have hr : (x:ℝ)+y = X+Y := by exact_mod_cast hS
    exact shortCode_inj (by rw [← hr]; exact hl.2.1) hl'.2.1 (by simpa only [shortCode,hr] using ht)
  subst X
  obtain rfl := Nat.add_left_cancel hS
  exact ⟨rfl,rfl,shortCode_inj _ _ he.2.2⟩


theorem width_bound {C r : ℝ} (hc : 0 ≤ C) (hr : 1 ≤ r) :
    (codeWidth (C*r):ℝ) ≤ (2*C+1)*r := by
  have hr' := zero_le_one.trans hr
  unfold codeWidth
  rw [Nat.cast_add_one]
  linarith only [Nat.floor_le (show 0 ≤ 2*(C*r) by positivity),hr]

theorem event_box_count {a C : ℝ} (hc : 0 ≤ C) (hn : 1 ≤ n)
    (h : ∀ s ∈ phiJumps I n, ∃ x y z : ℕ, x+y ≤ n ∧
      LocalCandidate a C n x y z ∧ s = (n:ℝ)+gain x y z) :
    ((phiJumps I n).ncard:ℝ) ≤ (2*C+1)^3 * (n:ℝ)^((7:ℝ)/4) := by
  let T := phiJumps I n
  let _ : Fintype T := (phiJumps_finite I n).fintype
  have hj (s : T) := h s s.property
  choose x y z ht using hj
  let g (s : T) := boxCode (ht s).1 (ht s).2.1
  have hi : Function.Injective g := by
    intro s r he
    obtain ⟨hx,hy,hz⟩ := boxCode_inj _ _ _ _ he
    apply Subtype.ext
    rw [(ht s).2.2,(ht r).2.2,hx,hy,hz]
  have hb := Fintype.card_le_of_injective g hi
  unfold eventBox at hb
  simp only [Fintype.card_prod,Fintype.card_fin] at hb
  have hcard : (phiJumps I n).ncard = Fintype.card T := by
    change T.ncard = _
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  rw [hcard]
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw := width_bound hc (Real.one_le_sqrt.mpr hv)
  have hu := width_bound hc (Real.one_le_rpow hv (show (0:ℝ) ≤ 3/4 by norm_num))
  refine (Nat.cast_le.mpr hb).trans ?_
  push_cast
  refine (mul_le_mul hw (mul_le_mul hu hw (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [show (7:ℝ)/4=3/4+1 by norm_num,Real.rpow_add_one (by positivity : (n:ℝ) ≠ 0)]
  apply le_of_eq
  linear_combination (2*C+1)^3 * (n:ℝ)^((3:ℝ)/4) * Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)

end CommonGeneratorThresholds
