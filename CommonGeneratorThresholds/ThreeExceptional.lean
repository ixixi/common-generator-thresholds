module

public import CommonGeneratorThresholds.ThreeTarget
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open Real Filter MeasureTheory
open scoped Classical

/-- An integral norm which cannot vanish when the product is nonsquare. -/
theorem quadratic_norm_lower {p q : ℕ} (h : ¬IsSquare (p*q)) (d j : ℤ) (hd : 1 ≤ d) :
    1 ≤ |(((p:ℝ)-q)*j-(p+q:ℝ)*d)^2-4*p*q*(d:ℝ)^2| := by
  let b := ((p:ℤ)-q)*j-(p+q:ℤ)*d
  have hn : b^2-4*p*q*d^2 ≠ (0:ℤ) := by
    intro he
    have hb : (b:ℚ)^2 = 4*p*q*(d:ℚ)^2 := by exact_mod_cast sub_eq_zero.mp he
    have hd' : (0:ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    apply h
    refine Rat.isSquare_natCast_iff.mp ⟨(b:ℚ)/(2*d), ?_⟩
    rw [Nat.cast_mul, ← sq, div_pow, hb]
    field_simp
    ring
  have hm : 1 ≤ |(b:ℝ)^2-4*p*q*(d:ℝ)^2| := by exact_mod_cast Int.one_le_abs hn
  simpa only [b, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hm

theorem conjugate_estimate {e x z d : ℝ} (hd : 1 ≤ d) (hz : 0 ≤ z)
    (hb : 1 ≤ |x*e| * |x*e-z*d|) :
    1 ≤ (1+|x| * (|x|+z))*d*|e| := by
  have hd' : 0 < d := by linarith
  rcases le_total 1 |e| with he|he
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hd) he
  have hx : |x*e| ≤ |x| * d := by rw [abs_mul]; gcongr; exact he.trans hd
  calc
    1 ≤ |x*e| * |x*e-z*d| := hb
    _ ≤ (|x| * |e|) * (|x| * d+z*d) := by
      rw [← abs_mul x e]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_sub _ _).trans (add_le_add hx ?_)
      exact (abs_of_nonneg (by positivity : 0 ≤ z*d)).le
    _ ≤ _ := by nlinarith only [show 0 ≤ d*|e| by positivity]

/-- Uniform separation of the rotation, for every integer numerator. -/
theorem rotation_separation {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) (h : ¬IsSquare (p*q))
    {l : ℝ} (hl : l = 1-2*splitRatio p q) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ d j : ℤ, 1 ≤ d → 1 ≤ M*d*|(j:ℝ)+l*d| := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp' : (0:ℝ) < p := by exact_mod_cast hq.trans_le hp
  have hsum : 0 < √p + √q := by positivity
  have hl' : ((p:ℝ)-q)*l = -(p+q:ℝ)+2*√p*√q := by
    rw [hl, splitRatio]
    field_simp
    linear_combination (-2*√q) * sq_sqrt hp'.le + (-2*√p) * sq_sqrt hq'.le
  refine ⟨1+|(p:ℝ)-q| * (|(p:ℝ)-q|+4*√p*√q), le_add_of_nonneg_right (by positivity), ?_⟩
  intro d j hd
  apply conjugate_estimate (by exact_mod_cast hd : 1 ≤ (d:ℝ)) (by positivity)
  rw [← abs_mul, mul_add, ← mul_assoc _ l, hl']
  have hs : (√p*√q)^2 = (p:ℝ)*q := by rw [mul_pow, sq_sqrt hp'.le, sq_sqrt hq'.le]
  convert quadratic_norm_lower h d j hd using 3
  linear_combination -4 * (d:ℝ)^2 * hs

theorem rotation_irrational {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) (h : ¬IsSquare (p*q))
    {l : ℝ} (hl : l = 1-2*splitRatio p q) : Irrational l := by
  obtain ⟨M, _, hm⟩ := rotation_separation hq hp h hl
  rintro ⟨t, ht⟩
  have hd := t.den_pos
  have hd' : (0:ℝ) < t.den := by exact_mod_cast hd
  have hh := hm t.den (-t.num) (by exact_mod_cast hd)
  rw [← ht, Rat.cast_def, Int.cast_natCast, Int.cast_neg, div_mul_cancel₀ _ hd'.ne'] at hh
  norm_num at hh

def rotationBand (l V D : ℝ) : Finset ℤ :=
  (Finset.Icc 1 ⌊D⌋).filter fun d => ∃ j : ℤ, |(j:ℝ)+l*d| * V ≤ 2

theorem mem_rotationBand {l V D : ℝ} {d : ℤ} :
    d ∈ rotationBand l V D ↔ 1 ≤ d ∧ (d:ℝ) ≤ D ∧ ∃ j : ℤ, |(j:ℝ)+l*d| * V ≤ 2 := by
  simp [rotationBand, Int.le_floor, and_assoc]

theorem rotation_unique {l V : ℝ} (hv : 4 < V) {d j j' : ℤ}
    (hj : |(j:ℝ)+l*d| * V ≤ 2) (hj' : |(j':ℝ)+l*d| * V ≤ 2) :
    j = j' := by
  by_contra h
  have hn : (1:ℝ) ≤ |(j:ℝ)-j'| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  have hs : |(j:ℝ)-j'| ≤ |(j:ℝ)+l*d| + |(j':ℝ)+l*d| := by
    simpa using abs_sub ((j:ℝ)+l*d) ((j':ℝ)+l*d)
  linarith only [hv, hj, hj', mul_le_mul_of_nonneg_right (hn.trans hs) (by linarith : 0 ≤ V)]

/-- The admissible denominators, with zero adjoined, are separated on the line. -/
theorem rotation_gap {l M V : ℝ} (hM : 1 ≤ M) (hv : 0 < V)
    (hm : ∀ d j : ℤ, 1 ≤ d → 1 ≤ M*d*|(j:ℝ)+l*d|)
    {d e j k : ℤ} (h : e < d) (hj : |(j:ℝ)+l*d| * V ≤ 2) (hk : |(k:ℝ)+l*e| * V ≤ 2) :
    1 ≤ 4*M/V * ((d:ℝ)-e) := by
  have hf : |((j:ℝ)-k)+l*((d:ℝ)-e)| * V ≤ 4 := by
    rw [show (j:ℝ)-k+l*((d:ℝ)-e) = ((j:ℝ)+l*d)-((k:ℝ)+l*e) by ring]
    linarith only [mul_le_mul_of_nonneg_right (abs_sub ((j:ℝ)+l*d) ((k:ℝ)+l*e)) hv.le, hj, hk]
  have hp := hm (d-e) (j-k) (by omega)
  push_cast at hp
  have hde : (0:ℝ) ≤ d-e := sub_nonneg.mpr (by exact_mod_cast h.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_right hp hv.le,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ M*((d:ℝ)-e) by exact mul_nonneg (by linarith) hde)]

/-- Mapping each admissible denominator to its scaled integer part simultaneously
controls the count and the harmonic sum, including a possibly empty band. -/
theorem rotation_band_sums {l M V D T : ℝ} (hM : 1 ≤ M) (hv : 0 < V)
    (hm : ∀ d j : ℤ, 1 ≤ d → 1 ≤ M*d*|(j:ℝ)+l*d|)
    (hD : 0 ≤ D) (hT : 1 ≤ T) (ht : 4*M/V*D ≤ T) :
    ((rotationBand l V D).card:ℝ) ≤ 4*M/V*D ∧
    ∑ d ∈ rotationBand l V D, (d:ℝ)⁻¹ ≤ 4*M/V * (1 + log T) := by
  let δ := 4*M/V
  have hδ : 0 < δ := div_pos (by linarith) hv
  let s := rotationBand l V D
  let f (d : ℤ) := ⌊δ*d⌋₊
  have h1 (d : ℤ) (hd : d ∈ s) : 1 ≤ f d := by
    obtain ⟨hd, _, j, hj⟩ := mem_rotationBand.mp hd
    apply Nat.floor_pos.mpr
    simpa using rotation_gap hM hv hm (k := 0) (e := 0) (by omega : 0 < d) hj
      (by norm_num)
  have hi (d e : ℤ) (hd : d ∈ s) (he : e ∈ s) (hlt : e < d) : f e < f d := by
    obtain ⟨he', _, k, hk⟩ := mem_rotationBand.mp he
    obtain ⟨_, _, j, hj⟩ := mem_rotationBand.mp hd
    have hg : 1 ≤ δ*((d:ℝ)-e) := rotation_gap hM hv hm hlt hj hk
    have he'' : (0:ℝ) ≤ e := by exact_mod_cast (show 0 ≤ e by omega)
    have hle : (f e : ℝ)+1 ≤ δ*d := by
      linarith only [hg, Nat.floor_le (mul_nonneg hδ.le he'')]
    exact Nat.le_floor (by simpa only [Nat.cast_add_one] using hle : (↑(f e+1):ℝ) ≤ δ*d)
  have hinj : Set.InjOn f (s: Set ℤ) := by
    intro d hd e he heq
    rcases lt_trichotomy e d with h | h | h
    · exact (hi d e hd he h).ne heq.symm |>.elim
    · exact h.symm
    · exact (hi e d he hd h).ne heq |>.elim
  have hsub : s.image f ⊆ Finset.Icc 1 ⌊δ*D⌋₊ := by
    intro i hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr ⟨h1 d hd,
      Nat.floor_mono (mul_le_mul_of_nonneg_left (mem_rotationBand.mp hd).2.1 hδ.le)⟩
  constructor
  · have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (mul_nonneg hδ.le hD))
  have hs : s.image f ⊆ Finset.Icc 1 ⌊T⌋₊ := by
    exact hsub.trans (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono ht))
  have hn : ∑ i ∈ Finset.Icc 1 ⌊T⌋₊, (i:ℝ)⁻¹ ≤ 1 + log T := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_floor_le_one_add_log T hT
  calc
    ∑ d ∈ s, (d:ℝ)⁻¹ ≤ ∑ d ∈ s, δ * (f d:ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' : (0:ℝ) < d := by
        exact_mod_cast lt_of_lt_of_le (by decide : (0:ℤ) < 1) (mem_rotationBand.mp hd).1
      have hf : (0:ℝ) < f d := by exact_mod_cast (h1 d hd)
      have he : (f d:ℝ) ≤ δ*d := Nat.floor_le (by positivity)
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hd' hf, one_mul]
      exact he
    _ = δ * ∑ i ∈ s.image f, (i:ℝ)⁻¹ := by rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ δ * (1 + log T) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans hn

/-- One denominator excludes a union of short intervals. -/
def affineBad (b A U : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0:ℝ) 1 | ∃ k : ℤ, |(k:ℝ)+b+A*t| * U ≤ 2}

theorem affine_bad_volume {A U : ℝ} (ha : 0 < A) (hu : 2 < U) (b : ℝ) :
    volume.real (affineBad b A U) ≤ 4/U + 12/(U*A) := by
  have hu' : 0 < U := by linarith
  let s := Finset.Icc ⌈-1-b-A⌉ ⌊1-b⌋
  let I (k : ℤ) := Set.Icc ((-2/U-k-b)/A) ((2/U-k-b)/A)
  have hsub : affineBad b A U ⊆ ⋃ k ∈ s, I k := by
    rintro t ⟨⟨ht0, ht1⟩, k, hk⟩
    have hm := abs_le.mp ((le_div_iff₀ hu').mpr hk)
    have hx : 2/U ≤ 1 := (div_le_iff₀ hu').mpr (by linarith)
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩,
      (div_le_iff₀ ha).mpr ?_, (le_div_iff₀ ha).mpr ?_⟩
    · nlinarith only [hm.1, hx, mul_le_mul_of_nonneg_left ht1 ha.le]
    · nlinarith only [hm.2, hx, mul_nonneg ha.le ht0]
    · rw [neg_div]; linarith only [hm.1]
    · linarith only [hm.2]
  have hc : (s.card:ℝ) ≤ A + 3 := by
    dsimp only [s]
    rw [Int.card_Icc]
    by_cases h : 0 ≤ ⌊1-b⌋+1-⌈-1-b-A⌉
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
      push_cast
      linarith only [Int.floor_le (1-b), Int.le_ceil (-1-b-A)]
    · rw [Int.toNat_eq_zero.mpr (le_of_not_ge h), Nat.cast_zero]
      linarith
  have hi (k : ℤ) : volume.real (I k) ≤ 4/(U*A) := by
    dsimp only [I]
    rw [volume_real_Icc]
    exact max_le (le_of_eq (by ring)) (by positivity)
  have hf : volume (⋃ k ∈ s, I k) ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_biUnion_finset_le s I).trans_lt (ENNReal.sum_lt_top.mpr
      fun k _ => by dsimp [I]; rw [volume_Icc]; exact ENNReal.ofReal_lt_top)
  calc
    volume.real (affineBad b A U) ≤ volume.real (⋃ k ∈ s, I k) := measureReal_mono hsub hf
    _ ≤ ∑ k ∈ s, volume.real (I k) := measureReal_biUnion_finset_le s I
    _ ≤ ∑ _k ∈ s, 4/(U*A) := Finset.sum_le_sum fun k _ => hi k
    _ = (s.card:ℝ)*(4/(U*A)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A+3)*(4/(U*A)) := by gcongr
    _ = _ := by field_simp; ring

/-- The pointwise obstruction for one positive denominator. -/
def dualBad (a l r U V W : ℝ) (d : ℤ) : Set ℝ :=
  {t ∈ Set.Icc (0:ℝ) 1 | ∃ j k : ℤ, |(j:ℝ)+l*d| * V ≤ 2 ∧
    |(k:ℝ)+a*j+(r+r*t/W)*d| * U ≤ 2}

theorem dual_bad_volume {l r U V W D : ℝ} (a : ℝ)
    (hr : 0 < r) (hu : 2 < U) (hv : 4 < V) (hw : 0 < W)
    (d : ℤ) (hd : d ∈ rotationBand l V D) :
    volume.real (dualBad a l r U V W d) ≤ 4/U + 12*W/(U*r)*(d:ℝ)⁻¹ := by
  obtain ⟨hd, _, j, hj⟩ := mem_rotationBand.mp hd
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hu' : 0 < U := by linarith
  have hsub : dualBad a l r U V W d ⊆ affineBad (a*j+r*d) (r*d/W) U := by
    rintro t ⟨ht, i, k, hi, hk⟩
    obtain rfl := rotation_unique hv hi hj
    refine ⟨ht, k, ?_⟩
    convert hk using 3
    ring
  have hf : volume (affineBad (a*j+r*d) (r*d/W) U) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ ht => ht.1 : affineBad (a*j+r*d) (r*d/W) U ⊆ Set.Icc 0 1)
      (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine (measureReal_mono hsub hf).trans ?_
  refine (affine_bad_volume (by positivity : 0 < r*d/W) hu _).trans ?_
  exact le_of_eq (by field_simp)

theorem dual_bad_total {l r U V W M D T : ℝ} (a : ℝ)
    (hr : 0 < r) (hu : 2 < U) (hv : 4 < V) (hw : 0 < W)
    (hM : 1 ≤ M) (hm : ∀ d j : ℤ, 1 ≤ d → 1 ≤ M*d*|(j:ℝ)+l*d|)
    (hD : 0 ≤ D) (hT : 1 ≤ T) (ht : 4*M/V*D ≤ T) :
    volume.real (⋃ d ∈ rotationBand l V D, dualBad a l r U V W d) ≤
      4/U*(4*M/V*D) + 12*W/(U*r)*(4*M/V*(1+log T)) := by
  have hu' : 0 < U := by linarith
  let s := rotationBand l V D
  obtain ⟨hc, hs⟩ := rotation_band_sums hM (by linarith : 0 < V) hm hD hT ht
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    ∑ d ∈ s, volume.real (dualBad a l r U V W d)
        ≤ ∑ d ∈ s, (4/U + 12*W/(U*r)*(d:ℝ)⁻¹) :=
      Finset.sum_le_sum (dual_bad_volume a hr hu hv hw)
    _ = 4/U*(s.card:ℝ) + 12*W/(U*r)*(∑ d ∈ s, (d:ℝ)⁻¹) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm _ (4/U)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hs (by positivity))

/-- A uniform exceptional length bound at the scales used for nonsquare products. -/
theorem exceptional_volume {l r M C n : ℝ} (a : ℝ) (hr : 0 < r)
    (hM : 1 ≤ M) (hm : ∀ d j : ℤ, 1 ≤ d → 1 ≤ M*d*|(j:ℝ)+l*d|) (hc : 8*M ≤ C)
    (hn : 1 ≤ n) (hu : 2 < n^((2:ℝ)/5)) (hv : 4 < n^((1:ℝ)/5)) :
    volume.real (⋃ d ∈ rotationBand l (n^((1:ℝ)/5)) (2*n^((3:ℝ)/5)/C),
      dualBad a l r (n^((2:ℝ)/5)) (n^((1:ℝ)/5)) (√n) d) ≤
      32*M/C + (48*M/r)*((1+log n)/n^((1:ℝ)/10)) := by
  have hn' : 0 < n := by linarith
  have hc' : 0 < C := by linarith
  have h1 : n^((3:ℝ)/5) = n^((2:ℝ)/5) * n^((1:ℝ)/5) := by
    rw [← rpow_add hn']; norm_num
  have h2 : n^((2:ℝ)/5) * n^((1:ℝ)/5) = √n * n^((1:ℝ)/10) := by
    rw [sqrt_eq_rpow, ← rpow_add hn', ← rpow_add hn']; norm_num
  have ht : 4*M/n^((1:ℝ)/5)*(2*n^((3:ℝ)/5)/C) ≤ n := by
    have hle : n^((2:ℝ)/5) ≤ n := rpow_le_self_of_one_le hn (by norm_num)
    rw [h1]
    field_simp
    linarith only [mul_le_mul hc hle (by positivity) hc'.le]
  refine (dual_bad_total a hr hu hv (by positivity) hM hm (by positivity) hn ht).trans ?_
  apply le_of_eq
  congr 1
  · rw [h1]; field_simp; ring
  · field_simp
    linear_combination -48 * (1 + log n) * h2

theorem exceptional_remainder (M r : ℝ) :
    Tendsto (fun n : ℕ => (48*M/r)*((1+log n)/(n:ℝ)^((1:ℝ)/10))) atTop (nhds 0) := by
  have hp : (0:ℝ) < 1/10 := by norm_num
  have hv := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp)
  have hl := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
  have hh := ((hv.add hl).const_mul (48*M/r)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, add_div, one_div, add_zero, mul_zero] using hh

theorem dual_bad_measurable (a l r U V W : ℝ) (d : ℤ) :
    MeasurableSet (dualBad a l r U V W d) := by
  have he : dualBad a l r U V W d = Set.Icc (0:ℝ) 1 ∩
      ⋃ j : ℤ, ⋃ k : ℤ, ⋃ _h : |(j:ℝ)+l*d| * V ≤ 2,
        {t : ℝ | |(k:ℝ)+a*j+(r+r*t/W)*d| * U ≤ 2} := by
    ext t
    simp [dualBad]
  rw [he]
  refine measurableSet_Icc.inter (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => ?_)
  apply measurableSet_le _ measurable_const
  fun_prop

/-- Choosing the constant before the length, at least half of the prescribed
interval remains for all sufficiently large indices. -/
theorem exceptional_frequency_measurable {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) (h : ¬IsSquare (p*q))
    {a l r : ℝ} (ha : a = splitRatio p q) (hl : l = 1-2*a) (hr : r = a*(1-a))
    (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v < 1) (K : ℝ) :
    ∃ C : ℝ, K ≤ C ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.Icc u v ∧ (v-u)/2 ≤ volume.real B ∧
        ∀ t ∈ B, ∀ d j k : ℤ, 1 ≤ d → (d:ℝ)*(C*(n:ℝ)^(-(3:ℝ)/5)) ≤ 2 →
          |(j:ℝ) + l*d| * (n:ℝ)^((1:ℝ)/5) ≤ 2 →
          2 < |(k:ℝ)+a*j+(r+r*t/√n)*d| * (n:ℝ)^((2:ℝ)/5) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp' : (0:ℝ) < p := by exact_mod_cast hq.trans_le hp
  have hr' : 0 < r := by
    rw [hr, ha, splitRatio]
    refine mul_pos (by positivity) (sub_pos.mpr ?_)
    exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
  obtain ⟨M, hM, hm⟩ := rotation_separation hq hp h (hl.trans (by rw [ha]))
  let C := max K (max (8*M) (128*M/(v-u)))
  have hC : 8*M ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC' : 0 < C := by linarith
  have hC'' : 32*M/C ≤ (v-u)/4 := by
    have hh : 128*M/(v-u) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    exact (div_le_iff₀ hC').mpr (by linarith only [(div_le_iff₀ (sub_pos.mpr huv)).mp hh])
  refine ⟨C, le_max_left _ _, hC', ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).comp ht).eventually (eventually_gt_atTop 2),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp ht).eventually (eventually_gt_atTop 4),
    (exceptional_remainder M r).eventually (gt_mem_nhds (show (0:ℝ) < (v-u)/4 by linarith))]
    with n hn hU hV he
  let s := rotationBand l ((n:ℝ)^((1:ℝ)/5)) (2*(n:ℝ)^((3:ℝ)/5)/C)
  let f := dualBad a l r ((n:ℝ)^((2:ℝ)/5)) ((n:ℝ)^((1:ℝ)/5)) (√n)
  let X := ⋃ d ∈ s, f d
  have hx : volume.real X ≤ (v-u)/2 := calc
    _ ≤ _ := exceptional_volume a hr' hM hm hC hn hU hV
    _ ≤ _ := by linarith only [hC'', he]
  have hsub : X ⊆ Set.Icc 0 1 := by
    intro t ht
    obtain ⟨d, _, hdt⟩ := Set.mem_iUnion₂.mp ht
    exact hdt.1
  have hf : volume X ≠ ⊤ := measure_ne_top_of_subset hsub
    (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hmX : MeasurableSet X := MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
    dual_bad_measurable _ _ _ _ _ _ d
  refine ⟨Set.Icc u v \ X, measurableSet_Icc.diff hmX, Set.sdiff_subset, ?_, ?_⟩
  · refine le_trans ?_ (le_measureReal_sdiff hf)
    rw [volume_real_Icc, max_eq_left (sub_nonneg.mpr huv.le)]
    linarith only [hx]
  rintro t ⟨⟨ht0,ht1⟩, hnot⟩ d j k hd hd' hj
  by_contra! hk
  apply hnot
  have hd'' : (d:ℝ) ≤ 2*(n:ℝ)^((3:ℝ)/5)/C := by
    have hn' : (0:ℝ) < n := by linarith
    rw [neg_div, rpow_neg hn'.le, ← div_eq_mul_inv, ← mul_div_assoc] at hd'
    exact (le_div_iff₀ hC').mpr ((div_le_iff₀ (by positivity)).mp hd')
  have hd₀ : d ∈ s := mem_rotationBand.mpr ⟨hd, hd'', j, hj⟩
  exact Set.mem_iUnion₂.mpr ⟨d, hd₀, ⟨hu.le.trans ht0, ht1.trans hv.le⟩, j, k, hj, hk⟩

theorem exceptional_frequency {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) (h : ¬IsSquare (p*q))
    {a l r : ℝ} (ha : a = splitRatio p q) (hl : l = 1-2*a) (hr : r = a*(1-a))
    (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v < 1) (K : ℝ) :
    ∃ C c : ℝ, K ≤ C ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ B : Set ℝ, B ⊆ Set.Icc u v ∧ c ≤ volume.real B ∧
        ∀ t ∈ B, ∀ d j k : ℤ, 1 ≤ d → (d:ℝ)*(C*(n:ℝ)^(-(3:ℝ)/5)) ≤ 2 →
          |(j:ℝ) + l*d| * (n:ℝ)^((1:ℝ)/5) ≤ 2 →
          2 < |(k:ℝ)+a*j+(r+r*t/√n)*d| * (n:ℝ)^((2:ℝ)/5) := by
  obtain ⟨C, hK, hC, hh⟩ :=
    exceptional_frequency_measurable hq hp h ha hl hr u v hu huv hv K
  refine ⟨C, (v-u)/2, hK, hC, by linarith, ?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨B, _, hb⟩ := hn
  exact ⟨B, hb⟩

end CommonGeneratorThresholds
