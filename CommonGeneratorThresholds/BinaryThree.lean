module

public import CommonGeneratorThresholds.SharpThree
public import CommonGeneratorThresholds.EarlyJump

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {Z : SpectralInput} {i j k : ι}

omit [DecidableEq ι] [Nonempty ι] in
theorem unit_residue {p : Profile (Option ι)} {B : Set ι}
    (h : Triple i j k) (hb : B = {i,j,k}) (hp : p ∈ Z.points (Option ι))
    {x y f : ℝ} (hy : 1 ≤ y) (hx : y ≤ x) (hf : 0 ≤ f) :
    tripleCost (onLeaves p) i j k x y 1 f + starPrice p (mark B) ≤ x+y+f+2 := by
  have h1 : onLeaves p {i,j} ≤ 1 := (Z.bounds hp _).2
  have h2 : onLeaves p {i,k} ≤ 1 := (Z.bounds hp _).2
  have h3 : onLeaves p {i,j,k} ≤ 1 := (Z.bounds hp _).2
  have hc := (unit_spokes h hb hp).1
  unfold tripleCost pairCost at *
  linarith only [hc,mul_le_mul_of_nonneg_left h1 (show 0 ≤ x-1 by linarith),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ y-1 by linarith),mul_le_mul_of_nonneg_left h3 hf]

theorem binary_three_input (Z : SpectralInput) (hd : Triple i j k) (hb : leaves I = {i,j,k})
    (h2 : ∀ u ∈ leaves I, Fintype.card (I u) = 2) :
    EarlyInput (phiValue I) := by
  have hm : mass I = mark (leaves I) := by
    funext u
    by_cases hu : u ∈ leaves I
    · simp [mass,mark,hu,h2 u hu]
    simp [mass_zero hu,mark,hu]
  have hi : i ∈ leaves I := by simp [hb]
  have hj : j ∈ leaves I := by simp [hb]
  have hk : k ∈ leaves I := by simp [hb]
  have H : Lightest I i 1 2 := by
    refine ⟨hi,by simp [hm,mark,hi],?_,?_⟩
    · intro l hl
      simp [hm,mark,hl]
    rw [hm,mark_total hd hb]; norm_num
  have hh : (leaves I).Nontrivial := ⟨i,hi,j,hj,hd.ij⟩
  constructor
  · intro s hs
    rw [phiValue_eq I hs]
    simpa using (phi_envelope Z H hh hs).1
  · intro n
    rw [phiValue_eq I (Nat.cast_nonneg n)]
    simpa using phi_envelope_integer Z H hh n
  · intro f
    have hs : 0 ≤ (f:ℝ)+9/2 := by positivity
    rw [phiValue_eq I hs]
    have ht : Z.psi 2 2 2 = 9/2 := by
      rw [Z.triangle_value _ _ _ (by norm_num) le_rfl le_rfl]
      norm_num
    have hu := grouped_lower Z H hd hj hk 2 2 f hs (by norm_num [ht,add_comm])
    have hv : Z.psi 3 3 2 = 49/8 := by
      rw [Z.triangle_value _ _ _ (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    norm_num [hm,mark,hj,hv] at hu
    linarith only [hu]
  intro s hs
  obtain ⟨x,y,z,f,u,v,t,p,hy,hx,hd',hb',hp,ht,he,hz⟩ := three_maximum Z hd hb hs
  rw [phiValue_eq I hs]
  refine ⟨x,y,z,f,hy,hx,ht,?_,?_,?_⟩
  · intro h0
    have h' := hz h0
    rw [phi_envelope_integer Z H hh] at h'
    simpa using h'
  · intro h1
    rw [he,hm,h1,Nat.cast_one]
    exact unit_residue hd' hb' hp (by exact_mod_cast h1 ▸ hy) (by exact_mod_cast hx)
      (by positivity)
  rintro rfl rfl rfl rfl
  rw [he,hm]
  simp only [tripleCost,Nat.cast_ofNat,Nat.cast_zero,zero_mul,add_zero]
  rw [add_comm]
  exact (unit_spokes hd' hb' hp).2

end CommonGeneratorThresholds
