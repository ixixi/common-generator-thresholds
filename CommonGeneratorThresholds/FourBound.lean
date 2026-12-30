module

public import CommonGeneratorThresholds.FourCuts

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds

variable {ι : Type} [Fintype ι] {Z : SpectralInput} {p : Profile (Option ι)} {i j k : ι}
  {a b c x y z L : ℝ}

/-- The star weights are a,b,c and the other edges are ij,ik,jk in this order. -/
def fourPrice (p : Profile (Option ι)) (i j k : ι) (a b c x y z : ℝ) :=
  a*p {none,some i}+b*p {none,some j}+c*p {none,some k}+
    x*p {some i,some j}+y*p {some i,some k}+z*p {some j,some k}

omit [Fintype ι] in
theorem four_swap_first (p : Profile (Option ι)) (i j k : ι) (a b c x y z : ℝ) :
    fourPrice p i j k a b c x y z = fourPrice p j i k b a c x z y := by
  rw [fourPrice,fourPrice,Set.pair_comm (some i) (some j)]; ring

omit [Fintype ι] in
theorem four_swap_last (p : Profile (Option ι)) (i j k : ι) (a b c x y z : ℝ) :
    fourPrice p i j k a b c x y z = fourPrice p i k j a c b y x z := by
  rw [fourPrice,fourPrice,Set.pair_comm (some j) (some k)]; ring

theorem four_bound_top (hd : Triple i j k) (hp : p ∈ Z.points (Option ι))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : Z.psi (x+b) (y+c) z ≤ L) (h₂ : Z.psi (x+a) (z+c) y ≤ L)
    (h₃ : Z.psi (y+a) (z+b) x ≤ L) (h₄ : Z.psi (a+b) c (y+z) ≤ L)
    (h₅ : Z.psi (a+c) b (x+z) ≤ L) (h₆ : Z.psi (b+c) a (x+y) ≤ L)
    (hm : p {none,some j}+p {some i,some k} ≤ p {none,some i}+p {some j,some k})
    (hn : p {none,some k}+p {some i,some j} ≤ p {none,some i}+p {some j,some k}) :
    fourPrice p i j k a b c x y z ≤ L := by
  by_cases hL : 0 < L
  · obtain ⟨A,B,C,D,ht,hA,hB,hC,hD,hu,hv,hw,hr,hs,hq⟩ :=
      four_capacities hL ha hb hc hx hy hz h₁ h₂ h₃ h₄ h₅ h₆
    have hcp := four_copositive hp none (some i) (some j) (some k) hA hB hC hD ht
    have h₇ := pair_triangle hp (show Triple none (some j) (some k) from
      ⟨by simp,by simp,by simp [hd.jk]⟩)
    have h₈ := pair_triangle hp (show Triple (some i) (some j) (some k) from
      ⟨by simp [hd.ij],by simp [hd.ik],by simp [hd.jk]⟩)
    have h₉ := pair_triangle hp (show Triple (some j) none (some i) from
      ⟨by simp,by simp [hd.ij.symm],by simp⟩)
    have h₁₀ := pair_triangle hp (show Triple (some k) none (some i) from
      ⟨by simp,by simp [hd.ik.symm],by simp⟩)
    rw [Set.pair_comm (some j) none,Set.pair_comm (some j) (some i)] at h₉
    rw [Set.pair_comm (some k) none,Set.pair_comm (some k) (some i)] at h₁₀
    have hdual := four_cut_dual (a := a-4*L*A*B) (b := b-4*L*A*C) (c := c-4*L*A*D)
      (x := x-4*L*B*C) (y := y-4*L*B*D) (z := z-4*L*C*D) h₇ h₈ h₉ h₁₀ hm hn
      (by linarith only [hu]) (by linarith only [hv]) (by linarith only [hw])
      (by linarith only [hr]) (by linarith only [hs]) (by linarith only [hq])
    unfold fourPrice
    linarith only [hdual,mul_le_mul_of_nonneg_left hcp hL.le]
  have h := (triangle_degrees Z (add_nonneg hx hb) (add_nonneg hy hc) hz).1.trans h₁
  have h' := (triangle_degrees Z (add_nonneg hx ha) (add_nonneg hz hc) hy).1.trans h₂
  rw [fourPrice,show a=0 by linarith,show b=0 by linarith,show c=0 by linarith,
    show x=0 by linarith,show y=0 by linarith,show z=0 by linarith,show L=0 by linarith]
  simp

theorem four_bound_two (hd : Triple i j k) (hp : p ∈ Z.points (Option ι))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : Z.psi (x+b) (y+c) z ≤ L) (h₂ : Z.psi (x+a) (z+c) y ≤ L)
    (h₃ : Z.psi (y+a) (z+b) x ≤ L) (h₄ : Z.psi (a+b) c (y+z) ≤ L)
    (h₅ : Z.psi (a+c) b (x+z) ≤ L) (h₆ : Z.psi (b+c) a (x+y) ≤ L)
    (hm : p {none,some k}+p {some i,some j} ≤ p {none,some j}+p {some i,some k}) :
    fourPrice p i j k a b c x y z ≤ L := by
  rcases le_total (p {none,some j}+p {some i,some k})
      (p {none,some i}+p {some j,some k}) with hn|hn
  · exact four_bound_top hd hp ha hb hc hx hy hz h₁ h₂ h₃ h₄ h₅ h₆ hn (hm.trans hn)
  rw [four_swap_first]
  rw [triangle_flip Z (add_nonneg hy ha) (add_nonneg hz hb) hx] at h₃
  rw [add_comm a b,add_comm y z] at h₄
  rw [Set.pair_comm (some i) (some j)] at hm
  exact four_bound_top ⟨hd.ij.symm,hd.jk,hd.ik⟩ hp hb ha hc hx hz hy
    h₂ h₁ h₃ h₄ h₆ h₅ hn hm

/-- An upper bound for the six triangle groupings is valid at every profile. -/
theorem four_bound (hd : Triple i j k) (hp : p ∈ Z.points (Option ι))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : Z.psi (x+b) (y+c) z ≤ L) (h₂ : Z.psi (x+a) (z+c) y ≤ L)
    (h₃ : Z.psi (y+a) (z+b) x ≤ L) (h₄ : Z.psi (a+b) c (y+z) ≤ L)
    (h₅ : Z.psi (a+c) b (x+z) ≤ L) (h₆ : Z.psi (b+c) a (x+y) ≤ L) :
    fourPrice p i j k a b c x y z ≤ L := by
  rcases le_total (p {none,some k}+p {some i,some j})
      (p {none,some j}+p {some i,some k}) with hm|hm
  · exact four_bound_two hd hp ha hb hc hx hy hz h₁ h₂ h₃ h₄ h₅ h₆ hm
  rw [four_swap_last]
  rw [triangle_flip Z (add_nonneg hx hb) (add_nonneg hy hc) hz] at h₁
  rw [add_comm b c,add_comm x y] at h₆
  exact four_bound_two ⟨hd.ik,hd.ij,hd.jk.symm⟩ hp ha hc hb hy hx hz
    h₁ h₃ h₂ h₅ h₄ h₆ hm

end CommonGeneratorThresholds
