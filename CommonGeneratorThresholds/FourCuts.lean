module

public import CommonGeneratorThresholds.FourMass

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open scoped Classical

variable {ι : Type} [Fintype ι] {Z : SpectralInput}
  {a b c x y z L u v w r s t : ℝ}

/-- With AB + CD maximal, the AB|CD coefficient vanishes. The six displayed
coefficients are twice the cut lengths, in singleton order followed by AC and AD. -/
theorem four_cut_expansion (a b c x y z u v w r s t : ℝ) :
    2*(a*u+b*v+c*w+x*r+y*s+z*t) =
      (a+b+c)*(v+w-t) + (a+x+y)*(r+s-t) + (b+x+z)*(v+r-u) +
      (c+y+z)*(w+s-u) + (a+c+x+z)*(u+t-v-s) + (a+b+y+z)*(u+t-w-r) := by
  ring

theorem four_cut_dual (h₁ : t ≤ v+w) (h₂ : t ≤ r+s) (h₃ : u ≤ v+r) (h₄ : u ≤ w+s)
    (h₅ : v+s ≤ u+t) (h₆ : w+r ≤ u+t)
    (ha : a+b+c ≤ 0) (hb : a+x+y ≤ 0) (hc : b+x+z ≤ 0) (hd : c+y+z ≤ 0)
    (hf : a+c+x+z ≤ 0) (hg : a+b+y+z ≤ 0) :
    a*u+b*v+c*w+x*r+y*s+z*t ≤ 0 := by
  linarith only [four_cut_expansion a b c x y z u v w r s t,
    mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr h₁),
    mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr h₂),
    mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr h₃),
    mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr h₄),
    mul_nonpos_of_nonpos_of_nonneg hf (sub_nonneg.mpr h₅),
    mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr h₆)]

theorem four_copositive {p : Profile ι} (hp : p ∈ Z.points ι) (i j k l : ι)
    {A B C D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ht : A+B+C+D=1) :
    4*(A*B*p {i,j}+A*C*p {i,k}+A*D*p {i,l}+B*C*p {j,k}+B*D*p {j,l}+C*D*p {k,l}) ≤ 1 := by
  let m (v : ι) := (if i=v then A else 0) + (if j=v then B else 0) +
    (if k=v then C else 0) + (if l=v then D else 0)
  have hm (v) : 0 ≤ m v := by unfold m; split_ifs <;> positivity
  have hsum (f : ι → ℝ) :
      ∑ v, m v * f v = A*f i + B*f j + C*f k + D*f l := by
    simp [m,add_mul,ite_mul,Finset.sum_add_distrib]
  have hs : ∑ v, m v = 1 := by simpa [ht] using hsum (fun _ => 1)
  have h := Z.copositive hp m hm
  have hq (v) : ∑ w, m v * m w * p {v,w} =
      m v * (A*p {v,i}+B*p {v,j}+C*p {v,k}+D*p {v,l}) := by
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [hsum]
  rw [hs,quadPrice] at h
  simp_rw [hq] at h
  rw [hsum] at h
  simp only [Set.insert_eq_of_mem (Set.mem_singleton _),Z.singleton hp,
    Set.pair_comm j i,Set.pair_comm k i,Set.pair_comm l i,
    Set.pair_comm k j,Set.pair_comm l j,Set.pair_comm l k] at h
  linarith only [h]

/-- The degrees of the triangle yield the quotas of the three merged blocks. -/
theorem merged_quota (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hp : Z.psi a b c ≤ L)
    (hu : u = a+b) (hv : v = a+c) (hw : w = b+c) :
    u ∈ Set.Icc 0 L ∧ v ∈ Set.Icc 0 L ∧ w ∈ Set.Icc 0 L ∧
      cutQuota L u + (cutQuota L v + cutQuota L w) ≤ 1 := by
  subst u v w
  obtain ⟨h₁,h₂,h₃⟩ := triangle_degrees Z ha hb hc
  exact ⟨⟨by positivity,h₁.trans hp⟩,⟨by positivity,h₂.trans hp⟩,⟨by positivity,h₃.trans hp⟩,
    by rw [← add_assoc]; exact triangle_quota Z hL ha hb hc hp⟩

theorem four_capacities (hL : 0 < L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : Z.psi (x+b) (y+c) z ≤ L) (h₂ : Z.psi (x+a) (z+c) y ≤ L)
    (h₃ : Z.psi (y+a) (z+b) x ≤ L) (h₄ : Z.psi (a+b) c (y+z) ≤ L)
    (h₅ : Z.psi (a+c) b (x+z) ≤ L) (h₆ : Z.psi (b+c) a (x+y) ≤ L) :
    ∃ A B C D : ℝ, A+B+C+D=1 ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧
      a+b+c ≤ 4*L*A*(B+C+D) ∧ a+x+y ≤ 4*L*B*(A+C+D) ∧ b+x+z ≤ 4*L*C*(A+B+D) ∧
      c+y+z ≤ 4*L*D*(A+B+C) ∧ a+c+x+z ≤ 4*L*(A+C)*(B+D) ∧
      a+b+y+z ≤ 4*L*(A+D)*(B+C) := by
  obtain ⟨he,hC,hD,e₂⟩ := merged_quota hL (by positivity) (by positivity) hz h₁
    (show b+c+x+y = _ by ring) (show b+x+z = _ by ring) (show c+y+z = _ by ring)
  obtain ⟨hf,hB,_,f₂⟩ := merged_quota hL (by positivity) (by positivity) hy h₂
    (show a+c+x+z = _ by ring) (show a+x+y = _ by ring) (show c+y+z = _ by ring)
  obtain ⟨hg,_,_,g₂⟩ := merged_quota hL (by positivity) (by positivity) hx h₃
    (show a+b+y+z = _ by ring) (show a+x+y = _ by ring) (show b+x+z = _ by ring)
  obtain ⟨hA,_,_,g₁⟩ := merged_quota hL (by positivity) hc (by positivity) h₄
    (show a+b+c = _ by ring) (show a+b+y+z = _ by ring) (show c+y+z = _ by ring)
  obtain ⟨_,_,_,f₁⟩ := merged_quota hL (by positivity) hb (by positivity) h₅
    (show a+b+c = _ by ring) (show a+c+x+z = _ by ring) (show b+x+z = _ by ring)
  obtain ⟨_,_,_,e₁⟩ := merged_quota hL (by positivity) ha (by positivity) h₆
    (show a+b+c = _ by ring) (show b+c+x+y = _ by ring) (show a+x+y = _ by ring)
  exact four_mass hL hA hB hC hD he hf hg (by ring) (by linarith only [e₁]) e₂
    (by linarith only [f₁]) f₂ (by linarith only [g₁]) g₂

end CommonGeneratorThresholds
