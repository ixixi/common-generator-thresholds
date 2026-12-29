module

public import CommonGeneratorThresholds.FractionalLower

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Set ι} {i j k : ι}
  {Z : SpectralInput} {p : Profile (Option ι)}

def mark (B : Set ι) (i : ι) : ℝ := if i ∈ B then 1 else 0

omit [DecidableEq ι] in
theorem mark_sum (h : Triple i j k) (hb : B = {i,j,k}) (u : ι → ℝ) :
    ∑ i, mark B i*u i = u i + u j + u k := by
  have H : Finset.univ.filter (fun t => t ∈ B) = {i,j,k} := by ext; simp [hb]
  simp only [mark,ite_mul,one_mul,zero_mul,← Finset.sum_filter,H]
  rw [Finset.sum_insert (by simp [h.ij,h.ik]),Finset.sum_pair h.jk,add_assoc]

omit [DecidableEq ι] in
theorem mark_total (h : Triple i j k) (hb : B = {i,j,k}) :
    ∑ i, mark B i = 3 := by
  simpa using (show ∑ i, mark B i*1 = 3 from (mark_sum h hb (fun _ => 1)).trans (by norm_num))

omit [DecidableEq ι] in
theorem mark_quad (h : Triple i j k) (hb : B = {i,j,k}) (hp : p ∈ Z.points (Option ι)) :
    quadPrice (onLeaves p) (mark B) = 2 * pairCost (onLeaves p) i j k 1 1 1 := by
  have he (t) : ∑ v, mark B t * mark B v * onLeaves p {t,v} =
      mark B t * (onLeaves p {t,i} + onLeaves p {t,j} + onLeaves p {t,k}) := by
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [mark_sum h hb]
  have hh (u) : onLeaves p {u,u} = 0 := by simp [onLeaves,Z.singleton hp]
  unfold quadPrice
  simp_rw [he]
  rw [mark_sum h hb,pairCost,hh,hh,hh,Set.pair_comm j i,Set.pair_comm k i,Set.pair_comm k j]
  ring

omit [DecidableEq ι] in
theorem unit_spokes (h : Triple i j k) (hb : B = {i,j,k}) (hp : p ∈ Z.points (Option ι)) :
    starPrice p (mark B) + pairCost (onLeaves p) i j k 1 1 1 ≤ 4 ∧
    starPrice p (mark B) + pairCost (onLeaves p) i j k 2 2 2 ≤ 49/8 := by
  have hm (i) : 0 ≤ mark B i := by unfold mark; split <;> norm_num
  have hu := extended_copositive hp hm 1 (by norm_num)
  have hv := extended_copositive hp hm (1/2) (by norm_num)
  rw [mark_total h hb,mark_quad h hb hp] at hu hv
  constructor
  · linarith
  unfold pairCost at *
  linarith only [hv]


omit [DecidableEq ι] in
theorem triple_budget (h : Triple i j k) (hb : B = {i,j,k}) (hp : p ∈ Z.points (Option ι))
    {x y z f : ℝ} (hx : z ≤ x) (hy : z ≤ y) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    tripleCost (onLeaves p) i j k x y z f ≤
      (x+y+gain x y z+f) * onLeaves p B := by
  have hi : B.Nontrivial := ⟨i,by simp [hb],j,by simp [hb],h.ij⟩
  obtain ⟨q,hq,he⟩ := active_prices Z hp hi
  have ht := triple_subset h hq (hz.trans hx) (hz.trans hy) hz hf
  rw [Z.triangle_value x y z hz hx hy] at ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht (Z.bounds hp _).1)
  simp only [tripleCost,pairCost]
  rw [he {i,j} (by rw [hb]; grind),he {i,k} (by rw [hb]; grind),
    he {j,k} (by rw [hb]; grind),he {i,j,k} (by rw [hb])]
  ring

omit [DecidableEq ι] in
theorem star_decrement (p : Profile (Option ι)) (B : Set ι) (a : ι → ℝ) :
    starPrice p (fun t => a t - mark B t) = starPrice p a - starPrice p (mark B) := by
  simp [starPrice,sub_mul,Finset.sum_sub_distrib]


omit [DecidableEq ι] in
theorem residual_star (h : Triple i j k) (hb : B = {i,j,k}) (hp : p ∈ Z.points (Option ι))
    {a : ι → ℝ} {m R u n : ℝ} (H : Spokes B a m R) (hm : 1 ≤ m)
    (hr : 2*m ≤ R) (hu : 0 ≤ u) (hn : 3*m ≤ n) :
    4 + starPrice p (fun t => a t - mark B t) + u * onLeaves p B ≤
      max (n+R) (u+R+2) := by
  let v (t) := a t - mark B t
  have ht : ∑ t, v t = m + R - 3 := by
    simp only [v,Finset.sum_sub_distrib,H.total,mark_total h hb]
  have hv : starPrice p v ≤ ∑ t, v t := by
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_of_le_one_right _ (Z.bounds hp _).2
    by_cases h' : t ∈ B
    · simpa [v,mark,h'] using hm.trans (H.min t h')
    simp [v,mark,h',H.off t h']
  have hw : u * onLeaves p B ≤ u := mul_le_of_le_one_right hu (Z.bounds hp _).2
  change 4 + starPrice p v + _ ≤ _
  rcases eq_or_lt_of_le hm with h1|h1
  · exact le_max_of_le_right (by linarith)
  rcases le_total u (2*(m-1)) with ht'|ht'
  · exact le_max_of_le_left (by linarith)
  have H' : Spokes B v (m-1) (R-2) := by
    refine ⟨H.two,by linarith,by linarith,?_,?_,by linarith⟩
    · intro t h'
      simpa [v,mark,h'] using H.min t h'
    intro t h'
    simp [v,mark,h',H.off t h']
  have he := spoke_envelope H' hp hu
  rw [envelope_large H'.pos (by linarith) ht'] at he
  exact le_max_of_le_right (by linarith)

end CommonGeneratorThresholds
