module

public import CommonGeneratorThresholds.WeightedBridge

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι κ J : Type} [Fintype ι] [Fintype κ]
  {Z : SpectralInput} {B : Set ι} {m R : ℝ} {a : ι → ℝ}
  {p : Profile (Option ι)}

structure Spokes (B : Set ι) (a : ι → ℝ) (m R : ℝ) : Prop where
  two : B.Nontrivial
  pos : 0 < m
  le : m ≤ R
  min : ∀ i ∈ B, m ≤ a i
  off : ∀ i ∉ B, a i = 0
  total : ∑ i, a i = m+R

theorem spoke_nonneg (H : Spokes B a m R) (i : ι) : 0 ≤ a i := by
  by_cases hi : i ∈ B
  · exact H.pos.le.trans (H.min i hi)
  exact (H.off i hi).ge

theorem active_prices (Z : SpectralInput) (hp : p ∈ Z.points (Option ι)) (hb : B.Nontrivial) :
    ∃ q ∈ Z.points ι, ∀ S : Set ι, S ⊆ B → onLeaves p S = onLeaves p B * q S := by
  have : Nontrivial B := Set.nontrivial_coe_sort.mpr hb
  let e : B ↪ Option ι := ⟨fun i => some i.val,by intro x y h; exact Subtype.ext (Option.some.inj h)⟩
  let r := Function.invFun (Subtype.val : B → ι)
  have hl : Function.LeftInverse r Subtype.val := Function.leftInverse_invFun Subtype.val_injective
  obtain ⟨u,hu,he⟩ := Z.subset hp e
  refine ⟨_,Z.group hu r hl.surjective,fun S hS => ?_⟩
  have hi : e '' (r '' S) = (some '' S : Set (Option ι)) := by
    rw [Set.image_image]
    apply Set.image_congr
    intro i hi
    exact congrArg (fun t : B => some t.val) (hl ⟨i,hS hi⟩)
  have hr : Set.range e = some '' B := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  simpa only [hi,hr,onLeaves] using he (r '' S)

/-- A lower bound for each cut, counting each crossing pair once. -/
theorem product_cut_lower [DecidableEq κ] {v : κ → ℝ} (hm : 0 < m)
    (hv : ∀ i, m ≤ v i) (ht : ∑ i, v i = m+R)
    (U : Finset κ) (hU : U.Nonempty) (hV : Uᶜ.Nonempty) :
    m*R ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, v i * v j := by
  have hn (i) := hm.le.trans (hv i)
  have hL (V : Finset κ) (h : V.Nonempty) : m ≤ ∑ i ∈ V, v i := by
    obtain ⟨k,hk⟩ := h
    exact (hv k).trans (Finset.single_le_sum (fun i _ => hn i) hk)
  have he := (Finset.sum_add_sum_compl U v).trans ht
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hL U hU)) (sub_nonneg.mpr (hL _ hV)),
    congrArg (fun t : ℝ => m*t) he]

theorem cut_minimum [Nontrivial κ] [DecidableEq κ] {v : κ → ℝ} {u : Profile κ}
    (hu : u ∈ Z.points κ) (hm : 0 < m) (hR : m ≤ R)
    (hv : ∀ i, m ≤ v i) (ht : ∑ i, v i = m+R) :
    2*(m*R) ≤ quadPrice u v := by
  have hn (i) := hm.le.trans (hv i)
  apply Z.cut hu (fun i j => v i * v j) (fun i j => mul_nonneg (hn i) (hn j))
    (fun i j => mul_comm _ _) _ (mul_nonneg hm.le (hm.le.trans hR))
  exact product_cut_lower hm hv ht

theorem active_sum (B : Set ι) {v : ι → ℝ} (hv : ∀ i ∉ B, v i = 0) :
    ∑ i : B, v i.val = ∑ i, v i :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun i h => hv i (fun hi => h ⟨⟨i,hi⟩,rfl⟩)) (fun _ => rfl)


theorem active_cut (H : Spokes B a m R) (hp : p ∈ Z.points (Option ι)) :
    2*(m*R)*onLeaves p B ≤ quadPrice (onLeaves p) a := by
  have : Nontrivial B := Set.nontrivial_coe_sort.mpr H.two
  let e : B ↪ Option ι := ⟨fun i => some i.val,by intro x y h; exact Subtype.ext (Option.some.inj h)⟩
  obtain ⟨u,hu,he⟩ := Z.subset hp e
  have ht := cut_minimum (v := fun i : B => a i.val) hu H.pos H.le
    (fun i => H.min i i.property) ((active_sum _ H.off).trans H.total)
  have hr : Set.range e = some '' B := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  refine (mul_le_mul_of_nonneg_right ht (Z.bounds hp _).1).trans_eq ?_
  unfold quadPrice
  rw [Finset.sum_mul]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro i h
    simp [H.off i (fun hi => h ⟨⟨i,hi⟩,rfl⟩)]
  intro i
  rw [Finset.sum_mul]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro j h
    simp [H.off j (fun hj => h ⟨⟨j,hj⟩,rfl⟩)]
  intro j
  have h := he {i,j}
  rw [Set.image_insert_eq,Set.image_singleton,hr] at h
  simp only [onLeaves,Set.image_insert_eq,Set.image_singleton]
  change _ = _ * p {e i,e j}
  rw [h]
  ring


theorem extended_copositive (hp : p ∈ Z.points (Option ι)) (ha : ∀ i, 0 ≤ a i)
    (x : ℝ) (hx : 0 < x) :
    4*x*starPrice p a + 2*quadPrice (onLeaves p) a ≤ ((∑ i, a i)+x)^2 := by
  let b : Option ι → ℝ := fun i => i.elim x a
  have hb (i) : 0 ≤ b i := by cases i; exact hx.le; exact ha _
  have he : quadPrice p b = x * starPrice p a + (x * starPrice p a + quadPrice (onLeaves p) a) := by
    unfold quadPrice starPrice onLeaves
    rw [Fintype.sum_option]
    simp only [Fintype.sum_option,Set.insert_eq_of_mem (Set.mem_singleton _),Z.singleton hp,
      mul_zero,zero_add,Finset.sum_add_distrib,Set.image_insert_eq,Set.image_singleton,
      Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      change x*a i*_ = x*(a i*_)
      ring
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change a i*x*p {some i,none} = x*(a i*p {none,some i})
    rw [Set.pair_comm]
    ring
  have h := Z.copositive hp b hb
  rw [he,Fintype.sum_option] at h
  change _ ≤ (x + ∑ i, a i)^2 at h
  linarith

theorem star_cut_bound (H : Spokes B a m R) (hp : p ∈ Z.points (Option ι)) (x : ℝ) (hx : 0 < x) :
    4*x*starPrice p a + 4*m*R*onLeaves p B ≤ (m+R+x)^2 := by
  have h := extended_copositive hp (spoke_nonneg H) x hx
  rw [H.total] at h
  linarith [active_cut H hp]

end CommonGeneratorThresholds
