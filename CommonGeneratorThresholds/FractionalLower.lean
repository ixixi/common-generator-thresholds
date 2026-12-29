module

public import CommonGeneratorThresholds.ThreeSort
public import CommonGeneratorThresholds.JumpRates

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter Equiv
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {I : ι → Type} [∀ i, Fintype (I i)] {i j k : ι} {m R : ℕ}
  {Z : SpectralInput}

theorem two_spare (h : Lightest I i m R) (hd : Triple i j k)
    (hj : j ∈ leaves I) (hk : k ∈ leaves I) :
    (m:ℝ)+mass I j+mass I k ≤ m+R ∧ 2*m ≤ R := by
  have hl := Finset.sum_le_univ_sum_of_nonneg (s := {i,j,k}) (f := mass I)
    (by intro v; unfold mass; positivity)
  rw [Finset.sum_insert (by simp [hd.ij,hd.ik]),Finset.sum_pair hd.jk,h.sum,h.weight] at hl
  refine ⟨by linarith,?_⟩
  exact_mod_cast (show (2:ℝ)*m ≤ R by linarith [h.lower j hj,h.lower k hk])

theorem grouped_star {q : Profile (Option Bool)} (hq : q ∈ Z.points (Option Bool))
    (h : Lightest I i m R) (hij : i ≠ j) :
    starPrice (fun S => q ((fun v : Option ι => v.elim none (triMap i j)) '' S)) (mass I) =
      mass I j * q {none,some false} + (R-mass I j)*q {none,some true} := by
  let g (v : Option ι) := v.elim none (triMap i j)
  let b := q {none,some true}
  let c := q {none,some false}
  have he (t : ι) :
      mass I t * q (g '' {none,some t}) = mass I t*b -
        (if i = t then mass I i*b else 0) + (if j = t then mass I j*(c-b) else 0) := by
    by_cases hi : i = t
    · subst t
      simp [g,triMap,hij.symm,Z.singleton hq]
    by_cases hj : j = t
    · subst t
      simp [g,triMap,hij,hij.symm,b,c]
      ring
    simp [g,triMap,hj,hi,Ne.symm hj,Ne.symm hi,b]
  unfold starPrice
  change ∑ t, mass I t * q (g '' {none,some t}) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,h.sum]
  simp [h.weight,c,b]
  ring

/-- Grouping gives a bound on this particular augmented graph before
any budget restriction or maximization. The two incident counts are independent. -/
theorem grouped_graph_lower (Z : SpectralInput) (h : Lightest I i m R)
    (hd : Triple i j k) (hj : j ∈ leaves I) (hk : k ∈ leaves I)
    (x y z f : ℕ) :
    (f : ℝ) + Z.psi (x + mass I j) (y + ((R : ℝ) - mass I j)) z ≤
      tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) := by
  have : Nonempty ι := ⟨i⟩
  have hw := triple_graph_allowed hd h.active hj hk x y z f
  have h0 := mass_pos hj
  have h1 := mass_pos hk
  have hn := (two_spare h hd hj hk).1
  obtain ⟨q,hq,hv⟩ := (Z.triangle (x + mass I j) (y + ((R : ℝ) - mass I j)) z
    (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) y]) (by positivity)).1
  let g (v : Option ι) := v.elim none (triMap i j)
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨u,hu⟩ := tri_map_surjective hd b
    exact ⟨some u,hu⟩
  have hu := (price_of_star Z hw).2 ⟨_,Z.group hq g hg,rfl⟩
  dsimp only at hu hv
  have hl : onLeaves (fun S => q (g '' S)) = fun S => q ((triMap i j) '' S) := by
    funext S
    rw [onLeaves,Set.image_image]
    rfl
  rw [hl,triple_graph_price,triple_group hq (triMap i j) (by simp [triMap])
    (by simp [triMap,hd.ij.symm]) (by simp [triMap,hd.ik.symm,hd.jk.symm]),
    grouped_star hq h hd.ij] at hu
  rw [← hv]
  unfold pairCost at hu ⊢
  linarith only [hu]


variable [Nonempty ι] [∀ l, DecidableEq (I l)] [∀ l, Nonempty (I l)]

theorem grouped_lower (Z : SpectralInput) (h : Lightest I i m R)
    (hd : Triple i j k) (hj : j ∈ leaves I) (hk : k ∈ leaves I)
    (t z f : ℕ) {s : ℝ} (hs : 0 ≤ s) (ht : Z.psi t t z + f ≤ s) :
    Z.psi (t+mass I j) ((t:ℝ)+R-mass I j) z + f ≤ Phi I hs := by
  have : Nontrivial ι := ⟨i,j,hd.ij⟩
  have hw := triple_graph_allowed hd h.active hj hk t t z f
  have hw' := triple_tau Z hd hw.1 (fun p => triple_graph_price p i j k t t z f)
  apply le_trans _ (star_le_phi hs hw (hw'.le.trans ht))
  rw [add_comm, add_sub_assoc]
  exact grouped_graph_lower Z h hd hj hk t t z f

theorem fractional_bounds (Z : SpectralInput) (h : Lightest I i m R)
    (hd : Triple i j k) (hj : j ∈ leaves I) (hk : k ∈ leaves I) :
    JumpBounds (phiValue I) m R := by
  intro n hn θ hθ h1
  have hb : (leaves I).Nontrivial := ⟨j,hj,k,hk,hd.jk⟩
  have H := light_spokes h hb
  have hn' : (2:ℝ)*m ≤ n := by exact_mod_cast (le_trans (le_max_right ..) hn)
  have hs := add_nonneg (Nat.cast_nonneg (α:=ℝ) n) hθ
  rw [phiValue_eq I hs]
  obtain ⟨ha,hr⟩ := two_spare h hd hj hk
  refine ⟨?_,?_⟩
  · let p := Fintype.card (I j) - 1
    let q := R - p
    let t := n/2
    let f := n-2*t
    have hp : mass I j = p := rfl
    have hk' := mass_pos hk
    have hpr : p ≤ R := by exact_mod_cast (show (p:ℝ) ≤ R by linarith)
    have hpq : p+q=R := Nat.add_sub_of_le hpr
    obtain ⟨z,_,hz,hg,hw⟩ := gain_choice (le_trans (le_max_left ..) hn) (t := t)
      rfl hpq hθ h1
    have he : (t:ℝ)+t+f=n := by
      exact_mod_cast (show t+t+f=n by unfold f t; omega)
    have hz' : (z:ℝ) ≤ t := Nat.cast_le.mpr hz
    have ht : Z.psi t t z + f ≤ n+θ := by
      rw [Z.triangle_value _ _ _ (by positivity) hz' hz']
      unfold gain at hg
      linarith
    have huv := grouped_lower Z h hd hj hk t z f hs ht
    have hr' : (R:ℝ) = p + (q:ℝ) := by exact_mod_cast hpq.symm
    rw [hp,show (t:ℝ)+R-p = t+q by linarith,
      Z.triangle_value _ _ _ (by positivity)
        (by linarith [Nat.cast_nonneg (α:=ℝ) p]) (by linarith [Nat.cast_nonneg (α:=ℝ) q])] at huv
    unfold gain at hw
    linarith
  have hu := phi_envelope_upper Z h hb hs
  rw [envelope_large H.pos (by exact_mod_cast hr) (by linarith)] at hu
  linarith

end CommonGeneratorThresholds
