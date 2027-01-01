module

public import CommonGeneratorThresholds.ThresholdLaw
public import CommonGeneratorThresholds.RawApplication
public import CommonGeneratorThresholds.RawLaws

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.Verified
open InvariantTensorRank Tensor Word Requests Filter Real
open scoped Classical
universe u

def spectral : SpectralInput := zhou_spectral zhou_laws

section
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] {w : J → ι → Prop} {a : J → ℝ}

theorem group_profile (P : RawPoint κ)
    (g : ι → κ) (hg : Function.Surjective g) :
    ∃ Q : RawPoint ι, ∀ S, Q.profile S = P.profile (g '' S) :=
  CommonGeneratorThresholds.ZhouLaws.group_profile zhou_laws P g hg

theorem subset_profile [Nontrivial ι] (P : RawPoint κ)
    (e : ι ↪ κ) :
    ∃ Q : RawPoint ι, ∀ S, P.profile (e '' S) = P.profile (Set.range e) * Q.profile S :=
  CommonGeneratorThresholds.ZhouLaws.subset_profile zhou_laws P e

theorem profile_cut [LinearOrder ι] (P : RawPoint ι)
    (W : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (t : ℝ) (ht : 0 ≤ t)
    (hc : ∀ U : Finset ι, U.Nonempty → Uᶜ.Nonempty → t ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j) :
    2*t ≤ ∑ i, ∑ j, W i j * P.profile {i,j} :=
  CommonGeneratorThresholds.ZhouLaws.profile_cut zhou_laws P W hw hs t ht hc

theorem profile_copositive (P : RawPoint ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) : 2*quadPrice P.profile a ≤ (∑ i, a i)^2 :=
  CommonGeneratorThresholds.ZhouLaws.profile_copositive zhou_laws P a ha

theorem triangle_value {a b c : ℝ} (hc : 0 ≤ c)
    (ha : c ≤ a) (hb : c ≤ b) :
    rawTriangle a b c = a + b + (max ((a+b)*c-a*b) 0)^2 / (4*a*b*c) :=
  CommonGeneratorThresholds.ZhouLaws.triangle_value zhou_laws hc ha hb

theorem support_limit [DecidableEq ι] [Nontrivial ι]
    (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) (ha : ∀ j, 0 ≤ a j) :
    Tendsto (fun n : ℕ => Real.logb 2
      (rank (labelTensor (sharedLegs ι)
        (fun S => 2^⌊(n:ℝ)*supportTotal w a S.val⌋₊))) / n)
      atTop (nhds (realPriceMax w a)) :=
  CommonGeneratorThresholds.ZhouLaws.support_limit zhou_laws hw ha

variable [Nontrivial ι]
theorem real_max (w : J → ι → Prop) (a : J → ℝ) :
    IsGreatest (supportPrice w a '' rawProfiles ι) (realPriceMax w a) :=
  CommonGeneratorThresholds.ZhouLaws.real_max zhou_laws w a

variable [DecidableEq ι] [DecidableEq J]
theorem lower_log (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (a : J → ℝ) (n : ℕ) :
    n * realPriceMax w a - Fintype.card J ≤ dyadicLogRank w a n :=
  CommonGeneratorThresholds.ZhouLaws.lower_log zhou_laws hw a n

theorem upper_log (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (ha : ∀ j, 0 ≤ a j) {K : ℕ} (hK : 0 < K) :
    ∃ C : ℝ, ∀ n : ℕ, K * dyadicLogRank w a n ≤
      C + n * (K * realPriceMax w a + Fintype.card J + 1) :=
  CommonGeneratorThresholds.ZhouLaws.upper_log zhou_laws hw ha hK

theorem real_rank_limit (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i)
    (ha : ∀ j, 0 ≤ a j) :
    Tendsto (fun n : ℕ => dyadicLogRank w a n / n) atTop (nhds (realPriceMax w a)) :=
  CommonGeneratorThresholds.ZhouLaws.real_rank_limit zhou_laws hw ha

end

section
variable {I : Bool → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] {s : ℝ}

theorem rectangular_formula (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a*b < (a+b)*c) (hbc : b*c < (b+c)*a) (hac : a*c < (a+c)*b) :
    Real.logb 2 (asymptoticRank
      (multiplication ℚ (fun i => dimensions a c i → Bool) (Fin b → Bool))) =
      ((a:ℝ)*b+a*c+b*c)^2 / (4*a*b*c) :=
  spectral_to_rectangular spectral a b c ha hb hc hab hbc hac

theorem rectangular_substitution (r : ℕ) (hr : 1 ≤ r) :
    omegaQ 1 r 1 = 1 + (r:ℝ) + 1 / (4*r) :=
  CommonGeneratorThresholds.rectangular_substitution (spectral_to_rectangular spectral) r hr

theorem binary_curve
    (hd : ∀ i, Fintype.card (I i) = 2) (hs : 0 ≤ s) (hr : 1 ≤ ⌊s⌋₊) :
    Phi I hs = 1 + (⌊s⌋₊ : ℝ) + 1 / (4 * ⌊s⌋₊) :=
  CommonGeneratorThresholds.binary_curve (spectral_to_rectangular spectral) hd hs hr

theorem binary_values (hd : ∀ i, Fintype.card (I i) = 2) :
    Phi I (s := 1) (by norm_num) = 9/4 ∧ Phi I (s := 2) (by norm_num) = 25/8 :=
  CommonGeneratorThresholds.binary_values (spectral_to_rectangular spectral) hd

theorem binary_saving (hd : ∀ i, Fintype.card (I i) = 2) :
    ∀ᶠ n : ℕ in atTop, (wordCost.{u} I n n : ℝ) ≤ (n:ℝ)^((5:ℝ)/2) ∧
      (n:ℝ)^((5:ℝ)/2) < (n:ℝ)^3 :=
  CommonGeneratorThresholds.binary_saving (spectral_to_rectangular spectral) hd

end

section
variable {ι : Type} [Fintype ι] {i j k : ι}
  {a b c x y z : ℝ} {r : Profile (Option ι)}

theorem full_triangle (a b c f : ℝ) :
    IsGreatest ((fun p => pairCost p none (some false) (some true) a b c + f * p Set.univ) ''
      rawProfiles (Option Bool)) (rawTriangle a b c + f) :=
  CommonGeneratorThresholds.ZhouLaws.full_triangle zhou_laws a b c f

theorem four_group (hd : Triple i j k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    rawTriangle (x+b) (y+c) z ∈ (fun p => fourPrice p i j k a b c x y z) '' rawProfiles (Option ι) ∧
    rawTriangle (b+c) a (x+y) ∈ (fun p => fourPrice p i j k a b c x y z) '' rawProfiles (Option ι) :=
  CommonGeneratorThresholds.four_group spectral hd ha hb hc hx hy hz

theorem four_copositive {p : Profile ι} (hp : p ∈ rawProfiles ι) (i j k l : ι)
    {A B C D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ht : A+B+C+D=1) :
    4*(A*B*p {i,j}+A*C*p {i,k}+A*D*p {i,l}+B*C*p {j,k}+B*D*p {j,l}+C*D*p {k,l}) ≤ 1 :=
  CommonGeneratorThresholds.four_copositive (Z := spectral) hp i j k l ha hb hc hd ht

theorem path_price {p : Profile (Option Bool)} (hp : p ∈ rawProfiles (Option Bool)) :
    1 ≤ p {none,some false} + p {none,some true} :=
  CommonGeneratorThresholds.path_price (Z := spectral) hp

variable {L : ℝ} {p : Profile (Option ι)}

theorem triangle_quota (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hp : rawTriangle a b c ≤ L) :
    cutQuota L (a+b) + cutQuota L (a+c) + cutQuota L (b+c) ≤ 1 :=
  CommonGeneratorThresholds.triangle_quota spectral hL ha hb hc hp

theorem four_bound (hd : Triple i j k) (hp : p ∈ rawProfiles (Option ι))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : rawTriangle (x+b) (y+c) z ≤ L) (h₂ : rawTriangle (x+a) (z+c) y ≤ L)
    (h₃ : rawTriangle (y+a) (z+b) x ≤ L) (h₄ : rawTriangle (a+b) c (y+z) ≤ L)
    (h₅ : rawTriangle (a+c) b (x+z) ≤ L) (h₆ : rawTriangle (b+c) a (x+y) ≤ L) :
    fourPrice p i j k a b c x y z ≤ L :=
  CommonGeneratorThresholds.four_bound (Z := spectral) hd hp ha hb hc hx hy hz h₁ h₂ h₃ h₄ h₅ h₆

theorem four_maximum (hd : Triple i j k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    IsGreatest ((fun p => fourPrice p i j k a b c x y z) '' rawProfiles (Option ι))
      (max (max (rawTriangle (x+b) (y+c) z) (rawTriangle (b+c) a (x+y)))
        (max (max (rawTriangle (x+a) (z+c) y) (rawTriangle (a+c) b (x+z)))
          (max (rawTriangle (y+a) (z+b) x) (rawTriangle (a+b) c (y+z))))) :=
  CommonGeneratorThresholds.four_maximum spectral hd ha hb hc hx hy hz

theorem triangle_transfer (hd : Triple i j k) (hr : r ∈ rawProfiles (Option ι))
    (a b c x y z f : ℝ) {d : ℝ} (hd₀ : 0 ≤ d) :
    fourPrice r i j k a b c x y z + f * onLeaves r {i,j,k} ≤
      fourPrice r i j k a b c (x+d) (y+d) (z+d) + (f-2*d) * onLeaves r {i,j,k} :=
  CommonGeneratorThresholds.triangle_transfer (Z := spectral) hd hr a b c x y z f hd₀

theorem sorted_three_upper {ι : Type} [Fintype ι] {i j k : ι}
    {r : Profile (Option ι)} {m p q a b c x y z f : ℝ}
    (hd : Triple i j k) (hr : r ∈ rawProfiles (Option ι))
    (H : AssignmentSpokes m p q a b c) (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (hf : 0 ≤ f) :
    fourPrice r i j k a b c x y z + f * onLeaves r {i,j,k} ≤
      max (envelope m (p+q) (x+y+f)) (x+y+f+(p+q)+gain (x+p) (y+q) z) :=
  CommonGeneratorThresholds.sorted_three_upper (Z := spectral) hd hr H hz hy hx hf

theorem best_assignment_upper {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : ι → Type} [∀ i, Fintype (I i)] {l a b i j k : ι} {m p q x y z f : ℕ}
    (h : Lightest I l m (p+q)) (ht : Triple l a b) (hs : leaves I = {l,a,b})
    (ha : mass I a = p) (hb : mass I b = q) (hqp : q ≤ p)
    (hd : Triple i j k) (he : leaves I = {i,j,k}) {r : Profile (Option ι)}
    (hr : r ∈ rawProfiles (Option ι)) (hy : z ≤ y) (hx : y ≤ x) :
    tripleCost (onLeaves r) i j k x y z f + starPrice r (mass I) ≤
      max (envelope m ((p:ℝ)+q) ((x:ℝ)+y+f))
        ((x:ℝ)+y+f+((p:ℝ)+q)+gain ((x:ℝ)+p) ((y:ℝ)+q) z) :=
  CommonGeneratorThresholds.best_assignment_upper spectral h ht hs ha hb hqp hd he hr hy hx

end

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j k : ι}
  {B : Set ι} {m R : ℝ} {a : ι → ℝ} {p : Profile (Option ι)} {r : Profile ι}

theorem pair_triangle (hr : r ∈ rawProfiles ι) (h : Triple i j k) :
    r {j,k} ≤ r {i,j} + r {i,k} :=
  CommonGeneratorThresholds.pair_triangle (Z := spectral) hr h

theorem cut_minimum [Nontrivial κ] [DecidableEq κ] {v : κ → ℝ} {u : Profile κ}
    (hu : u ∈ rawProfiles κ) (hm : 0 < m) (hR : m ≤ R)
    (hv : ∀ i, m ≤ v i) (ht : ∑ i, v i = m+R) :
    2*(m*R) ≤ quadPrice u v :=
  CommonGeneratorThresholds.cut_minimum (Z := spectral) hu hm hR hv ht

theorem star_cut_bound (H : Spokes B a m R) (hp : p ∈ rawProfiles (Option ι)) (x : ℝ) (hx : 0 < x) :
    4*x*starPrice p a + 4*m*R*onLeaves p B ≤ (m+R+x)^2 :=
  CommonGeneratorThresholds.star_cut_bound (Z := spectral) H hp x hx

variable {J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

theorem triple_tau [Nontrivial ι] (h : Triple i j k)
    {w : J → ι → Prop} (hw : ∀ j i, ∃ k, w j k ∧ k ≠ i) {x y z f : ℕ}
    (he : ∀ p, edgePrice p w = tripleCost p i j k x y z f) :
    tau w = rawTriangle x y z + f :=
  CommonGeneratorThresholds.triple_tau spectral h hw he

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {i j k : ι} {m p q x y z f n R : ℕ} {s t : ℝ}

omit [DecidableEq ι] [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem sorted_decrement (h : Triple i j k) (hb : leaves I = {i,j,k})
    {p : Profile (Option ι)} (hp : p ∈ rawProfiles (Option ι))
    (H : Spokes (leaves I) (mass I) m R)
    {x y z f n : ℝ} (hm : 1 ≤ (m:ℝ)) (hr : 2*(m:ℝ) ≤ R)
    (hn : 3*(m:ℝ) ≤ n) (hx : y ≤ x) (hy : z ≤ y) (hz : 1 ≤ z) (hf : 0 ≤ f) :
    tripleCost (onLeaves p) i j k x y z f + starPrice p (mass I) ≤
    max (n+R) (x+y+f+gain (x-1) (y-1) (z-1)+R) :=
  CommonGeneratorThresholds.sorted_decrement (Z := spectral) h hb hp H hm hr hn hx hy hz hf

omit [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem weighted_shared (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (hs : 0 ≤ s) :
    IsGreatest ((fun p => starPrice p (mass I) + s * onLeaves p (leaves I)) ''
      rawProfiles (Option ι)) (envelope m R s) :=
  CommonGeneratorThresholds.weighted_shared spectral h hb hs

theorem phase_integer (h : Lightest I i m R)
    (hb : 2 ≤ (leaves I).ncard) (r : ℕ) :
    phiValue I r = omegaQ m r R ∧ phiValue I r = envelope m R r :=
  CommonGeneratorThresholds.phase_integer spectral h hb r

theorem phi_envelope (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (hs : 0 ≤ s) :
    envelope m R ⌊s⌋₊ ≤ Phi I hs ∧ Phi I hs ≤ envelope m R s :=
  CommonGeneratorThresholds.phi_envelope spectral h hb hs

theorem strict_saving (h : Lightest I i m R)
    (hb : (leaves I).Nontrivial) (hs : 0 < s) :
    Phi I hs.le < (∑ j, mass I j) + s :=
  CommonGeneratorThresholds.strict_saving spectral h hb hs

omit [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem grouped_graph_lower (h : Lightest I i m R)
    (hd : Triple i j k) (hj : j ∈ leaves I) (hk : k ∈ leaves I)
    (x y z f : ℕ) :
    (f : ℝ) + rawTriangle (x + mass I j) (y + ((R : ℝ) - mass I j)) z ≤
      tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) :=
  CommonGeneratorThresholds.grouped_graph_lower spectral h hd hj hk x y z f

theorem grouped_lower (h : Lightest I i m R)
    (hd : Triple i j k) (hj : j ∈ leaves I) (hk : k ∈ leaves I)
    (t z f : ℕ) {s : ℝ} (hs : 0 ≤ s) (ht : rawTriangle t t z + f ≤ s) :
    rawTriangle (t+mass I j) ((t:ℝ)+R-mass I j) z + f ≤ Phi I hs :=
  CommonGeneratorThresholds.grouped_lower spectral h hd hj hk t z f hs ht

theorem three_maximum (hd : Triple i j k) (hb : leaves I = {i,j,k})
    (hs : 0 ≤ s) :
    ∃ (x y z f : ℕ) (i j k : ι) (p : Profile (Option ι)),
      z ≤ y ∧ y ≤ x ∧ Triple i j k ∧ leaves I = {i,j,k} ∧ p ∈ rawProfiles (Option ι) ∧
      (x:ℝ)+y+f+gain x y z ≤ s ∧
      Phi I hs = tripleCost (onLeaves p) i j k x y z f + starPrice p (mass I) ∧
      (z = 0 → Phi I hs ≤ Phi I (Nat.cast_nonneg ⌊s⌋₊)) :=
  CommonGeneratorThresholds.three_maximum spectral hd hb hs

theorem fractional_bounds (h : Lightest I i m R)
    (hd : Triple i j k) (hj : j ∈ leaves I) (hk : k ∈ leaves I) :
    JumpBounds (phiValue I) m R :=
  CommonGeneratorThresholds.fractional_bounds spectral h hd hj hk

theorem sharp_bounds (h : Lightest I i m R)
    (hd : Triple i j k) (hb : leaves I = {i,j,k}) :
    SharpJumpBounds (phiValue I) m R :=
  CommonGeneratorThresholds.sharp_bounds spectral h hd hb

theorem phase_bounds (h : Lightest I i m R)
    (hb : 3 ≤ (leaves I).ncard) : JumpBounds (phiValue I) m R ∧
    ((leaves I).ncard = 3 → SharpJumpBounds (phiValue I) m R) :=
  CommonGeneratorThresholds.phase_bounds spectral h hb

theorem phase_many (h : Lightest I i m R)
    (hb : 3 ≤ (leaves I).ncard) :
    (∀ n : ℕ, max 10 (2*m) ≤ n → ⌈√n/(2*((R:ℝ)+3))⌉₊ - 1 ≤ (phiJumps I n).ncard) ∧
    (∀ᶠ n : ℕ in atTop, √n/(4*((R:ℝ)+3)) ≤ ((phiJumps I n).ncard:ℝ)) ∧
    ∀ᶠ t : ℝ in atTop, 0 ≤ t+R-phiValue I t ∧
      t+R-phiValue I t ≤ 3*((R:ℝ)+3)/√t :=
  CommonGeneratorThresholds.phase_many spectral h hb

theorem phase_sharp (h : Lightest I i m R)
    (hb : (leaves I).ncard = 3) :
    (∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ n : ℕ in atTop,
      √θ/(4*√n) ≤ (n:ℝ)+R+θ-phiValue I (n+θ) ∧
      (n:ℝ)+R+θ-phiValue I (n+θ) ≤ 2*((R:ℝ)+3)/√n) ∧
    ∀ᶠ n : ℕ in atTop, 1/(16*(n:ℝ)) ≤ plateauLength (phiValue I) n ∧
      plateauLength (phiValue I) n ≤ ((R:ℝ)+3)^2/n :=
  CommonGeneratorThresholds.phase_sharp spectral h hb

theorem phase_binary (hb : (leaves I).ncard = 3)
    (h2 : ∀ u ∈ leaves I, Fintype.card (I u) = 2) :
    IsLeast {s : ℝ | IsPhiJump I s ∧ s ≠ (⌊s⌋₊:ℝ)} (9/2) ∧
    phiValue I 4 = 6 ∧ phiValue I (9/2) = 49/8 ∧
    ∀ n : ℕ, 4 ≤ n → ∃ r : ℝ, (n:ℝ) < r ∧ r ≤ n + 1/2 ∧ IsPhiJump I r :=
  CommonGeneratorThresholds.phase_binary spectral hb h2

theorem early_table_cells (hb : (leaves I).ncard = 3)
    (h2 : ∀ u ∈ leaves I, Fintype.card (I u) = 2) :
    (∀ s : ℝ, 0 ≤ s → s < 1 → phiValue I s = 3) ∧
    (∀ s : ℝ, 1 ≤ s → s < 2 → phiValue I s = 25/8) ∧
    (∀ s : ℝ, 2 ≤ s → s < 3 → phiValue I s = 4) ∧
    (∀ s : ℝ, 3 ≤ s → s < 4 → phiValue I s = 5) ∧
    (∀ s : ℝ, 4 ≤ s → s < 9/2 → phiValue I s = 6) ∧
    (∀ s : ℝ, 9/2 ≤ s → s < 5 → phiValue I s = 49/8) := by
  obtain ⟨u,v,w,h₁,h₂,h₃,he⟩ := Set.ncard_eq_three.mp hb
  exact CommonGeneratorThresholds.early_table_cells (binary_three_input spectral ⟨h₁,h₂,h₃⟩ he h2)

theorem early_fractional_iff (hb : (leaves I).ncard = 3)
    (h2 : ∀ u ∈ leaves I, Fintype.card (I u) = 2) (ht : s < 5) :
    IsPhiJump I s ∧ s ≠ (⌊s⌋₊:ℝ) ↔ s = 9/2 := by
  obtain ⟨u,v,w,h₁,h₂,h₃,he⟩ := Set.ncard_eq_three.mp hb
  exact CommonGeneratorThresholds.early_fractional_iff (binary_three_input spectral ⟨h₁,h₂,h₃⟩ he h2) ht

theorem early_move (hb : (leaves I).ncard = 3)
    (h2 : ∀ u ∈ leaves I, Fintype.card (I u) = 2) {n : ℕ} (hn : 4 ≤ n) :
    (n:ℝ) + 2 + 1/8 ≤ phiValue I (n + 1/2) := by
  obtain ⟨u,v,w,h₁,h₂,h₃,he⟩ := Set.ncard_eq_three.mp hb
  exact CommonGeneratorThresholds.early_move (binary_three_input spectral ⟨h₁,h₂,h₃⟩ he h2) hn

end CommonGeneratorThresholds.Verified
