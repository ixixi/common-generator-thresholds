module

public import CommonGeneratorThresholds.ThresholdLaw
public import CommonGeneratorThresholds.RawApplication
public import CommonGeneratorThresholds.VerifiedSpectrum

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.Verified
open InvariantTensorRank Tensor Word Requests Filter Real
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {i j k : ι} {m p q x y z f n R : ℕ} {s t : ℝ}

omit [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem assigned_first {i j k : ι} (h : Lightest I i m (p+q))
    (hd : Triple i j k) (he : leaves I = {i,j,k}) (x y z f : ℕ) :
    envelope m ((p:ℝ)+q) ((x:ℝ)+y+f) ≤
      tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) :=
  CommonGeneratorThresholds.assigned_first spectral h hd he x y z f

omit [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem assigned_second {i j k : ι} (h : Lightest I i m (p+q))
    (hd : Triple i j k) (he : leaves I = {i,j,k}) (ha : mass I j = p)
    {x y z : ℕ} (hx : z ≤ x) (hy : z ≤ y) (f : ℕ) :
    (x:ℝ)+y+f+((p:ℝ)+q)+gain ((x:ℝ)+p) ((y:ℝ)+q) z ≤
      tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) :=
  CommonGeneratorThresholds.assigned_second spectral h hd he ha hx hy f

omit [Nonempty ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem assigned_lower {i j k : ι} (h : Lightest I i m (p+q))
    (hd : Triple i j k) (he : leaves I = {i,j,k}) (ha : mass I j = p)
    (hx : z ≤ x) (hy : z ≤ y) (f : ℕ) :
    assignmentValue m p q x y z f ≤ tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) :=
  CommonGeneratorThresholds.assigned_lower spectral h hd he ha hx hy f

omit [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem best_assignment {i j k : ι} (h : Lightest I i m (p+q))
    (hd : Triple i j k) (he : leaves I = {i,j,k}) (ha : mass I j = p) (hb : mass I k = q)
    (hq : q ≤ p) (hy : z ≤ y) (hx : y ≤ x) (f : ℕ) :
    tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) = assignmentValue m p q x y z f :=
  CommonGeneratorThresholds.best_assignment spectral h hd he ha hb hq hy hx f

omit [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem assignment_upper (h : ThreeMass I m p q)
    {i j k : ι} (hd : Triple i j k) (he : leaves I = {i,j,k}) (hy : z ≤ y) (hx : y ≤ x) (f : ℕ) :
    tau (starEdges (StarCount I) (tripleGraph i j k x y z f)) ≤ assignmentValue m p q x y z f :=
  CommonGeneratorThresholds.assignment_upper spectral h hd he hy hx f

theorem phase_real (h : ThreeMass I m p q) (hs : 0 ≤ s) :
    phiValue I s = max (envelope m ((p:ℝ)+q) ⌊s⌋₊) ((p:ℝ)+q+bestCandidate p q hs) ∧
      (∃ r : ℚ, (r:ℝ) = phiValue I s) ∧
      (IsPhiJump I s → ∃ r : ℚ, (r:ℝ) = s) :=
  CommonGeneratorThresholds.phase_real spectral h hs

theorem phase_leading (h : ThreeMass I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      |rootHeight I p q n t-max (t-√((p:ℝ)*q)/√n) 0| ≤ K/n :=
  CommonGeneratorThresholds.phase_leading spectral h

theorem phase_model (h : ThreeMass I m p q) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      max (rootModel p q n t) 0 - C/n ≤ rootHeight I p q n t ∧
      rootHeight I p q n t ≤ max (rootModel p q n t) 0 + K/(n*√n) :=
  CommonGeneratorThresholds.phase_model spectral h

theorem phase_boundary (h : ThreeMass I m p q) {V : ℝ} (hv : 0 ≤ V) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ V →
      |phiValue I (n+r/n)-n-((p:ℝ)+q)-(max (√r-√((p:ℝ)*q)) 0)^2/n| ≤ K/(n*√n) :=
  CommonGeneratorThresholds.phase_boundary spectral h hv

theorem phase_linear (h : ThreeMass I m p q) {u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*n ≤ ((jumpWindow I n u v).ncard:ℝ) :=
  CommonGeneratorThresholds.phase_linear spectral h hu huv hv

theorem phase_plateau (h : ThreeMass I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |plateauLength (phiValue I) n - (p:ℝ)*q/n| ≤ K/(n*√n) :=
  CommonGeneratorThresholds.phase_plateau spectral h

theorem phase_deficit (h : ThreeMass I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      |(n:ℝ)+((p:ℝ)+q)+θ-phiValue I (n+θ)-2*√((p:ℝ)*q*θ/n)| ≤ K/n :=
  CommonGeneratorThresholds.phase_deficit spectral h

theorem phase_count_upper (h : ThreeMass I m p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ((phiJumps I n).ncard:ℝ) ≤ C * (n:ℝ)^((7:ℝ)/4) :=
  CommonGeneratorThresholds.phase_count_upper spectral h

theorem phase_square (h : ThreeMass I m p q) (hs : IsSquare (p*q))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((7:ℝ)/6) ≤ (jumpWindow I n u v).ncard :=
  CommonGeneratorThresholds.phase_square spectral h hs hu huv hv

theorem phase_nonsquare (h : ThreeMass I m p q) (hs : ¬IsSquare (p*q))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((11:ℝ)/10) ≤ (jumpWindow I n u v).ncard :=
  CommonGeneratorThresholds.phase_nonsquare spectral h hs hu huv hv

theorem phase_superlinear (h : ThreeMass I m p q)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((11:ℝ)/10) ≤ (jumpWindow I n u v).ncard ∧
      (jumpWindow I n u v).ncard ≤ (phiJumps I n).ncard ∧
      ((phiJumps I n).ncard:ℝ) ≤ C*(n:ℝ)^((7:ℝ)/4) :=
  CommonGeneratorThresholds.phase_superlinear spectral h hu huv hv

theorem independent {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {J : κ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (J i)]
    {r : ℕ} (h : ThreeMass I m p q) (h' : ThreeMass J r p q)
    (hs : 0 ≤ s) (hn : 2*m ≤ ⌊s⌋₊) (hn' : 2*r ≤ ⌊s⌋₊) :
    phiValue I s = phiValue J s :=
  CommonGeneratorThresholds.ThreeLaw.independent (three_law spectral h) (three_law spectral h') hs hn hn'

theorem normalized_mono (h : ThreeMass I m p q) {θ : ℝ}
    (hθ : 0 ≤ θ) (ht : θ < 1) {r : ℕ} (hn : 2*m ≤ n) (hr : n ≤ r) :
    phiValue I (n+θ)-n-((p:ℝ)+q) ≤ phiValue I (r+θ)-r-((p:ℝ)+q) :=
  CommonGeneratorThresholds.ThreeLaw.normalized_mono (three_law spectral h) hθ ht hn hr

theorem gain_lower (h : ThreeMass I m p q) (hx : z ≤ x) (hy : z ≤ y)
    (hn : x+y ≤ n) (hg : gain x y z ≤ t^2) :
    √(gain ((x:ℝ)+p) ((y:ℝ)+q) z) ≤ rootHeight I p q n t :=
  CommonGeneratorThresholds.ThreeLaw.gain_lower (three_law spectral h) hx hy hn hg

theorem jump_entry (h : ThreeMass I m p q) (hs : IsPhiJump I s)
    (hn : (⌊s⌋₊:ℝ) < s) :
    ∃ x y z f : ℕ, z ≤ y ∧ y ≤ x ∧ (x:ℝ)+y+f+gain x y z = s ∧
      phiValue I s = (x:ℝ)+y+f+((p:ℝ)+q)+shifted p q x y z :=
  CommonGeneratorThresholds.ThreeLaw.jump_entry (three_law spectral h) hs hn

theorem localize (h : ThreeMass I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 < rootHeight I p q n t → ∀ x y z f : ℕ, OptimalAt I p q n t x y z f →
      x+y+f = n ∧ rootHeight I p q n t ≤ rootModel p q n t + K/(n*√n) ∧
      LocalCandidate (splitRatio p q) K n x y z :=
  CommonGeneratorThresholds.ThreeLaw.localize (three_law spectral h) h.nearGain h.tangent h.winner

theorem upper_model (h : ThreeMass I m p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 < rootHeight I p q n t → rootHeight I p q n t ≤ rootModel p q n t + K/(n*√n) :=
  CommonGeneratorThresholds.ThreeLaw.upper_model (three_law spectral h) h.nearGain h.tangent h.winner

theorem three_thresholds (h : ThreeMass I m p q) :
    (∀ s : ℝ, ∀ hs : 0 ≤ s,
      phiValue I s = max (envelope m ((p:ℝ)+q) ⌊s⌋₊) ((p:ℝ)+q+bestCandidate p q hs) ∧
      (∃ r : ℚ, (r:ℝ) = phiValue I s) ∧
      (IsPhiJump I s → ∃ r : ℚ, (r:ℝ) = s)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |plateauLength (phiValue I) n - (p:ℝ)*q/n| ≤ K/(n*√n)) ∧
    (∀ u v : ℝ, 0 < u → u < v → v < 1 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((11:ℝ)/10) ≤ (jumpWindow I n u v).ncard ∧
      (jumpWindow I n u v).ncard ≤ (phiJumps I n).ncard ∧
      ((phiJumps I n).ncard:ℝ) ≤ C*(n:ℝ)^((7:ℝ)/4)) ∧
    (IsSquare (p*q) → ∀ u v : ℝ, 0 < u → u < v → v < 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((7:ℝ)/6) ≤ (jumpWindow I n u v).ncard) := by
  exact CommonGeneratorThresholds.three_thresholds zhou_laws h

end CommonGeneratorThresholds.Verified
